import FormalConjectures.ErdosProblems.«1140»
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
Self-contained elementary real-variable proof that
`{n : ℕ | Erdos1140Prop n} \ {2, 5, 7, 13, 31, 61, 181, 199}` is a subsingleton.
-/

namespace OMA.Erdos1140Proof

open Filter Topology

def convOne (f : ℕ → ℤ) (m : ℕ) : ℤ := ∑ d ∈ m.divisors, f d

def rootCount (n q : ℕ) : ℕ :=
  ((Finset.range q).filter (fun B => B ^ 2 % q = (2 * n) % q)).card

def rootConv (n m : ℕ) : ℕ :=
  ∑ g ∈ m.divisors.filter (fun g => g ^ 2 ∣ m), rootCount n (m / g ^ 2)

def QFormEquiv (A B C A' B' C' : ℤ) : Prop :=
  ∃ p q r s : ℤ, p * s - q * r = 1 ∧
    A' = A * p ^ 2 + 2 * B * p * r + C * r ^ 2 ∧
    B' = A * p * q + B * (p * s + q * r) + C * r * s ∧
    C' = A * q ^ 2 + 2 * B * q * s + C * s ^ 2

lemma QFormEquiv.refl (A B C : ℤ) : QFormEquiv A B C A B C :=
  ⟨1, 0, 0, 1, by ring, by ring, by ring, by ring⟩

lemma QFormEquiv.trans {A1 B1 C1 A2 B2 C2 A3 B3 C3 : ℤ}
    (h1 : QFormEquiv A1 B1 C1 A2 B2 C2) (h2 : QFormEquiv A2 B2 C2 A3 B3 C3) :
    QFormEquiv A1 B1 C1 A3 B3 C3 := by
  obtain ⟨p1, q1, r1, s1, hd1, hA1, hB1, hC1⟩ := h1
  obtain ⟨p2, q2, r2, s2, hd2, hA2, hB2, hC2⟩ := h2
  refine ⟨p1 * p2 + q1 * r2, p1 * q2 + q1 * s2, r1 * p2 + s1 * r2, r1 * q2 + s1 * s2, ?_, ?_, ?_, ?_⟩
  · linear_combination (p2 * s2 - q2 * r2) * hd1 + hd2
  · rw [hA2, hA1, hB1, hC1]; ring
  · rw [hB2, hA1, hB1, hC1]; ring
  · rw [hC2, hA1, hB1, hC1]; ring

lemma QFormEquiv.symm {A B C A' B' C' : ℤ} (h : QFormEquiv A B C A' B' C') :
    QFormEquiv A' B' C' A B C := by
  obtain ⟨p, q, r, s, hd, hA, hB, hC⟩ := h
  refine ⟨s, -q, -r, p, ?_, ?_, ?_, ?_⟩
  · linarith
  · rw [hA, hB, hC]
    linear_combination A * (p * s - q * r + 1) * (-hd)
  · rw [hA, hB, hC]
    linear_combination B * (p * s - q * r + 1) * (-hd)
  · rw [hA, hB, hC]
    linear_combination C * (p * s - q * r + 1) * (-hd)

lemma QFormEquiv.disc {A B C A' B' C' : ℤ} (h : QFormEquiv A B C A' B' C') :
    B' ^ 2 - A' * C' = B ^ 2 - A * C := by
  obtain ⟨p, q, r, s, hd, hA, hB, hC⟩ := h
  rw [hA, hB, hC]
  linear_combination (B ^ 2 - A * C) * (p * s - q * r + 1) * hd

noncomputable def Lχ (f : ℕ → ℤ) (s : ℝ) : ℝ :=
  limUnder atTop (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s)

noncomputable def Ztilde (s : ℝ) : ℝ :=
  limUnder atTop (fun N : ℕ =>
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s)) - ((N : ℝ) ^ (1 - s) - 1) / (1 - s))

namespace Part12
open Erdos1140

lemma prime_of_prop {n : ℕ} (h : Erdos1140Prop n) : n.Prime := by
  have h0 := h.2 0 (by simpa using h.1)
  simpa using h0

lemma zero_split {n p : ℕ} (hn : Erdos1140Prop n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsize : p ^ 2 + 1 < 2 * n) (y : ℕ) : y ^ 2 % p ≠ (2 * n) % p := by
  intro hmod
  have hnp : n.Prime := prime_of_prop hn
  have hodd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hhalf : 2 * ((p + 1) / 2) = p + 1 := by omega
  let x0 : ℕ := (y * ((p + 1) / 2)) % p
  have hx0_lt : x0 < p := Nat.mod_lt _ hp.pos
  have h2x0 : (2 * x0) % p = y % p := by
    dsimp [x0]
    calc
      (2 * (y * ((p + 1) / 2) % p)) % p = (2 * (y * ((p + 1) / 2))) % p := by
        rw [Nat.mul_mod_mod]
      _ = (y * (2 * ((p + 1) / 2))) % p := by ring_nf
      _ = (y * (p + 1)) % p := by rw [hhalf]
      _ = (y * p + y) % p := by ring_nf
      _ = y % p := by rw [Nat.mul_add_mod_self_right]
  let x : ℕ := min x0 (p - x0)
  have hx_le : 2 * x + 1 ≤ p := by
    dsimp [x]
    omega
  have hx_sq : x ^ 2 % p = x0 ^ 2 % p := by
    dsimp [x]
    by_cases hle : x0 ≤ p - x0
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle)]
      have hsub : (p - x0) ^ 2 + 2 * p * x0 = p ^ 2 + x0 ^ 2 := by
        zify [le_of_lt hx0_lt]
        ring
      have h1 : ((p - x0) ^ 2 + 2 * p * x0) % p = (p - x0) ^ 2 % p := by
        rw [show 2 * p * x0 = p * (2 * x0) by ring, Nat.add_mul_mod_self_left]
      have h2 : (p ^ 2 + x0 ^ 2) % p = x0 ^ 2 % p := by
        rw [show p ^ 2 = p * p by ring, Nat.mul_add_mod_self_left]
      rw [← h1, hsub, h2]
  have h4x_mod : (2 * (2 * x ^ 2)) % p = (2 * n) % p := by
    calc
      (2 * (2 * x ^ 2)) % p = (4 * (x ^ 2 % p)) % p := by
        rw [show 2 * (2 * x ^ 2) = 4 * x ^ 2 by ring, Nat.mul_mod_mod]
      _ = (4 * (x0 ^ 2 % p)) % p := by rw [hx_sq]
      _ = ((2 * x0) ^ 2) % p := by
        rw [Nat.mul_mod_mod, show 4 * x0 ^ 2 = (2 * x0) ^ 2 by ring]
      _ = (((2 * x0) % p) ^ 2) % p := by rw [Nat.pow_mod]
      _ = ((y % p) ^ 2) % p := by rw [h2x0]
      _ = y ^ 2 % p := by rw [← Nat.pow_mod]
      _ = (2 * n) % p := hmod
  have h2x_lt : 2 * x ^ 2 < n := by nlinarith
  have hdvd_diff : p ∣ n - 2 * x ^ 2 := by
    have hmod2 : (2 * (n - 2 * x ^ 2)) % p = 0 := by
      have hsub : 2 * n = 2 * (n - 2 * x ^ 2) + 2 * (2 * x ^ 2) := by omega
      have h0 : (2 * (n - 2 * x ^ 2) + 2 * (2 * x ^ 2)) % p = (2 * (2 * x ^ 2)) % p := by
        rw [← hsub, h4x_mod]
      have h1 : (2 * (n - 2 * x ^ 2) % p + 2 * (2 * x ^ 2) % p) % p = 2 * (2 * x ^ 2) % p := by
        simpa [Nat.add_mod] using h0
      have ha := Nat.mod_lt (2 * (n - 2 * x ^ 2)) hp.pos
      have hb := Nat.mod_lt (2 * (2 * x ^ 2)) hp.pos
      by_contra hne
      have hpos : 0 < 2 * (n - 2 * x ^ 2) % p := Nat.pos_of_ne_zero hne
      by_cases hsum : 2 * (n - 2 * x ^ 2) % p + 2 * (2 * x ^ 2) % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have hlt2 : 2 * (n - 2 * x ^ 2) % p + 2 * (2 * x ^ 2) % p - p < p := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at h1; omega
    have h2dvd : p ∣ 2 * (n - 2 * x ^ 2) := Nat.dvd_of_mod_eq_zero hmod2
    have hcop2 : Nat.Coprime p 2 := by
      rw [Nat.coprime_comm]
      exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
    exact hcop2.dvd_of_dvd_mul_left h2dvd
  have hprime_diff : (n - 2 * x ^ 2).Prime := hn.2 x h2x_lt
  have heq : p = n - 2 * x ^ 2 := (Nat.prime_dvd_prime_iff_eq hp hprime_diff).mp hdvd_diff
  have hsum_eq : 2 * n = 4 * x ^ 2 + 2 * p := by omega
  nlinarith

lemma thue_pigeonhole {n : ℕ} (hn : 0 < n) (c : ℕ) :
    ∃ (a b : ℤ), (a ≠ 0 ∨ b ≠ 0) ∧ |a| ≤ (Nat.sqrt n : ℤ) ∧ |b| ≤ (Nat.sqrt n : ℤ) ∧
      (n : ℤ) ∣ a - (c : ℤ) * b := by
  let K := Nat.sqrt n
  let S : Finset (ℕ × ℕ) := Finset.range (K + 1) ×ˢ Finset.range (K + 1)
  have hcard : (Finset.range n).card < S.card := by
    simp only [S, Finset.card_product, Finset.card_range]
    have hlt := Nat.lt_succ_sqrt n
    simpa [K, sq] using hlt
  have hmaps : ∀ p ∈ S, (p.1 + c * p.2) % n ∈ Finset.range n := fun p _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ hn)
  obtain ⟨⟨u1, v1⟩, h1, ⟨u2, v2⟩, h2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [S, Finset.mem_product, Finset.mem_range] at h1 h2
  refine ⟨(u1 : ℤ) - u2, (v2 : ℤ) - v1, ?_, ?_, ?_, ?_⟩
  · by_contra hboth
    push Not at hboth
    apply hne
    ext <;> omega
  · rw [abs_le]; omega
  · rw [abs_le]; omega
  · have hmod : ((u1 + c * v1 : ℕ) : ℤ) ≡ ((u2 + c * v2 : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
      exact_mod_cast (show (u1 + c * v1) % n = (u2 + c * v2) % n from heq)
    rw [Int.modEq_iff_dvd] at hmod
    have hrew : ((u2 + c * v2 : ℕ) : ℤ) - ((u1 + c * v1 : ℕ) : ℤ) =
        -(((u1 : ℤ) - u2) - (c : ℤ) * ((v2 : ℤ) - v1)) := by
      push_cast; ring
    rw [hrew, dvd_neg] at hmod
    exact hmod

lemma not_prime_sq (u : ℕ) : ¬ (u ^ 2).Prime := by
  rcases u with _ | _ | u
  · norm_num
  · norm_num
  · intro hp
    have hdvd : u + 2 ∣ (u + 2) ^ 2 := ⟨u + 2, by ring⟩
    rcases hp.eq_one_or_self_of_dvd (u + 2) hdvd with h1 | h2
    · omega
    · nlinarith

lemma not_sq_eq_two_sq {a b : ℕ} (h : a ^ 2 = 2 * b ^ 2) : a = 0 ∧ b = 0 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha
      have hb0 : b ^ 2 = 0 := by omega
      exact ⟨rfl, sq_eq_zero_iff.mp hb0⟩
    · have h2a : 2 ∣ a ^ 2 := ⟨b ^ 2, h⟩
      have h2a' : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2a
      obtain ⟨a', rfl⟩ := h2a'
      have hb : b ^ 2 = 2 * a' ^ 2 := by nlinarith
      have h2b : 2 ∣ b := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨a' ^ 2, hb⟩
      obtain ⟨b', rfl⟩ := h2b
      have hlt : a' < 2 * a' := by omega
      have hsub := ih a' hlt (by nlinarith : a' ^ 2 = 2 * b' ^ 2)
      omega

private lemma zmod_cast_eq_of_mod {m n r : ℕ} (h : n % m = r) : (n : ZMod m) = (r : ZMod m) := by
  rw [← Nat.mod_add_div n m, h]
  simp

lemma not_mod8_one_or_three {n : ℕ} (hn : Erdos1140Prop n) (hgt : 2 < n) :
    n % 8 ≠ 1 ∧ n % 8 ≠ 3 := by
  have hnp : n.Prime := prime_of_prop hn
  have _ : Fact n.Prime := ⟨hnp⟩
  have hn2 : (n : ℕ) ≠ 2 := by omega
  have hleg : ∀ h13 : n % 8 = 1 ∨ n % 8 = 3, legendreSym n (-2 : ℤ) = 1 := by
    intro h13
    have hsplit : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
    rw [hsplit, legendreSym.mul, legendreSym.at_neg_one hn2, legendreSym.at_two hn2]
    rcases h13 with h1 | h3
    · have h4 : (n : ZMod 4) = ((1 : ℕ) : ZMod 4) := zmod_cast_eq_of_mod (by omega)
      have h8 : (n : ZMod 8) = ((1 : ℕ) : ZMod 8) := zmod_cast_eq_of_mod h1
      rw [h4, h8]; decide
    · have h4 : (n : ZMod 4) = ((3 : ℕ) : ZMod 4) := zmod_cast_eq_of_mod (by omega)
      have h8 : (n : ZMod 8) = ((3 : ℕ) : ZMod 8) := zmod_cast_eq_of_mod h3
      rw [h4, h8]; decide
  have kill : n % 8 = 1 ∨ n % 8 = 3 → False := by
    intro h13
    have hsq : IsSquare ((-2 : ℤ) : ZMod n) :=
      (legendreSym.eq_one_iff n (by
        intro h0
        have hd : (n : ℤ) ∣ -2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) n).mp h0
        have hd2 : (n : ℤ) ∣ 2 := by simpa using dvd_neg.mp hd
        have hd2' : n ∣ 2 := Int.natCast_dvd_natCast.mp hd2
        have := Nat.le_of_dvd (by norm_num) hd2'
        omega)).mp (hleg h13)
    obtain ⟨r, hr⟩ := hsq
    let c : ℕ := r.val
    have hc : (n : ℤ) ∣ (c : ℤ) ^ 2 + 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hcr : (c : ZMod n) = r := ZMod.natCast_zmod_val r
      rw [hcr, sq, ← hr]
      ring
    obtain ⟨a, b, hne, ha, hb, hdvd⟩ := thue_pigeonhole hnp.pos c
    have hsqrt_lt : (Nat.sqrt n : ℤ) ^ 2 < n := by
      have hle : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
      have hne_sq : Nat.sqrt n ^ 2 ≠ n := fun heq => by
        apply not_prime_sq (Nat.sqrt n)
        rw [heq]; exact hnp
      exact_mod_cast lt_of_le_of_ne hle hne_sq
    have ha2 : a ^ 2 < n := by
      have ⟨h1, h2⟩ := abs_le.mp ha
      nlinarith
    have hb2 : b ^ 2 < n := by
      have ⟨h1, h2⟩ := abs_le.mp hb
      nlinarith
    have hsum_pos : 0 < a ^ 2 + 2 * b ^ 2 := by
      rcases hne with ha0 | hb0 <;> positivity
    have hsum_lt : a ^ 2 + 2 * b ^ 2 < 3 * n := by omega
    have hsum_dvd : (n : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
      have hid : a ^ 2 + 2 * b ^ 2 = (a - c * b) * (a + c * b) + ((c : ℤ) ^ 2 + 2) * b ^ 2 := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hdvd _) (dvd_mul_of_dvd_left hc _)
    obtain ⟨k, hk⟩ := hsum_dvd
    have hk_pos : 0 < k := by nlinarith
    have hk_lt3 : k < 3 := by nlinarith
    have hk_range : k = 1 ∨ k = 2 := by omega
    have hex : ∃ u v : ℕ, u ^ 2 + 2 * v ^ 2 = n := by
      rcases hk_range with rfl | rfl
      · refine ⟨a.natAbs, b.natAbs, ?_⟩
        zify; nlinarith [sq_abs a, sq_abs b]
      · have h2a : (2 : ℤ) ∣ a ^ 2 := ⟨n - b ^ 2, by omega⟩
        have h2a' : (2 : ℤ) ∣ a := Int.prime_two.dvd_of_dvd_pow h2a
        obtain ⟨a', rfl⟩ := h2a'
        refine ⟨b.natAbs, a'.natAbs, ?_⟩
        zify; nlinarith [sq_abs b, sq_abs a']
    obtain ⟨u, v, huv⟩ := hex
    have hv_pos : 0 < v := by
      by_contra hv0
      have hv0' : v = 0 := by omega
      subst hv0'
      apply not_prime_sq u
      have : u ^ 2 = n := by simpa using huv
      rw [this]; exact hnp
    have hu_pos : 0 < u := by
      by_contra hu0
      have hu0' : u = 0 := by omega
      subst hu0'
      have h2n : 2 ∣ n := ⟨v ^ 2, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hnp).mp h2n
      omega
    have h2v_lt : 2 * v ^ 2 < n := by nlinarith
    have hpr := hn.2 v h2v_lt
    have hsub : n - 2 * v ^ 2 = u ^ 2 := by omega
    rw [hsub] at hpr
    exact not_prime_sq u hpr
  exact ⟨fun h => kill (Or.inl h), fun h => kill (Or.inr h)⟩

lemma shape_mod8_five {n : ℕ} (hn : Erdos1140Prop n) (h5 : n % 8 = 5) :
    ∃ t : ℕ, Odd t ∧ 2 * n = t ^ 2 + 1 := by
  have hnp : n.Prime := prime_of_prop hn
  have _ : Fact n.Prime := ⟨hnp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := n) (by omega)
  have go : ∀ x y : ℕ, y ≤ x → x ^ 2 + y ^ 2 = n → ∃ t : ℕ, Odd t ∧ 2 * n = t ^ 2 + 1 := by
    intro x y hyx hxy
    have hy_lt : y < x := by
      by_contra hge
      have heq : x = y := by omega
      subst heq
      have h2n : 2 ∣ n := ⟨x ^ 2, by omega⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hnp).mp h2n
      omega
    have h2y_lt : 2 * y ^ 2 < n := by nlinarith
    have hpr : (n - 2 * y ^ 2).Prime := hn.2 y h2y_lt
    have hfac : n - 2 * y ^ 2 = (x - y) * (x + y) := by
      zify [le_of_lt hy_lt, le_of_lt h2y_lt]
      zify at hxy
      nlinarith
    rw [hfac] at hpr
    have hn5 : 5 ≤ n := by omega
    have hx_ge2 : 2 ≤ x := by nlinarith only [hxy, hy_lt, hn5]
    have hge2 : 2 ≤ x + y := by omega
    have hdiff_pos : 0 < x - y := by omega
    have hdiff1 : x - y = 1 := by
      rcases hpr.eq_one_or_self_of_dvd (x - y) (dvd_mul_right _ _) with h1 | hself
      · exact h1
      · nlinarith
    refine ⟨2 * y + 1, ⟨y, rfl⟩, ?_⟩
    have hx : x = y + 1 := by omega
    subst hx
    nlinarith
  by_cases hba : b ≤ a
  · exact go a b hba hab
  · exact go b a (by omega) (by linarith)

lemma shape_mod8_seven {n : ℕ} (hn : Erdos1140Prop n) (h7 : n % 8 = 7) :
    ∃ y : ℕ, 0 < y ∧ n = 8 * y ^ 2 - 1 := by
  have hnp : n.Prime := prime_of_prop hn
  have _ : Fact n.Prime := ⟨hnp⟩
  have hn2 : (n : ℕ) ≠ 2 := by omega
  have hleg : legendreSym n (2 : ℤ) = 1 := by
    rw [legendreSym.at_two hn2]
    have h8 : (n : ZMod 8) = ((7 : ℕ) : ZMod 8) := zmod_cast_eq_of_mod h7
    rw [h8]; decide
  have hsq : IsSquare ((2 : ℤ) : ZMod n) :=
    (legendreSym.eq_one_iff n (by
      intro h0
      have hd : (n : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 n).mp h0
      have hd2 : n ∣ 2 := Int.natCast_dvd_natCast.mp hd
      have := Nat.le_of_dvd (by norm_num) hd2
      omega)).mp hleg
  obtain ⟨r, hr⟩ := hsq
  let c : ℕ := r.val
  have hc : (n : ℤ) ∣ (c : ℤ) ^ 2 - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hcr : (c : ZMod n) = r := ZMod.natCast_zmod_val r
    rw [hcr, sq, ← hr]
    ring
  obtain ⟨a, b, hne, ha, hb, hdvd⟩ := thue_pigeonhole hnp.pos c
  have hsqrt_lt : (Nat.sqrt n : ℤ) ^ 2 < n := by
    have hle : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
    have hne_sq : Nat.sqrt n ^ 2 ≠ n := fun heq => by
      apply not_prime_sq (Nat.sqrt n)
      rw [heq]; exact hnp
    exact_mod_cast lt_of_le_of_ne hle hne_sq
  have ha2 : a ^ 2 < n := by
    have ⟨h1, h2⟩ := abs_le.mp ha
    nlinarith
  have hb2 : b ^ 2 < n := by
    have ⟨h1, h2⟩ := abs_le.mp hb
    nlinarith
  have hdiff_dvd : (n : ℤ) ∣ a ^ 2 - 2 * b ^ 2 := by
    have hid : a ^ 2 - 2 * b ^ 2 = (a - c * b) * (a + c * b) + ((c : ℤ) ^ 2 - 2) * b ^ 2 := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left hdvd _) (dvd_mul_of_dvd_left hc _)
  have hdiff_ne0 : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro h0
    have hnat : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
      zify; nlinarith [sq_abs a, sq_abs b]
    have ⟨ha0, hb0⟩ := not_sq_eq_two_sq hnat
    rcases hne with h | h
    · exact h (Int.natAbs_eq_zero.mp ha0)
    · exact h (Int.natAbs_eq_zero.mp hb0)
  obtain ⟨k, hk⟩ := hdiff_dvd
  have hk_eq : k = -1 := by
    have hlo : -2 * (n : ℤ) < a ^ 2 - 2 * b ^ 2 := by nlinarith
    have hhi : a ^ 2 - 2 * b ^ 2 < n := by nlinarith
    have hk_lt1 : k < 1 := by nlinarith
    have hk_gt_neg2 : -2 < k := by nlinarith
    have hk_ne0 : k ≠ 0 := fun h0 => hdiff_ne0 (by simp [hk, h0])
    omega
  let u : ℕ := a.natAbs
  let v : ℕ := b.natAbs
  have huv : 2 * v ^ 2 = n + u ^ 2 := by
    zify [u, v]
    have : a ^ 2 - 2 * b ^ 2 = -n := by rw [hk, hk_eq]; ring
    nlinarith [sq_abs a, sq_abs b]
  have hu_pos : 0 < u := by
    by_contra hu0
    have hu0' : u = 0 := by omega
    have h2n : 2 ∣ n := ⟨v ^ 2, by rw [hu0'] at huv; nlinarith⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hnp).mp h2n
    omega
  have hu_lt_v : u < v := by
    have hu2 : (u : ℤ) ^ 2 < n := by simpa [u, sq_abs] using ha2
    have hu2' : u ^ 2 < n := by exact_mod_cast hu2
    nlinarith
  have h2sub_lt : 2 * (v - u) ^ 2 < n := by
    zify [le_of_lt hu_lt_v]
    zify at huv
    nlinarith
  have hpr : (n - 2 * (v - u) ^ 2).Prime := hn.2 (v - u) h2sub_lt
  have hfac : n - 2 * (v - u) ^ 2 = u * (4 * v - 3 * u) := by
    zify [le_of_lt hu_lt_v, le_of_lt h2sub_lt, show 3 * u ≤ 4 * v by omega]
    zify at huv
    nlinarith
  rw [hfac] at hpr
  have hge2 : 2 ≤ 4 * v - 3 * u := by omega
  have hu1 : u = 1 := by
    rcases hpr.eq_one_or_self_of_dvd u (dvd_mul_right _ _) with h1 | hself
    · exact h1
    · nlinarith
  have hv_even : 2 ∣ v := by
    have h4 : 4 ∣ v ^ 2 := by
      have : 2 * v ^ 2 = n + 1 := by rw [huv, hu1]; ring
      omega
    have h2v : 2 ∣ v ^ 2 := dvd_trans (by decide : 2 ∣ 4) h4
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2v
  obtain ⟨y, hy⟩ := hv_even
  have hn_eq : n + 1 = 8 * y ^ 2 := by
    rw [hy, hu1] at huv
    nlinarith
  refine ⟨y, ?_, by omega⟩
  by_contra hy0
  have hy0' : y = 0 := by omega
  rw [hy0'] at hn_eq
  omega

lemma shape_classification {n : ℕ} (hn : Erdos1140Prop n) (hgt : 199 < n) :
    n.Prime ∧
      ((n % 8 = 5 ∧ ∃ t : ℕ, Odd t ∧ 2 * n = t ^ 2 + 1) ∨
       (n % 8 = 7 ∧ ∃ y : ℕ, 0 < y ∧ n = 8 * y ^ 2 - 1)) := by
  have hnp : n.Prime := prime_of_prop hn
  have hodd : n % 2 = 1 := by
    have := hnp.eq_two_or_odd
    omega
  have ⟨h1, h3⟩ := not_mod8_one_or_three hn (by omega)
  have h57 : n % 8 = 5 ∨ n % 8 = 7 := by omega
  refine ⟨hnp, ?_⟩
  rcases h57 with h5 | h7
  · exact Or.inl ⟨h5, shape_mod8_five hn h5⟩
  · exact Or.inr ⟨h7, shape_mod8_seven hn h7⟩

/- ### Module 2: CRT-based finite verification up to 10^10 -/

private def qrMaskCalc (p : ℕ) : ℕ :=
  (List.range p).foldl (fun acc y => acc ||| (1 <<< ((y * y) % p))) 0

private lemma testBit_foldl_or (l : List ℕ) (f : ℕ → ℕ) (m r : ℕ) :
    (l.foldl (fun acc y => acc ||| (1 <<< f y)) m).testBit r = true →
    m.testBit r = true ∨ ∃ y ∈ l, f y = r := by
  induction l generalizing m with
  | nil => intro h; exact Or.inl h
  | cons a t ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨y, hy, hfy⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with hm | hshift
      · exact Or.inl hm
      · rw [Nat.testBit_shiftLeft] at hshift
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hshift
        obtain ⟨hle, hbit⟩ := hshift
        have hsub0 : r - f a = 0 := by
          cases h : r - f a with
          | zero => rfl
          | succ k =>
            rw [h, Nat.testBit_succ] at hbit
            simp at hbit
        exact Or.inr ⟨a, List.mem_cons_self .., by omega⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem a hy, hfy⟩

private lemma exists_sq_of_testBit_qrMaskCalc {p r : ℕ}
    (h : (qrMaskCalc p).testBit r = true) : ∃ y : ℕ, y ^ 2 % p = r := by
  rcases testBit_foldl_or (List.range p) (fun y => (y * y) % p) 0 r h with h0 | ⟨y, _, hy⟩
  · simp at h0
  · exact ⟨y, by simpa [sq] using hy⟩

private def qrHi1 : List (ℕ × ℕ) :=
  [(19, 199411), (23, 340831), (29, 332473075), (31, 303908791),
   (37, 96068509339), (41, 1870503675703), (43, 3678700564051),
   (47, 4626135339999), (53, 5310023542746835), (59, 156326468341437115),
   (61, 1662926210933060155), (67, 61808106872519771731), (71, 20052041432995567487)]

private def qrHi2 : List (ℕ × ℕ) :=
  [(17, 107287), (19, 199411), (23, 340831), (29, 332473075), (31, 303908791),
   (37, 96068509339), (41, 1870503675703), (43, 3678700564051),
   (47, 4626135339999), (53, 5310023542746835)]

private lemma qrHi1_valid :
    ∀ pm ∈ qrHi1, pm.1.Prime ∧ pm.1 ≠ 2 ∧ pm.2 = qrMaskCalc pm.1 := by
  decide

private lemma qrHi2_valid :
    ∀ pm ∈ qrHi2, pm.1.Prime ∧ pm.1 ≠ 2 ∧ pm.2 = qrMaskCalc pm.1 := by
  decide

private lemma crt_255255 (t : ℕ) (ht : t < 255255) :
    ((t % 3) * 170170 + (t % 5) * 51051 + (t % 7) * 145860 +
     (t % 11) * 46410 + (t % 13) * 157080 + (t % 17) * 195195) % 255255 = t := by
  set s := (t % 3) * 170170 + (t % 5) * 51051 + (t % 7) * 145860 +
           (t % 11) * 46410 + (t % 13) * 157080 + (t % 17) * 195195
  set r := s % 255255
  have hr_lt : r < 255255 := Nat.mod_lt _ (by norm_num)
  have h3 : r % 3 = t % 3 := by dsimp [r, s]; omega
  have h5 : r % 5 = t % 5 := by dsimp [r, s]; omega
  have h7 : r % 7 = t % 7 := by dsimp [r, s]; omega
  have h11 : r % 11 = t % 11 := by dsimp [r, s]; omega
  have h13 : r % 13 = t % 13 := by dsimp [r, s]; omega
  have h17 : r % 17 = t % 17 := by dsimp [r, s]; omega
  have hdvd : ∀ d : ℕ, r % d = t % d → (d : ℤ) ∣ (r : ℤ) - t := fun d hd => by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast (show t % d = r % d from hd.symm)
  have h255 : (255255 : ℤ) ∣ (r : ℤ) - t := by
    have d15 : (15 : ℤ) ∣ (r : ℤ) - t := by
      simpa using IsCoprime.mul_dvd (by decide : IsCoprime (3 : ℤ) 5) (hdvd 3 h3) (hdvd 5 h5)
    have d105 : (105 : ℤ) ∣ (r : ℤ) - t := by
      simpa using IsCoprime.mul_dvd (by decide : IsCoprime (15 : ℤ) 7) d15 (hdvd 7 h7)
    have d1155 : (1155 : ℤ) ∣ (r : ℤ) - t := by
      simpa using IsCoprime.mul_dvd (by decide : IsCoprime (105 : ℤ) 11) d105 (hdvd 11 h11)
    have d15015 : (15015 : ℤ) ∣ (r : ℤ) - t := by
      simpa using IsCoprime.mul_dvd (by decide : IsCoprime (1155 : ℤ) 13) d1155 (hdvd 13 h13)
    simpa using IsCoprime.mul_dvd (by decide : IsCoprime (15015 : ℤ) 17) d15015 (hdvd 17 h17)
  obtain ⟨k, hk⟩ := h255
  have hk0 : k = 0 := by nlinarith
  have heq : (r : ℤ) = t := by linarith
  exact_mod_cast heq

private lemma crt_15015 (y : ℕ) :
    ((y % 3) * 5005 + (y % 5) * 6006 + (y % 7) * 10725 +
     (y % 11) * 1365 + (y % 13) * 6930) % 15015 = y % 15015 := by
  set t := y % 15015
  have ht : t < 15015 := Nat.mod_lt _ (by norm_num)
  set s := (y % 3) * 5005 + (y % 5) * 6006 + (y % 7) * 10725 +
           (y % 11) * 1365 + (y % 13) * 6930
  set r := s % 15015
  have hr_lt : r < 15015 := Nat.mod_lt _ (by norm_num)
  have h3 : r % 3 = t % 3 := by dsimp [r, s, t]; omega
  have h5 : r % 5 = t % 5 := by dsimp [r, s, t]; omega
  have h7 : r % 7 = t % 7 := by dsimp [r, s, t]; omega
  have h11 : r % 11 = t % 11 := by dsimp [r, s, t]; omega
  have h13 : r % 13 = t % 13 := by dsimp [r, s, t]; omega
  have hdvd : ∀ d : ℕ, r % d = t % d → (d : ℤ) ∣ (r : ℤ) - t := fun d hd => by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast (show t % d = r % d from hd.symm)
  have h15015 : (15015 : ℤ) ∣ (r : ℤ) - t := by
    have d15 : (15 : ℤ) ∣ (r : ℤ) - t := by
      simpa using IsCoprime.mul_dvd (by decide : IsCoprime (3 : ℤ) 5) (hdvd 3 h3) (hdvd 5 h5)
    have d105 : (105 : ℤ) ∣ (r : ℤ) - t := by
      simpa using IsCoprime.mul_dvd (by decide : IsCoprime (15 : ℤ) 7) d15 (hdvd 7 h7)
    have d1155 : (1155 : ℤ) ∣ (r : ℤ) - t := by
      simpa using IsCoprime.mul_dvd (by decide : IsCoprime (105 : ℤ) 11) d105 (hdvd 11 h11)
    simpa using IsCoprime.mul_dvd (by decide : IsCoprime (1155 : ℤ) 13) d1155 (hdvd 13 h13)
  obtain ⟨k, hk⟩ := h15015
  have hk0 : k = 0 := by nlinarith
  have heq : (r : ℤ) = t := by linarith
  exact_mod_cast heq

private def checkForm1 : Bool :=
  [1, 2].all fun a3 =>
  [1, 4].all fun a5 =>
  [2, 3, 4, 5].all fun a7 =>
  [1, 3, 4, 7, 8, 10].all fun a11 =>
  [1, 2, 6, 7, 11, 12].all fun a13 =>
  [2, 3, 6, 8, 9, 11, 14, 15].all fun a17 =>
    let t := (a3 * 170170 + a5 * 51051 + a7 * 145860 +
              a11 * 46410 + a13 * 157080 + a17 * 195195) % 255255
    if 21 ≤ t && t ≤ 141423 && t % 2 == 1 then
      qrHi1.any fun pm => pm.1 < t && pm.2.testBit ((t * t + 1) % pm.1)
    else true

private def checkForm2 : Bool :=
  [1, 2].all fun a3 =>
  [0, 2, 3].all fun a5 =>
  [0, 2, 5].all fun a7 =>
  [2, 3, 5, 6, 8, 9].all fun a11 =>
  [0, 4, 5, 6, 7, 8, 9].all fun a13 =>
    let r := (a3 * 5005 + a5 * 6006 + a7 * 10725 + a11 * 1365 + a13 * 6930) % 15015
    [0, 1, 2].all fun q =>
      let y := r + q * 15015
      if 6 ≤ y && y ≤ 35356 then
        qrHi2.any fun pm => pm.1 * pm.1 + 1 < 16 * y * y - 2 &&
          pm.2.testBit ((16 * y * y - 2) % pm.1)
      else true

set_option maxHeartbeats 800000 in
private lemma checkForm1_eq_true : checkForm1 = true := by decide

set_option maxHeartbeats 800000 in
private lemma checkForm2_eq_true : checkForm2 = true := by decide

private lemma form1_small_filter (p : ℕ) (L : List ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hcheck : (List.range p).all (fun r => r ∈ L || (qrMaskCalc p).testBit ((r * r + 1) % p)) = true)
    {n t : ℕ} (hn : Erdos1140Prop n) (heq : 2 * n = t ^ 2 + 1) (hpt : p < t) :
    t % p ∈ L := by
  have hmem : t % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hall := List.all_eq_true.mp hcheck (t % p) hmem
  rw [Bool.or_eq_true, decide_eq_true_eq] at hall
  rcases hall with hin | hbit
  · exact hin
  · exfalso
    obtain ⟨y, hy⟩ := exists_sq_of_testBit_qrMaskCalc hbit
    have hmod : ((t % p) * (t % p) + 1) % p = (2 * n) % p := by
      rw [heq, sq]
      simp [Nat.add_mod, Nat.mul_mod]
    rw [hmod] at hy
    exact zero_split hn hp hp2 (by nlinarith) y hy

private lemma form2_small_filter (p : ℕ) (L : List ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hcheck : (List.range p).all (fun r => r ∈ L || (qrMaskCalc p).testBit ((16 * r * r + p - 2) % p)) = true)
    {n y : ℕ} (hn : Erdos1140Prop n) (heq : n = 8 * y ^ 2 - 1) (hy6 : 6 ≤ y) (hsize : p ^ 2 + 1 < 2 * n) :
    y % p ∈ L := by
  have hmem : y % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hall := List.all_eq_true.mp hcheck (y % p) hmem
  rw [Bool.or_eq_true, decide_eq_true_eq] at hall
  rcases hall with hin | hbit
  · exact hin
  · exfalso
    obtain ⟨z, hz⟩ := exists_sq_of_testBit_qrMaskCalc hbit
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h2n : 2 * n + 2 = 16 * y ^ 2 := by
      have : 1 ≤ 8 * y ^ 2 := by nlinarith
      omega
    have hmod : (16 * (y % p) * (y % p) + p - 2) % p = (2 * n) % p := by
      have hzmod : ((16 * (y % p) * (y % p) + p - 2 : ℕ) : ℤ) ≡ ((2 * n : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hsub_z : ((16 * (y % p) * (y % p) + p - 2 : ℕ) : ℤ) =
            16 * ((y % p : ℕ) : ℤ) ^ 2 + (p : ℤ) - 2 := by
          have : 2 ≤ 16 * (y % p) * (y % p) + p := by omega
          zify [this]; ring
        have h2n_z : ((2 * n : ℕ) : ℤ) = 16 * (y : ℤ) ^ 2 - 2 := by
          push_cast; zify at h2n; linarith
        rw [hsub_z, h2n_z]
        have hdiff : (16 * (y : ℤ) ^ 2 - 2) - (16 * ((y % p : ℕ) : ℤ) ^ 2 + (p : ℤ) - 2) =
            16 * ((y : ℤ) - (y % p : ℕ)) * ((y : ℤ) + (y % p : ℕ)) - (p : ℤ) := by ring
        rw [hdiff]
        have hp_dvd : (p : ℤ) ∣ (y : ℤ) - (y % p : ℕ) := by
          refine ⟨(y / p : ℕ), ?_⟩
          have hdm : p * (y / p) + y % p = y := Nat.div_add_mod y p
          have hdmz : (p : ℤ) * (y / p : ℕ) + (y % p : ℕ) = (y : ℤ) := by exact_mod_cast hdm
          linarith
        exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp_dvd 16) _) (dvd_refl _)
      exact_mod_cast hzmod
    rw [hmod] at hz
    exact zero_split hn hp hp2 hsize z hz

private def isCompositeSmall (m : ℕ) : Bool :=
  m < 2 || [2, 3, 5, 7, 11, 13].any fun d => d < m && m % d == 0

private lemma not_prime_of_isCompositeSmall {m : ℕ} (h : isCompositeSmall m = true) : ¬ m.Prime := by
  unfold isCompositeSmall at h
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hlt | hany
  · intro hp; have := hp.two_le; omega
  · obtain ⟨d, hd_mem, hd_cond⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_cond
    obtain ⟨hd_lt, hd_mod⟩ := hd_cond
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem; omega
    intro hp
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_mod) with h1 | hself
    · omega
    · omega

private def smallCheckList : Bool :=
  (List.range 200).all fun n =>
    n == 0 || n == 2 || n == 5 || n == 7 || n == 13 || n == 31 || n == 61 || n == 181 || n == 199 ||
      (List.range 10).any fun x => 2 * x * x < n && isCompositeSmall (n - 2 * x * x)

private lemma smallCheckList_eq_true : smallCheckList = true := by decide

lemma classified_le_1e10 {n : ℕ} (hn : Erdos1140Prop n) (hle : n ≤ 10 ^ 10) :
    n ∈ ({2, 5, 7, 13, 31, 61, 181, 199} : Set ℕ) := by
  by_cases hsmall : n ≤ 199
  · have hall := List.all_eq_true.mp smallCheckList_eq_true n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq] at hall
    rcases hall with ((((((((h0 | h2) | h5) | h7) | h13) | h31) | h61) | h181) | h199) | hany
    · have := hn.1; omega
    · simp [h2]
    · simp [h5]
    · simp [h7]
    · simp [h13]
    · simp [h31]
    · simp [h61]
    · simp [h181]
    · simp [h199]
    · exfalso
      obtain ⟨x, _, hx_cond⟩ := List.any_eq_true.mp hany
      rw [Bool.and_eq_true, decide_eq_true_eq] at hx_cond
      obtain ⟨hx_lt, hx_comp⟩ := hx_cond
      have hpr := hn.2 x (by rw [sq, ← mul_assoc]; exact hx_lt)
      exact not_prime_of_isCompositeSmall hx_comp (by rw [mul_assoc, ← sq]; exact hpr)
  · exfalso
    have hgt : 199 < n := by omega
    obtain ⟨_, hcases⟩ := shape_classification hn hgt
    rcases hcases with ⟨_, t, ht_odd, ht_eq⟩ | ⟨_, y, hy_pos, hy_eq⟩
    · have ht_lo : 21 ≤ t := by
        obtain ⟨k, rfl⟩ := ht_odd
        by_contra hlt
        have hk : k ≤ 9 := by omega
        nlinarith only [hk, ht_eq, hgt]
      have ht_hi : t ≤ 141423 := by nlinarith only [ht_eq, hle]
      have h3 := form1_small_filter 3 [1, 2] (by decide) (by decide) (by decide) hn ht_eq (by omega)
      have h5 := form1_small_filter 5 [1, 4] (by decide) (by decide) (by decide) hn ht_eq (by omega)
      have h7 := form1_small_filter 7 [2, 3, 4, 5] (by decide) (by decide) (by decide) hn ht_eq (by omega)
      have h11 := form1_small_filter 11 [1, 3, 4, 7, 8, 10] (by decide) (by decide) (by decide) hn ht_eq (by omega)
      have h13 := form1_small_filter 13 [1, 2, 6, 7, 11, 12] (by decide) (by decide) (by decide) hn ht_eq (by omega)
      have h17 := form1_small_filter 17 [2, 3, 6, 8, 9, 11, 14, 15] (by decide) (by decide) (by decide) hn ht_eq (by omega)
      have h1 := List.all_eq_true.mp checkForm1_eq_true (t % 3) h3
      have h2 := List.all_eq_true.mp h1 (t % 5) h5
      have h3' := List.all_eq_true.mp h2 (t % 7) h7
      have h4 := List.all_eq_true.mp h3' (t % 11) h11
      have h5' := List.all_eq_true.mp h4 (t % 13) h13
      have h6 := List.all_eq_true.mp h5' (t % 17) h17
      dsimp only at h6
      rw [crt_255255 t (by omega)] at h6
      have ht_mod2 : t % 2 = 1 := Nat.odd_iff.mp ht_odd
      have hcond : (decide (21 ≤ t) && decide (t ≤ 141423) && (t % 2 == 1)) = true := by
        simp [ht_lo, ht_hi, ht_mod2]
      rw [hcond, if_pos rfl] at h6
      obtain ⟨pm, hpm_mem, hpm_cond⟩ := List.any_eq_true.mp h6
      rw [Bool.and_eq_true, decide_eq_true_eq] at hpm_cond
      obtain ⟨hpm_lt, hpm_bit⟩ := hpm_cond
      obtain ⟨hpm_p, hpm_ne2, hpm_mask⟩ := qrHi1_valid pm hpm_mem
      rw [hpm_mask] at hpm_bit
      obtain ⟨z, hz⟩ := exists_sq_of_testBit_qrMaskCalc hpm_bit
      have hsq_eq : t * t + 1 = 2 * n := by nlinarith only [ht_eq]
      rw [hsq_eq] at hz
      exact zero_split hn hpm_p hpm_ne2 (by nlinarith only [hpm_lt, ht_eq]) z hz
    · have h8y : n + 1 = 8 * y ^ 2 := by
        have : 1 ≤ 8 * y ^ 2 := by nlinarith only [hy_pos]
        omega
      have hy_lo : 6 ≤ y := by
        by_contra hlt
        have hy5 : y ≤ 5 := by omega
        nlinarith only [hy5, h8y, hgt]
      have hy_hi : y ≤ 35356 := by nlinarith only [h8y, hle]
      have h3 := form2_small_filter 3 [1, 2] (by decide) (by decide) (by decide) hn hy_eq hy_lo (by omega)
      have h5 := form2_small_filter 5 [0, 2, 3] (by decide) (by decide) (by decide) hn hy_eq hy_lo (by omega)
      have h7 := form2_small_filter 7 [0, 2, 5] (by decide) (by decide) (by decide) hn hy_eq hy_lo (by omega)
      have h11 := form2_small_filter 11 [2, 3, 5, 6, 8, 9] (by decide) (by decide) (by decide) hn hy_eq hy_lo (by omega)
      have h13 := form2_small_filter 13 [0, 4, 5, 6, 7, 8, 9] (by decide) (by decide) (by decide) hn hy_eq hy_lo (by omega)
      have h1 := List.all_eq_true.mp checkForm2_eq_true (y % 3) h3
      have h2 := List.all_eq_true.mp h1 (y % 5) h5
      have h3' := List.all_eq_true.mp h2 (y % 7) h7
      have h4 := List.all_eq_true.mp h3' (y % 11) h11
      have h5' := List.all_eq_true.mp h4 (y % 13) h13
      dsimp only at h5'
      rw [crt_15015 y] at h5'
      have hq_mem : y / 15015 ∈ ([0, 1, 2] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have h6 := List.all_eq_true.mp h5' (y / 15015) hq_mem
      have hy_rec : y % 15015 + y / 15015 * 15015 = y := by omega
      rw [hy_rec] at h6
      have hcond : (decide (6 ≤ y) && decide (y ≤ 35356)) = true := by simp [hy_lo, hy_hi]
      rw [hcond, if_pos rfl] at h6
      obtain ⟨pm, hpm_mem, hpm_cond⟩ := List.any_eq_true.mp h6
      rw [Bool.and_eq_true, decide_eq_true_eq] at hpm_cond
      obtain ⟨hpm_lt, hpm_bit⟩ := hpm_cond
      obtain ⟨hpm_p, hpm_ne2, hpm_mask⟩ := qrHi2_valid pm hpm_mem
      rw [hpm_mask] at hpm_bit
      obtain ⟨z, hz⟩ := exists_sq_of_testBit_qrMaskCalc hpm_bit
      have h2n_eq : 16 * y * y - 2 = 2 * n := by
        have hsq : 16 * y * y = 16 * y ^ 2 := by ring
        omega
      rw [h2n_eq] at hz hpm_lt
      exact zero_split hn hpm_p hpm_ne2 (by nlinarith only [hpm_lt]) z hz
end Part12

namespace Part3A
open Erdos1140

def chi8 (r m : ℕ) : ℤ :=
  if r % 8 = 5 then
    match m % 8 with
    | 1 => 1 | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
  else
    match m % 8 with
    | 1 => 1 | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0

def chi (n m : ℕ) : ℤ := chi8 n m * jacobiSym (m : ℤ) n

lemma chi8_mod8 (r m : ℕ) : chi8 r (m % 8) = chi8 r m := by
  simp [chi8]

lemma chi8_mul (r a b : ℕ) : chi8 r (a * b) = chi8 r a * chi8 r b := by
  have h : ∀ c : Bool, ∀ x < 8, ∀ y < 8,
      (if c then
        match (x * y) % 8 with | 1 => (1 : ℤ) | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
       else
        match (x * y) % 8 with | 1 => (1 : ℤ) | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0) =
      (if c then
        match x with | 1 => (1 : ℤ) | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
       else
        match x with | 1 => (1 : ℤ) | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0) *
      (if c then
        match y with | 1 => (1 : ℤ) | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
       else
        match y with | 1 => (1 : ℤ) | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0) := by
    decide
  have h' := h (decide (r % 8 = 5)) (a % 8) (Nat.mod_lt _ (by norm_num)) (b % 8) (Nat.mod_lt _ (by norm_num))
  simpa [chi8, Nat.mul_mod] using h'

lemma chi8_one (r : ℕ) : chi8 r 1 = 1 := by
  unfold chi8; split_ifs <;> rfl

lemma chi8_even (r m : ℕ) (h : 2 ∣ m) : chi8 r m = 0 := by
  obtain ⟨k, rfl⟩ := h
  have hm : (2 * k) % 8 = 0 ∨ (2 * k) % 8 = 2 ∨ (2 * k) % 8 = 4 ∨ (2 * k) % 8 = 6 := by omega
  unfold chi8
  rcases hm with h0 | h2 | h4 | h6
  · rw [h0]; split_ifs <;> rfl
  · rw [h2]; split_ifs <;> rfl
  · rw [h4]; split_ifs <;> rfl
  · rw [h6]; split_ifs <;> rfl

lemma chi8_range (r m : ℕ) : chi8 r m = -1 ∨ chi8 r m = 0 ∨ chi8 r m = 1 := by
  have hm : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
  unfold chi8
  split_ifs <;> (interval_cases (m % 8) <;> simp)

lemma chi_mul (n a b : ℕ) : chi n (a * b) = chi n a * chi n b := by
  simp only [chi, chi8_mul, Nat.cast_mul, jacobiSym.mul_left]
  ring

lemma chi_one (n : ℕ) : chi n 1 = 1 := by
  simp [chi, chi8_one]

lemma chi_even (n m : ℕ) (h : 2 ∣ m) : chi n m = 0 := by
  simp [chi, chi8_even n m h]

lemma chi_dvd_n {n m : ℕ} (hn : n.Prime) (h : n ∣ m) : chi n m = 0 := by
  unfold chi
  have _ : NeZero n := ⟨hn.ne_zero⟩
  have hz : jacobiSym (m : ℤ) n = 0 := by
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro hcop
    have hgcd : n ∣ Nat.gcd m n := Nat.dvd_gcd h (dvd_refl n)
    have h1 : n ∣ 1 := by
      have : Int.gcd (m : ℤ) n = Nat.gcd m n := Int.gcd_natCast_natCast m n
      rw [this] at hcop
      exact hcop ▸ hgcd
    exact hn.not_dvd_one h1
  simp [hz]

lemma chi_range (n m : ℕ) : chi n m = -1 ∨ chi n m = 0 ∨ chi n m = 1 := by
  unfold chi
  have h1 := chi8_range n m
  have h2 := jacobiSym.trichotomy (m : ℤ) n
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]

lemma chi_periodic (n m : ℕ) : chi n (m + 8 * n) = chi n m := by
  unfold chi
  have h8 : (m + 8 * n) % 8 = m % 8 := by omega
  have hc8 : chi8 n (m + 8 * n) = chi8 n m := by rw [← chi8_mod8, h8, chi8_mod8]
  have hj : jacobiSym ((m + 8 * n : ℕ) : ℤ) n = jacobiSym (m : ℤ) n := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (m : ℤ)]
    congr 1
    push_cast
    rw [Int.add_mul_emod_self_right]
  rw [hc8, hj]

lemma chi_prime_eq_legendre {n p : ℕ} (hn : n.Prime) (hn57 : n % 8 = 5 ∨ n % 8 = 7)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≠ n) :
    haveI : Fact p.Prime := ⟨hp⟩
    chi n p = legendreSym p (2 * n : ℤ) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact n.Prime := ⟨hn⟩
  have hn2 : n ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hjac : jacobiSym (p : ℤ) n = legendreSym n (p : ℤ) :=
    (jacobiSym.legendreSym.to_jacobiSym n (p : ℤ)).symm
  have hqr := legendreSym.quadratic_reciprocity hp2 hn2 hpn
  have hleg2 : legendreSym p (2 * n : ℤ) = legendreSym p 2 * legendreSym p n := by
    simpa using legendreSym.mul p 2 n
  rw [chi, hjac, hleg2, legendreSym.at_two hp2]
  have hpn_ne0 : ((n : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0
    have hd' : p ∣ n := Int.natCast_dvd_natCast.mp hd
    exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp hd')
  have hsq2 : legendreSym p (n : ℤ) * legendreSym p (n : ℤ) = 1 := by
    rcases legendreSym.eq_one_or_neg_one p hpn_ne0 with h1 | h1 <;> rw [h1] <;> norm_num
  have hleg_n : legendreSym n (p : ℤ) = (-1 : ℤ) ^ (p / 2 * (n / 2)) * legendreSym p (n : ℤ) := by
    calc
      legendreSym n (p : ℤ) = legendreSym n (p : ℤ) * (legendreSym p (n : ℤ) * legendreSym p (n : ℤ)) := by
        rw [hsq2, mul_one]
      _ = (legendreSym n (p : ℤ) * legendreSym p (n : ℤ)) * legendreSym p (n : ℤ) := by ring
      _ = (-1 : ℤ) ^ (p / 2 * (n / 2)) * legendreSym p (n : ℤ) := by rw [hqr]
  rw [hleg_n]
  suffices hsign : chi8 n p * (-1 : ℤ) ^ (p / 2 * (n / 2)) = ZMod.χ₈ (p : ZMod 8) by
    calc
      chi8 n p * ((-1 : ℤ) ^ (p / 2 * (n / 2)) * legendreSym p n)
          = (chi8 n p * (-1 : ℤ) ^ (p / 2 * (n / 2))) * legendreSym p n := by ring
      _ = ZMod.χ₈ (p : ZMod 8) * legendreSym p n := by rw [hsign]
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hcast : ∀ r : ℕ, p % 8 = r → (p : ZMod 8) = (r : ZMod 8) := fun r hr => by
    rw [← Nat.mod_add_div p 8, hr]
    push_cast
    have h80 : (8 : ZMod 8) = 0 := by decide
    rw [h80, zero_mul, add_zero]
  rcases hn57 with h5 | h7
  · have heven : Even (p / 2 * (n / 2)) := by
      have : Even (n / 2) := ⟨n / 8 * 2 + 1, by omega⟩
      exact Even.mul_left this _
    rw [Even.neg_one_pow heven, mul_one]
    unfold chi8; rw [if_pos h5]
    rcases hp8 with h | h | h | h <;> rw [h, hcast _ h] <;> decide
  · have hpar : (p / 2 * (n / 2)) % 2 = (p / 2) % 2 := by
      have : (n / 2) % 2 = 1 := by omega
      rw [Nat.mul_mod, this, mul_one, Nat.mod_mod]
    have hpow : (-1 : ℤ) ^ (p / 2 * (n / 2)) = (-1 : ℤ) ^ ((p / 2) % 2) := by
      rw [← hpar]
      rcases Nat.even_or_odd (p / 2 * (n / 2)) with he | ho
      · rw [he.neg_one_pow, Nat.even_iff.mp he]; norm_num
      · rw [ho.neg_one_pow, Nat.odd_iff.mp ho]; norm_num
    rw [hpow]
    unfold chi8; rw [if_neg (by omega)]
    rcases hp8 with h | h | h | h
    · have h2 : (p / 2) % 2 = 0 := by omega
      rw [h, h2, hcast _ h]; decide
    · have h2 : (p / 2) % 2 = 1 := by omega
      rw [h, h2, hcast _ h]; decide
    · have h2 : (p / 2) % 2 = 0 := by omega
      rw [h, h2, hcast _ h]; decide
    · have h2 : (p / 2) % 2 = 1 := by omega
      rw [h, h2, hcast _ h]; decide

private lemma exists_nonsquare_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : ZMod p, ¬ IsSquare g := by
  have _ : Fact p.Prime := ⟨hp⟩
  have h1ne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
    intro h
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      have h11 : (1 : ZMod p) + 1 = 0 := by linear_combination h
      simpa [one_add_one_eq_two] using h11
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  have hnotinj : ¬ Function.Injective (fun x : ZMod p => x * x) := by
    intro hinj
    exact h1ne (hinj (by ring))
  have hnotsurj : ¬ Function.Surjective (fun x : ZMod p => x * x) :=
    fun hsurj => hnotinj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnotsurj
  push Not at hnotsurj
  obtain ⟨g, hg⟩ := hnotsurj
  exact ⟨g, fun ⟨r, hr⟩ => hg r hr.symm⟩

private lemma sum_range_eq_sum_zmod (N : ℕ) [NeZero N] (f : ℕ → ℤ) :
    ∑ m ∈ Finset.range N, f m = ∑ x : ZMod N, f x.val := by
  refine Finset.sum_bij (fun m _ => (m : ZMod N)) ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_univ _
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hv
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  · intro m hm
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)]

lemma sum_jacobiSym_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ m ∈ Finset.range p, jacobiSym (m : ℤ) p = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_nonsquare_zmod hp hp2
  have hg_ne0 : g ≠ 0 := by
    intro h0; subst h0; exact hg ⟨0, by simp⟩
  have hlg : legendreSym p (g.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simpa [ZMod.natCast_zmod_val] using hg
  let S : ℤ := ∑ m ∈ Finset.range p, jacobiSym (m : ℤ) p
  have hS_eq : S = ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
    dsimp [S]
    rw [sum_range_eq_sum_zmod p]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (jacobiSym.legendreSym.to_jacobiSym p (x.val : ℤ)).symm
  have hbij : ∑ x : ZMod p, legendreSym p ((g * x).val : ℤ) =
      ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
    refine Fintype.sum_bijective (fun x : ZMod p => g * x) ?_ _ _ (fun _ => rfl)
    have hu : IsUnit g := isUnit_iff_ne_zero.mpr hg_ne0
    exact ⟨fun a b h => hu.mul_left_cancel h, fun b => ⟨g⁻¹ * b, by simp [hg_ne0]⟩⟩
  have hpull : ∑ x : ZMod p, legendreSym p ((g * x).val : ℤ) =
      legendreSym p (g.val : ℤ) * ∑ x : ZMod p, legendreSym p (x.val : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcast : (((g * x).val : ℤ) : ZMod p) = (((g.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod p) := by
      simp
    have h1 : legendreSym p ((g * x).val : ℤ) = legendreSym p ((g.val : ℤ) * (x.val : ℤ)) := by
      simp only [legendreSym, hcast]
    rw [h1, legendreSym.mul]
  have hmul : S = -S := by
    calc
      S = ∑ x : ZMod p, legendreSym p (x.val : ℤ) := hS_eq
      _ = ∑ x : ZMod p, legendreSym p ((g * x).val : ℤ) := hbij.symm
      _ = legendreSym p (g.val : ℤ) * ∑ x : ZMod p, legendreSym p (x.val : ℤ) := hpull
      _ = (-1) * S := by rw [hlg, ← hS_eq]
      _ = -S := neg_one_mul S
  omega

lemma chi_period_sum_zero {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) :
    ∑ m ∈ Finset.range (8 * n), chi n m = 0 := by
  have _ : NeZero n := ⟨hn.ne_zero⟩
  have _ : NeZero (8 * n) := ⟨Nat.mul_ne_zero (by norm_num) hn.ne_zero⟩
  have hcop : Nat.Coprime 8 n := by
    have hodd : n % 2 = 1 := by have := hn.eq_two_or_odd; omega
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)).pow_left 3
  let e : ZMod (8 * n) ≃ ZMod 8 × ZMod n := (ZMod.chineseRemainder hcop).toEquiv
  rw [sum_range_eq_sum_zmod (8 * n)]
  have hbij : ∑ x : ZMod (8 * n), chi n x.val =
      ∑ ab : ZMod 8 × ZMod n, chi8 n ab.1.val * jacobiSym (ab.2.val : ℤ) n := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    unfold chi
    have h8 : (e x).1.val = x.val % 8 := by
      have : (e x).1 = (x.val : ZMod 8) := by simp [e, ZMod.chineseRemainder]
      rw [this, ZMod.val_natCast]
    have hn' : (e x).2.val = x.val % n := by
      have : (e x).2 = (x.val : ZMod n) := by simp [e, ZMod.chineseRemainder]
      rw [this, ZMod.val_natCast]
    rw [h8, hn', chi8_mod8]
    congr 1
    rw [jacobiSym.mod_left (x.val : ℤ), jacobiSym.mod_left ((x.val % n : ℕ) : ℤ)]
    simp [Int.natCast_emod]
  rw [hbij, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have h8zero : ∑ a : ZMod 8, chi8 n a.val = 0 := by
    rw [← sum_range_eq_sum_zmod 8]
    unfold chi8; split_ifs <;> decide
  rw [h8zero, zero_mul]

private lemma chi8_prod_mod4 (n1 n2 a b : ℕ) (hab : a % 4 = b % 4) :
    chi8 n1 a * chi8 n2 a = chi8 n1 b * chi8 n2 b := by
  have hcheck : ∀ c1 c2 : Bool, ∀ x < 8, ∀ y < 8, x % 4 = y % 4 →
      (if c1 then match x with | 1 => (1:ℤ) | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
       else match x with | 1 => (1:ℤ) | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0) *
      (if c2 then match x with | 1 => (1:ℤ) | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
       else match x with | 1 => (1:ℤ) | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0) =
      (if c1 then match y with | 1 => (1:ℤ) | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
       else match y with | 1 => (1:ℤ) | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0) *
      (if c2 then match y with | 1 => (1:ℤ) | 7 => 1 | 3 => -1 | 5 => -1 | _ => 0
       else match y with | 1 => (1:ℤ) | 3 => 1 | 5 => -1 | 7 => -1 | _ => 0) := by
    decide
  have h' := hcheck (decide (n1 % 8 = 5)) (decide (n2 % 8 = 5))
    (a % 8) (Nat.mod_lt _ (by norm_num)) (b % 8) (Nat.mod_lt _ (by norm_num)) (by omega)
  simpa [chi8] using h'

lemma chi_prod_periodic (n1 n2 m : ℕ) :
    chi n1 (m + 4 * n1 * n2) * chi n2 (m + 4 * n1 * n2) = chi n1 m * chi n2 m := by
  unfold chi
  have hj1 : jacobiSym ((m + 4 * n1 * n2 : ℕ) : ℤ) n1 = jacobiSym (m : ℤ) n1 := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (m : ℤ)]
    congr 1; push_cast
    rw [show (m : ℤ) + 4 * (n1 : ℤ) * (n2 : ℤ) = (m : ℤ) + (n1 : ℤ) * (4 * n2) by ring,
      Int.add_mul_emod_self_left]
  have hj2 : jacobiSym ((m + 4 * n1 * n2 : ℕ) : ℤ) n2 = jacobiSym (m : ℤ) n2 := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (m : ℤ)]
    congr 1; push_cast
    rw [show (m : ℤ) + 4 * (n1 : ℤ) * (n2 : ℤ) = (m : ℤ) + (n2 : ℤ) * (4 * n1) by ring,
      Int.add_mul_emod_self_left]
  have hmod4 : (m + 4 * n1 * n2) % 4 = m % 4 := by
    rw [show 4 * n1 * n2 = 4 * (n1 * n2) by ring, Nat.add_mul_mod_self_left]
  have hc := chi8_prod_mod4 n1 n2 (m + 4 * n1 * n2) m hmod4
  calc
    chi8 n1 (m + 4 * n1 * n2) * jacobiSym (↑(m + 4 * n1 * n2)) n1 *
        (chi8 n2 (m + 4 * n1 * n2) * jacobiSym (↑(m + 4 * n1 * n2)) n2)
        = (chi8 n1 (m + 4 * n1 * n2) * chi8 n2 (m + 4 * n1 * n2)) *
          (jacobiSym (↑(m + 4 * n1 * n2)) n1 * jacobiSym (↑(m + 4 * n1 * n2)) n2) := by ring
    _ = (chi8 n1 m * chi8 n2 m) * (jacobiSym (m : ℤ) n1 * jacobiSym (m : ℤ) n2) := by rw [hc, hj1, hj2]
    _ = chi8 n1 m * jacobiSym (m : ℤ) n1 * (chi8 n2 m * jacobiSym (m : ℤ) n2) := by ring

lemma chi_prod_period_sum_zero {n1 n2 : ℕ} (hp1 : n1.Prime) (hp2 : n2.Prime)
    (h1 : n1 % 8 = 5 ∨ n1 % 8 = 7) (h2 : n2 % 8 = 5 ∨ n2 % 8 = 7) (hne : n1 ≠ n2) :
    ∑ m ∈ Finset.range (4 * n1 * n2), chi n1 m * chi n2 m = 0 := by
  have _ : NeZero n1 := ⟨hp1.ne_zero⟩
  have _ : NeZero n2 := ⟨hp2.ne_zero⟩
  have _ : NeZero (n1 * n2) := ⟨Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero⟩
  have _ : NeZero (4 * (n1 * n2)) := ⟨Nat.mul_ne_zero (by norm_num) (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero)⟩
  have h12 : Nat.Coprime n1 n2 := (Nat.coprime_primes hp1 hp2).mpr hne
  have h41 : Nat.Coprime 4 n1 := by
    have : n1 % 2 = 1 := by omega
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr this)).pow_left 2
  have h42 : Nat.Coprime 4 n2 := by
    have : n2 % 2 = 1 := by omega
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr this)).pow_left 2
  have h4_12 : Nat.Coprime 4 (n1 * n2) := h41.mul_right h42
  have heq_mul : 4 * n1 * n2 = 4 * (n1 * n2) := by ring
  rw [heq_mul]
  let e1 : ZMod (4 * (n1 * n2)) ≃ ZMod 4 × ZMod (n1 * n2) := (ZMod.chineseRemainder h4_12).toEquiv
  let e2 : ZMod (n1 * n2) ≃ ZMod n1 × ZMod n2 := (ZMod.chineseRemainder h12).toEquiv
  let e : ZMod (4 * (n1 * n2)) ≃ ZMod 4 × (ZMod n1 × ZMod n2) := e1.trans (Equiv.prodCongr (Equiv.refl _) e2)
  rw [sum_range_eq_sum_zmod (4 * (n1 * n2))]
  have hbij : ∑ x : ZMod (4 * (n1 * n2)), chi n1 x.val * chi n2 x.val =
      ∑ p : ZMod 4 × (ZMod n1 × ZMod n2),
        (chi8 n1 p.1.val * chi8 n2 p.1.val) *
          (jacobiSym (p.2.1.val : ℤ) n1 * jacobiSym (p.2.2.val : ℤ) n2) := by
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have h4 : (e x).1.val = x.val % 4 := by
      have : (e x).1 = (x.val : ZMod 4) := by simp [e, e1, ZMod.chineseRemainder]
      rw [this, ZMod.val_natCast]
    have h1' : (e x).2.1.val = x.val % n1 := by
      have hmid : (e1 x).2 = (x.val : ZMod (n1 * n2)) := by simp [e1, ZMod.chineseRemainder]
      have : (e x).2.1 = (x.val : ZMod n1) := by
        change (e2 (e1 x).2).1 = (x.val : ZMod n1)
        rw [hmid]
        simpa [e2, ZMod.chineseRemainder] using ZMod.cast_natCast (dvd_mul_right n1 n2) x.val
      rw [this, ZMod.val_natCast]
    have h2' : (e x).2.2.val = x.val % n2 := by
      have hmid : (e1 x).2 = (x.val : ZMod (n1 * n2)) := by simp [e1, ZMod.chineseRemainder]
      have : (e x).2.2 = (x.val : ZMod n2) := by
        change (e2 (e1 x).2).2 = (x.val : ZMod n2)
        rw [hmid]
        simpa [e2, ZMod.chineseRemainder] using ZMod.cast_natCast (dvd_mul_left n2 n1) x.val
      rw [this, ZMod.val_natCast]
    unfold chi
    have hc : chi8 n1 x.val * chi8 n2 x.val = chi8 n1 (e x).1.val * chi8 n2 (e x).1.val :=
      chi8_prod_mod4 n1 n2 _ _ (by rw [h4, Nat.mod_mod])
    have hj1 : jacobiSym (x.val : ℤ) n1 = jacobiSym ((e x).2.1.val : ℤ) n1 := by
      rw [h1', jacobiSym.mod_left (x.val : ℤ), jacobiSym.mod_left ((x.val % n1 : ℕ) : ℤ)]
      simp [Int.natCast_emod]
    have hj2 : jacobiSym (x.val : ℤ) n2 = jacobiSym ((e x).2.2.val : ℤ) n2 := by
      rw [h2', jacobiSym.mod_left (x.val : ℤ), jacobiSym.mod_left ((x.val % n2 : ℕ) : ℤ)]
      simp [Int.natCast_emod]
    calc
      chi8 n1 x.val * jacobiSym (x.val : ℤ) n1 * (chi8 n2 x.val * jacobiSym (x.val : ℤ) n2)
          = (chi8 n1 x.val * chi8 n2 x.val) * (jacobiSym (x.val : ℤ) n1 * jacobiSym (x.val : ℤ) n2) := by ring
      _ = (chi8 n1 (e x).1.val * chi8 n2 (e x).1.val) *
            (jacobiSym ((e x).2.1.val : ℤ) n1 * jacobiSym ((e x).2.2.val : ℤ) n2) := by rw [hc, hj1, hj2]
  rw [hbij, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hz1 : ∑ a : ZMod n1, jacobiSym (a.val : ℤ) n1 = 0 := by
    rw [← sum_range_eq_sum_zmod n1 (fun m => jacobiSym (m : ℤ) n1)]
    exact sum_jacobiSym_eq_zero hp1 (by omega)
  rw [hz1, zero_mul, mul_zero]

lemma abs_partial_sum_le_of_periodic {f : ℕ → ℤ} {P : ℕ} (hP : 0 < P) (hP2 : 2 ∣ P)
    (hper : ∀ m, f (m + P) = f m)
    (hrange : ∀ m, f m = -1 ∨ f m = 0 ∨ f m = 1)
    (heven : ∀ m, 2 ∣ m → f m = 0)
    (hsum0 : ∑ m ∈ Finset.range P, f m = 0) (N : ℕ) :
    |∑ m ∈ Finset.range N, f m| ≤ (P / 4 : ℤ) := by
  have hperq : ∀ q k, f (q * P + k) = f k := by
    intro q
    induction q with
    | zero => intro k; simp
    | succ q' ihq =>
      intro k
      rw [Nat.succ_mul, add_right_comm, hper, ihq]
  have hshift : ∀ q, ∑ m ∈ Finset.range (q * P), f m = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      simp_rw [hperq]
      exact hsum0
  have hred : ∑ m ∈ Finset.range N, f m = ∑ m ∈ Finset.range (N % P), f m := by
    conv_lhs => rw [← Nat.div_add_mod' N P]
    rw [Finset.sum_range_add, hshift, zero_add]
    simp_rw [hperq]
  rw [hred]
  set r := N % P
  have hr : r ≤ P := le_of_lt (Nat.mod_lt N hP)
  let Spos := (Finset.range P).filter (fun m => f m = 1)
  let Sneg := (Finset.range P).filter (fun m => f m = -1)
  let Sodd := (Finset.range P).filter (fun m => m % 2 = 1)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2; omega
  have hsub : Spos ∪ Sneg ⊆ Sodd := by
    intro m hm
    simp only [Spos, Sneg, Sodd, Finset.mem_union, Finset.mem_filter] at hm ⊢
    rcases hm with ⟨hmr, hf1⟩ | ⟨hmr, hf2⟩
    · refine ⟨hmr, ?_⟩
      by_contra hne
      have := heven m (Nat.dvd_of_mod_eq_zero (by omega)); omega
    · refine ⟨hmr, ?_⟩
      by_contra hne
      have := heven m (Nat.dvd_of_mod_eq_zero (by omega)); omega
  have hodd_card : Sodd.card = P / 2 := by
    obtain ⟨k, rfl⟩ := hP2
    have : Sodd = (Finset.range k).image (fun i => 2 * i + 1) := by
      ext m
      simp only [Sodd, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hm, ho⟩; exact ⟨m / 2, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, by omega⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
    omega
  have hsum_split : ∑ m ∈ Finset.range P, f m = (Spos.card : ℤ) - (Sneg.card : ℤ) := by
    have h1 : ∑ m ∈ Finset.range P, f m =
        ∑ m ∈ Spos, f m + ∑ m ∈ Sneg, f m := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro m hm hnot
      simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter] at hnot
      rcases hrange m with h | h | h
      · exact absurd (Or.inr ⟨hm, h⟩) hnot
      · exact h
      · exact absurd (Or.inl ⟨hm, h⟩) hnot
    rw [h1]
    have hp : ∑ m ∈ Spos, f m = (Spos.card : ℤ) := by
      have hc : ∑ m ∈ Spos, f m = ∑ _m ∈ Spos, (1 : ℤ) :=
        Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hn : ∑ m ∈ Sneg, f m = -(Sneg.card : ℤ) := by
      have hc : ∑ m ∈ Sneg, f m = ∑ _m ∈ Sneg, (-1 : ℤ) :=
        Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hp, hn]; ring
  have heq_card : Spos.card = Sneg.card := by omega
  have hcard_le : Spos.card ≤ P / 4 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hodd_card] at hle
    omega
  rw [abs_le]
  constructor
  · have hlb : -(Sneg.card : ℤ) ≤ ∑ m ∈ Finset.range r, f m := by
      have hcard_sub : ((Finset.range r).filter (fun m => f m = -1)).card ≤ Sneg.card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hr))
      have hsum_neg : ∑ m ∈ (Finset.range r).filter (fun m => f m = -1), f m =
          -(((Finset.range r).filter (fun m => f m = -1)).card : ℤ) := by
        rw [Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2),
          Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      have hcomp : Finset.range r =
          (Finset.range r).filter (fun m => f m = -1) ∪
          (Finset.range r).filter (fun m => f m ≠ -1) := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; tauto
      have hnn : 0 ≤ ∑ m ∈ (Finset.range r).filter (fun m => f m ≠ -1), f m := by
        refine Finset.sum_nonneg fun m hm => ?_
        have hne := (Finset.mem_filter.mp hm).2
        rcases hrange m with h | h | h
        · exact absurd h hne
        · omega
        · omega
      have htot : ∑ m ∈ Finset.range r, f m =
          ∑ m ∈ (Finset.range r).filter (fun m => f m = -1), f m +
          ∑ m ∈ (Finset.range r).filter (fun m => f m ≠ -1), f m := by
        conv_lhs => rw [hcomp]
        exact Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))
      omega
    omega
  · have hub : ∑ m ∈ Finset.range r, f m ≤ (Spos.card : ℤ) := by
      have hcard_sub : ((Finset.range r).filter (fun m => f m = 1)).card ≤ Spos.card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hr))
      have hsum_pos : ∑ m ∈ (Finset.range r).filter (fun m => f m = 1), f m =
          (((Finset.range r).filter (fun m => f m = 1)).card : ℤ) := by
        rw [Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcomp : Finset.range r =
          (Finset.range r).filter (fun m => f m = 1) ∪
          (Finset.range r).filter (fun m => f m ≠ 1) := by
        ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; tauto
      have hnp : ∑ m ∈ (Finset.range r).filter (fun m => f m ≠ 1), f m ≤ 0 := by
        refine Finset.sum_nonpos fun m hm => ?_
        have hne := (Finset.mem_filter.mp hm).2
        rcases hrange m with h | h | h
        · omega
        · omega
        · exact absurd h hne
      have htot : ∑ m ∈ Finset.range r, f m =
          ∑ m ∈ (Finset.range r).filter (fun m => f m = 1), f m +
          ∑ m ∈ (Finset.range r).filter (fun m => f m ≠ 1), f m := by
        conv_lhs => rw [hcomp]
        exact Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))
      omega
    omega
end Part3A

namespace Part3B
open Erdos1140

/- ### 1. Divisor convolution a_n -/

lemma convOne_mul_coprime {f : ℕ → ℤ} (hmul : ∀ a b, f (a * b) = f a * f b)
    {a b : ℕ} (hcop : Nat.Coprime a b) :
    convOne f (a * b) = convOne f a * convOne f b := by
  unfold convOne
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have himg : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hd, _⟩
      refine ⟨Nat.gcd d a, Nat.gcd d b, ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
      have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
      have hmul_dvd : Nat.gcd d a * Nat.gcd d b ∣ d :=
        hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      have hd_dvd : d ∣ Nat.gcd d a * Nat.gcd d b := by
        have h1 : d ∣ Nat.gcd d a * b := by
          have : d ∣ d * b := dvd_mul_right d b
          have : d ∣ a * b := hd
          rw [← Nat.gcd_mul_right]
          exact Nat.dvd_gcd (dvd_mul_right d b) hd
        have hcop_da : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
          Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0))
        obtain ⟨k, hk⟩ := Nat.gcd_dvd_left d a
        have hk_dvd_b : k ∣ b := by
          have hg_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
          have hka : k ∣ a * b / Nat.gcd d a := by
            have h1' : Nat.gcd d a * k ∣ a * b := hk ▸ hd
            have h2' : a * b = Nat.gcd d a * (a / Nat.gcd d a * b) := by
              rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
            rw [h2', Nat.mul_div_cancel_left _ hg_pos]
            exact (Nat.mul_dvd_mul_iff_left hg_pos).mp (h2' ▸ h1')
          have hk_eq : k = d / Nat.gcd d a := by
            calc
              k = Nat.gcd d a * k / Nat.gcd d a := (Nat.mul_div_cancel_left k hg_pos).symm
              _ = d / Nat.gcd d a := by rw [← hk]
          rw [hk_eq] at hka ⊢
          have hdiv_eq : a * b / Nat.gcd d a = (a / Nat.gcd d a) * b :=
            (Nat.div_mul_right_comm (Nat.gcd_dvd_right d a) b).symm
          rw [hdiv_eq] at hka
          exact hcop_da.dvd_of_dvd_mul_left hka
        have hk_dvd_g : k ∣ Nat.gcd d b := Nat.dvd_gcd ⟨Nat.gcd d a, by rw [mul_comm, ← hk]⟩ hk_dvd_b
        have hmul_g : Nat.gcd d a * k ∣ Nat.gcd d a * Nat.gcd d b :=
          mul_dvd_mul_left (Nat.gcd d a) hk_dvd_g
        rwa [← hk] at hmul_g
      exact Nat.dvd_antisymm hmul_dvd hd_dvd
    · rintro ⟨d1, d2, ⟨⟨h1, _⟩, ⟨h2, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul h1 h2, mul_ne_zero ha0 hb0⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
    dsimp only at heq
    have hc12 : Nat.Coprime a1 b2 := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
    have hc21 : Nat.Coprime a2 b1 := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
    have ha12 : a1 ∣ a2 := hc12.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩
    have ha21 : a2 ∣ a1 := hc21.dvd_of_dvd_mul_right ⟨b2, heq⟩
    have ha_eq : a1 = a2 := Nat.dvd_antisymm ha12 ha21
    have ha_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero ha0)
    have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [← ha_eq] at heq)
    exact Prod.ext ha_eq hb_eq
  rw [himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => hmul d1 d2

lemma convOne_prime_pow {f : ℕ → ℤ} (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    {p : ℕ} (hp : p.Prime) (e : ℕ) :
    convOne f (p ^ e) = ∑ j ∈ Finset.range (e + 1), (f p) ^ j := by
  have hpow : ∀ j, f (p ^ j) = (f p) ^ j := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  unfold convOne
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => hpow j

private lemma sum_neg_one_pow_even (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have ho : Odd (2 * k + 1) := ⟨k, by omega⟩
    have he : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    rw [ho.neg_one_pow, he.neg_one_pow]; ring

private lemma sum_neg_one_pow_odd (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 2), (-1 : ℤ) ^ j = 0 := by
  rw [Finset.sum_range_succ, sum_neg_one_pow_even]
  have ho : Odd (2 * k + 1) := ⟨k, by omega⟩
  rw [ho.neg_one_pow]; ring

lemma sum_geom_nonneg (u : ℤ) (hu : u = -1 ∨ u = 0 ∨ u = 1) (e : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (e + 1), u ^ j := by
  rcases hu with rfl | rfl | rfl
  · rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show e + 1 = 2 * k + 1 by omega, sum_neg_one_pow_even]; norm_num
    · rw [show e + 1 = 2 * k + 2 by omega, sum_neg_one_pow_odd]
  · rw [Finset.sum_range_succ']; simp [zero_pow]
  · simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; omega

lemma sum_geom_even_pos (u : ℤ) (hu : u = -1 ∨ u = 0 ∨ u = 1) (e : ℕ) :
    1 ≤ ∑ j ∈ Finset.range (2 * e + 1), u ^ j := by
  rcases hu with rfl | rfl | rfl
  · rw [sum_neg_one_pow_even]
  · rw [Finset.sum_range_succ']; simp [zero_pow]
  · simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; omega

lemma convOne_nonneg {f : ℕ → ℤ} (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hrange : ∀ m, f m = -1 ∨ f m = 0 ∨ f m = 1) (m : ℕ) :
    0 ≤ convOne f m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [convOne]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [convOne, h1]
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    let e := m.factorization p
    have he_pos : 0 < e := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
    have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
    let r := m / p ^ e
    have hm_eq : m = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
    have hcop : Nat.Coprime (p ^ e) r := by
      rw [Nat.coprime_pow_left_iff he_pos]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm0)
    have hr_lt : r < m := by
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpe_dvd) (Nat.pow_pos hp.pos)
      nlinarith
    rw [hm_eq, convOne_mul_coprime hmul hcop, convOne_prime_pow h1 hmul hp e]
    exact mul_nonneg (sum_geom_nonneg (f p) (hrange p) e) (ih r hr_lt)

lemma convOne_sq_pos {f : ℕ → ℤ} (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hrange : ∀ m, f m = -1 ∨ f m = 0 ∨ f m = 1) {k : ℕ} (hk : 0 < k) :
    1 ≤ convOne f (k ^ 2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_ne k 1 with rfl | hk1
    · simp [convOne, h1]
    let p := k.minFac
    have hp : p.Prime := Nat.minFac_prime hk1
    let e := k.factorization p
    have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd k)
    have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
    let r := k / p ^ e
    have hk_eq : k = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
    have hcop : Nat.Coprime (p ^ e) r := by
      rw [Nat.coprime_pow_left_iff he_pos]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
    have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hk hpe_dvd) (Nat.pow_pos hp.pos)
    have hr_lt : r < k := by
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      nlinarith
    have hsq_eq : k ^ 2 = p ^ (2 * e) * r ^ 2 := by
      rw [hk_eq, mul_pow, ← pow_mul, mul_comm e 2]
    have hcop2 : Nat.Coprime (p ^ (2 * e)) (r ^ 2) := by
      rw [show p ^ (2 * e) = (p ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
      exact hcop.pow 2 2
    rw [hsq_eq, convOne_mul_coprime hmul hcop2, convOne_prime_pow h1 hmul hp (2 * e)]
    have h1' := sum_geom_even_pos (f p) (hrange p) e
    have h2' := ih r hr_lt hr_pos
    nlinarith

lemma convOne_two_pow {f : ℕ → ℤ} (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (h2 : f 2 = 0) (e : ℕ) : convOne f (2 ^ e) = 1 := by
  rw [convOne_prime_pow h1 hmul Nat.prime_two e, h2, Finset.sum_range_succ']
  simp [zero_pow]

lemma convOne_mul_two_n_pow {f : ℕ → ℤ} {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2)
    (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (h2 : f 2 = 0) (hfn : f n = 0)
    (i j m : ℕ) (hcop : Nat.Coprime m (2 * n)) :
    convOne f (2 ^ i * n ^ j * m) = convOne f m := by
  have hcop2n : Nat.Coprime (2 ^ i) (n ^ j) :=
    ((Nat.coprime_primes Nat.prime_two hn).mpr hn2.symm).pow i j
  have hcop_m2 : Nat.Coprime (2 ^ i) m := (hcop.coprime_dvd_right (dvd_mul_right 2 n)).symm.pow_left i
  have hcop_mn : Nat.Coprime (n ^ j) m := (hcop.coprime_dvd_right (dvd_mul_left n 2)).symm.pow_left j
  have hcop_all : Nat.Coprime (2 ^ i * n ^ j) m := hcop_m2.mul_left hcop_mn
  rw [convOne_mul_coprime hmul hcop_all, convOne_mul_coprime hmul hcop2n,
    convOne_two_pow h1 hmul h2 i, convOne_prime_pow h1 hmul hn j, hfn, Finset.sum_range_succ']
  simp [zero_pow]

/- ### 2. Hensel lifting and root count lower bound for a_n(m') -/

lemma rootCount_one (n : ℕ) : rootCount n 1 = 1 := by
  unfold rootCount
  have : ((Finset.range 1).filter (fun B => B ^ 2 % 1 = (2 * n) % 1)) = {0} := by
    ext x; simp [Nat.mod_one]
  rw [this, Finset.card_singleton]

lemma hensel_lift_sq {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n)
    (hroot : ∃ b0 : ℕ, b0 ^ 2 % p = (2 * n) % p) (r : ℕ) (hr : 1 ≤ r) :
    ∃ b < p ^ r, b ^ 2 % p ^ r = (2 * n) % p ^ r ∧ ¬ p ∣ b := by
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨b0, hb0⟩ := hroot
    refine ⟨b0 % p, by simpa using Nat.mod_lt b0 hp.pos, ?_, ?_⟩
    · simp only [pow_one]
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]; exact hb0
    · intro hd
      have h0' : b0 % p = 0 := by
        have hlt := Nat.mod_lt b0 hp.pos
        obtain ⟨k, hk⟩ := hd
        rcases k with _ | k <;> nlinarith
      have h2n0 : (2 * n) % p = 0 := by rw [← hb0, Nat.pow_mod, h0']; simp
      have hp2n : p ∣ 2 * n := Nat.dvd_of_mod_eq_zero h2n0
      rcases hp.dvd_mul.mp hp2n with h2 | hn'
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hpn hn'
  | succ r hr ih =>
    obtain ⟨b, hb_lt, hb_mod, hpb⟩ := ih
    have hdvd_z : ((p ^ r : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 - 2 * n := by
      rw [← Int.modEq_iff_dvd]
      exact_mod_cast hb_mod.symm
    obtain ⟨q, hq⟩ := hdvd_z
    have hcop : Nat.Coprime (2 * b) p := by
      have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
      have hbp : Nat.Coprime b p := (hp.coprime_iff_not_dvd.mpr hpb).symm
      exact h2p.mul_left hbp
    have _ : Fact p.Prime := ⟨hp⟩
    have h2b_ne0 : ((2 * b : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 * b := (ZMod.natCast_eq_zero_iff (2 * b) p).mp h0
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl p))
    let kz : ZMod p := - (q : ZMod p) * ((2 * b : ℕ) : ZMod p)⁻¹
    let k : ℕ := kz.val
    have hk_lt : k < p := ZMod.val_lt kz
    have hk_cong : (p : ℤ) ∣ (2 * (b : ℤ) * (k : ℤ) + q) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hk_cast : (k : ZMod p) = kz := ZMod.natCast_zmod_val kz
      rw [hk_cast]
      dsimp [kz]
      push_cast at h2b_ne0 ⊢
      have h2_ne : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul h2b_ne0
      have hb_ne : (b : ZMod p) ≠ 0 := right_ne_zero_of_mul h2b_ne0
      field_simp [h2_ne, hb_ne]
      ring
    let b' : ℕ := b + k * p ^ r
    have hb'_lt : b' < p ^ (r + 1) := by
      have h1 : k + 1 ≤ p := hk_lt
      have : b + k * p ^ r < (k + 1) * p ^ r := by nlinarith
      calc
        b' < (k + 1) * p ^ r := this
        _ ≤ p * p ^ r := Nat.mul_le_mul_right _ h1
        _ = p ^ (r + 1) := by rw [pow_succ']
    have hb'_mod : b' ^ 2 % p ^ (r + 1) = (2 * n) % p ^ (r + 1) := by
      have hz : ((b' ^ 2 : ℕ) : ℤ) ≡ ((2 * n : ℕ) : ℤ) [ZMOD ((p ^ (r + 1) : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hq' : (b : ℤ) ^ 2 - 2 * (n : ℤ) = (p : ℤ) ^ r * q := by simpa using hq
        have hid : ((2 * n : ℕ) : ℤ) - ((b' ^ 2 : ℕ) : ℤ) =
            -(((p ^ r : ℕ) : ℤ) * (2 * (b : ℤ) * (k : ℤ) + q) +
              (k : ℤ) ^ 2 * ((p ^ (2 * r) : ℕ) : ℤ)) := by
          dsimp [b']
          have hpow : (p : ℤ) ^ (2 * r) = ((p : ℤ) ^ r) ^ 2 := by rw [pow_mul', sq]
          rw [hpow]; linear_combination -hq'
        rw [hid, dvd_neg]
        refine dvd_add ?_ ?_
        · obtain ⟨t, ht⟩ := hk_cong
          refine ⟨t, ?_⟩
          rw [ht, pow_succ]; push_cast; ring
        · have hle : r + 1 ≤ 2 * r := by omega
          have hdvd_pow : ((p ^ (r + 1) : ℕ) : ℤ) ∣ ((p ^ (2 * r) : ℕ) : ℤ) := by
            exact_mod_cast Nat.pow_dvd_pow p hle
          exact dvd_mul_of_dvd_right hdvd_pow _
      exact_mod_cast hz
    have hpb' : ¬ p ∣ b' := by
      intro hd
      have hpr : p ∣ p ^ r := dvd_pow_self p (by omega)
      have hkp : p ∣ k * p ^ r := dvd_mul_of_dvd_right hpr k
      exact hpb ((Nat.dvd_add_left hkp).mp hd)
    exact ⟨b', hb'_lt, hb'_mod, hpb'⟩

lemma two_le_rootCount_prime_pow {n p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n)
    (hroot : ∃ b0 : ℕ, b0 ^ 2 % p = (2 * n) % p) (hr : 1 ≤ r) :
    2 ≤ rootCount n (p ^ r) := by
  obtain ⟨b, hb_lt, hb_mod, hpb⟩ := hensel_lift_sq hp hp2 hpn hroot r hr
  let b2 := p ^ r - b
  have hb_pos : 0 < b := by
    by_contra h0; exact hpb (by rw [show b = 0 by omega]; exact dvd_zero p)
  have hb2_lt : b2 < p ^ r := by omega
  have hb2_mod : b2 ^ 2 % p ^ r = (2 * n) % p ^ r := by
    have hz : ((b2 ^ 2 : ℕ) : ℤ) ≡ ((b ^ 2 : ℕ) : ℤ) [ZMOD ((p ^ r : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨2 * (b : ℤ) - ((p ^ r : ℕ) : ℤ), ?_⟩
      have hb2z : (b2 : ℤ) = ((p ^ r : ℕ) : ℤ) - (b : ℤ) := by
        dsimp [b2]; exact Int.ofNat_sub (le_of_lt hb_lt)
      have h1 : ((b ^ 2 : ℕ) : ℤ) - ((b2 ^ 2 : ℕ) : ℤ) = (b : ℤ) ^ 2 - (b2 : ℤ) ^ 2 := by push_cast; rfl
      rw [h1, hb2z]; ring
    have hnat : b2 ^ 2 % p ^ r = b ^ 2 % p ^ r := by exact_mod_cast hz
    rw [hnat, hb_mod]
  have hne : b ≠ b2 := by
    intro heq
    have h2b : 2 * b = p ^ r := by omega
    have h2dvd : 2 ∣ p ^ r := ⟨b, h2b.symm⟩
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
  have hsub : ({b, b2} : Finset ℕ) ⊆ (Finset.range (p ^ r)).filter (fun B => B ^ 2 % p ^ r = (2 * n) % p ^ r) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_mod⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb2_lt, hb2_mod⟩
  calc
    2 = ({b, b2} : Finset ℕ).card := (Finset.card_pair hne).symm
    _ ≤ rootCount n (p ^ r) := Finset.card_le_card hsub

lemma rootCount_mul_ge {n q1 q2 : ℕ} (hq1 : 0 < q1) (hq2 : 0 < q2) (hcop : Nat.Coprime q1 q2) :
    rootCount n q1 * rootCount n q2 ≤ rootCount n (q1 * q2) := by
  have _ : NeZero q1 := ⟨by omega⟩
  have _ : NeZero q2 := ⟨by omega⟩
  have _ : NeZero (q1 * q2) := ⟨by positivity⟩
  let S1 := (Finset.range q1).filter (fun B => B ^ 2 % q1 = (2 * n) % q1)
  let S2 := (Finset.range q2).filter (fun B => B ^ 2 % q2 = (2 * n) % q2)
  let S12 := (Finset.range (q1 * q2)).filter (fun B => B ^ 2 % (q1 * q2) = (2 * n) % (q1 * q2))
  let e : ZMod (q1 * q2) ≃ ZMod q1 × ZMod q2 := (ZMod.chineseRemainder hcop).toEquiv
  let φ : ℕ × ℕ → ℕ := fun p => (e.symm ((p.1 : ZMod q1), (p.2 : ZMod q2))).val
  have hcard : rootCount n q1 * rootCount n q2 = (S1 ×ˢ S2).card := (Finset.card_product S1 S2).symm
  rw [hcard]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro ⟨b1, b2⟩ hb
    simp only [S1, S2, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨⟨hb1_lt, hb1_mod⟩, ⟨hb2_lt, hb2_mod⟩⟩ := hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    set x : ZMod (q1 * q2) := e.symm ((b1 : ZMod q1), (b2 : ZMod q2))
    have hx_val : (x.val : ZMod (q1 * q2)) = x := ZMod.natCast_zmod_val x
    have hx1 : (e x).1 = (b1 : ZMod q1) := by simp [x]
    have hx2 : (e x).2 = (b2 : ZMod q2) := by simp [x]
    have hcast_e : ∀ m : ℕ, e (m : ZMod (q1 * q2)) = ((m : ZMod q1), (m : ZMod q2)) := fun m => by
      change (ZMod.chineseRemainder hcop) (m : ZMod (q1 * q2)) = (m : ZMod q1 × ZMod q2)
      exact map_natCast (ZMod.chineseRemainder hcop) m
    have hsq_zmod : ((x.val ^ 2 : ℕ) : ZMod (q1 * q2)) = ((2 * n : ℕ) : ZMod (q1 * q2)) := by
      apply e.injective
      apply Prod.ext
      · have h1 : (e ((x.val ^ 2 : ℕ) : ZMod (q1 * q2))).1 = ((x.val ^ 2 : ℕ) : ZMod q1) :=
          congrArg Prod.fst (hcast_e (x.val ^ 2))
        have h2 : (e ((2 * n : ℕ) : ZMod (q1 * q2))).1 = ((2 * n : ℕ) : ZMod q1) :=
          congrArg Prod.fst (hcast_e (2 * n))
        rw [h1, h2]
        have hxv1 : ((x.val : ℕ) : ZMod q1) = (b1 : ZMod q1) := by
          have : (e x).1 = ((x.val : ℕ) : ZMod q1) := by
            calc
              (e x).1 = (e (x.val : ZMod (q1 * q2))).1 := by rw [hx_val]
              _ = ((x.val : ℕ) : ZMod q1) := congrArg Prod.fst (hcast_e x.val)
          rw [← this, hx1]
        have hm := (ZMod.natCast_eq_natCast_iff' (b1 ^ 2) (2 * n) q1).mpr hb1_mod
        rw [Nat.cast_pow, hxv1, ← Nat.cast_pow]
        exact hm
      · have h1 : (e ((x.val ^ 2 : ℕ) : ZMod (q1 * q2))).2 = ((x.val ^ 2 : ℕ) : ZMod q2) :=
          congrArg Prod.snd (hcast_e (x.val ^ 2))
        have h2 : (e ((2 * n : ℕ) : ZMod (q1 * q2))).2 = ((2 * n : ℕ) : ZMod q2) :=
          congrArg Prod.snd (hcast_e (2 * n))
        rw [h1, h2]
        have hxv2 : ((x.val : ℕ) : ZMod q2) = (b2 : ZMod q2) := by
          have : (e x).2 = ((x.val : ℕ) : ZMod q2) := by
            calc
              (e x).2 = (e (x.val : ZMod (q1 * q2))).2 := by rw [hx_val]
              _ = ((x.val : ℕ) : ZMod q2) := congrArg Prod.snd (hcast_e x.val)
          rw [← this, hx2]
        have hm := (ZMod.natCast_eq_natCast_iff' (b2 ^ 2) (2 * n) q2).mpr hb2_mod
        rw [Nat.cast_pow, hxv2, ← Nat.cast_pow]
        exact hm
    exact (ZMod.natCast_eq_natCast_iff' (x.val ^ 2) (2 * n) (q1 * q2)).mp hsq_zmod
  · intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    simp only [S1, S2, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at ha hb
    have hval : e.symm ((a1 : ZMod q1), (a2 : ZMod q2)) = e.symm ((b1 : ZMod q1), (b2 : ZMod q2)) :=
      ZMod.val_injective (q1 * q2) heq
    have hpair := e.symm.injective hval
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    have h1' := congrArg ZMod.val h1
    have h2' := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt ha.1.1, ZMod.val_natCast_of_lt hb.1.1] at h1'
    rw [ZMod.val_natCast_of_lt ha.2.1, ZMod.val_natCast_of_lt hb.2.1] at h2'
    exact Prod.ext h1' h2'

lemma rootConv_mul_ge {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    rootConv n a * rootConv n b ≤ rootConv n (a * b) := by
  unfold rootConv
  rw [Finset.sum_mul_sum]
  let Sa := a.divisors.filter (fun g => g ^ 2 ∣ a)
  let Sb := b.divisors.filter (fun g => g ^ 2 ∣ b)
  let Sab := (a * b).divisors.filter (fun g => g ^ 2 ∣ a * b)
  have hprod_eq : ∑ g1 ∈ Sa, ∑ g2 ∈ Sb, rootCount n (a / g1 ^ 2) * rootCount n (b / g2 ^ 2) =
      ∑ p ∈ Sa ×ˢ Sb, rootCount n (a / p.1 ^ 2) * rootCount n (b / p.2 ^ 2) :=
    (Finset.sum_product (s := Sa) (t := Sb) (f := fun p => rootCount n (a / p.1 ^ 2) * rootCount n (b / p.2 ^ 2))).symm
  rw [hprod_eq]
  calc
    ∑ p ∈ Sa ×ˢ Sb, rootCount n (a / p.1 ^ 2) * rootCount n (b / p.2 ^ 2)
        ≤ ∑ p ∈ Sa ×ˢ Sb, rootCount n ((a * b) / (p.1 * p.2) ^ 2) := by
        refine Finset.sum_le_sum fun ⟨g1, g2⟩ hp => ?_
        simp only [Sa, Sb, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
        obtain ⟨⟨⟨hg1d, _⟩, hg1sq⟩, ⟨⟨hg2d, _⟩, hg2sq⟩⟩ := hp
        have hg1_pos : 0 < g1 := Nat.pos_of_dvd_of_pos hg1d ha
        have hg2_pos : 0 < g2 := Nat.pos_of_dvd_of_pos hg2d hb
        have hq1_pos : 0 < a / g1 ^ 2 := Nat.div_pos (Nat.le_of_dvd ha hg1sq) (by positivity)
        have hq2_pos : 0 < b / g2 ^ 2 := Nat.div_pos (Nat.le_of_dvd hb hg2sq) (by positivity)
        have hcop_q : Nat.Coprime (a / g1 ^ 2) (b / g2 ^ 2) :=
          hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hg1sq) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hg2sq)
        have hdiv_eq : a / g1 ^ 2 * (b / g2 ^ 2) = a * b / (g1 * g2) ^ 2 := by
          obtain ⟨q1, hq1⟩ := hg1sq
          obtain ⟨q2, hq2⟩ := hg2sq
          rw [hq1, hq2, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by positivity), mul_pow]
          have hmul_eq : g1 ^ 2 * q1 * (g2 ^ 2 * q2) = (g1 ^ 2 * g2 ^ 2) * (q1 * q2) := by ring
          rw [hmul_eq, Nat.mul_div_cancel_left _ (by positivity)]
        rw [← hdiv_eq]
        exact rootCount_mul_ge hq1_pos hq2_pos hcop_q
    _ ≤ ∑ g ∈ Sab, rootCount n (a * b / g ^ 2) := by
        let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
        have hinj : Set.InjOn f ((Sa ×ˢ Sb : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
          simp only [Sa, Sb, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at h1 h2
          dsimp only [f] at heq
          have hc12 : Nat.Coprime a1 b2 := hcop.coprime_dvd_left h1.1.1.1 |>.coprime_dvd_right h2.2.1.1
          have hc21 : Nat.Coprime a2 b1 := hcop.coprime_dvd_left h2.1.1.1 |>.coprime_dvd_right h1.2.1.1
          have ha12 : a1 ∣ a2 := hc12.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩
          have ha21 : a2 ∣ a1 := hc21.dvd_of_dvd_mul_right ⟨b2, heq⟩
          have ha_eq : a1 = a2 := Nat.dvd_antisymm ha12 ha21
          have ha_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1.1 ha
          have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [← ha_eq] at heq)
          exact Prod.ext ha_eq hb_eq
        have himg_sub : (Sa ×ˢ Sb).image f ⊆ Sab := by
          intro g hg
          obtain ⟨⟨g1, g2⟩, hp, rfl⟩ := Finset.mem_image.mp hg
          simp only [Sa, Sb, Sab, Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
          have hsq : (g1 * g2) ^ 2 ∣ a * b := by
            rw [mul_pow]; exact mul_dvd_mul hp.1.2 hp.2.2
          exact ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, by positivity⟩, hsq⟩
        calc
          ∑ p ∈ Sa ×ˢ Sb, rootCount n (a * b / (p.1 * p.2) ^ 2)
              = ∑ g ∈ (Sa ×ˢ Sb).image f, rootCount n (a * b / g ^ 2) :=
                (Finset.sum_image (f := fun g => rootCount n (a * b / g ^ 2)) (g := f)
                  (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ ∑ g ∈ Sab, rootCount n (a * b / g ^ 2) :=
                Finset.sum_le_sum_of_subset himg_sub

lemma convOne_le_rootConv {f : ℕ → ℤ} {n : ℕ} (_hn : n.Prime)
    (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hrange : ∀ m, f m = -1 ∨ f m = 0 ∨ f m = 1)
    (hnz : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ n → f p ≠ 0)
    (hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ n → f p = 1 → ∃ b0 : ℕ, b0 ^ 2 % p = (2 * n) % p)
    {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m (2 * n)) :
    convOne f m ≤ (rootConv n m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · have hrc1 : rootConv n 1 = 1 := by
        unfold rootConv
        have : (Nat.divisors 1).filter (fun g => g ^ 2 ∣ 1) = {1} := by decide
        rw [this, Finset.sum_singleton]; simpa using rootCount_one n
      simp [convOne, h1, hrc1]
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hp_pos : 0 < p := hp.pos
    let e := m.factorization p
    have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd m)
    have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
    have hpe_pos : 0 < p ^ e := Nat.pow_pos hp_pos
    let r := m / p ^ e
    have hm_eq : m = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
    have hcop_pr : Nat.Coprime (p ^ e) r := by
      rw [Nat.coprime_pow_left_iff he_pos]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
    have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm hpe_dvd) hpe_pos
    have hr_lt : r < m := by
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      nlinarith
    have hcop_r : Nat.Coprime r (2 * n) := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpe_dvd)
    have hp_cop : Nat.Coprime p (2 * n) := hcop.coprime_dvd_left (Nat.minFac_dvd m)
    have hp2 : p ≠ 2 := fun h => by
      have h2c : Nat.Coprime 2 (2 * n) := h ▸ hp_cop
      exact absurd (h2c.coprime_dvd_right (dvd_mul_right 2 n)) (by decide)
    have hpn : ¬ p ∣ n := fun hd => by
      have h1d : p ∣ 1 := hp_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right hd 2)
      exact hp.not_dvd_one h1d
    have hpn_ne : p ≠ n := fun h => hpn (h ▸ dvd_refl n)
    have hpe_bound : convOne f (p ^ e) ≤ (rootConv n (p ^ e) : ℤ) := by
      rw [convOne_prime_pow h1 hmul hp e]
      rcases hrange p with hfp | hfp | hfp
      · rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hsum_eq : ∑ j ∈ Finset.range (e + 1), (f p) ^ j = 1 := by
            rw [hfp, show e + 1 = 2 * k + 1 by omega, sum_neg_one_pow_even]
          have hrc_ge1 : 1 ≤ rootConv n (p ^ e) := by
            unfold rootConv
            have hmem : p ^ k ∈ (p ^ e).divisors.filter (fun g => g ^ 2 ∣ p ^ e) := by
              rw [Finset.mem_filter, Nat.mem_divisors]
              refine ⟨⟨Nat.pow_dvd_pow p (by omega), ne_of_gt hpe_pos⟩, ?_⟩
              rw [← pow_mul, show k * 2 = e by omega]
            have h1' : rootCount n (p ^ e / (p ^ k) ^ 2) = 1 := by
              rw [← pow_mul, show k * 2 = e by omega, Nat.div_self hpe_pos, rootCount_one]
            calc
              1 = rootCount n (p ^ e / (p ^ k) ^ 2) := h1'.symm
              _ ≤ ∑ g ∈ (p ^ e).divisors.filter (fun g => g ^ 2 ∣ p ^ e), rootCount n (p ^ e / g ^ 2) :=
                Finset.single_le_sum (f := fun g => rootCount n (p ^ e / g ^ 2)) (fun _ _ => Nat.zero_le _) hmem
          rw [hsum_eq]; exact_mod_cast hrc_ge1
        · have hsum0 : ∑ j ∈ Finset.range (e + 1), (f p) ^ j = 0 := by
            rw [hfp, show e + 1 = 2 * k + 2 by omega, sum_neg_one_pow_odd]
          rw [hsum0]; exact Nat.cast_nonneg _
      · exact absurd hfp (hnz p hp hp2 hpn_ne)
      · rw [hfp]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hr_exist := hroot p hp hp2 hpn_ne hfp
        have hrc_ge : e + 1 ≤ rootConv n (p ^ e) := by
          unfold rootConv
          let S := (Finset.range (e / 2 + 1)).image (fun j => p ^ j)
          have hS_sub : S ⊆ (p ^ e).divisors.filter (fun g => g ^ 2 ∣ p ^ e) := by
            intro g hg
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
            have hj_le : j ≤ e / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [Finset.mem_filter, Nat.mem_divisors]
            refine ⟨⟨Nat.pow_dvd_pow p (by omega), ne_of_gt hpe_pos⟩, ?_⟩
            rw [← pow_mul]; exact Nat.pow_dvd_pow p (by omega)
          have hinj : Function.Injective (fun j => p ^ j) := Nat.pow_right_injective hp.two_le
          have hsum_img : ∑ g ∈ S, rootCount n (p ^ e / g ^ 2) =
              ∑ j ∈ Finset.range (e / 2 + 1), rootCount n (p ^ (e - 2 * j)) := by
            rw [Finset.sum_image (fun a _ b _ h => hinj h)]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj_le : j ≤ e / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [← pow_mul, mul_comm j 2, Nat.pow_div (by omega) hp_pos]
          have hge_terms : e + 1 ≤ ∑ j ∈ Finset.range (e / 2 + 1), rootCount n (p ^ (e - 2 * j)) := by
            rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
            · have hk2 : e / 2 = k := by omega
              rw [hk2, Finset.sum_range_succ]
              have hlast : rootCount n (p ^ (e - 2 * k)) = 1 := by
                rw [show e - 2 * k = 0 by omega, pow_zero, rootCount_one]
              have hprev : 2 * k ≤ ∑ j ∈ Finset.range k, rootCount n (p ^ (e - 2 * j)) := by
                calc
                  2 * k = ∑ _j ∈ Finset.range k, 2 := by simp [mul_comm]
                  _ ≤ ∑ j ∈ Finset.range k, rootCount n (p ^ (e - 2 * j)) := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hjlt : j < k := Finset.mem_range.mp hj
                    exact two_le_rootCount_prime_pow hp hp2 hpn hr_exist (by omega)
              omega
            · have hk2 : e / 2 = k := by omega
              rw [hk2]
              calc
                e + 1 = 2 * (k + 1) := by omega
                _ = ∑ _j ∈ Finset.range (k + 1), 2 := by simp [mul_comm]
                _ ≤ ∑ j ∈ Finset.range (k + 1), rootCount n (p ^ (e - 2 * j)) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                  exact two_le_rootCount_prime_pow hp hp2 hpn hr_exist (by omega)
          calc
            e + 1 ≤ ∑ g ∈ S, rootCount n (p ^ e / g ^ 2) := hsum_img ▸ hge_terms
            _ ≤ rootConv n (p ^ e) := Finset.sum_le_sum_of_subset hS_sub
        exact_mod_cast hrc_ge
    have hpe_nn : 0 ≤ convOne f (p ^ e) := convOne_nonneg h1 hmul hrange (p ^ e)
    have hr_nn : 0 ≤ convOne f r := convOne_nonneg h1 hmul hrange r
    have hr_bound : convOne f r ≤ (rootConv n r : ℤ) := ih r hr_lt hr_pos hcop_r
    rw [hm_eq, convOne_mul_coprime hmul hcop_pr]
    calc
      convOne f (p ^ e) * convOne f r
          ≤ (rootConv n (p ^ e) : ℤ) * (rootConv n r : ℤ) :=
            mul_le_mul hpe_bound hr_bound hr_nn (Nat.cast_nonneg _)
      _ = ((rootConv n (p ^ e) * rootConv n r : ℕ) : ℤ) := by push_cast; rfl
      _ ≤ (rootConv n (p ^ e * r) : ℤ) := by
            exact_mod_cast rootConv_mul_ge hpe_pos hr_pos hcop_pr

/- ### 3. SL2(Z) reduction of indefinite binary quadratic forms of discriminant 8n -/

lemma qform_shift (A B C k : ℤ) :
    QFormEquiv A B C A (B + k * A) (C + 2 * k * B + k ^ 2 * A) :=
  ⟨1, k, 0, 1, by ring, by ring, by ring, by ring⟩

lemma qform_swap (A B C : ℤ) : QFormEquiv A B C C (-B) A :=
  ⟨0, -1, 1, 0, by ring, by ring, by ring, by ring⟩

private lemma exists_balanced_shift (A B : ℤ) (hA : A ≠ 0) :
    ∃ k : ℤ, 2 * |B + k * A| ≤ |A| := by
  let a : ℤ := |A|
  have ha : 0 < a := abs_pos.mpr hA
  let r : ℤ := B % a
  have hr0 : 0 ≤ r := Int.emod_nonneg B (ne_of_gt ha)
  have hra : r < a := Int.emod_lt_of_pos B ha
  let q : ℤ := B / a
  have hdiv : a * q + r = B := Int.mul_ediv_add_emod B a
  by_cases hhalf : 2 * r ≤ a
  · refine ⟨if 0 ≤ A then -q else q, ?_⟩
    by_cases hpos : 0 ≤ A
    · rw [if_pos hpos]
      have ha_eq : a = A := abs_of_nonneg hpos
      rw [ha_eq] at hdiv
      have hval : B + (-q) * A = r := by linarith
      rw [hval, abs_of_nonneg hr0]; exact hhalf
    · rw [if_neg hpos]
      have ha_eq : a = -A := abs_of_neg (lt_of_not_ge hpos)
      rw [ha_eq] at hdiv
      have hval : B + q * A = r := by linarith
      rw [hval, abs_of_nonneg hr0]; exact hhalf
  · refine ⟨if 0 ≤ A then -(q + 1) else q + 1, ?_⟩
    by_cases hpos : 0 ≤ A
    · rw [if_pos hpos]
      have ha_eq : a = A := abs_of_nonneg hpos
      rw [ha_eq] at hdiv
      have hval : B + (-(q + 1)) * A = r - a := by linarith
      rw [hval, abs_of_neg (by linarith)]; linarith
    · rw [if_neg hpos]
      have ha_eq : a = -A := abs_of_neg (lt_of_not_ge hpos)
      rw [ha_eq] at hdiv
      have hval : B + (q + 1) * A = r - a := by linarith
      rw [hval, abs_of_neg (by linarith)]; linarith

lemma sl2_reduce_to_small {n : ℕ} (hn_odd : n % 2 = 1) (A B C : ℤ)
    (hA : A ≠ 0) (hdisc : B ^ 2 - A * C = 2 * n) :
    ∃ A' B' C' : ℤ, QFormEquiv A B C A' B' C' ∧
      0 < A'.natAbs ∧ A'.natAbs ^ 2 ≤ 2 * n := by
  induction hN : A.natAbs using Nat.strong_induction_on generalizing A B C with
  | h N ih =>
    have hN_pos : 0 < N := by rw [← hN]; exact Int.natAbs_pos.mpr hA
    by_cases hle : N ^ 2 ≤ 2 * n
    · exact ⟨A, B, C, QFormEquiv.refl _ _ _, hN ▸ hN_pos, hN ▸ hle⟩
    · obtain ⟨k, hk⟩ := exists_balanced_shift A B hA
      let B1 : ℤ := B + k * A
      let C1 : ℤ := C + 2 * k * B + k ^ 2 * A
      have hstep1 : QFormEquiv A B C A B1 C1 := qform_shift A B C k
      have hdisc1 : B1 ^ 2 - A * C1 = 2 * n := by rw [hstep1.disc, hdisc]
      have hC1_ne0 : C1 ≠ 0 := by
        intro h0
        have hsq : B1 ^ 2 = 2 * (n : ℤ) := by rw [h0, mul_zero, sub_zero] at hdisc1; exact hdisc1
        have h2b : (2 : ℤ) ∣ B1 ^ 2 := ⟨n, hsq⟩
        have h2b' : (2 : ℤ) ∣ B1 := Int.prime_two.dvd_of_dvd_pow h2b
        obtain ⟨b', hb'⟩ := h2b'
        have h4 : (4 : ℤ) ∣ 2 * (n : ℤ) := ⟨b' ^ 2, by rw [← hsq, hb']; ring⟩
        obtain ⟨m, hm⟩ := h4
        have h2n : (2 : ℤ) ∣ (n : ℤ) := ⟨m, by linarith⟩
        have : (n : ℤ) % 2 = 0 := Int.emod_eq_zero_of_dvd h2n
        omega
      have hC1_lt : C1.natAbs < N := by
        have hA2 : (2 * n : ℤ) < A ^ 2 := by
          have : 2 * n < A.natAbs ^ 2 := by rw [hN]; omega
          zify at this
          simpa [sq_abs] using this
        have h4B1 : 4 * B1 ^ 2 ≤ A ^ 2 := by
          have := mul_self_le_mul_self (by positivity) hk
          nlinarith [sq_abs B1, sq_abs A]
        have hAC1_abs : |A * C1| < A ^ 2 := by
          have heq : A * C1 = B1 ^ 2 - 2 * n := by linarith
          rw [heq, abs_lt]
          constructor <;> nlinarith
        rw [abs_mul] at hAC1_abs
        have hA_pos : 0 < |A| := abs_pos.mpr hA
        have hC_abs_lt : |C1| < |A| := by nlinarith [sq_abs A]
        rw [← hN]
        exact Int.ofNat_lt.mp (by simpa using hC_abs_lt)
      have hstep2 : QFormEquiv A B1 C1 C1 (-B1) A := qform_swap A B1 C1
      have hdisc2 : (-B1) ^ 2 - C1 * A = 2 * n := by linarith
      obtain ⟨A', B', C', hrec, hpos', hle'⟩ := ih C1.natAbs hC1_lt C1 (-B1) A hC1_ne0 hdisc2 rfl
      exact ⟨A', B', C', (hstep1.trans hstep2).trans hrec, hpos', hle'⟩
end Part3B

namespace Part3C
private lemma mvt_step {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt F (f t) t)
    (hanti : AntitoneOn f (Set.Icc a b)) :
    (b - a) * f b ≤ F b - F a := by
  have hcont : ContinuousOn F (Set.Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (Set.Ioo a b) := fun t ht =>
    (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F hab hcont hdiff
  have hfc : deriv F c = f c := (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
  rw [hfc] at hslope
  have hle : f b ≤ f c := hanti ⟨le_of_lt hc.1, le_of_lt hc.2⟩ ⟨le_of_lt hab, le_refl b⟩ (le_of_lt hc.2)
  have hpos : 0 < b - a := sub_pos.mpr hab
  have heq : (b - a) * f c = F b - F a := by
    rw [hslope]; field_simp [ne_of_gt hpos]
  nlinarith

private lemma mono_of_deriv_nonneg {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt F (f t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    F a ≤ F b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · have hcont : ContinuousOn F (Set.Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ F (Set.Ioo a b) := fun t ht =>
      (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F hlt hcont hdiff
    have hfc : deriv F c = f c := (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
    rw [hfc] at hslope
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hfnn : 0 ≤ f c := hnn c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have heq : F b - F a = (b - a) * f c := by rw [hslope]; field_simp [ne_of_gt hpos]
    nlinarith

private lemma sum_antitone_le_antideriv {F f : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Icc 0 M, HasDerivAt F (f t) t)
    (hanti : AntitoneOn f (Set.Icc 0 M))
    (hnn : ∀ t ∈ Set.Icc 0 M, 0 ≤ f t) (K : ℕ) (hK : (K : ℝ) ≤ M) :
    ∑ k ∈ Finset.range (K + 1), f (k : ℝ) ≤ f 0 + (F M - F 0) := by
  have htel : ∑ k ∈ Finset.range K, f ((k + 1 : ℕ) : ℝ) ≤ F (K : ℝ) - F 0 := by
    have hstep : ∀ k ∈ Finset.range K, f ((k + 1 : ℕ) : ℝ) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hsub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc 0 M := fun t ht => by
        refine ⟨le_trans (Nat.cast_nonneg k) ht.1, le_trans ht.2 ?_⟩
        have : (k + 1 : ℕ) ≤ K := hk_lt
        exact le_trans (by exact_mod_cast this) hK
      have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hm := mvt_step hlt (fun t ht => hderiv t (hsub ht)) (hanti.mono hsub)
      have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hdiff1, one_mul] at hm
      exact hm
    calc
      ∑ k ∈ Finset.range K, f ((k + 1 : ℕ) : ℝ)
          ≤ ∑ k ∈ Finset.range K, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) := Finset.sum_le_sum hstep
      _ = F (K : ℝ) - F 0 := by
        simpa using Finset.sum_range_sub (fun k : ℕ => F (k : ℝ)) K
  have hFM : F (K : ℝ) ≤ F M := by
    have hsub : Set.Icc (K : ℝ) M ⊆ Set.Icc 0 M := fun t ht => ⟨le_trans (Nat.cast_nonneg K) ht.1, ht.2⟩
    exact mono_of_deriv_nonneg hK (fun t ht => hderiv t (hsub ht)) (fun t ht => hnn t (hsub ht))
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero]
  linarith

private lemma sum_odd_antitone_le_antideriv {F f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Icc 0 M, HasDerivAt F (f t) t)
    (hanti : AntitoneOn f (Set.Icc 0 M))
    (hnn : ∀ t ∈ Set.Icc 0 M, 0 ≤ f t) (K : ℕ) (hK : ∀ k < K, (2 * k + 1 : ℝ) ≤ M) :
    ∑ k ∈ Finset.range K, f ((2 * k + 1 : ℕ) : ℝ) ≤ f 0 + (F M - F 0) / 2 := by
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hF0M : F 0 ≤ F M := mono_of_deriv_nonneg hM hderiv hnn
    have hf0 : 0 ≤ f 0 := hnn 0 ⟨le_refl 0, hM⟩
    linarith
  | succ K =>
    rw [Finset.sum_range_succ']
    simp only [mul_zero, zero_add, Nat.cast_one]
    have h1_le_M : (1 : ℝ) ≤ M := by simpa using hK 0 (Nat.succ_pos K)
    have hf1 : f 1 ≤ f 0 := hanti ⟨le_refl 0, hM⟩ ⟨by norm_num, h1_le_M⟩ (by norm_num)
    have htel : 2 * ∑ k ∈ Finset.range K, f ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤
        F ((2 * K + 1 : ℕ) : ℝ) - F 1 := by
      rw [Finset.mul_sum]
      have hstep : ∀ k ∈ Finset.range K,
          2 * f ((2 * (k + 1) + 1 : ℕ) : ℝ) ≤
            F ((2 * (k + 1) + 1 : ℕ) : ℝ) - F ((2 * k + 1 : ℕ) : ℝ) := by
        intro k hk
        have hk_lt : k < K := Finset.mem_range.mp hk
        have hhi : (2 * (k + 1) + 1 : ℝ) ≤ M := by
          have := hK (k + 1) (Nat.succ_lt_succ hk_lt)
          push_cast at this ⊢; linarith
        have hsub : Set.Icc ((2 * k + 1 : ℕ) : ℝ) ((2 * (k + 1) + 1 : ℕ) : ℝ) ⊆ Set.Icc 0 M := fun t ht => by
          refine ⟨le_trans (Nat.cast_nonneg _) ht.1, le_trans ht.2 ?_⟩
          push_cast; linarith
        have hlt : ((2 * k + 1 : ℕ) : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hm := mvt_step hlt (fun t ht => hderiv t (hsub ht)) (hanti.mono hsub)
        have hdiff2 : ((2 * (k + 1) + 1 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 2 := by push_cast; ring
        rw [hdiff2] at hm
        exact hm
      calc
        ∑ k ∈ Finset.range K, 2 * f ((2 * (k + 1) + 1 : ℕ) : ℝ)
            ≤ ∑ k ∈ Finset.range K, (F ((2 * (k + 1) + 1 : ℕ) : ℝ) - F ((2 * k + 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hstep
        _ = F ((2 * K + 1 : ℕ) : ℝ) - F 1 := by
          simpa using Finset.sum_range_sub (fun k : ℕ => F ((2 * k + 1 : ℕ) : ℝ)) K
    have hF01 : F 0 ≤ F 1 := by
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 M := fun t ht => ⟨ht.1, le_trans ht.2 h1_le_M⟩
      exact mono_of_deriv_nonneg (by norm_num) (fun t ht => hderiv t (hsub ht)) (fun t ht => hnn t (hsub ht))
    have hFKM : F ((2 * K + 1 : ℕ) : ℝ) ≤ F M := by
      have hhi : ((2 * K + 1 : ℕ) : ℝ) ≤ M := by
        have := hK K (Nat.lt_succ_self K); push_cast at this ⊢; linarith
      have hsub : Set.Icc ((2 * K + 1 : ℕ) : ℝ) M ⊆ Set.Icc 0 M := fun t ht =>
        ⟨le_trans (Nat.cast_nonneg _) ht.1, ht.2⟩
      exact mono_of_deriv_nonneg hhi (fun t ht => hderiv t (hsub ht)) (fun t ht => hnn t (hsub ht))
    linarith

/- Count of integers (and odd integers) in a real half-open interval (a, b]. -/

private lemma card_int_Ioc_le (a b : ℝ) (hab : a ≤ b) :
    ∀ S : Finset ℤ, (∀ x ∈ S, a < (x : ℝ) ∧ (x : ℝ) ≤ b) →
      (S.card : ℝ) ≤ (b - a) + 1 := by
  intro S hS
  let lo : ℤ := ⌊a⌋ + 1
  let hi : ℤ := ⌊b⌋
  have hsub : S ⊆ Finset.Icc lo hi := by
    intro x hx
    obtain ⟨h1, h2⟩ := hS x hx
    rw [Finset.mem_Icc]
    refine ⟨?_, Int.le_floor.mpr h2⟩
    have : ⌊a⌋ < x := Int.floor_lt.mpr h1
    omega
  have hcard : S.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have h1 : (S.card : ℝ) ≤ ((hi + 1 - lo).toNat : ℝ) := by exact_mod_cast hcard
  by_cases hle : hi + 1 - lo ≤ 0
  · have : (hi + 1 - lo).toNat = 0 := Int.toNat_of_nonpos hle
    rw [this] at h1; push_cast at h1; linarith
  · have hpos : 0 ≤ hi + 1 - lo := by omega
    have hto : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      have : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hpos
      exact_mod_cast this
    rw [hto] at h1
    have hhi : (hi : ℝ) ≤ b := Int.floor_le b
    have hlo : a < (lo : ℝ) := by dsimp [lo]; push_cast; exact Int.lt_floor_add_one a
    linarith

private lemma card_odd_int_Ioc_le (a b : ℝ) (hab : a ≤ b) :
    ∀ S : Finset ℤ, (∀ x ∈ S, a < (x : ℝ) ∧ (x : ℝ) ≤ b ∧ x % 2 ≠ 0) →
      (S.card : ℝ) ≤ (b - a) / 2 + 1 := by
  intro S hS
  -- Map odd integer x to (x - 1) / 2 ∈ ((a - 1)/2, (b - 1)/2]
  let T : Finset ℤ := S.image (fun x => (x - 1) / 2)
  have hinj : Set.InjOn (fun x : ℤ => (x - 1) / 2) (S : Set ℤ) := by
    intro x hx y hy hxy
    have hxodd := (hS x hx).2.2
    have hyodd := (hS y hy).2.2
    have hxm : x % 2 = 1 := by omega
    have hym : y % 2 = 1 := by omega
    have hx1 : 2 * ((x - 1) / 2) = x - 1 := by omega
    have hy1 : 2 * ((y - 1) / 2) = y - 1 := by omega
    linarith
  have hcard : S.card = T.card := (Finset.card_image_of_injOn hinj).symm
  rw [hcard]
  have hT : ∀ z ∈ T, (a - 1) / 2 < (z : ℝ) ∧ (z : ℝ) ≤ (b - 1) / 2 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, h2, hodd⟩ := hS x hx
    have hxm : x % 2 = 1 := by omega
    have hdiv : 2 * ((x - 1) / 2) = x - 1 := by omega
    have hdiv_r : 2 * (((x - 1) / 2 : ℤ) : ℝ) = (x : ℝ) - 1 := by exact_mod_cast hdiv
    constructor <;> linarith
  have hbound := card_int_Ioc_le ((a - 1) / 2) ((b - 1) / 2) (by linarith) T hT
  linarith

/- Exact 1D antiderivative calculation for the hyperbolic sector. -/

private lemma sector_antideriv_prop {A B ε Y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 1 < ε) (hY : 0 < Y) :
    let α : ℝ := ((ε ^ 2 + 1) / (ε ^ 2 - 1)) * Real.sqrt (B / A)
    let M : ℝ := ((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Y / B)
    let f : ℝ → ℝ := fun v => Real.sqrt ((Y + B * v ^ 2) / A) - α * v
    let F : ℝ → ℝ := fun v =>
      (1 / Real.sqrt A) * ((v / 2) * Real.sqrt (Y + B * v ^ 2) +
        (Y / (2 * Real.sqrt B)) * Real.log (v * Real.sqrt B + Real.sqrt (Y + B * v ^ 2))) -
      (α / 2) * v ^ 2
    0 < M ∧
    (∀ t ∈ Set.Icc 0 M, HasDerivAt F (f t) t) ∧
    AntitoneOn f (Set.Icc 0 M) ∧
    (∀ t ∈ Set.Icc 0 M, 0 ≤ f t) ∧
    F M - F 0 = Y * Real.log ε / (2 * Real.sqrt (A * B)) := by
  intro α M f F
  have hε2 : 0 < ε ^ 2 - 1 := by nlinarith
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hM_pos : 0 < M := by
    dsimp [M]; positivity
  have hpos_rad : ∀ t : ℝ, 0 < Y + B * t ^ 2 := fun t => by positivity
  have hpos_arg : ∀ t : ℝ, 0 ≤ t → 0 < t * Real.sqrt B + Real.sqrt (Y + B * t ^ 2) := fun t ht => by
    have : 0 < Real.sqrt (Y + B * t ^ 2) := Real.sqrt_pos.mpr (hpos_rad t)
    positivity
  have hderiv : ∀ t ∈ Set.Icc 0 M, HasDerivAt F (f t) t := by
    intro t ht
    have hrad : 0 < Y + B * t ^ 2 := hpos_rad t
    have hsrad : 0 < Real.sqrt (Y + B * t ^ 2) := Real.sqrt_pos.mpr hrad
    have harg : 0 < t * Real.sqrt B + Real.sqrt (Y + B * t ^ 2) := hpos_arg t ht.1
    have hd_inner : HasDerivAt (fun v => Y + B * v ^ 2) (2 * B * t) t := by
      have h1 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun v : ℝ => Y + B * v ^ 2) (0 + B * (2 * t)) t :=
        (hasDerivAt_const t Y).add (h1.const_mul B)
      exact h2.congr_deriv (by ring)
    have hd_sqrt : HasDerivAt (fun v => Real.sqrt (Y + B * v ^ 2))
        (B * t / Real.sqrt (Y + B * t ^ 2)) t := by
      have h := hd_inner.sqrt (ne_of_gt hrad)
      exact h.congr_deriv (by field_simp [ne_of_gt hsrad])
    have hd_term1 : HasDerivAt (fun v => (v / 2) * Real.sqrt (Y + B * v ^ 2))
        ((1 / 2) * Real.sqrt (Y + B * t ^ 2) + (t / 2) * (B * t / Real.sqrt (Y + B * t ^ 2))) t := by
      have h1 : HasDerivAt (fun v : ℝ => v / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      exact h1.mul hd_sqrt
    have hd_arg : HasDerivAt (fun v => v * Real.sqrt B + Real.sqrt (Y + B * v ^ 2))
        (Real.sqrt B + B * t / Real.sqrt (Y + B * t ^ 2)) t := by
      have h1 : HasDerivAt (fun v : ℝ => v * Real.sqrt B) (Real.sqrt B) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sqrt B)
      exact h1.add hd_sqrt
    have hd_log : HasDerivAt (fun v => Real.log (v * Real.sqrt B + Real.sqrt (Y + B * v ^ 2)))
        ((Real.sqrt B + B * t / Real.sqrt (Y + B * t ^ 2)) /
          (t * Real.sqrt B + Real.sqrt (Y + B * t ^ 2))) t :=
      hd_arg.log (ne_of_gt harg)
    have hd_term2 : HasDerivAt (fun v => (Y / (2 * Real.sqrt B)) *
        Real.log (v * Real.sqrt B + Real.sqrt (Y + B * v ^ 2)))
        ((Y / (2 * Real.sqrt B)) * ((Real.sqrt B + B * t / Real.sqrt (Y + B * t ^ 2)) /
          (t * Real.sqrt B + Real.sqrt (Y + B * t ^ 2)))) t :=
      hd_log.const_mul _
    have hd_quad : HasDerivAt (fun v => (α / 2) * v ^ 2) (α * t) t := by
      have h1 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (h1.const_mul (α / 2)).congr_deriv (by ring)
    have hd_all := ((hd_term1.add hd_term2).const_mul (1 / Real.sqrt A)).sub hd_quad
    refine hd_all.congr_deriv ?_
    dsimp [f]
    rw [Real.sqrt_div (le_of_lt hrad)]
    have hB_sq : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB)
    have hrad_sq : Real.sqrt (Y + B * t ^ 2) ^ 2 = Y + B * t ^ 2 := Real.sq_sqrt (le_of_lt hrad)
    field_simp [ne_of_gt hsA, ne_of_gt hsB, ne_of_gt hsrad, ne_of_gt harg]
    linear_combination -Real.sqrt B * (t * Real.sqrt B + Real.sqrt (Y + B * t ^ 2)) * hrad_sq - Y * t * hB_sq
  have hanti : AntitoneOn f (Set.Icc 0 M) := by
    intro x hx y hy hxy
    -- Direct algebraic proof that f is antitone: √(Y+By^2) - √(Y+Bx^2) ≤ √B*(y - x) ≤ α*√A*(y - x)
    dsimp [f]
    rw [Real.sqrt_div (le_of_lt (hpos_rad x)), Real.sqrt_div (le_of_lt (hpos_rad y))]
    have hdiff_sqrt : Real.sqrt (Y + B * y ^ 2) - Real.sqrt (Y + B * x ^ 2) ≤ Real.sqrt B * (y - x) := by
      have hsx : 0 < Real.sqrt (Y + B * x ^ 2) := Real.sqrt_pos.mpr (hpos_rad x)
      have hsy : 0 < Real.sqrt (Y + B * y ^ 2) := Real.sqrt_pos.mpr (hpos_rad y)
      have hsum_pos : 0 < Real.sqrt (Y + B * y ^ 2) + Real.sqrt (Y + B * x ^ 2) := by linarith
      have hprod : (Real.sqrt (Y + B * y ^ 2) - Real.sqrt (Y + B * x ^ 2)) *
          (Real.sqrt (Y + B * y ^ 2) + Real.sqrt (Y + B * x ^ 2)) = B * (y - x) * (y + x) := by
        have h1 := Real.sq_sqrt (le_of_lt (hpos_rad y))
        have h2 := Real.sq_sqrt (le_of_lt (hpos_rad x))
        nlinarith
      have hlb : Real.sqrt B * (y + x) ≤ Real.sqrt (Y + B * y ^ 2) + Real.sqrt (Y + B * x ^ 2) := by
        have h1 : Real.sqrt B * y ≤ Real.sqrt (Y + B * y ^ 2) := by
          calc
            Real.sqrt B * y = Real.sqrt (B * y ^ 2) := by
              rw [Real.sqrt_mul (le_of_lt hB), Real.sqrt_sq hy.1]
            _ ≤ Real.sqrt (Y + B * y ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have h2 : Real.sqrt B * x ≤ Real.sqrt (Y + B * x ^ 2) := by
          calc
            Real.sqrt B * x = Real.sqrt (B * x ^ 2) := by
              rw [Real.sqrt_mul (le_of_lt hB), Real.sqrt_sq hx.1]
            _ ≤ Real.sqrt (Y + B * x ^ 2) := Real.sqrt_le_sqrt (by linarith)
        linarith
      have hBsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt (le_of_lt hB)
      have h1 : Real.sqrt B * (y - x) * (Real.sqrt B * (y + x)) = B * (y - x) * (y + x) := by
        linear_combination (y - x) * (y + x) * hBsq
      have h2 : Real.sqrt B * (y - x) * (Real.sqrt B * (y + x)) ≤
          Real.sqrt B * (y - x) * (Real.sqrt (Y + B * y ^ 2) + Real.sqrt (Y + B * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hlb (mul_nonneg (le_of_lt hsB) (sub_nonneg.mpr hxy))
      nlinarith
    have hα_ge : Real.sqrt B / Real.sqrt A ≤ α := by
      dsimp [α]
      rw [Real.sqrt_div (le_of_lt hB)]
      have hfrac : 1 ≤ (ε ^ 2 + 1) / (ε ^ 2 - 1) := by
        rw [one_le_div hε2]; linarith
      have hq : 0 ≤ Real.sqrt B / Real.sqrt A := by positivity
      nlinarith
    have hdiv_le : (Real.sqrt (Y + B * y ^ 2) - Real.sqrt (Y + B * x ^ 2)) / Real.sqrt A ≤
        (Real.sqrt B / Real.sqrt A) * (y - x) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hdiff_sqrt (le_of_lt hsA)
    have : (Real.sqrt B / Real.sqrt A) * (y - x) ≤ α * (y - x) :=
      mul_le_mul_of_nonneg_right hα_ge (sub_nonneg.mpr hxy)
    linarith [sub_div (Real.sqrt (Y + B * y ^ 2)) (Real.sqrt (Y + B * x ^ 2)) (Real.sqrt A)]
  have hM_rad : Real.sqrt (Y + B * M ^ 2) = ((ε ^ 2 + 1) / (2 * ε)) * Real.sqrt Y := by
    have hsq : Y + B * M ^ 2 = (((ε ^ 2 + 1) / (2 * ε)) * Real.sqrt Y) ^ 2 := by
      dsimp [M]
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (le_of_lt hY)]
      field_simp [ne_of_gt hB, ne_of_gt (lt_trans zero_lt_one hε)]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hfM : f M = 0 := by
    dsimp [f, α, M]
    rw [Real.sqrt_div (le_of_lt (hpos_rad _))]
    have h1 : Real.sqrt (Y + B * (((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Y / B)) ^ 2) =
        ((ε ^ 2 + 1) / (2 * ε)) * Real.sqrt Y := hM_rad
    rw [h1, Real.sqrt_div (le_of_lt hB), Real.sqrt_div (le_of_lt hY)]
    field_simp [ne_of_gt hsA, ne_of_gt hsB, ne_of_gt hε2, ne_of_gt (lt_trans zero_lt_one hε)]
    ring
  have hnn : ∀ t ∈ Set.Icc 0 M, 0 ≤ f t := fun t ht => by
    rw [← hfM]
    exact hanti ht ⟨le_of_lt hM_pos, le_refl M⟩ ht.2
  have hFM0 : F M - F 0 = Y * Real.log ε / (2 * Real.sqrt (A * B)) := by
    dsimp [F]
    have hargM : M * Real.sqrt B + Real.sqrt (Y + B * M ^ 2) = ε * Real.sqrt Y := by
      rw [hM_rad]
      dsimp [M]
      rw [Real.sqrt_div (le_of_lt hY)]
      field_simp [ne_of_gt hsB, ne_of_gt (lt_trans zero_lt_one hε)]
      ring
    have harg0 : (0 : ℝ) * Real.sqrt B + Real.sqrt (Y + B * (0 : ℝ) ^ 2) = Real.sqrt Y := by
      simp
    have hlog_diff : Real.log (ε * Real.sqrt Y) - Real.log (Real.sqrt Y) = Real.log ε := by
      rw [Real.log_mul (ne_of_gt (lt_trans zero_lt_one hε)) (ne_of_gt hsY)]
      ring
    rw [hargM, harg0, hM_rad]
    have hcancel : (1 / Real.sqrt A) * (M / 2 * (((ε ^ 2 + 1) / (2 * ε)) * Real.sqrt Y)) -
        α / 2 * M ^ 2 = 0 := by
      dsimp [α, M]
      rw [Real.sqrt_div (le_of_lt hB), Real.sqrt_div (le_of_lt hY)]
      field_simp [ne_of_gt hsA, ne_of_gt hsB, ne_of_gt hε2, ne_of_gt (lt_trans zero_lt_one hε)]
      ring
    have hAB : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul (le_of_lt hA) B
    rw [hAB]
    have hdiff_eq : (1 / Real.sqrt A * (M / 2 * ((ε ^ 2 + 1) / (2 * ε) * Real.sqrt Y) +
        Y / (2 * Real.sqrt B) * Real.log (ε * Real.sqrt Y)) - α / 2 * M ^ 2) -
        (1 / Real.sqrt A * (0 / 2 * Real.sqrt (Y + B * 0 ^ 2) +
        Y / (2 * Real.sqrt B) * Real.log (Real.sqrt Y)) - α / 2 * 0 ^ 2) =
        ((1 / Real.sqrt A) * (M / 2 * (((ε ^ 2 + 1) / (2 * ε)) * Real.sqrt Y)) - α / 2 * M ^ 2) +
        (Y / (2 * (Real.sqrt A * Real.sqrt B))) * (Real.log (ε * Real.sqrt Y) - Real.log (Real.sqrt Y)) := by
      ring
    rw [hdiff_eq, hcancel, zero_add, hlog_diff]
    ring
  exact ⟨hM_pos, hderiv, hanti, hnn, hFM0⟩

/- Unified lattice-point count in a hyperbolic sector (both x-odd and y-odd parity). -/

private lemma sector_coords_bounds {A B ε Y : ℝ} {x y : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hε : 1 < ε) (hY : 0 < Y)
    (hnorm_pos : 0 < A * (x : ℝ) ^ 2 - B * (y : ℝ) ^ 2)
    (hnorm_le : A * (x : ℝ) ^ 2 - B * (y : ℝ) ^ 2 ≤ Y)
    (hsum_pos : 0 < Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ))
    (hlo : Real.sqrt (A * (x : ℝ) ^ 2 - B * (y : ℝ) ^ 2) ≤ Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ))
    (hhi : Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ) < ε * Real.sqrt (A * (x : ℝ) ^ 2 - B * (y : ℝ) ^ 2)) :
    let α : ℝ := ((ε ^ 2 + 1) / (ε ^ 2 - 1)) * Real.sqrt (B / A)
    let M : ℝ := ((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Y / B)
    0 ≤ y ∧ (y : ℝ) ≤ M ∧ α * (y : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ Real.sqrt ((Y + B * (y : ℝ) ^ 2) / A) := by
  intro α M
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hε2 : 0 < ε ^ 2 - 1 := by nlinarith
  have hprod : (Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ)) *
      (Real.sqrt A * (x : ℝ) - Real.sqrt B * (y : ℝ)) = A * (x : ℝ) ^ 2 - B * (y : ℝ) ^ 2 := by
    have h1 := Real.sq_sqrt (le_of_lt hA)
    have h2 := Real.sq_sqrt (le_of_lt hB)
    nlinarith
  have hdiff_pos : 0 < Real.sqrt A * (x : ℝ) - Real.sqrt B * (y : ℝ) := by nlinarith
  have hlo_sq : A * (x : ℝ) ^ 2 - B * (y : ℝ) ^ 2 ≤ (Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ)) ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hlo
    rwa [Real.mul_self_sqrt (le_of_lt hnorm_pos), ← sq] at this
  have hhi_sq : (Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ)) ^ 2 <
      ε ^ 2 * (A * (x : ℝ) ^ 2 - B * (y : ℝ) ^ 2) := by
    have h1 := mul_self_lt_mul_self (le_of_lt hsum_pos) hhi
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (le_of_lt hnorm_pos), ← sq, ← sq] at h1
    exact h1
  have hle_diff : Real.sqrt A * (x : ℝ) - Real.sqrt B * (y : ℝ) ≤ Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ) := by
    nlinarith [hprod, hlo_sq, hsum_pos]
  have hy_nn_r : 0 ≤ (y : ℝ) := by nlinarith [hsB, hle_diff]
  have hy_nn : 0 ≤ y := by exact_mod_cast hy_nn_r
  have hlin : (ε ^ 2 + 1) * (Real.sqrt B * (y : ℝ)) < (ε ^ 2 - 1) * (Real.sqrt A * (x : ℝ)) := by
    have : Real.sqrt A * (x : ℝ) + Real.sqrt B * (y : ℝ) <
        ε ^ 2 * (Real.sqrt A * (x : ℝ) - Real.sqrt B * (y : ℝ)) := by nlinarith
    linarith
  have hαy_lt_x : α * (y : ℝ) < (x : ℝ) := by
    dsimp [α]
    rw [Real.sqrt_div (le_of_lt hB)]
    have hdiv : ((ε ^ 2 + 1) / (ε ^ 2 - 1)) * (Real.sqrt B / Real.sqrt A) * (y : ℝ) =
        ((ε ^ 2 + 1) * (Real.sqrt B * (y : ℝ))) / ((ε ^ 2 - 1) * Real.sqrt A) := by
      field_simp [ne_of_gt hε2, ne_of_gt hsA]
    rw [hdiv, div_lt_iff₀ (by positivity)]
    linarith
  have hx_le : (x : ℝ) ≤ Real.sqrt ((Y + B * (y : ℝ) ^ 2) / A) := by
    have hx_pos : 0 < (x : ℝ) := by nlinarith
    have hx2 : (x : ℝ) ^ 2 ≤ (Y + B * (y : ℝ) ^ 2) / A := by
      rw [le_div_iff₀ hA]; linarith
    rw [← Real.sqrt_sq (le_of_lt hx_pos)]
    exact Real.sqrt_le_sqrt hx2
  have hy_le_M : (y : ℝ) ≤ M := by
    have hsq : α ^ 2 * (y : ℝ) ^ 2 ≤ (Y + B * (y : ℝ) ^ 2) / A := by
      have hα_pos : 0 < α := by dsimp [α]; positivity
      have h1 : α * (y : ℝ) ≤ Real.sqrt ((Y + B * (y : ℝ) ^ 2) / A) := le_trans (le_of_lt hαy_lt_x) hx_le
      have h2 := mul_self_le_mul_self (by positivity) h1
      rwa [Real.mul_self_sqrt (by positivity), mul_mul_mul_comm, ← sq, ← sq] at h2
    have hdiff_coeff : A * α ^ 2 - B = 4 * ε ^ 2 * B / (ε ^ 2 - 1) ^ 2 := by
      dsimp [α]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hA, ne_of_gt hε2]
      ring
    have hBy : (4 * ε ^ 2 * B / (ε ^ 2 - 1) ^ 2) * (y : ℝ) ^ 2 ≤ Y := by
      have h1 : A * α ^ 2 * (y : ℝ) ^ 2 ≤ Y + B * (y : ℝ) ^ 2 := by
        have := (le_div_iff₀ hA).mp hsq; linarith
      nlinarith
    have hy2 : (y : ℝ) ^ 2 ≤ M ^ 2 := by
      dsimp [M]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (y : ℝ) ^ 2 ≤ Y * (ε ^ 2 - 1) ^ 2 / (4 * ε ^ 2 * B) := by
        rw [le_div_iff₀ (by positivity)]
        have hBy' : 4 * ε ^ 2 * B * (y : ℝ) ^ 2 / (ε ^ 2 - 1) ^ 2 ≤ Y := by
          rwa [div_mul_eq_mul_div] at hBy
        rw [div_le_iff₀ (by positivity)] at hBy'
        linarith
      convert this using 1; ring
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    nlinarith [sq_nonneg ((y : ℝ) - M)]
  exact ⟨hy_nn, hy_le_M, hαy_lt_x, hx_le⟩

lemma sector_card_bound_x_odd {A B ε Y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 1 < ε) (hY : 0 < Y)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S,
      p.1 % 2 ≠ 0 ∧
      0 < A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ∧
      A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ≤ Y ∧
      0 < Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
      Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2) ≤ Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
      Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) < ε * Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2)) :
    (S.card : ℝ) ≤ Y * Real.log ε / (4 * Real.sqrt (A * B)) +
      (((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Y / B) + 1 + Real.sqrt (Y / A) / 2) := by
  let α : ℝ := ((ε ^ 2 + 1) / (ε ^ 2 - 1)) * Real.sqrt (B / A)
  let M : ℝ := ((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Y / B)
  let f : ℝ → ℝ := fun v => Real.sqrt ((Y + B * v ^ 2) / A) - α * v
  obtain ⟨hM_pos, hderiv, hanti, hnn, hFM0⟩ := sector_antideriv_prop hA hB hε hY
  let K : ℕ := ⌊M⌋₊
  have hK_le : (K : ℝ) ≤ M := Nat.floor_le (le_of_lt hM_pos)
  have hcard_fiber : S.card = ∑ k ∈ Finset.range (K + 1), (S.filter (fun p => p.2 = (k : ℤ))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hxy
        obtain ⟨_, hnp, hnl, hsp, hlo, hhi⟩ := hS (x, y) hxy
        obtain ⟨hy0, hyM, _, _⟩ := sector_coords_bounds hA hB hε hY hnp hnl hsp hlo hhi
        refine ⟨y.toNat, ?_, hxy, (Int.toNat_of_nonneg hy0).symm⟩
        have hy_nat : (y.toNat : ℝ) ≤ M := by
          have hcast : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hy0
          dsimp only at hyM
          rwa [hcast]
        exact Nat.lt_succ_iff.mpr (Nat.le_floor hy_nat)
      · rintro ⟨_, _, hxy, _⟩; exact hxy
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; exact hne (by omega)
  have hfiber_le : ∀ k ∈ Finset.range (K + 1),
      ((S.filter (fun p => p.2 = (k : ℤ))).card : ℝ) ≤ f (k : ℝ) / 2 + 1 := by
    intro k hk
    have hk_le_M : (k : ℝ) ≤ M := by
      have : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact le_trans (by exact_mod_cast this) hK_le
    let Fk := S.filter (fun p => p.2 = (k : ℤ))
    let Xk : Finset ℤ := Fk.image Prod.fst
    have hinj : Set.InjOn Prod.fst (Fk : Set (ℤ × ℤ)) := by
      intro p1 hp1 p2 hp2 hfst
      have hy1 := (Finset.mem_filter.mp hp1).2
      have hy2 := (Finset.mem_filter.mp hp2).2
      exact Prod.ext hfst (hy1.trans hy2.symm)
    have hcard_eq : Fk.card = Xk.card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hXk : ∀ x ∈ Xk, α * (k : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ Real.sqrt ((Y + B * (k : ℝ) ^ 2) / A) ∧ x % 2 ≠ 0 := by
      intro x hx
      obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hmemS, hy'⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hodd, hnp, hnl, hsp, hlo, hhi⟩ := hS (x', y') hmemS
      obtain ⟨_, _, h1, h2⟩ := sector_coords_bounds hA hB hε hY hnp hnl hsp hlo hhi
      subst hy'
      exact ⟨by simpa using h1, by simpa using h2, hodd⟩
    have hle_ab : α * (k : ℝ) ≤ Real.sqrt ((Y + B * (k : ℝ) ^ 2) / A) := by
      have := hnn (k : ℝ) ⟨Nat.cast_nonneg k, hk_le_M⟩
      dsimp [f] at this; linarith
    have hb := card_odd_int_Ioc_le (α * (k : ℝ)) (Real.sqrt ((Y + B * (k : ℝ) ^ 2) / A)) hle_ab Xk hXk
    dsimp [f]; linarith
  have hsum_le : (S.card : ℝ) ≤ (∑ k ∈ Finset.range (K + 1), f (k : ℝ)) / 2 + ((K : ℝ) + 1) := by
    rw [hcard_fiber]
    push_cast
    calc
      ∑ k ∈ Finset.range (K + 1), ((S.filter (fun p => p.2 = (k : ℤ))).card : ℝ)
          ≤ ∑ k ∈ Finset.range (K + 1), (f (k : ℝ) / 2 + 1) := Finset.sum_le_sum hfiber_le
      _ = (∑ k ∈ Finset.range (K + 1), f (k : ℝ)) / 2 + ((K : ℝ) + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range]
          simp
  have hsum_f := sum_antitone_le_antideriv (le_of_lt hM_pos) hderiv hanti hnn K hK_le
  rw [hFM0] at hsum_f
  have hsum_f' : ∑ k ∈ Finset.range (K + 1), f (k : ℝ) ≤ Real.sqrt (Y / A) + Y * Real.log ε / (2 * Real.sqrt (A * B)) := by
    have hf0 : Real.sqrt ((Y + B * (0 : ℝ) ^ 2) / A) - ((ε ^ 2 + 1) / (ε ^ 2 - 1)) * Real.sqrt (B / A) * 0 =
        Real.sqrt (Y / A) := by simp
    rw [hf0] at hsum_f
    exact hsum_f
  have hdiv : Y * Real.log ε / (2 * Real.sqrt (A * B)) / 2 = Y * Real.log ε / (4 * Real.sqrt (A * B)) := by ring
  dsimp only [M] at hK_le
  linarith

lemma sector_card_bound_y_odd {A B ε Y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 1 < ε) (hY : 0 < Y)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S,
      p.2 % 2 ≠ 0 ∧
      0 < A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ∧
      A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ≤ Y ∧
      0 < Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
      Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2) ≤ Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
      Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) < ε * Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2)) :
    (S.card : ℝ) ≤ Y * Real.log ε / (4 * Real.sqrt (A * B)) +
      (((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Y / B) + 1 + Real.sqrt (Y / A)) := by
  let α : ℝ := ((ε ^ 2 + 1) / (ε ^ 2 - 1)) * Real.sqrt (B / A)
  let M : ℝ := ((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Y / B)
  let f : ℝ → ℝ := fun v => Real.sqrt ((Y + B * v ^ 2) / A) - α * v
  obtain ⟨hM_pos, hderiv, hanti, hnn, hFM0⟩ := sector_antideriv_prop hA hB hε hY
  let K : ℕ := if M < 1 then 0 else (⌊M⌋₊ - 1) / 2 + 1
  have hK_le : ∀ k < K, (2 * k + 1 : ℝ) ≤ M := by
    intro k hk
    dsimp [K] at hk
    split_ifs at hk with hM1
    · omega
    · have hM_ge1 : 1 ≤ ⌊M⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; exact hM1 ((Nat.floor_eq_zero).mp h0))
      have h2k1 : 2 * k + 1 ≤ ⌊M⌋₊ := by omega
      exact le_trans (by exact_mod_cast h2k1) (Nat.floor_le (le_of_lt hM_pos))
  have hK_bound : (K : ℝ) ≤ M + 1 := by
    dsimp [K]
    split_ifs with hM1
    · push_cast; linarith
    · have hfl : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (le_of_lt hM_pos)
      have hnat : (⌊M⌋₊ - 1) / 2 + 1 ≤ ⌊M⌋₊ + 1 := by omega
      have hcast : (((⌊M⌋₊ - 1) / 2 + 1 : ℕ) : ℝ) ≤ (⌊M⌋₊ : ℝ) + 1 := by exact_mod_cast hnat
      linarith
  have hcard_fiber : S.card = ∑ k ∈ Finset.range K, (S.filter (fun p => p.2 = (2 * k + 1 : ℤ))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hxy
        obtain ⟨hyodd, hnp, hnl, hsp, hlo, hhi⟩ := hS (x, y) hxy
        obtain ⟨hy0, hyM, _, _⟩ := sector_coords_bounds hA hB hε hY hnp hnl hsp hlo hhi
        have hy_nat : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg hy0).symm
        have hy_odd_nat : y.toNat % 2 = 1 := by omega
        have hy_ge1 : 1 ≤ y.toNat := by omega
        have hcast : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast hy_nat.symm
        dsimp only at hyM
        have hy_le_fl : y.toNat ≤ ⌊M⌋₊ := Nat.le_floor (by rwa [hcast])
        have hM_not_lt1 : ¬ M < 1 := by
          have : (1 : ℝ) ≤ (y.toNat : ℝ) := by exact_mod_cast hy_ge1
          linarith
        refine ⟨(y.toNat - 1) / 2, ?_, hxy, by omega⟩
        dsimp [K]; rw [if_neg hM_not_lt1]; omega
      · rintro ⟨_, _, hxy, _⟩; exact hxy
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; exact hne (by omega)
  have hfiber_le : ∀ k ∈ Finset.range K,
      ((S.filter (fun p => p.2 = (2 * k + 1 : ℤ))).card : ℝ) ≤ f ((2 * k + 1 : ℕ) : ℝ) + 1 := by
    intro k hk
    have hk_le_M : ((2 * k + 1 : ℕ) : ℝ) ≤ M := by
      have := hK_le k (Finset.mem_range.mp hk); push_cast at this ⊢; linarith
    let Fk := S.filter (fun p => p.2 = (2 * k + 1 : ℤ))
    let Xk : Finset ℤ := Fk.image Prod.fst
    have hinj : Set.InjOn Prod.fst (Fk : Set (ℤ × ℤ)) := by
      intro p1 hp1 p2 hp2 hfst
      have hy1 := (Finset.mem_filter.mp hp1).2
      have hy2 := (Finset.mem_filter.mp hp2).2
      exact Prod.ext hfst (hy1.trans hy2.symm)
    have hcard_eq : Fk.card = Xk.card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hXk : ∀ x ∈ Xk,
        α * ((2 * k + 1 : ℕ) : ℝ) < (x : ℝ) ∧
        (x : ℝ) ≤ Real.sqrt ((Y + B * ((2 * k + 1 : ℕ) : ℝ) ^ 2) / A) := by
      intro x hx
      obtain ⟨⟨x', y'⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hmemS, hy'⟩ := Finset.mem_filter.mp hmem
      obtain ⟨_, hnp, hnl, hsp, hlo, hhi⟩ := hS (x', y') hmemS
      obtain ⟨_, _, h1, h2⟩ := sector_coords_bounds hA hB hε hY hnp hnl hsp hlo hhi
      subst hy'
      refine ⟨?_, ?_⟩ <;> (push_cast at h1 h2 ⊢; linarith)
    have hle_ab : α * ((2 * k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((Y + B * ((2 * k + 1 : ℕ) : ℝ) ^ 2) / A) := by
      have := hnn ((2 * k + 1 : ℕ) : ℝ) ⟨Nat.cast_nonneg _, hk_le_M⟩
      dsimp [f] at this; linarith
    have hb := card_int_Ioc_le (α * ((2 * k + 1 : ℕ) : ℝ))
      (Real.sqrt ((Y + B * ((2 * k + 1 : ℕ) : ℝ) ^ 2) / A)) hle_ab Xk hXk
    dsimp [f]; linarith
  have hsum_le : (S.card : ℝ) ≤ (∑ k ∈ Finset.range K, f ((2 * k + 1 : ℕ) : ℝ)) + (K : ℝ) := by
    rw [hcard_fiber, Nat.cast_sum]
    calc
      ∑ k ∈ Finset.range K, ((S.filter (fun p => p.2 = (2 * k + 1 : ℤ))).card : ℝ)
          ≤ ∑ k ∈ Finset.range K, (f ((2 * k + 1 : ℕ) : ℝ) + 1) := Finset.sum_le_sum hfiber_le
      _ = (∑ k ∈ Finset.range K, f ((2 * k + 1 : ℕ) : ℝ)) + (K : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]; simp
  have hsum_f := sum_odd_antitone_le_antideriv (le_of_lt hM_pos) hderiv hanti hnn K hK_le
  rw [hFM0] at hsum_f
  have hsum_f' : ∑ k ∈ Finset.range K, f ((2 * k + 1 : ℕ) : ℝ) ≤
      Real.sqrt (Y / A) + Y * Real.log ε / (2 * Real.sqrt (A * B)) / 2 := by
    have hf0 : Real.sqrt ((Y + B * (0 : ℝ) ^ 2) / A) - ((ε ^ 2 + 1) / (ε ^ 2 - 1)) * Real.sqrt (B / A) * 0 =
        Real.sqrt (Y / A) := by simp
    rw [hf0] at hsum_f
    exact hsum_f
  have hdiv : Y * Real.log ε / (2 * Real.sqrt (A * B)) / 2 = Y * Real.log ε / (4 * Real.sqrt (A * B)) := by ring
  dsimp only [M] at hK_bound
  linarith
end Part3C

namespace Part3D
open Erdos1140 Filter Topology

/- Shared definitions matching Module 3B (will be unified directly on assembly). -/

private lemma qform_shift' (A B C k : ℤ) :
    QFormEquiv A B C A (B + k * A) (C + 2 * k * B + k ^ 2 * A) :=
  ⟨1, k, 0, 1, by ring, by ring, by ring, by ring⟩

private lemma qform_swap_diag (A0 C0 : ℤ) : QFormEquiv A0 0 C0 C0 0 A0 :=
  ⟨0, -1, 1, 0, by ring, by ring, by ring, by ring⟩

private lemma exists_balanced_shift' (A B : ℤ) (hA : A ≠ 0) :
    ∃ k : ℤ, 2 * |B + k * A| ≤ |A| := by
  let a : ℤ := |A|
  have ha : 0 < a := abs_pos.mpr hA
  let r : ℤ := B % a
  have hr0 : 0 ≤ r := Int.emod_nonneg B (ne_of_gt ha)
  have hra : r < a := Int.emod_lt_of_pos B ha
  let q : ℤ := B / a
  have hdiv : a * q + r = B := Int.mul_ediv_add_emod B a
  by_cases hhalf : 2 * r ≤ a
  · refine ⟨if 0 ≤ A then -q else q, ?_⟩
    have hka : (if 0 ≤ A then -q else q) * A = -(a * q) := by
      split_ifs with h
      · rw [show a = A from abs_of_nonneg h]; ring
      · rw [show a = -A from abs_of_neg (lt_of_not_ge h)]; ring
    rw [hka, show B + -(a * q) = r by linarith, abs_of_nonneg hr0]
    exact hhalf
  · refine ⟨if 0 ≤ A then -(q + 1) else q + 1, ?_⟩
    have hka : (if 0 ≤ A then -(q + 1) else q + 1) * A = -(a * (q + 1)) := by
      split_ifs with h
      · rw [show a = A from abs_of_nonneg h]; ring
      · rw [show a = -A from abs_of_neg (lt_of_not_ge h)]; ring
    rw [hka, show B + -(a * (q + 1)) = r - a by linarith, abs_of_neg (by linarith)]
    linarith

/- ### 1. Classification to the 4 positive-leading canonical forms -/

set_option maxHeartbeats 400000 in
lemma sl2_canonical {n : ℕ} (hn199 : 199 < n) (hn_odd : n % 2 = 1)
    (hzero : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ^ 2 + 1 < 2 * n → ∀ y : ℕ, y ^ 2 % p ≠ (2 * n) % p)
    (hred : ∀ (A B C : ℤ), A ≠ 0 → B ^ 2 - A * C = 2 * (n : ℤ) →
      ∃ A' B' C' : ℤ, QFormEquiv A B C A' B' C' ∧ 0 < A'.natAbs ∧ A'.natAbs ^ 2 ≤ 2 * n)
    {A B C : ℤ} (hA : A ≠ 0) (hdisc : B ^ 2 - A * C = 2 * (n : ℤ)) :
    QFormEquiv 1 0 (-(2 * (n : ℤ))) A B C ∨
    QFormEquiv (2 * (n : ℤ)) 0 (-1) A B C ∨
    QFormEquiv 2 0 (-(n : ℤ)) A B C ∨
    QFormEquiv (n : ℤ) 0 (-2) A B C := by
  obtain ⟨A1, B1, C1, heq1, hpos1, hle1⟩ := hred A B C hA hdisc
  have hdisc1 : B1 ^ 2 - A1 * C1 = 2 * (n : ℤ) := by rw [heq1.disc, hdisc]
  have hstep_to_12 : ∃ A2 B2 C2 : ℤ, QFormEquiv A B C A2 B2 C2 ∧
      (A2 = 1 ∨ A2 = -1 ∨ A2 = 2 ∨ A2 = -2) := by
    by_cases hsmall : A1.natAbs ≤ 2
    · refine ⟨A1, B1, C1, heq1, ?_⟩
      omega
    · set a : ℕ := A1.natAbs
      have ha3 : 3 ≤ a := by omega
      have hnot4 : ¬ 4 ∣ a := by
        intro h4
        have h4A : (4 : ℤ) ∣ A1 := Int.ofNat_dvd_left.mpr h4
        obtain ⟨k, hk⟩ := h4A
        have hmod4 : B1 ^ 2 % 4 = (2 * (n : ℤ)) % 4 := by
          have : B1 ^ 2 = 2 * (n : ℤ) + 4 * (k * C1) := by rw [hk] at hdisc1; linarith
          rw [this]; omega
        have h2n4 : (2 * (n : ℤ)) % 4 = 2 := by omega
        have hsq4 : B1 ^ 2 % 4 = 0 ∨ B1 ^ 2 % 4 = 1 := by
          have hb : B1 % 4 = 0 ∨ B1 % 4 = 1 ∨ B1 % 4 = 2 ∨ B1 % 4 = 3 := by omega
          rcases hb with h | h | h | h <;>
          · have hq := Int.mul_ediv_add_emod B1 4
            have : B1 ^ 2 = 4 * (4 * (B1 / 4) ^ 2 + 2 * (B1 / 4) * (B1 % 4)) + (B1 % 4) ^ 2 := by
              linear_combination (B1 + 4 * (B1 / 4) + B1 % 4) * (-hq)
            rw [this, h]; omega
        omega
      let m : ℕ := if 2 ∣ a then a / 2 else a
      have hm_dvd : m ∣ a := by
        dsimp [m]; split_ifs with h2
        · exact Nat.div_dvd_of_dvd h2
        · exact dvd_refl a
      have hm_odd : m % 2 = 1 := by
        dsimp [m]; split_ifs with h2 <;> omega
      have hm_ge3 : 3 ≤ m := by
        dsimp [m]; split_ifs with h2 <;> omega
      let p : ℕ := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
      have hp_dvd_a : p ∣ a := dvd_trans hp_dvd_m hm_dvd
      have hp2 : p ≠ 2 := by
        intro h2; have : 2 ∣ m := h2 ▸ hp_dvd_m; omega
      have hp_le_a : p ≤ a := Nat.le_of_dvd (by omega) hp_dvd_a
      have hp2_le : p ^ 2 ≤ 2 * n := le_trans (Nat.pow_le_pow_left hp_le_a 2) hle1
      by_cases hlt : p ^ 2 + 1 < 2 * n
      · exfalso
        have hpA : (p : ℤ) ∣ A1 := Int.ofNat_dvd_left.mpr hp_dvd_a
        obtain ⟨k, hk⟩ := hpA
        have hp_pos_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
        let y : ℕ := (B1 % (p : ℤ)).toNat
        have hy_z : (y : ℤ) = B1 % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg B1 (ne_of_gt hp_pos_z))
        have hmod_z : ((y ^ 2 : ℕ) : ℤ) % (p : ℤ) = ((2 * n : ℕ) : ℤ) % (p : ℤ) := by
          have h1 : (y : ℤ) ^ 2 ≡ B1 ^ 2 [ZMOD (p : ℤ)] := by
            rw [hy_z]; exact (Int.mod_modEq B1 (p : ℤ)).pow 2
          have h2 : B1 ^ 2 ≡ (2 * (n : ℤ)) [ZMOD (p : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            refine ⟨-k * C1, ?_⟩
            rw [hk] at hdisc1; linarith
          simpa [Int.ModEq] using h1.trans h2
        have hmod_n : y ^ 2 % p = (2 * n) % p := by exact_mod_cast hmod_z
        exact hzero hp hp2 hlt y hmod_n
      · have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
        have hp2_odd : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hp_odd]
        have h2n_eq : 2 * n = p ^ 2 + 1 := by omega
        have ha_eq_p : a = p := by
          obtain ⟨q, hq⟩ := hp_dvd_a
          have hq_pos : 0 < q := by rcases q with _ | q <;> [simp at hq; omega]; omega
          have hq_le1 : q ≤ 1 := by
            by_contra h2
            have : 2 * p ≤ a := by rw [hq]; nlinarith
            have : 4 * p ^ 2 ≤ a ^ 2 := by nlinarith
            have := hp.two_le; nlinarith
          have : q = 1 := by omega
          simpa [this] using hq
        have hp_ge21 : 21 ≤ p := by
          by_contra hlt21
          have : p ≤ 19 := by omega
          nlinarith
        have hA1_ne : A1 ≠ 0 := by omega
        obtain ⟨k, hk⟩ := exists_balanced_shift' A1 B1 hA1_ne
        let B2 : ℤ := B1 + k * A1
        let C2 : ℤ := C1 + 2 * k * B1 + k ^ 2 * A1
        have heq2 : QFormEquiv A B C A1 B2 C2 := heq1.trans (qform_shift' A1 B1 C1 k)
        have hdisc2 : B2 ^ 2 - A1 * C2 = 2 * (n : ℤ) := by rw [heq2.disc, hdisc]
        have hA1_abs : |A1| = (p : ℤ) := by
          have : (a : ℤ) = |A1| := Int.natCast_natAbs A1
          rw [← this, ha_eq_p]
        have hB2_le : 2 * |B2| ≤ (p : ℤ) := by rwa [hA1_abs] at hk
        have hB2_bounds : -(p : ℤ) ≤ 2 * B2 ∧ 2 * B2 ≤ (p : ℤ) := by
          have := abs_le.mp (show |B2| ≤ (p : ℤ) / 2 by omega)
          omega
        have hp_dvd_sq : (p : ℤ) ∣ (B2 - 1) * (B2 + 1) := by
          have hpA : (p : ℤ) ∣ A1 := Int.ofNat_dvd_left.mpr hp_dvd_a
          obtain ⟨u, hu⟩ := hpA
          refine ⟨u * C2 + (p : ℤ), ?_⟩
          have h2n_z : (2 * (n : ℤ)) = (p : ℤ) ^ 2 + 1 := by exact_mod_cast h2n_eq
          linear_combination hdisc2 + h2n_z + C2 * hu
        have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hB2_pm1 : B2 = 1 ∨ B2 = -1 := by
          rcases hp_prime_int.dvd_or_dvd hp_dvd_sq with hd | hd
          · left
            have habs : |B2 - 1| < (p : ℤ) := by rw [abs_lt]; omega
            have h0 : B2 - 1 = 0 := by
              obtain ⟨t, ht⟩ := hd
              have : |t| * (p : ℤ) < (p : ℤ) := by
                rw [ht, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (p : ℤ)), mul_comm] at habs
                exact habs
              have ht0 : t = 0 := by nlinarith [abs_nonneg t]
              rw [ht, ht0, mul_zero]
            omega
          · right
            have habs : |B2 + 1| < (p : ℤ) := by rw [abs_lt]; omega
            have h0 : B2 + 1 = 0 := by
              obtain ⟨t, ht⟩ := hd
              have : |t| * (p : ℤ) < (p : ℤ) := by
                rw [ht, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (p : ℤ)), mul_comm] at habs
                exact habs
              have ht0 : t = 0 := by nlinarith [abs_nonneg t]
              rw [ht, ht0, mul_zero]
            omega
        have hC2_eq : C2 = -A1 := by
          have hA1_sq : A1 ^ 2 = (p : ℤ) ^ 2 := by rw [← sq_abs, hA1_abs]
          have hB2_sq : B2 ^ 2 = 1 := by rcases hB2_pm1 with h | h <;> (rw [h]; ring)
          have h2n_z : (2 * (n : ℤ)) = (p : ℤ) ^ 2 + 1 := by exact_mod_cast h2n_eq
          have hmul : A1 * (C2 + A1) = 0 := by linear_combination -hdisc2 + hB2_sq + hA1_sq - h2n_z
          rcases mul_eq_zero.mp hmul with h0 | h0
          · exact absurd h0 hA1_ne
          · linarith
        have hstep3 : QFormEquiv A1 B2 C2 (2 * B2) (B2 - A1) (-A1) := by
          refine ⟨1, 0, 1, 1, by ring, ?_, ?_, ?_⟩ <;> (rw [hC2_eq]; ring)
        refine ⟨2 * B2, B2 - A1, -A1, heq2.trans hstep3, ?_⟩
        rcases hB2_pm1 with h | h
        · right; right; left; rw [h]; ring
        · right; right; right; rw [h]; ring
  obtain ⟨A2, B2, C2, heq2, hA2⟩ := hstep_to_12
  have hdisc2 : B2 ^ 2 - A2 * C2 = 2 * (n : ℤ) := by rw [heq2.disc, hdisc]
  rcases hA2 with rfl | rfl | rfl | rfl
  · left
    have hsh := qform_shift' 1 B2 C2 (-B2)
    have hB0 : B2 + -B2 * 1 = 0 := by ring
    have hC0 : C2 + 2 * -B2 * B2 + (-B2) ^ 2 * 1 = -(2 * (n : ℤ)) := by linarith
    rw [hB0, hC0] at hsh
    exact (heq2.trans hsh).symm
  · right; left
    have hsh := qform_shift' (-1) B2 C2 B2
    have hB0 : B2 + B2 * (-1) = 0 := by ring
    have hC0 : C2 + 2 * B2 * B2 + B2 ^ 2 * (-1) = 2 * (n : ℤ) := by linarith
    rw [hB0, hC0] at hsh
    exact ((heq2.trans hsh).trans (qform_swap_diag (-1) (2 * (n : ℤ)))).symm
  · right; right; left
    have h2B : (2 : ℤ) ∣ B2 := by
      have : (2 : ℤ) ∣ B2 ^ 2 := ⟨(n : ℤ) + C2, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨b, rfl⟩ := h2B
    have hsh := qform_shift' 2 (2 * b) C2 (-b)
    have hB0 : 2 * b + -b * 2 = 0 := by ring
    have hC0 : C2 + 2 * -b * (2 * b) + (-b) ^ 2 * 2 = -(n : ℤ) := by linarith
    rw [hB0, hC0] at hsh
    exact (heq2.trans hsh).symm
  · right; right; right
    have h2B : (2 : ℤ) ∣ B2 := by
      have : (2 : ℤ) ∣ B2 ^ 2 := ⟨(n : ℤ) - C2, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow this
    obtain ⟨b, rfl⟩ := h2B
    have hsh := qform_shift' (-2) (2 * b) C2 b
    have hB0 : 2 * b + b * (-2) = 0 := by ring
    have hC0 : C2 + 2 * b * (2 * b) + b ^ 2 * (-2) = (n : ℤ) := by linarith
    rw [hB0, hC0] at hsh
    exact ((heq2.trans hsh).trans (qform_swap_diag (-2) (n : ℤ))).symm

/- ### 2. Explicit Pell unit and unified unit normalization -/

lemma exists_pell_unit {n : ℕ} (hn199 : 199 < n)
    (hshape : (∃ t : ℕ, 2 * n = t ^ 2 + 1 ∧ t % 2 = 1) ∨
              (∃ y : ℕ, n = 8 * y ^ 2 - 1 ∧ 1 ≤ y)) :
    ∃ u0 v0 : ℤ, 0 < u0 ∧ 0 < v0 ∧ u0 ^ 2 - 2 * (n : ℤ) * v0 ^ 2 = 1 ∧
      1 < (u0 : ℝ) + (v0 : ℝ) * Real.sqrt (2 * (n : ℝ)) ∧
      (u0 : ℝ) + (v0 : ℝ) * Real.sqrt (2 * (n : ℝ)) < 8 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rcases hshape with ⟨t, ht, _⟩ | ⟨y, hy, hy1⟩
  · refine ⟨4 * (n : ℤ) - 1, 2 * (t : ℤ), by omega, by nlinarith, ?_, ?_, ?_⟩
    · have ht_z : 2 * (n : ℤ) = (t : ℤ) ^ 2 + 1 := by exact_mod_cast ht
      linear_combination 8 * (n : ℤ) * ht_z
    · have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by nlinarith : 0 < t)
      have hsq : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hn_r : (199 : ℝ) < (n : ℝ) := by exact_mod_cast hn199
      push_cast; nlinarith
    · have hpell_r : ((4 * (n : ℝ) - 1) ^ 2 - 2 * (n : ℝ) * (2 * (t : ℝ)) ^ 2) = 1 := by
        have ht_r : 2 * (n : ℝ) = (t : ℝ) ^ 2 + 1 := by exact_mod_cast ht
        linear_combination 8 * (n : ℝ) * ht_r
      have hsq : (2 * (t : ℝ) * Real.sqrt (2 * (n : ℝ))) ^ 2 < (4 * (n : ℝ) - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      have hu0_pos : (0 : ℝ) < 4 * (n : ℝ) - 1 := by
        have : (199 : ℝ) < (n : ℝ) := by exact_mod_cast hn199
        linarith
      have hlt : 2 * (t : ℝ) * Real.sqrt (2 * (n : ℝ)) < 4 * (n : ℝ) - 1 := by
        nlinarith [sq_nonneg (4 * (n : ℝ) - 1 - 2 * (t : ℝ) * Real.sqrt (2 * (n : ℝ)))]
      push_cast; linarith
  · refine ⟨2 * (n : ℤ) + 1, 4 * (y : ℤ), by omega, by omega, ?_, ?_, ?_⟩
    · have hy_z : (n : ℤ) = 8 * (y : ℤ) ^ 2 - 1 := by
        have : n + 1 = 8 * y ^ 2 := by omega
        have : (n : ℤ) + 1 = 8 * (y : ℤ) ^ 2 := by exact_mod_cast this
        linarith
      linear_combination 4 * (n : ℤ) * hy_z
    · have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hsq : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hn_r : (199 : ℝ) < (n : ℝ) := by exact_mod_cast hn199
      push_cast; nlinarith
    · have hpell_r : ((2 * (n : ℝ) + 1) ^ 2 - 2 * (n : ℝ) * (4 * (y : ℝ)) ^ 2) = 1 := by
        have : n + 1 = 8 * y ^ 2 := by omega
        have hy_r : (n : ℝ) + 1 = 8 * (y : ℝ) ^ 2 := by exact_mod_cast this
        linear_combination 4 * (n : ℝ) * hy_r
      have hsq : (4 * (y : ℝ) * Real.sqrt (2 * (n : ℝ))) ^ 2 < (2 * (n : ℝ) + 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      have hn_r : (199 : ℝ) < (n : ℝ) := by exact_mod_cast hn199
      have hlt : 4 * (y : ℝ) * Real.sqrt (2 * (n : ℝ)) < 2 * (n : ℝ) + 1 := by
        nlinarith [sq_nonneg (2 * (n : ℝ) + 1 - 4 * (y : ℝ) * Real.sqrt (2 * (n : ℝ)))]
      push_cast; linarith

private lemma unit_normalize_pos {n : ℕ} {A0 C0 q B C u0 v0 : ℤ}
    (hn : 0 < n) (hq : 0 < q)
    (hA0 : 0 < A0) (hC0 : C0 < 0) (hAC : A0 * C0 = -(2 * (n : ℤ)))
    (hu0 : 0 < u0) (hv0 : 0 < v0) (hpell : u0 ^ 2 - 2 * (n : ℤ) * v0 ^ 2 = 1)
    (heq : QFormEquiv A0 0 C0 q B C) :
    let A : ℝ := (A0 : ℝ)
    let Bc : ℝ := ((-C0 : ℤ) : ℝ)
    let ε : ℝ := (u0 : ℝ) + (v0 : ℝ) * Real.sqrt (2 * (n : ℝ))
    ∃ p q1 r s : ℤ,
      p * s - q1 * r = 1 ∧
      q = A0 * p ^ 2 + C0 * r ^ 2 ∧
      B = A0 * p * q1 + C0 * r * s ∧
      0 < Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ) ∧
      Real.sqrt (q : ℝ) ≤ Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ) ∧
      Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ) < ε * Real.sqrt (q : ℝ) := by
  intro A Bc ε
  have hA_pos : 0 < A := by dsimp [A]; exact_mod_cast hA0
  have hBc_pos : 0 < Bc := by dsimp [Bc]; exact_mod_cast (by omega : 0 < -C0)
  have hAB : A * Bc = 2 * (n : ℝ) := by
    have : A0 * (-C0) = 2 * (n : ℤ) := by linarith
    dsimp [A, Bc]; exact_mod_cast this
  have hsAB : Real.sqrt A * Real.sqrt Bc = Real.sqrt (2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul (le_of_lt hA_pos), hAB]
  have hε_gt1 : 1 < ε := by
    have hu : (1 : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast hu0
    have hv : (0 : ℝ) < (v0 : ℝ) := by exact_mod_cast hv0
    have hsn : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    dsimp [ε]; nlinarith
  have hε_inv : ((u0 : ℝ) - (v0 : ℝ) * Real.sqrt (2 * (n : ℝ))) = ε⁻¹ := by
    have hp_r : (u0 : ℝ) ^ 2 - 2 * (n : ℝ) * (v0 : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
    have hprod : ε * ((u0 : ℝ) - (v0 : ℝ) * Real.sqrt (2 * (n : ℝ))) = 1 := by
      dsimp [ε]
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
      linear_combination hp_r - (v0 : ℝ) ^ 2 * hsq
    exact eq_inv_of_mul_eq_one_right hprod
  obtain ⟨p0, q0, r0, s0, hd0, hq0, hB0, _⟩ := heq
  have hq0' : q = A0 * p0 ^ 2 + C0 * r0 ^ 2 := by simpa using hq0
  have hB0' : B = A0 * p0 * q0 + C0 * r0 * s0 := by simpa using hB0
  have hne0 : Real.sqrt A * (p0 : ℝ) + Real.sqrt Bc * (r0 : ℝ) ≠ 0 := by
    intro h0
    have hq_r : (q : ℝ) = (Real.sqrt A * (p0 : ℝ) + Real.sqrt Bc * (r0 : ℝ)) *
        (Real.sqrt A * (p0 : ℝ) - Real.sqrt Bc * (r0 : ℝ)) := by
      have h1 : (q : ℝ) = A * (p0 : ℝ) ^ 2 - Bc * (r0 : ℝ) ^ 2 := by
        have : (q : ℝ) = (A0 : ℝ) * (p0 : ℝ) ^ 2 + (C0 : ℝ) * (r0 : ℝ) ^ 2 := by exact_mod_cast hq0'
        dsimp [A, Bc]; push_cast; linarith
      have hA_sq := Real.sq_sqrt (le_of_lt hA_pos)
      have hBc_sq := Real.sq_sqrt (le_of_lt hBc_pos)
      linear_combination h1 - (p0 : ℝ) ^ 2 * hA_sq + (r0 : ℝ) ^ 2 * hBc_sq
    rw [h0, zero_mul] at hq_r
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    linarith
  have hpos_start : ∃ p1 q1 r1 s1 : ℤ,
      p1 * s1 - q1 * r1 = 1 ∧ q = A0 * p1 ^ 2 + C0 * r1 ^ 2 ∧ B = A0 * p1 * q1 + C0 * r1 * s1 ∧
      0 < Real.sqrt A * (p1 : ℝ) + Real.sqrt Bc * (r1 : ℝ) := by
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · refine ⟨-p0, -q0, -r0, -s0, by linarith, by rw [hq0']; ring, by rw [hB0']; ring, ?_⟩
      push_cast; linarith
    · exact ⟨p0, q0, r0, s0, hd0, hq0', hB0', hpos⟩
  obtain ⟨p1, q1, r1, s1, hd1, hq1, hB1, hval1⟩ := hpos_start
  have hstep_fwd : ∀ (p q' r s : ℤ),
      p * s - q' * r = 1 → q = A0 * p ^ 2 + C0 * r ^ 2 → B = A0 * p * q' + C0 * r * s →
      ∃ p' q'' r' s' : ℤ,
        p' * s' - q'' * r' = 1 ∧ q = A0 * p' ^ 2 + C0 * r' ^ 2 ∧ B = A0 * p' * q'' + C0 * r' * s' ∧
        Real.sqrt A * (p' : ℝ) + Real.sqrt Bc * (r' : ℝ) =
          ε * (Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ)) := by
    intro p q' r s hd hqm hBm
    refine ⟨u0 * p + (-C0 * v0) * r, u0 * q' + (-C0 * v0) * s,
            (A0 * v0) * p + u0 * r, (A0 * v0) * q' + u0 * s, ?_, ?_, ?_, ?_⟩
    · linear_combination (p * s - q' * r) * hpell + (p * s - q' * r) * v0 ^ 2 * hAC + hd
    · linear_combination hqm - (A0 * p ^ 2 + C0 * r ^ 2) * hpell - (A0 * p ^ 2 + C0 * r ^ 2) * v0 ^ 2 * hAC
    · linear_combination hBm - (A0 * p * q' + C0 * r * s) * hpell - (A0 * p * q' + C0 * r * s) * v0 ^ 2 * hAC
    · push_cast
      have hC0_eq : (-(C0 : ℝ)) = Bc := by dsimp [Bc]; push_cast; ring
      have hA_sq := Real.sq_sqrt (le_of_lt hA_pos)
      have hBc_sq := Real.sq_sqrt (le_of_lt hBc_pos)
      dsimp [ε]
      rw [← hsAB, hC0_eq]
      change Real.sqrt A * ((u0 : ℝ) * (p : ℝ) + Bc * (v0 : ℝ) * (r : ℝ)) +
        Real.sqrt Bc * (A * (v0 : ℝ) * (p : ℝ) + (u0 : ℝ) * (r : ℝ)) =
        ((u0 : ℝ) + (v0 : ℝ) * (Real.sqrt A * Real.sqrt Bc)) *
          (Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ))
      linear_combination -(v0 : ℝ) * (p : ℝ) * Real.sqrt Bc * hA_sq -
        (v0 : ℝ) * (r : ℝ) * Real.sqrt A * hBc_sq
  have hstep_bwd : ∀ (p q' r s : ℤ),
      p * s - q' * r = 1 → q = A0 * p ^ 2 + C0 * r ^ 2 → B = A0 * p * q' + C0 * r * s →
      ∃ p' q'' r' s' : ℤ,
        p' * s' - q'' * r' = 1 ∧ q = A0 * p' ^ 2 + C0 * r' ^ 2 ∧ B = A0 * p' * q'' + C0 * r' * s' ∧
        Real.sqrt A * (p' : ℝ) + Real.sqrt Bc * (r' : ℝ) =
          ε⁻¹ * (Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ)) := by
    intro p q' r s hd hqm hBm
    refine ⟨u0 * p + (C0 * v0) * r, u0 * q' + (C0 * v0) * s,
            (-A0 * v0) * p + u0 * r, (-A0 * v0) * q' + u0 * s, ?_, ?_, ?_, ?_⟩
    · linear_combination (p * s - q' * r) * hpell + (p * s - q' * r) * v0 ^ 2 * hAC + hd
    · linear_combination hqm - (A0 * p ^ 2 + C0 * r ^ 2) * hpell - (A0 * p ^ 2 + C0 * r ^ 2) * v0 ^ 2 * hAC
    · linear_combination hBm - (A0 * p * q' + C0 * r * s) * hpell - (A0 * p * q' + C0 * r * s) * v0 ^ 2 * hAC
    · rw [← hε_inv]
      push_cast
      have hC0_eq : (C0 : ℝ) = -Bc := by dsimp [Bc]; push_cast; ring
      have hA_sq := Real.sq_sqrt (le_of_lt hA_pos)
      have hBc_sq := Real.sq_sqrt (le_of_lt hBc_pos)
      rw [← hsAB, hC0_eq]
      change Real.sqrt A * ((u0 : ℝ) * (p : ℝ) + -Bc * (v0 : ℝ) * (r : ℝ)) +
        Real.sqrt Bc * (-A * (v0 : ℝ) * (p : ℝ) + (u0 : ℝ) * (r : ℝ)) =
        ((u0 : ℝ) - (v0 : ℝ) * (Real.sqrt A * Real.sqrt Bc)) *
          (Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ))
      linear_combination (v0 : ℝ) * (p : ℝ) * Real.sqrt Bc * hA_sq +
        (v0 : ℝ) * (r : ℝ) * Real.sqrt A * hBc_sq
  have hpow_nat : ∀ k : ℕ,
      ∃ p q' r s : ℤ,
        p * s - q' * r = 1 ∧ q = A0 * p ^ 2 + C0 * r ^ 2 ∧ B = A0 * p * q' + C0 * r * s ∧
        Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ) =
          ε ^ k * (Real.sqrt A * (p1 : ℝ) + Real.sqrt Bc * (r1 : ℝ)) := by
    intro k
    induction k with
    | zero => exact ⟨p1, q1, r1, s1, hd1, hq1, hB1, by simp⟩
    | succ k ih =>
      obtain ⟨p, q', r, s, hd, hqm, hBm, hv⟩ := ih
      obtain ⟨p', q'', r', s', hd', hqm', hBm', hv'⟩ := hstep_fwd p q' r s hd hqm hBm
      exact ⟨p', q'', r', s', hd', hqm', hBm', by rw [hv', hv, pow_succ']; ring⟩
  have hpow_neg : ∀ k : ℕ,
      ∃ p q' r s : ℤ,
        p * s - q' * r = 1 ∧ q = A0 * p ^ 2 + C0 * r ^ 2 ∧ B = A0 * p * q' + C0 * r * s ∧
        Real.sqrt A * (p : ℝ) + Real.sqrt Bc * (r : ℝ) =
          (ε⁻¹) ^ k * (Real.sqrt A * (p1 : ℝ) + Real.sqrt Bc * (r1 : ℝ)) := by
    intro k
    induction k with
    | zero => exact ⟨p1, q1, r1, s1, hd1, hq1, hB1, by simp⟩
    | succ k ih =>
      obtain ⟨p, q', r, s, hd, hqm, hBm, hv⟩ := ih
      obtain ⟨p', q'', r', s', hd', hqm', hBm', hv'⟩ := hstep_bwd p q' r s hd hqm hBm
      exact ⟨p', q'', r', s', hd', hqm', hBm', by rw [hv', hv, pow_succ']; ring⟩
  set val1 : ℝ := Real.sqrt A * (p1 : ℝ) + Real.sqrt Bc * (r1 : ℝ)
  have hsqq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hlogε : 0 < Real.log ε := Real.log_pos hε_gt1
  set ratio : ℝ := val1 / Real.sqrt (q : ℝ)
  have hratio : 0 < ratio := div_pos hval1 hsqq
  set m : ℤ := ⌊Real.log ratio / Real.log ε⌋
  have hm_le : (m : ℝ) * Real.log ε ≤ Real.log ratio := (le_div_iff₀ hlogε).mp (Int.floor_le _)
  have hlt_m1 : Real.log ratio < ((m : ℝ) + 1) * Real.log ε := (div_lt_iff₀ hlogε).mp (Int.lt_floor_add_one _)
  have hε_pos : 0 < ε := lt_trans zero_lt_one hε_gt1
  have hzpow_bounds : Real.sqrt (q : ℝ) ≤ ε ^ (-m) * val1 ∧ ε ^ (-m) * val1 < ε * Real.sqrt (q : ℝ) := by
    have hlog_eq : Real.log (ε ^ (-m) * ratio) = Real.log ratio - (m : ℝ) * Real.log ε := by
      rw [Real.log_mul (ne_of_gt (zpow_pos hε_pos (-m))) (ne_of_gt hratio), Real.log_zpow]
      push_cast; ring
    have hge1 : 1 ≤ ε ^ (-m) * ratio := by
      rw [← Real.exp_zero, ← Real.exp_log (mul_pos (zpow_pos hε_pos (-m)) hratio)]
      exact Real.exp_le_exp.mpr (by rw [hlog_eq]; linarith)
    have hltε : ε ^ (-m) * ratio < ε := by
      conv_lhs => rw [← Real.exp_log (mul_pos (zpow_pos hε_pos (-m)) hratio)]
      conv_rhs => rw [← Real.exp_log hε_pos]
      exact Real.exp_lt_exp.mpr (by rw [hlog_eq]; linarith)
    have hmul_eq : ε ^ (-m) * val1 = (ε ^ (-m) * ratio) * Real.sqrt (q : ℝ) := by
      dsimp [ratio]; field_simp [ne_of_gt hsqq]
    rw [hmul_eq]
    exact ⟨by nlinarith, by nlinarith⟩
  by_cases hm0 : 0 ≤ -m
  · obtain ⟨p, q', r, s, hd, hqm, hBm, hv⟩ := hpow_nat (-m).toNat
    have hpow_eq : ε ^ (-m).toNat = ε ^ (-m) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hm0]
    rw [hpow_eq] at hv
    exact ⟨p, q', r, s, hd, hqm, hBm, by rw [hv]; exact lt_of_lt_of_le hsqq hzpow_bounds.1,
      by rw [hv]; exact hzpow_bounds.1, by rw [hv]; exact hzpow_bounds.2⟩
  · obtain ⟨p, q', r, s, hd, hqm, hBm, hv⟩ := hpow_neg m.toNat
    have hm_nn : 0 ≤ m := by omega
    have hpow_eq : (ε⁻¹) ^ m.toNat = ε ^ (-m) := by
      rw [inv_pow, ← zpow_natCast, Int.toNat_of_nonneg hm_nn, zpow_neg]
    rw [hpow_eq] at hv
    exact ⟨p, q', r, s, hd, hqm, hBm, by rw [hv]; exact lt_of_lt_of_le hsqq hzpow_bounds.1,
      by rw [hv]; exact hzpow_bounds.1, by rw [hv]; exact hzpow_bounds.2⟩

/- ### 3. Injectivity & 4-sector bound on coprime rootConv sum -/

private lemma eq_B_of_same_col {A0 C0 q B1 B2 p r q1 s1 q2 s2 : ℤ}
    (hq : 0 < q) (hB1_lo : 0 ≤ B1) (hB1_hi : B1 < q) (hB2_lo : 0 ≤ B2) (hB2_hi : B2 < q)
    (hd1 : p * s1 - q1 * r = 1) (hd2 : p * s2 - q2 * r = 1)
    (hq_eq : q = A0 * p ^ 2 + C0 * r ^ 2)
    (hB1_eq : B1 = A0 * p * q1 + C0 * r * s1)
    (hB2_eq : B2 = A0 * p * q2 + C0 * r * s2) :
    B1 = B2 := by
  have hpB : p * (B1 - B2) = q * (q1 - q2) := by
    linear_combination p * hB1_eq - p * hB2_eq - (q1 - q2) * hq_eq + C0 * r * (hd1 - hd2)
  have hrB : r * (B1 - B2) = q * (s1 - s2) := by
    linear_combination r * hB1_eq - r * hB2_eq - (s1 - s2) * hq_eq - A0 * p * (hd1 - hd2)
  have hdiff : B1 - B2 = q * (s1 * (q1 - q2) - q1 * (s1 - s2)) := by
    linear_combination s1 * hpB - q1 * hrB - (B1 - B2) * hd1
  have habs : |B1 - B2| < q := by rw [abs_lt]; omega
  set k : ℤ := s1 * (q1 - q2) - q1 * (s1 - s2)
  have hk0 : k = 0 := by
    have : |k| * q < q := by
      rw [hdiff, abs_mul, abs_of_pos hq, mul_comm] at habs; exact habs
    nlinarith [abs_nonneg k]
  rw [hk0, mul_zero] at hdiff
  omega

private lemma eq_g_of_same_scaled_col {g1 g2 p1 r1 q1 s1 p2 r2 q2 s2 : ℤ}
    (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hd1 : p1 * s1 - q1 * r1 = 1) (hd2 : p2 * s2 - q2 * r2 = 1)
    (hp : g1 * p1 = g2 * p2) (hr : g1 * r1 = g2 * r2) :
    g1 = g2 ∧ p1 = p2 ∧ r1 = r2 := by
  have h21 : g2 ∣ g1 := ⟨p2 * s1 - r2 * q1, by linear_combination -g1 * hd1 + s1 * hp - q1 * hr⟩
  have h12 : g1 ∣ g2 := ⟨p1 * s2 - r1 * q2, by linear_combination -g2 * hd2 - s2 * hp + q2 * hr⟩
  have hg_eq : g1 = g2 := Int.dvd_antisymm (le_of_lt hg1) (le_of_lt hg2) h12 h21
  subst hg_eq
  have hp_eq : p1 = p2 := mul_left_cancel₀ (ne_of_gt hg1) hp
  have hr_eq : r1 = r2 := mul_left_cancel₀ (ne_of_gt hg1) hr
  exact ⟨rfl, hp_eq, hr_eq⟩

/- Sector index parameters: 0 -> (1, 2n), 1 -> (2n, 1), 2 -> (2, n), 3 -> (n, 2). -/

private def secA (n : ℕ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2 * (n : ℤ)
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => (n : ℤ)

private def secB (n : ℕ) : Fin 4 → ℤ
  | ⟨0, _⟩ => 2 * (n : ℤ)
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => (n : ℤ)
  | ⟨3, _⟩ => 2

set_option maxHeartbeats 600000 in
lemma sum_coprime_rootConv_le {n Y : ℕ} (hn199 : 199 < n) (hn_odd : n % 2 = 1) (hY : 1 ≤ Y)
    (hzero : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ^ 2 + 1 < 2 * n → ∀ y : ℕ, y ^ 2 % p ≠ (2 * n) % p)
    (hred : ∀ (A B C : ℤ), A ≠ 0 → B ^ 2 - A * C = 2 * (n : ℤ) →
      ∃ A' B' C' : ℤ, QFormEquiv A B C A' B' C' ∧ 0 < A'.natAbs ∧ A'.natAbs ^ 2 ≤ 2 * n)
    {u0 v0 : ℤ} (hu0 : 0 < u0) (hv0 : 0 < v0) (hpell : u0 ^ 2 - 2 * (n : ℤ) * v0 ^ 2 = 1)
    (hsec_x : ∀ {A B ε Yr : ℝ}, 0 < A → 0 < B → 1 < ε → 0 < Yr →
      ∀ S : Finset (ℤ × ℤ),
        (∀ p ∈ S, p.1 % 2 ≠ 0 ∧ 0 < A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ∧
          A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ≤ Yr ∧
          0 < Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
          Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2) ≤ Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
          Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) < ε * Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2)) →
        (S.card : ℝ) ≤ Yr * Real.log ε / (4 * Real.sqrt (A * B)) +
          (((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Yr / B) + 1 + Real.sqrt (Yr / A) / 2))
    (hsec_y : ∀ {A B ε Yr : ℝ}, 0 < A → 0 < B → 1 < ε → 0 < Yr →
      ∀ S : Finset (ℤ × ℤ),
        (∀ p ∈ S, p.2 % 2 ≠ 0 ∧ 0 < A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ∧
          A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2 ≤ Yr ∧
          0 < Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
          Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2) ≤ Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) ∧
          Real.sqrt A * (p.1 : ℝ) + Real.sqrt B * (p.2 : ℝ) < ε * Real.sqrt (A * (p.1 : ℝ) ^ 2 - B * (p.2 : ℝ) ^ 2)) →
        (S.card : ℝ) ≤ Yr * Real.log ε / (4 * Real.sqrt (A * B)) +
          (((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt (Yr / B) + 1 + Real.sqrt (Yr / A))) :
    let ε : ℝ := (u0 : ℝ) + (v0 : ℝ) * Real.sqrt (2 * (n : ℝ))
    (∑ m' ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m (2 * n)), (rootConv n m' : ℝ)) ≤
      (Y : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) + 4 * (ε + 2) * Real.sqrt (Y : ℝ) := by
  intro ε
  have hn_pos : 0 < n := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hε_gt1 : 1 < ε := by
    have hu : (1 : ℝ) ≤ (u0 : ℝ) := by exact_mod_cast hu0
    have hv : (0 : ℝ) < (v0 : ℝ) := by exact_mod_cast hv0
    have hsn : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    dsimp [ε]; nlinarith
  let CopY := (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m (2 * n))
  let Triples : Finset (ℕ × ℕ × ℕ) :=
    CopY.biUnion fun m' =>
      (m'.divisors.filter (fun g => g ^ 2 ∣ m')).biUnion fun g =>
        ((Finset.range (m' / g ^ 2)).filter (fun B => B ^ 2 % (m' / g ^ 2) = (2 * n) % (m' / g ^ 2))).image
          fun B => (m', g, B)
  have hcard_triples : Triples.card = ∑ m' ∈ CopY, rootConv n m' := by
    dsimp [Triples]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m' _ => ?_
      unfold rootConv
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g _ => ?_
        unfold rootCount
        exact Finset.card_image_of_injective _ (fun _ _ h => by injection h with _ h2; injection h2)
      · intro g1 _ g2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2
        exact hne (by injection h2 with _ h2'; injection h2' with hg _; exact hg.symm)
    · intro m1 _ m2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨_, _, ht1'⟩ := Finset.mem_biUnion.mp ht1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht1'
      obtain ⟨_, _, ht2'⟩ := Finset.mem_biUnion.mp ht2
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp ht2'
      exact hne (by injection h2 with hm _; exact hm.symm)
  -- Existence of sector representation for every triple t ∈ Triples
  have hexist : ∀ t : ℕ × ℕ × ℕ, t ∈ Triples →
      ∃ (idx : Fin 4) (p q1 r s : ℤ),
        p * s - q1 * r = 1 ∧
        ((t.1 / t.2.1 ^ 2 : ℕ) : ℤ) = secA n idx * p ^ 2 - secB n idx * r ^ 2 ∧
        (t.2.2 : ℤ) = secA n idx * p * q1 - secB n idx * r * s ∧
        0 < Real.sqrt (secA n idx : ℝ) * ((t.2.1 : ℤ) * p : ℝ) + Real.sqrt (secB n idx : ℝ) * ((t.2.1 : ℤ) * r : ℝ) ∧
        Real.sqrt (t.1 : ℝ) ≤
          Real.sqrt (secA n idx : ℝ) * ((t.2.1 : ℤ) * p : ℝ) + Real.sqrt (secB n idx : ℝ) * ((t.2.1 : ℤ) * r : ℝ) ∧
        Real.sqrt (secA n idx : ℝ) * ((t.2.1 : ℤ) * p : ℝ) + Real.sqrt (secB n idx : ℝ) * ((t.2.1 : ℤ) * r : ℝ) <
          ε * Real.sqrt (t.1 : ℝ) := by
    intro ⟨m', g, B⟩ ht
    simp only [Triples, CopY, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc, Nat.mem_divisors, Finset.mem_range] at ht
    obtain ⟨m1, ⟨⟨hm1_ge, _⟩, _⟩, g1, ⟨⟨hg1d, _⟩, hg1sq⟩, B1, ⟨_, hB1mod⟩, heq⟩ := ht
    have hm_eq : m1 = m' := (Prod.mk.inj heq).1
    have hg_eq : g1 = g := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hB_eq : B1 = B := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst m1; subst g1; subst B1
    set q := m' / g ^ 2
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg1d (by omega)
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hg1sq) (by positivity)
    have hm'_eq : m' = g ^ 2 * q := (Nat.mul_div_cancel' hg1sq).symm
    have hdiv_z : (q : ℤ) ∣ (B : ℤ) ^ 2 - 2 * (n : ℤ) := by
      rw [← Int.modEq_iff_dvd]; exact_mod_cast hB1mod.symm
    obtain ⟨C, hC⟩ := hdiv_z
    have hdisc : (B : ℤ) ^ 2 - (q : ℤ) * C = 2 * (n : ℤ) := by linarith
    have hq_ne : (q : ℤ) ≠ 0 := by omega
    have hcan := sl2_canonical hn199 hn_odd hzero hred hq_ne hdisc
    have hmk : ∀ (idx : Fin 4), QFormEquiv (secA n idx) 0 (-(secB n idx)) (q : ℤ) (B : ℤ) C →
        ∃ (p q1 r s : ℤ),
          p * s - q1 * r = 1 ∧
          (q : ℤ) = secA n idx * p ^ 2 - secB n idx * r ^ 2 ∧
          (B : ℤ) = secA n idx * p * q1 - secB n idx * r * s ∧
          0 < Real.sqrt (secA n idx : ℝ) * ((g : ℤ) * p : ℝ) + Real.sqrt (secB n idx : ℝ) * ((g : ℤ) * r : ℝ) ∧
          Real.sqrt (m' : ℝ) ≤
            Real.sqrt (secA n idx : ℝ) * ((g : ℤ) * p : ℝ) + Real.sqrt (secB n idx : ℝ) * ((g : ℤ) * r : ℝ) ∧
          Real.sqrt (secA n idx : ℝ) * ((g : ℤ) * p : ℝ) + Real.sqrt (secB n idx : ℝ) * ((g : ℤ) * r : ℝ) <
            ε * Real.sqrt (m' : ℝ) := by
      intro idx hqform
      have hA_pos : 0 < secA n idx := by fin_cases idx <;> dsimp [secA] <;> omega
      have hB_pos : 0 < secB n idx := by fin_cases idx <;> dsimp [secB] <;> omega
      have hAC : secA n idx * (-(secB n idx)) = -(2 * (n : ℤ)) := by
        fin_cases idx <;> dsimp [secA, secB] <;> ring
      obtain ⟨p, q1, r, s, hd, hqm, hBm, hpos, hlo, hhi⟩ :=
        unit_normalize_pos hn_pos (by omega : (0 : ℤ) < (q : ℤ)) hA_pos (by omega) hAC hu0 hv0 hpell hqform
      have hneg_neg : ((-(-(secB n idx)) : ℤ) : ℝ) = (secB n idx : ℝ) := by push_cast; ring
      rw [hneg_neg] at hpos hlo hhi
      have hsq_m' : Real.sqrt (m' : ℝ) = (g : ℝ) * Real.sqrt (q : ℝ) := by
        rw [hm'_eq]; push_cast
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg g)]
      have hlin_g : Real.sqrt (secA n idx : ℝ) * ((g : ℤ) * p : ℝ) +
          Real.sqrt (secB n idx : ℝ) * ((g : ℤ) * r : ℝ) =
          (g : ℝ) * (Real.sqrt (secA n idx : ℝ) * (p : ℝ) + Real.sqrt (secB n idx : ℝ) * (r : ℝ)) := by
        push_cast; ring
      have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      refine ⟨p, q1, r, s, hd, by linarith, by linarith, ?_, ?_, ?_⟩
      · rw [hlin_g]; exact mul_pos hg_r hpos
      · rw [hlin_g, hsq_m']; push_cast at hlo; exact mul_le_mul_of_nonneg_left hlo (le_of_lt hg_r)
      · rw [hlin_g, hsq_m']; dsimp only [ε]; push_cast at hhi; nlinarith
    rcases hcan with h0 | h1 | h2 | h3
    · obtain ⟨p, q1, r, s, h⟩ := hmk ⟨0, by omega⟩ h0; exact ⟨⟨0, by omega⟩, p, q1, r, s, h⟩
    · obtain ⟨p, q1, r, s, h⟩ := hmk ⟨1, by omega⟩ h1; exact ⟨⟨1, by omega⟩, p, q1, r, s, h⟩
    · obtain ⟨p, q1, r, s, h⟩ := hmk ⟨2, by omega⟩ h2; exact ⟨⟨2, by omega⟩, p, q1, r, s, h⟩
    · obtain ⟨p, q1, r, s, h⟩ := hmk ⟨3, by omega⟩ h3; exact ⟨⟨3, by omega⟩, p, q1, r, s, h⟩
  -- Choose canonical witness for each t ∈ Triples
  classical
  let pickIdx : (ℕ × ℕ × ℕ) → Fin 4 := fun t =>
    if h : t ∈ Triples then (hexist t h).choose else ⟨0, by omega⟩
  let pickP : (ℕ × ℕ × ℕ) → ℤ := fun t =>
    if h : t ∈ Triples then (hexist t h).choose_spec.choose else 0
  let pickQ1 : (ℕ × ℕ × ℕ) → ℤ := fun t =>
    if h : t ∈ Triples then (hexist t h).choose_spec.choose_spec.choose else 0
  let pickR : (ℕ × ℕ × ℕ) → ℤ := fun t =>
    if h : t ∈ Triples then (hexist t h).choose_spec.choose_spec.choose_spec.choose else 0
  let pickS : (ℕ × ℕ × ℕ) → ℤ := fun t =>
    if h : t ∈ Triples then (hexist t h).choose_spec.choose_spec.choose_spec.choose_spec.choose else 0
  have hpick_spec : ∀ t (ht : t ∈ Triples),
      pickP t * pickS t - pickQ1 t * pickR t = 1 ∧
      ((t.1 / t.2.1 ^ 2 : ℕ) : ℤ) = secA n (pickIdx t) * (pickP t) ^ 2 - secB n (pickIdx t) * (pickR t) ^ 2 ∧
      (t.2.2 : ℤ) = secA n (pickIdx t) * pickP t * pickQ1 t - secB n (pickIdx t) * pickR t * pickS t ∧
      0 < Real.sqrt (secA n (pickIdx t) : ℝ) * ((t.2.1 : ℤ) * pickP t : ℝ) +
          Real.sqrt (secB n (pickIdx t) : ℝ) * ((t.2.1 : ℤ) * pickR t : ℝ) ∧
      Real.sqrt (t.1 : ℝ) ≤
        Real.sqrt (secA n (pickIdx t) : ℝ) * ((t.2.1 : ℤ) * pickP t : ℝ) +
        Real.sqrt (secB n (pickIdx t) : ℝ) * ((t.2.1 : ℤ) * pickR t : ℝ) ∧
      Real.sqrt (secA n (pickIdx t) : ℝ) * ((t.2.1 : ℤ) * pickP t : ℝ) +
      Real.sqrt (secB n (pickIdx t) : ℝ) * ((t.2.1 : ℤ) * pickR t : ℝ) <
        ε * Real.sqrt (t.1 : ℝ) := by
    intro t ht
    simp only [pickIdx, pickP, pickQ1, pickR, pickS, dif_pos ht]
    exact (hexist t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let φ : (ℕ × ℕ × ℕ) → (ℤ × ℤ) := fun t => ((t.2.1 : ℤ) * pickP t, (t.2.1 : ℤ) * pickR t)
  -- Partition Triples by pickIdx into 4 parts
  have hpart : Triples.card = ∑ i : Fin 4, (Triples.filter (fun t => pickIdx t = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t; simp
    · intro i1 _ i2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro t _ h1 h2; exact hne (h1.symm.trans h2)
  -- Helper extracting membership properties of t ∈ Triples
  have ht_props : ∀ t ∈ Triples,
      1 ≤ t.1 ∧ t.1 ≤ Y ∧ Nat.Coprime t.1 (2 * n) ∧ 0 < t.2.1 ∧ t.2.1 ^ 2 ∣ t.1 ∧ t.2.2 < t.1 / t.2.1 ^ 2 := by
    intro ⟨m', g, B⟩ ht
    simp only [Triples, CopY, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc, Nat.mem_divisors, Finset.mem_range] at ht
    obtain ⟨m1, ⟨⟨h1, h2⟩, hcop⟩, g1, ⟨⟨hg1d, _⟩, hg1sq⟩, B1, ⟨hBlt, _⟩, heq⟩ := ht
    injection heq with hm_eq hrest; injection hrest with hg_eq hB_eq
    subst hm_eq hg_eq hB_eq
    exact ⟨h1, h2, hcop, Nat.pos_of_dvd_of_pos hg1d (by omega), hg1sq, hBlt⟩
  -- For each i : Fin 4, φ is injective on Ti = Triples.filter (pickIdx · = i)
  have hcard_i : ∀ i : Fin 4,
      ((Triples.filter (fun t => pickIdx t = i)).card : ℝ) ≤
        (Y : ℝ) * Real.log ε / (4 * Real.sqrt (2 * (n : ℝ))) + (ε + 2) * Real.sqrt (Y : ℝ) := by
    intro i
    let Ti := Triples.filter (fun t => pickIdx t = i)
    let Si : Finset (ℤ × ℤ) := Ti.image φ
    have hinj : Set.InjOn φ (Ti : Set (ℕ × ℕ × ℕ)) := by
      intro t1 ht1 t2 ht2 heq
      obtain ⟨ht1T, hi1⟩ := Finset.mem_filter.mp ht1
      obtain ⟨ht2T, hi2⟩ := Finset.mem_filter.mp ht2
      obtain ⟨hm1_ge, _, _, hg1_pos, hg1_sq, hB1_lt⟩ := ht_props t1 ht1T
      obtain ⟨hm2_ge, _, _, hg2_pos, hg2_sq, hB2_lt⟩ := ht_props t2 ht2T
      obtain ⟨hd1, hq1, hB1, _, _, _⟩ := hpick_spec t1 ht1T
      obtain ⟨hd2, hq2, hB2, _, _, _⟩ := hpick_spec t2 ht2T
      rw [hi1] at hq1 hB1
      rw [hi2] at hq2 hB2
      have hfst : (t1.2.1 : ℤ) * pickP t1 = (t2.2.1 : ℤ) * pickP t2 := congrArg Prod.fst heq
      have hsnd : (t1.2.1 : ℤ) * pickR t1 = (t2.2.1 : ℤ) * pickR t2 := congrArg Prod.snd heq
      obtain ⟨hg_eq_z, hp_eq, hr_eq⟩ :=
        eq_g_of_same_scaled_col (by omega) (by omega) hd1 hd2 hfst hsnd
      have hg_eq : t1.2.1 = t2.2.1 := by exact_mod_cast hg_eq_z
      have hq_eq_z : ((t1.1 / t1.2.1 ^ 2 : ℕ) : ℤ) = ((t2.1 / t2.2.1 ^ 2 : ℕ) : ℤ) := by
        rw [hq1, hq2, hp_eq, hr_eq]
      have hq_eq : t1.1 / t1.2.1 ^ 2 = t2.1 / t2.2.1 ^ 2 := by exact_mod_cast hq_eq_z
      have hm_eq : t1.1 = t2.1 := by
        calc
          t1.1 = t1.2.1 ^ 2 * (t1.1 / t1.2.1 ^ 2) := (Nat.mul_div_cancel' hg1_sq).symm
          _ = t2.2.1 ^ 2 * (t2.1 / t2.2.1 ^ 2) := by rw [hq_eq, hg_eq]
          _ = t2.1 := Nat.mul_div_cancel' hg2_sq
      have hq_pos : 0 < t1.1 / t1.2.1 ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hg1_sq) (by positivity)
      have hd2' : pickP t1 * pickS t2 - pickQ1 t2 * pickR t1 = 1 := by rwa [hp_eq, hr_eq]
      have hB2' : (t2.2.2 : ℤ) = secA n i * pickP t1 * pickQ1 t2 + -(secB n i) * pickR t1 * pickS t2 := by
        rw [hp_eq, hr_eq]; linarith
      have hB_eq_z : (t1.2.2 : ℤ) = (t2.2.2 : ℤ) := by
        refine eq_B_of_same_col (A0 := secA n i) (C0 := -(secB n i)) (q := ((t1.1 / t1.2.1 ^ 2 : ℕ) : ℤ))
          (by omega) (Nat.cast_nonneg _) (by exact_mod_cast hB1_lt) (Nat.cast_nonneg _)
          (by rw [hq_eq]; exact_mod_cast hB2_lt) hd1 hd2' (by linarith) (by linarith) hB2'
      have hB_eq : t1.2.2 = t2.2.2 := by exact_mod_cast hB_eq_z
      rcases t1 with ⟨m1, g1, b1⟩; rcases t2 with ⟨m2, g2, b2⟩
      dsimp only at hm_eq hg_eq hB_eq; subst hm_eq hg_eq hB_eq; rfl
    have hcard_eq : Ti.card = Si.card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hn_r199 : (199 : ℝ) < (n : ℝ) := by exact_mod_cast hn199
    have hA_pos : (0 : ℝ) < (secA n i : ℝ) := by fin_cases i <;> dsimp [secA] <;> positivity
    have hB_pos : (0 : ℝ) < (secB n i : ℝ) := by fin_cases i <;> dsimp [secB] <;> positivity
    have hA_ge1 : (1 : ℝ) ≤ (secA n i : ℝ) := by
      fin_cases i <;> dsimp [secA] <;> push_cast <;> linarith
    have hB_ge1 : (1 : ℝ) ≤ (secB n i : ℝ) := by
      fin_cases i <;> dsimp [secB] <;> push_cast <;> linarith
    have hAB : (secA n i : ℝ) * (secB n i : ℝ) = 2 * (n : ℝ) := by
      fin_cases i <;> dsimp [secA, secB] <;> push_cast <;> ring
    have hnorm_prop : ∀ pt ∈ Si,
        0 < (secA n i : ℝ) * (pt.1 : ℝ) ^ 2 - (secB n i : ℝ) * (pt.2 : ℝ) ^ 2 ∧
        (secA n i : ℝ) * (pt.1 : ℝ) ^ 2 - (secB n i : ℝ) * (pt.2 : ℝ) ^ 2 ≤ (Y : ℝ) ∧
        0 < Real.sqrt (secA n i : ℝ) * (pt.1 : ℝ) + Real.sqrt (secB n i : ℝ) * (pt.2 : ℝ) ∧
        Real.sqrt ((secA n i : ℝ) * (pt.1 : ℝ) ^ 2 - (secB n i : ℝ) * (pt.2 : ℝ) ^ 2) ≤
          Real.sqrt (secA n i : ℝ) * (pt.1 : ℝ) + Real.sqrt (secB n i : ℝ) * (pt.2 : ℝ) ∧
        Real.sqrt (secA n i : ℝ) * (pt.1 : ℝ) + Real.sqrt (secB n i : ℝ) * (pt.2 : ℝ) <
          ε * Real.sqrt ((secA n i : ℝ) * (pt.1 : ℝ) ^ 2 - (secB n i : ℝ) * (pt.2 : ℝ) ^ 2) ∧
        (secA n i * pt.1 ^ 2 - secB n i * pt.2 ^ 2) % 2 ≠ 0 := by
      intro pt hpt
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hpt
      obtain ⟨htT, hi⟩ := Finset.mem_filter.mp ht
      obtain ⟨hm_ge, hm_le, hcop, _, hg_sq, _⟩ := ht_props t htT
      obtain ⟨_, hq_eq, _, hpos, hlo, hhi⟩ := hpick_spec t htT
      rw [hi] at hq_eq hpos hlo hhi
      have hform_z : secA n i * (φ t).1 ^ 2 - secB n i * (φ t).2 ^ 2 = (t.1 : ℤ) := by
        dsimp [φ]
        have hm_eq : (t.1 : ℤ) = (t.2.1 : ℤ) ^ 2 * ((t.1 / t.2.1 ^ 2 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hg_sq).symm
        linear_combination (t.2.1 : ℤ) ^ 2 * (-hq_eq) - hm_eq
      have hform_r : (secA n i : ℝ) * ((φ t).1 : ℝ) ^ 2 - (secB n i : ℝ) * ((φ t).2 : ℝ) ^ 2 = (t.1 : ℝ) := by
        exact_mod_cast hform_z
      rw [hform_r, hform_z]
      have ht_odd : (t.1 : ℤ) % 2 ≠ 0 := by
        have h2 : Nat.Coprime t.1 2 := hcop.coprime_dvd_right (dvd_mul_right 2 n)
        have hodd : t.1 % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp h2)
        omega
      refine ⟨by exact_mod_cast (by omega : 0 < t.1), by exact_mod_cast hm_le, ?_, ?_, ?_, ht_odd⟩
      · simpa [φ] using hpos
      · simpa [φ] using hlo
      · simpa [φ] using hhi
    have herr_le : ((ε ^ 2 - 1) / (2 * ε)) * Real.sqrt ((Y : ℝ) / (secB n i : ℝ)) + 1 +
        Real.sqrt ((Y : ℝ) / (secA n i : ℝ)) ≤ (ε + 2) * Real.sqrt (Y : ℝ) := by
      have h1 : (ε ^ 2 - 1) / (2 * ε) ≤ ε := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hsY_ge1 : 1 ≤ Real.sqrt (Y : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hY)
      have hsB_ge1 : 1 ≤ Real.sqrt (secB n i : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hB_ge1
      have hsA_ge1 : 1 ≤ Real.sqrt (secA n i : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA_ge1
      have hqB : Real.sqrt ((Y : ℝ) / (secB n i : ℝ)) ≤ Real.sqrt (Y : ℝ) := by
        rw [Real.sqrt_div (le_of_lt hY_pos)]
        exact div_le_self (Real.sqrt_nonneg _) hsB_ge1
      have hqA : Real.sqrt ((Y : ℝ) / (secA n i : ℝ)) ≤ Real.sqrt (Y : ℝ) := by
        rw [Real.sqrt_div (le_of_lt hY_pos)]
        exact div_le_self (Real.sqrt_nonneg _) hsA_ge1
      have hε2_nn : 0 ≤ (ε ^ 2 - 1) / (2 * ε) := by
        have : 0 ≤ ε ^ 2 - 1 := by nlinarith
        positivity
      nlinarith
    fin_cases i
    · -- i = 0: (1, 2n), x is odd
      have hbound := hsec_x hA_pos hB_pos hε_gt1 hY_pos Si (fun pt hpt => by
        obtain ⟨h1, h2, h3, h4, h5, hodd⟩ := hnorm_prop pt hpt
        dsimp [secA, secB] at hodd
        have hxodd : pt.1 % 2 ≠ 0 := by
          intro he
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero he
          have : 1 * pt.1 ^ 2 - 2 * (n : ℤ) * pt.2 ^ 2 = 2 * (2 * k ^ 2 - (n : ℤ) * pt.2 ^ 2) := by
            rw [hk]; ring
          rw [this] at hodd; omega
        exact ⟨hxodd, h1, h2, h3, h4, h5⟩)
      rw [hAB] at hbound
      have hsA_nn : 0 ≤ Real.sqrt ((Y : ℝ) / (secA n ⟨0, by omega⟩ : ℝ)) := Real.sqrt_nonneg _
      linarith
    · -- i = 1: (2n, 1), y is odd
      have hbound := hsec_y hA_pos hB_pos hε_gt1 hY_pos Si (fun pt hpt => by
        obtain ⟨h1, h2, h3, h4, h5, hodd⟩ := hnorm_prop pt hpt
        dsimp [secA, secB] at hodd
        have hyodd : pt.2 % 2 ≠ 0 := by
          intro he
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero he
          have : 2 * (n : ℤ) * pt.1 ^ 2 - 1 * pt.2 ^ 2 = 2 * ((n : ℤ) * pt.1 ^ 2 - 2 * k ^ 2) := by
            rw [hk]; ring
          rw [this] at hodd; omega
        exact ⟨hyodd, h1, h2, h3, h4, h5⟩)
      rw [hAB] at hbound; linarith
    · -- i = 2: (2, n), y is odd
      have hbound := hsec_y hA_pos hB_pos hε_gt1 hY_pos Si (fun pt hpt => by
        obtain ⟨h1, h2, h3, h4, h5, hodd⟩ := hnorm_prop pt hpt
        dsimp [secA, secB] at hodd
        have hyodd : pt.2 % 2 ≠ 0 := by
          intro he
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero he
          have : 2 * pt.1 ^ 2 - (n : ℤ) * pt.2 ^ 2 = 2 * (pt.1 ^ 2 - 2 * (n : ℤ) * k ^ 2) := by
            rw [hk]; ring
          rw [this] at hodd; omega
        exact ⟨hyodd, h1, h2, h3, h4, h5⟩)
      rw [hAB] at hbound; linarith
    · -- i = 3: (n, 2), x is odd
      have hbound := hsec_x hA_pos hB_pos hε_gt1 hY_pos Si (fun pt hpt => by
        obtain ⟨h1, h2, h3, h4, h5, hodd⟩ := hnorm_prop pt hpt
        dsimp [secA, secB] at hodd
        have hxodd : pt.1 % 2 ≠ 0 := by
          intro he
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero he
          have : (n : ℤ) * pt.1 ^ 2 - 2 * pt.2 ^ 2 = 2 * (2 * (n : ℤ) * k ^ 2 - pt.2 ^ 2) := by
            rw [hk]; ring
          rw [this] at hodd; omega
        exact ⟨hxodd, h1, h2, h3, h4, h5⟩)
      rw [hAB] at hbound
      have hsA_nn : 0 ≤ Real.sqrt ((Y : ℝ) / (secA n ⟨3, by omega⟩ : ℝ)) := Real.sqrt_nonneg _
      linarith
  have hsum_cast : (∑ m' ∈ CopY, (rootConv n m' : ℝ)) = (Triples.card : ℝ) := by
    rw [hcard_triples, Nat.cast_sum]
  rw [hsum_cast, hpart, Nat.cast_sum]
  calc
    ∑ i : Fin 4, ((Triples.filter (fun t => pickIdx t = i)).card : ℝ)
        ≤ ∑ _i : Fin 4, ((Y : ℝ) * Real.log ε / (4 * Real.sqrt (2 * (n : ℝ))) + (ε + 2) * Real.sqrt (Y : ℝ)) :=
          Finset.sum_le_sum (fun i _ => hcard_i i)
    _ = (Y : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) + 4 * (ε + 2) * Real.sqrt (Y : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/- ### 4. Summing over 2^i * n^j ≤ X -/

private lemma geom_sum_le_inv (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq (ne_of_lt hr1)]
  have : r ^ N - 1 ≥ -1 := by linarith [pow_nonneg hr0 N]
  rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by field_simp [ne_of_gt h1mr, ne_of_lt (sub_neg.mpr hr1)]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (le_of_lt h1mr)

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    have hnn_inter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, g b := Finset.sum_nonneg (fun b _ => hg b)
    linarith

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

lemma sum_convOne_le_asymptotic {f : ℕ → ℤ} {n : ℕ} (hn : n.Prime) (hn199 : 199 < n)
    {ε : ℝ} (hε : 1 < ε)
    (hnn : ∀ m, 0 ≤ convOne f m)
    (hmul2n : ∀ i j m, Nat.Coprime m (2 * n) → convOne f (2 ^ i * n ^ j * m) = convOne f m)
    (hcop_bound : ∀ Y : ℕ, 1 ≤ Y →
      (∑ m' ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m (2 * n)), (convOne f m' : ℝ)) ≤
        (Y : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) + 4 * (ε + 2) * Real.sqrt (Y : ℝ))
    (X : ℕ) (hX : 1 ≤ X) :
    (∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ)) ≤
      (4 * (n : ℝ) / ((n : ℝ) - 1) * Real.log ε / Real.sqrt (8 * (n : ℝ))) * (X : ℝ) +
      32 * (ε + 2) * Real.sqrt (X : ℝ) := by
  have hn2 : n ≠ 2 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  let L : ℕ := Nat.log 2 X + 1
  let IJ : Finset (ℕ × ℕ) := (Finset.range L ×ˢ Finset.range L).filter (fun p => 2 ^ p.1 * n ^ p.2 ≤ X)
  let Cop (Y : ℕ) := (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m (2 * n))
  -- Every m ∈ Icc 1 X factors into (i, j) ∈ IJ and m' ∈ Cop (X / (2^i * n^j))
  have hcover : Finset.Icc 1 X ⊆
      IJ.biUnion (fun p => (Cop (X / (2 ^ p.1 * n ^ p.2))).image (fun m' => 2 ^ p.1 * n ^ p.2 * m')) := by
    intro m hm
    obtain ⟨hm1, hmX⟩ := Finset.mem_Icc.mp hm
    have hm0 : m ≠ 0 := by omega
    let i := m.factorization 2
    let j := m.factorization n
    have hi_dvd : 2 ^ i ∣ m := Nat.ordProj_dvd m 2
    have hj_dvd : n ^ j ∣ m := Nat.ordProj_dvd m n
    have hcop_2n : Nat.Coprime (2 ^ i) (n ^ j) :=
      ((Nat.coprime_primes Nat.prime_two hn).mpr hn2.symm).pow i j
    have hij_dvd : 2 ^ i * n ^ j ∣ m := hcop_2n.mul_dvd_of_dvd_of_dvd hi_dvd hj_dvd
    let m' := m / (2 ^ i * n ^ j)
    have hm_eq : 2 ^ i * n ^ j * m' = m := Nat.mul_div_cancel' hij_dvd
    have hij_pos : 0 < 2 ^ i * n ^ j := by positivity
    have hij_le_X : 2 ^ i * n ^ j ≤ X := le_trans (Nat.le_of_dvd (by omega) hij_dvd) hmX
    have hi_lt : i < L := Nat.lt_succ_iff.mpr (Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hij_le_X))
    have hj_lt : j < L := by
      have h2j : 2 ^ j ≤ n ^ j := Nat.pow_le_pow_left (by omega) j
      have hnj_le : n ^ j ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hij_le_X
      exact Nat.lt_succ_iff.mpr (Nat.le_log_of_pow_le (by norm_num) (le_trans h2j hnj_le))
    have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hij_dvd) hij_pos
    have hm'_le : m' ≤ X / (2 ^ i * n ^ j) := Nat.div_le_div_right hmX
    have hm'_cop2 : Nat.Coprime m' 2 := by
      refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
      intro h2
      have : 2 ^ (i + 1) ∣ m := by
        obtain ⟨k, hk⟩ := h2
        refine ⟨n ^ j * k, ?_⟩
        rw [← hm_eq, hk, pow_succ]; ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp this
      omega
    have hm'_copn : Nat.Coprime m' n := by
      refine (hn.coprime_iff_not_dvd.mpr ?_).symm
      intro hnd
      have : n ^ (j + 1) ∣ m := by
        obtain ⟨k, hk⟩ := hnd
        refine ⟨2 ^ i * k, ?_⟩
        rw [← hm_eq, hk, pow_succ]; ring
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hn hm0).mp this
      omega
    have hm'_cop : Nat.Coprime m' (2 * n) := hm'_cop2.mul_right hm'_copn
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), ?_, Finset.mem_image.mpr ⟨m', ?_, hm_eq⟩⟩
    · simp only [IJ, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hi_lt, hj_lt⟩, hij_le_X⟩
    · simp only [Cop, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm'_pos, hm'_le⟩, hm'_cop⟩
  have hsum_le1 : (∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ)) ≤
      ∑ p ∈ IJ, ∑ m' ∈ Cop (X / (2 ^ p.1 * n ^ p.2)), (convOne f m' : ℝ) := by
    calc
      ∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ)
          ≤ ∑ m ∈ IJ.biUnion (fun p => (Cop (X / (2 ^ p.1 * n ^ p.2))).image (fun m' => 2 ^ p.1 * n ^ p.2 * m')),
              (convOne f m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun m _ _ => by exact_mod_cast hnn m)
      _ ≤ ∑ p ∈ IJ, ∑ m ∈ (Cop (X / (2 ^ p.1 * n ^ p.2))).image (fun m' => 2 ^ p.1 * n ^ p.2 * m'),
              (convOne f m : ℝ) :=
            sum_biUnion_le_nonneg IJ _ (fun m => (convOne f m : ℝ)) (fun m => by exact_mod_cast hnn m)
      _ = ∑ p ∈ IJ, ∑ m' ∈ Cop (X / (2 ^ p.1 * n ^ p.2)), (convOne f m' : ℝ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have hinj : Function.Injective (fun m' => 2 ^ p.1 * n ^ p.2 * m') :=
              mul_right_injective₀ (by positivity)
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
            refine Finset.sum_congr rfl fun m' hm' => ?_
            have hcop := (Finset.mem_filter.mp hm').2
            exact_mod_cast hmul2n p.1 p.2 m' hcop
  have hlogε_nn : 0 ≤ Real.log ε := le_of_lt (Real.log_pos hε)
  have hsum_le2 : (∑ p ∈ IJ, ∑ m' ∈ Cop (X / (2 ^ p.1 * n ^ p.2)), (convOne f m' : ℝ)) ≤
      (X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) *
        (∑ p ∈ Finset.range L ×ˢ Finset.range L, (1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2) +
      4 * (ε + 2) * Real.sqrt (X : ℝ) *
        (∑ p ∈ Finset.range L ×ˢ Finset.range L, (3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) := by
    have hstep : ∀ p ∈ IJ,
        (∑ m' ∈ Cop (X / (2 ^ p.1 * n ^ p.2)), (convOne f m' : ℝ)) ≤
          (X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) * ((1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2) +
          4 * (ε + 2) * Real.sqrt (X : ℝ) * ((3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) := by
      intro p hp
      have hp_le : 2 ^ p.1 * n ^ p.2 ≤ X := (Finset.mem_filter.mp hp).2
      have hY_ge1 : 1 ≤ X / (2 ^ p.1 * n ^ p.2) := Nat.div_pos hp_le (by positivity)
      have hb := hcop_bound (X / (2 ^ p.1 * n ^ p.2)) hY_ge1
      have hdiv_le : ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) ≤ (X : ℝ) / ((2 : ℝ) ^ p.1 * (n : ℝ) ^ p.2) := by
        have hmul_le : (2 ^ p.1 * n ^ p.2) * (X / (2 ^ p.1 * n ^ p.2)) ≤ X := Nat.mul_div_le X _
        have hmul_r : ((2 : ℝ) ^ p.1 * (n : ℝ) ^ p.2) * ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast hmul_le
        exact (le_div_iff₀' (by positivity)).mpr hmul_r
      have hterm1 : ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) ≤
          (X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) * ((1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2) := by
        have h1 : ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) * (Real.log ε / Real.sqrt (2 * (n : ℝ))) ≤
            ((X : ℝ) / ((2 : ℝ) ^ p.1 * (n : ℝ) ^ p.2)) * (Real.log ε / Real.sqrt (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        have hlhs : ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) =
            ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) * (Real.log ε / Real.sqrt (2 * (n : ℝ))) := by ring
        have hrhs : ((X : ℝ) / ((2 : ℝ) ^ p.1 * (n : ℝ) ^ p.2)) * (Real.log ε / Real.sqrt (2 * (n : ℝ))) =
            (X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) * ((1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2) := by
          rw [one_div_pow, one_div_pow]; field_simp
        linarith
      have hterm2 : Real.sqrt ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) ≤
          Real.sqrt (X : ℝ) * ((3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) := by
        have hs1 : Real.sqrt ((X / (2 ^ p.1 * n ^ p.2) : ℕ) : ℝ) ≤
            Real.sqrt ((X : ℝ) / ((2 : ℝ) ^ p.1 * (n : ℝ) ^ p.2)) := Real.sqrt_le_sqrt hdiv_le
        have hs2 : Real.sqrt ((X : ℝ) / ((2 : ℝ) ^ p.1 * (n : ℝ) ^ p.2)) =
            Real.sqrt (X : ℝ) * ((1 / Real.sqrt 2) ^ p.1 * (1 / Real.sqrt (n : ℝ)) ^ p.2) := by
          rw [Real.sqrt_div (le_of_lt hX_pos), Real.sqrt_mul (by positivity),
            sqrt_pow_nat (by norm_num) p.1, sqrt_pow_nat (le_of_lt hn_pos) p.2,
            one_div_pow, one_div_pow]
          field_simp
        have h2_le : 1 / Real.sqrt 2 ≤ 3 / 4 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
          have : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 2]
        have hn_le : 1 / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
          have hs_ge2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := by
            rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
            exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ n))
          exact one_div_le_one_div_of_le (by norm_num) hs_ge2
        have hp1 : (1 / Real.sqrt 2) ^ p.1 ≤ (3 / 4 : ℝ) ^ p.1 := pow_le_pow_left₀ (by positivity) h2_le p.1
        have hp2 : (1 / Real.sqrt (n : ℝ)) ^ p.2 ≤ (1 / 2 : ℝ) ^ p.2 := pow_le_pow_left₀ (by positivity) hn_le p.2
        have hmul : (1 / Real.sqrt 2) ^ p.1 * (1 / Real.sqrt (n : ℝ)) ^ p.2 ≤
            (3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 :=
          mul_le_mul hp1 hp2 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (X : ℝ))
        linarith
      nlinarith
    calc
      ∑ p ∈ IJ, ∑ m' ∈ Cop (X / (2 ^ p.1 * n ^ p.2)), (convOne f m' : ℝ)
          ≤ ∑ p ∈ IJ, ((X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) * ((1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2) +
              4 * (ε + 2) * Real.sqrt (X : ℝ) * ((3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2)) :=
            Finset.sum_le_sum hstep
      _ ≤ ∑ p ∈ Finset.range L ×ˢ Finset.range L,
            ((X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) * ((1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2) +
              4 * (ε + 2) * Real.sqrt (X : ℝ) * ((3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hgeom1 : ∑ p ∈ Finset.range L ×ˢ Finset.range L, (1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2 ≤
      2 * ((n : ℝ) / ((n : ℝ) - 1)) := by
    rw [Finset.sum_product, ← Finset.sum_mul_sum]
    have hg1 : ∑ i ∈ Finset.range L, (1 / 2 : ℝ) ^ i ≤ 2 := by
      have := geom_sum_le_inv (1 / 2 : ℝ) (by norm_num) (by norm_num) L; linarith
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hg2 : ∑ j ∈ Finset.range L, (1 / (n : ℝ)) ^ j ≤ (n : ℝ) / ((n : ℝ) - 1) := by
      have h1 : (1 / (n : ℝ)) < 1 := by rw [div_lt_one hn_pos]; exact hn_gt1
      have := geom_sum_le_inv (1 / (n : ℝ)) (by positivity) h1 L
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      have heq : 1 / (1 - 1 / (n : ℝ)) = (n : ℝ) / ((n : ℝ) - 1) := by
        field_simp [ne_of_gt hn_pos, hn1_ne]
      linarith
    exact mul_le_mul hg1 hg2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
  have hgeom2 : ∑ p ∈ Finset.range L ×ˢ Finset.range L, (3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 ≤ 8 := by
    rw [Finset.sum_product, ← Finset.sum_mul_sum]
    have hg1 : ∑ i ∈ Finset.range L, (3 / 4 : ℝ) ^ i ≤ 4 := by
      have := geom_sum_le_inv (3 / 4 : ℝ) (by norm_num) (by norm_num) L; linarith
    have hg2 : ∑ j ∈ Finset.range L, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have := geom_sum_le_inv (1 / 2 : ℝ) (by norm_num) (by norm_num) L; linarith
    have := mul_le_mul hg1 hg2 (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    linarith
  have hsq8 : Real.sqrt (8 * (n : ℝ)) = 2 * Real.sqrt (2 * (n : ℝ)) := by
    rw [show (8 : ℝ) * (n : ℝ) = 4 * (2 * (n : ℝ)) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  have hmain_eq : (X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) * (2 * ((n : ℝ) / ((n : ℝ) - 1))) =
      (4 * (n : ℝ) / ((n : ℝ) - 1) * Real.log ε / Real.sqrt (8 * (n : ℝ))) * (X : ℝ) := by
    rw [hsq8]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have h199 : (199 : ℝ) < (n : ℝ) := by exact_mod_cast hn199
      linarith
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (n : ℝ))), hn1]
    ring
  have hterm1_bound : (X : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) *
      (∑ p ∈ Finset.range L ×ˢ Finset.range L, (1 / 2 : ℝ) ^ p.1 * (1 / (n : ℝ)) ^ p.2) ≤
      (4 * (n : ℝ) / ((n : ℝ) - 1) * Real.log ε / Real.sqrt (8 * (n : ℝ))) * (X : ℝ) := by
    rw [← hmain_eq]
    exact mul_le_mul_of_nonneg_left hgeom1 (by positivity)
  have hterm2_bound : 4 * (ε + 2) * Real.sqrt (X : ℝ) *
      (∑ p ∈ Finset.range L ×ˢ Finset.range L, (3 / 4 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2) ≤
      32 * (ε + 2) * Real.sqrt (X : ℝ) := by
    have := mul_le_mul_of_nonneg_left hgeom2 (show 0 ≤ 4 * (ε + 2) * Real.sqrt (X : ℝ) by positivity)
    linarith
  linarith

/- ### 5. Abel summation, Lχ definition, Dirichlet hyperbola limit, and L_one_upper -/

lemma abel_summation (f g : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Icc A B, f m * g m =
      (∑ k ∈ Finset.range (B + 1), f k) * g B - (∑ k ∈ Finset.range A, f k) * g A +
      ∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
      Finset.sum_range_succ]
    ring
  | succ B hAB ih =>
    have hIcc : Finset.Icc A (B + 1) = insert (B + 1) (Finset.Icc A B) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico A (B + 1) = insert B (Finset.Ico A B) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ (f := f) (B + 1)]
    ring

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ico A B, (g m - g (m + 1)) = g A - g B := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    have hIco : Finset.Ico A (B + 1) = insert B (Finset.Ico A B) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]; ring

lemma abel_decreasing_bound {f g : ℕ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, f k| ≤ M)
    {A B : ℕ} (hAB : A ≤ B)
    (hanti : ∀ m ∈ Finset.Ico A B, g (m + 1) ≤ g m)
    (hgB : 0 ≤ g B) :
    |∑ m ∈ Finset.Icc A B, f m * g m| ≤ 2 * M * g A := by
  rw [abel_summation f g A B hAB]
  have hgA : 0 ≤ g A := by
    have hmono : ∀ k, A ≤ k → k ≤ B → g B ≤ g k := by
      intro k hAk hkB
      have : ∀ d, k + d ≤ B → g (k + d) ≤ g k := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hle
          have hstep := hanti (k + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have hprev := ihd (by omega)
          simpa [Nat.add_assoc] using le_trans hstep hprev
      have := this (B - k) (by omega)
      rwa [Nat.add_sub_cancel' hkB] at this
    exact le_trans hgB (hmono A le_rfl hAB)
  have h1 : |(∑ k ∈ Finset.range (B + 1), f k) * g B| ≤ M * g B := by
    rw [abs_mul, abs_of_nonneg hgB]; exact mul_le_mul_of_nonneg_right (hF (B + 1)) hgB
  have h2 : |(∑ k ∈ Finset.range A, f k) * g A| ≤ M * g A := by
    rw [abs_mul, abs_of_nonneg hgA]; exact mul_le_mul_of_nonneg_right (hF A) hgA
  have h3 : |∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| ≤
      M * (g A - g B) := by
    calc
      |∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))|
          ≤ ∑ m ∈ Finset.Ico A B, |(∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico A B, M * (g m - g (m + 1)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hnn : 0 ≤ g m - g (m + 1) := sub_nonneg.mpr (hanti m hm)
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right (hF (m + 1)) hnn
      _ = M * ∑ m ∈ Finset.Ico A B, (g m - g (m + 1)) := (Finset.mul_sum _ _ _).symm
      _ = M * (g A - g B) := by rw [sum_Ico_sub_succ g hAB]
  calc
    |(∑ k ∈ Finset.range (B + 1), f k) * g B - (∑ k ∈ Finset.range A, f k) * g A +
        ∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))|
        ≤ |(∑ k ∈ Finset.range (B + 1), f k) * g B - (∑ k ∈ Finset.range A, f k) * g A| +
            |∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| :=
          abs_add_le _ _
    _ ≤ |(∑ k ∈ Finset.range (B + 1), f k) * g B| + |(∑ k ∈ Finset.range A, f k) * g A| +
            |∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| := by
          linarith [abs_sub ((∑ k ∈ Finset.range (B + 1), f k) * g B) ((∑ k ∈ Finset.range A, f k) * g A)]
    _ ≤ M * g B + M * g A + M * (g A - g B) := by linarith
    _ = 2 * M * g A := by ring

lemma Lχ_tendsto_and_tail {f : ℕ → ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, (f k : ℝ)| ≤ M)
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s) atTop (nhds (Lχ f s)) ∧
    ∀ N : ℕ, 1 ≤ N →
      |Lχ f s - ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s| ≤ 2 * M / ((N + 1 : ℕ) : ℝ) ^ s := by
  let S : ℕ → ℝ := fun N => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s
  have hdiff_le : ∀ {N1 N2 : ℕ}, 1 ≤ N1 → N1 ≤ N2 →
      |S N2 - S N1| ≤ 2 * M / ((N1 + 1 : ℕ) : ℝ) ^ s := by
    intro N1 N2 hN1 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp only [sub_self, abs_zero]; positivity
    · have hsub : S N2 - S N1 = ∑ m ∈ Finset.Icc (N1 + 1) N2, (f m : ℝ) * (1 / (m : ℝ) ^ s) := by
        dsimp [S]
        have hdisj : Disjoint (Finset.Icc 1 N1) (Finset.Icc (N1 + 1) N2) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        have hunion : Finset.Icc 1 N2 = Finset.Icc 1 N1 ∪ Finset.Icc (N1 + 1) N2 := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsub]
      have hb := abel_decreasing_bound (f := fun k => (f k : ℝ)) (g := fun k => 1 / (k : ℝ) ^ s)
        hM hF (by omega : N1 + 1 ≤ N2) (fun m hm => by
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hpow_le : (m : ℝ) ^ s ≤ ((m + 1 : ℕ) : ℝ) ^ s :=
            Real.rpow_le_rpow (le_of_lt hm_pos) (by exact_mod_cast (Nat.le_succ m)) (le_of_lt hs)
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm_pos s) hpow_le)
        (by positivity)
      simpa [mul_one_div, div_eq_mul_inv] using hb
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => 2 * M / ((N + 1 : ℕ) : ℝ) ^ s) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-s)) atTop (nhds 0) := by
        have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact (tendsto_rpow_neg_atTop hs).comp hnat
      have h2 := h1.const_mul (2 * M)
      rw [mul_zero] at h2
      refine h2.congr fun N => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨max N0 1, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · have h1 := hdiff_le (le_trans (le_max_right N0 1) hm) hmn
      have h2 := hN0 m (le_trans (le_max_left N0 1) hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      rw [abs_sub_comm]; exact lt_of_le_of_lt h1 h2
    · have h1 := hdiff_le (le_trans (le_max_right N0 1) hn) hnm
      have h2 := hN0 n (le_trans (le_max_left N0 1) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact lt_of_le_of_lt h1 h2
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLeq : Lχ f s = L := hL.limUnder_eq
  rw [hLeq]
  refine ⟨hL, fun N hN => ?_⟩
  have ht : Tendsto (fun K : ℕ => |S K - S N|) atTop (nhds |L - S N|) :=
    (hL.sub tendsto_const_nhds).abs
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop N] with K hK
  exact hdiff_le hN hK

lemma hyperbola_limit {f : ℕ → ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, (f k : ℝ)| ≤ M)
    (habs : ∀ m : ℕ, |(f m : ℝ)| ≤ 1) :
    Tendsto (fun X : ℕ => (∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ)) / (X : ℝ))
      atTop (nhds (Lχ f 1)) := by
  have hconv := Lχ_tendsto_and_tail hM hF zero_lt_one
  have hident : ∀ X : ℕ,
      ∑ m ∈ Finset.Icc 1 X, convOne f m = ∑ d ∈ Finset.Icc 1 X, f d * ((X / d : ℕ) : ℤ) := by
    intro X
    unfold convOne
    have hswap : ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ m.divisors, f d =
        ∑ d ∈ Finset.Icc 1 X, ∑ _m ∈ (Finset.Icc 1 X).filter (fun m => d ∣ m), f d := by
      calc
        ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ m.divisors, f d
            = ∑ m ∈ Finset.Icc 1 X, ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ∣ m), f d := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hmX : m ≤ X := (Finset.mem_Icc.mp hm).2
              congr 1; ext d
              simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨hd, _⟩
                exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hmX⟩, hd⟩
              · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
        _ = ∑ d ∈ Finset.Icc 1 X, ∑ _m ∈ (Finset.Icc 1 X).filter (fun m => d ∣ m), f d := by
              simp_rw [Finset.sum_filter]
              exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hcard : ((Finset.Icc 1 X).filter (fun m => d ∣ m)).card = X / d := by
      have himg : (Finset.Icc 1 X).filter (fun m => d ∣ m) = (Finset.Icc 1 (X / d)).image (fun k => d * k) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm1, hmX⟩, ⟨k, rfl⟩⟩
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · rcases k with _ | k <;> omega
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmX)
        · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
          have := (Nat.le_div_iff_mul_le (by omega)).mp hkX
          linarith
      rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega))]
      simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
  have herr_bound : ∀ X : ℕ, 4 ≤ X →
      |(∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ)) / (X : ℝ) - Lχ f 1| ≤
        (1 + 4 * M) / (Nat.sqrt X : ℝ) := by
    intro X hX4
    set D : ℕ := Nat.sqrt X
    have hD_ge2 : 2 ≤ D := Nat.le_sqrt.mpr (by omega)
    have hD_lt_X : D < X := by
      have hsq : D * D ≤ X := Nat.sqrt_le X
      nlinarith
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hident_r : ∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ) =
        ∑ d ∈ Finset.Icc 1 X, (f d : ℝ) * ((X / d : ℕ) : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) (hident X)
      push_cast at h; exact h
    have hsplit : ∑ d ∈ Finset.Icc 1 X, (f d : ℝ) * ((X / d : ℕ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ) +
        ∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ) := by
      have hunion : Finset.Icc 1 X = Finset.Icc 1 D ∪ Finset.Icc (D + 1) X := by
        ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) X) := by
        rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    have h1 : |(∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
        ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ)| ≤ (D : ℝ) / (X : ℝ) := by
      have hrewrite : (∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ) =
          (∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))) / (X : ℝ) := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ => ?_
        field_simp [ne_of_gt hX_pos]
      rw [hrewrite, abs_div, abs_of_pos hX_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hX_pos)
      calc
        |∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))|
            ≤ ∑ d ∈ Finset.Icc 1 D, |(f d : ℝ) * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 D, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              rw [abs_mul]
              have hrem : |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
                have hlo : (d : ℝ) * ((X / d : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.mul_div_le X d
                have hhi : (X : ℝ) < (d : ℝ) * (((X / d : ℕ) : ℝ) + 1) := by
                  have hlt : X < d * (X / d + 1) := by
                    have := Nat.div_add_mod X d
                    have := Nat.mod_lt X (by omega : 0 < d)
                    nlinarith
                  exact_mod_cast hlt
                have h1' : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := (le_div_iff₀' hd_pos).mpr hlo
                have h2' : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀' hd_pos).mpr hhi
                rw [abs_le]; constructor <;> linarith
              calc
                |(f d : ℝ)| * |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 * 1 :=
                  mul_le_mul (habs d) hrem (abs_nonneg _) (by norm_num)
                _ = 1 := one_mul 1
        _ = (D : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    have h2 : |∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)| ≤ 2 * M * (D : ℝ) := by
      have hb := abel_decreasing_bound (f := fun k => (f k : ℝ)) (g := fun d => ((X / d : ℕ) : ℝ))
        hM hF (by omega : D + 1 ≤ X) (fun m hm => by
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
          exact_mod_cast Nat.div_le_div_left (Nat.le_succ m) (by omega))
        (Nat.cast_nonneg _)
      have hXD : X / (D + 1) ≤ D := by
        have hlt : X < (D + 1) * (D + 1) := Nat.lt_succ_sqrt X
        have : X / (D + 1) < D + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        omega
      have hXD_r : ((X / (D + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hXD
      nlinarith
    have h2' : |(∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ)| ≤
        2 * M * (D : ℝ) / (X : ℝ) := by
      rw [abs_div, abs_of_pos hX_pos]; exact div_le_div_of_nonneg_right h2 (le_of_lt hX_pos)
    have h3 : |Lχ f 1 - ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ)| ≤ 2 * M / (D : ℝ) := by
      have ht := hconv.2 D (by omega)
      have hpow1 : ∀ d : ℕ, (d : ℝ) ^ (1 : ℝ) = (d : ℝ) := fun d => Real.rpow_one (d : ℝ)
      simp_rw [hpow1] at ht
      have hle : 2 * M / ((D + 1 : ℕ) : ℝ) ≤ 2 * M / (D : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hD_pos (by exact_mod_cast Nat.le_succ D)
      linarith
    have hDX : (D : ℝ) / (X : ℝ) ≤ 1 / (D : ℝ) := by
      rw [div_le_div_iff₀ hX_pos hD_pos, one_mul]
      exact_mod_cast Nat.sqrt_le X
    rw [hident_r, hsplit, add_div]
    have htri : |(∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) +
        (∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) - Lχ f 1| ≤
        |(∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ)| +
        |(∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ)| +
        |Lχ f 1 - ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ)| := by
      have heq : (∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) +
          (∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) - Lχ f 1 =
          ((∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
            ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ)) +
          ((∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
            (Lχ f 1 - ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ))) := by ring
      rw [heq]
      have h1' := abs_add_le
        ((∑ d ∈ Finset.Icc 1 D, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ))
        ((∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          (Lχ f 1 - ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ)))
      have h2'' := abs_sub
        ((∑ d ∈ Finset.Icc (D + 1) X, (f d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ))
        (Lχ f 1 - ∑ d ∈ Finset.Icc 1 D, (f d : ℝ) / (d : ℝ))
      linarith
    have h2M : 2 * M * (D : ℝ) / (X : ℝ) ≤ 2 * M / (D : ℝ) := by
      rw [mul_div_assoc]; have := mul_le_mul_of_nonneg_left hDX (show 0 ≤ 2 * M by linarith)
      rwa [mul_one_div] at this
    have hsum_rhs : 1 / (D : ℝ) + 2 * M / (D : ℝ) + 2 * M / (D : ℝ) = (1 + 4 * M) / (D : ℝ) := by ring
    linarith
  -- Conclude Tendsto via squeeze with (1 + 4 * M) / Nat.sqrt X → 0
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsqrt_tend : Tendsto (fun X : ℕ => (Nat.sqrt X : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    let N : ℕ := max 1 (Nat.ceil b + 1)
    refine ⟨N * N, fun X hX => ?_⟩
    have hN_le : N ≤ Nat.sqrt X := Nat.le_sqrt.mpr hX
    have hb_le : b ≤ (N : ℝ) := le_trans (Nat.le_ceil b) (by exact_mod_cast (by omega : Nat.ceil b ≤ N))
    exact le_trans hb_le (by exact_mod_cast hN_le)
  have hzero_tend : Tendsto (fun X : ℕ => (1 + 4 * M) / (Nat.sqrt X : ℝ)) atTop (nhds 0) := by
    have := (tendsto_inv_atTop_zero.comp hsqrt_tend).const_mul (1 + 4 * M)
    simpa [mul_zero, div_eq_mul_inv] using this
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hzero_tend) ε hε
  refine ⟨max N0 4, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := herr_bound X (le_trans (le_max_right N0 4) hX)
  have h2 := hN0 X (le_trans (le_max_left N0 4) hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  exact lt_of_le_of_lt h1 h2

lemma L_one_upper_from_asymptotic {f : ℕ → ℤ} {n : ℕ} (hn199 : 199 < n)
    {M ε C : ℝ} (hM : 0 ≤ M) (hε1 : 1 < ε) (hε_lt : ε < 8 * (n : ℝ))
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, (f k : ℝ)| ≤ M)
    (habs : ∀ m : ℕ, |(f m : ℝ)| ≤ 1)
    (hasym : ∀ X : ℕ, 1 ≤ X →
      (∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ)) ≤
        (4 * (n : ℝ) / ((n : ℝ) - 1) * Real.log ε / Real.sqrt (8 * (n : ℝ))) * (X : ℝ) +
        C * Real.sqrt (X : ℝ)) :
    Lχ f 1 ≤ (405 / 100 : ℝ) * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
  let U : ℝ := 4 * (n : ℝ) / ((n : ℝ) - 1) * Real.log ε / Real.sqrt (8 * (n : ℝ))
  have ht_lhs := hyperbola_limit hM hF habs
  have ht_rhs : Tendsto (fun X : ℕ => U + C / Real.sqrt (X : ℝ)) atTop (nhds U) := by
    have hsq : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun X : ℕ => C / Real.sqrt (X : ℝ)) atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp hsq).const_mul C
      simpa [mul_zero, div_eq_mul_inv] using this
    simpa [add_zero] using tendsto_const_nhds.add hinv
  have hle_U : Lχ f 1 ≤ U := by
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have h1 := hasym X hX
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hX_pos)
    have hrhs : (U * (X : ℝ) + C * Real.sqrt (X : ℝ)) / (X : ℝ) = U + C / Real.sqrt (X : ℝ) := by
      have hspos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
      calc
        (U * (X : ℝ) + C * Real.sqrt (X : ℝ)) / (X : ℝ)
            = U * (X : ℝ) / (X : ℝ) + C * Real.sqrt (X : ℝ) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
              rw [add_div, Real.mul_self_sqrt (le_of_lt hX_pos)]
        _ = U + C / Real.sqrt (X : ℝ) := by field_simp [ne_of_gt hX_pos, ne_of_gt hspos]
    linarith
  have hU_le : U ≤ (405 / 100 : ℝ) * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
    dsimp [U]
    have hn_r : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 200 ≤ n)
    have hcoeff : 4 * (n : ℝ) / ((n : ℝ) - 1) ≤ (405 / 100 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog_le : Real.log ε ≤ Real.log (8 * (n : ℝ)) :=
      Real.log_le_log (lt_trans zero_lt_one hε1) (le_of_lt hε_lt)
    have hlog_nn : 0 ≤ Real.log ε := le_of_lt (Real.log_pos hε1)
    have hnum : 4 * (n : ℝ) / ((n : ℝ) - 1) * Real.log ε ≤ (405 / 100 : ℝ) * Real.log (8 * (n : ℝ)) :=
      mul_le_mul hcoeff hlog_le hlog_nn (by norm_num)
    exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  exact le_trans hle_U hU_le
end Part3D

namespace Part4A
open Filter Topology

/- Shared definitions matching Modules 3B & 3D (unified on assembly). -/

/- ### 1. Elementary real-variable inequalities -/

lemma exp_sub_one_le {u : ℝ} (_hu : 0 ≤ u) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos u))
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

lemma rpow_sub_one_div_le {x d : ℝ} (hx : 1 ≤ x) (hd : 0 < d) :
    (x ^ d - 1) / d ≤ x ^ d * Real.log x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hu : 0 ≤ d * Real.log x := mul_nonneg (le_of_lt hd) hlog_nn
  have hexp := exp_sub_one_le hu
  have hrpow : Real.exp (d * Real.log x) = x ^ d := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  rw [hrpow] at hexp
  rw [div_le_iff₀ hd]
  linarith

lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) := by
      have hs1 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hle : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
      have hsq1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsq0 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      rw [div_le_iff₀ hs1]
      have hdiff : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
          (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by nlinarith
      nlinarith
    linarith

lemma sum_inv_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
      have h1 : Real.log ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hN_pos hN1_pos)
      rw [Real.log_div (ne_of_gt hN_pos) (ne_of_gt hN1_pos)] at h1
      have h2 : (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -(1 / ((N + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [ne_of_gt hN1_pos]; ring
      linarith
    linarith

lemma sum_odd_inv_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % 2 = 1), (1 : ℝ) / (m : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (N : ℝ) + 1 := by
  let K : ℕ := (N - 1) / 2
  have himg : (Finset.Icc 1 N).filter (fun m => m % 2 = 1) =
      (Finset.range (K + 1)).image (fun k => 2 * k + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨⟨hm1, hmN⟩, hodd⟩; exact ⟨(m - 1) / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => by omega)]
  have hsumK : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * Real.log ((2 * j + 1 : ℕ) : ℝ) + 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((2 * (j + 1) + 1 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * (Real.log ((2 * (j + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * j + 1 : ℕ) : ℝ)) := by
        have ha : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
        have hb : (0 : ℝ) < ((2 * (j + 1) + 1 : ℕ) : ℝ) := by positivity
        have h1 : Real.log (((2 * j + 1 : ℕ) : ℝ) / ((2 * (j + 1) + 1 : ℕ) : ℝ)) ≤
            ((2 * j + 1 : ℕ) : ℝ) / ((2 * (j + 1) + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at h1
        have h2 : ((2 * j + 1 : ℕ) : ℝ) / ((2 * (j + 1) + 1 : ℕ) : ℝ) - 1 =
            -2 * (1 / ((2 * (j + 1) + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [ne_of_gt hb]; ring
        linarith
      linarith
  have h2K1_le : ((2 * K + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * K + 1 ≤ N)
  have hlog_le : Real.log ((2 * K + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h2K1_le
  linarith [hsumK K]

lemma sum_odd_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % 2 = 1), Real.log (m : ℝ) / (m : ℝ) ≤
      (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2 + 1 / 2 := by
  let K : ℕ := (N - 1) / 2
  have himg : (Finset.Icc 1 N).filter (fun m => m % 2 = 1) =
      (Finset.range (K + 1)).image (fun k => 2 * k + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨⟨hm1, hmN⟩, hodd⟩; exact ⟨(m - 1) / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => by omega)]
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog_div_anti : AntitoneOn (fun t : ℝ => Real.log t / t) (Set.Ici 3) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · have hderiv : ∀ t ∈ Set.Icc a b,
          HasDerivAt (fun x : ℝ => Real.log x / x) ((1 - Real.log t) / t ^ 2) t := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1, show (3 : ℝ) ≤ a from ha]
        have hd := (Real.hasDerivAt_log (ne_of_gt ht_pos)).div (hasDerivAt_id t) (ne_of_gt ht_pos)
        exact hd.congr_deriv (by dsimp [id]; field_simp [ne_of_gt ht_pos])
      have hcont : ContinuousOn (fun x : ℝ => Real.log x / x) (Set.Icc a b) := fun t ht =>
        (hderiv t ht).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (fun x : ℝ => Real.log x / x) (Set.Ioo a b) := fun t ht =>
        (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x => Real.log x / x) hlt hcont hdiff
      have hfc : deriv (fun x => Real.log x / x) c = (1 - Real.log c) / c ^ 2 :=
        (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
      rw [hfc] at hslope
      have hc3 : (3 : ℝ) ≤ c := le_trans ha (le_of_lt hc.1)
      have hlogc : 1 ≤ Real.log c := le_trans (le_of_lt hlog3_gt1) (Real.log_le_log (by norm_num) hc3)
      have hneg : (1 - Real.log c) / c ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg c)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      have heq : Real.log b / b - Real.log a / a = (b - a) * ((1 - Real.log c) / c ^ 2) := by
        rw [hslope]; field_simp [ne_of_gt hpos]
      nlinarith
  have hstep_mvt : ∀ a b : ℝ, 3 ≤ a → a < b →
      (b - a) * (Real.log b / b) ≤ (1 / 2 : ℝ) * ((Real.log b) ^ 2 - (Real.log a) ^ 2) := by
    intro a b ha hab
    have hderiv : ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (Real.log x) ^ 2) (Real.log t / t) t := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2) (2 * Real.log t * (1 / t)) t := by
        have := (Real.hasDerivAt_log (ne_of_gt ht_pos)).pow 2
        exact this.congr_deriv (by ring)
      exact (h1.const_mul (1 / 2)).congr_deriv (by ring)
    have hcont : ContinuousOn (fun x : ℝ => (1 / 2 : ℝ) * (Real.log x) ^ 2) (Set.Icc a b) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun x : ℝ => (1 / 2 : ℝ) * (Real.log x) ^ 2) (Set.Ioo a b) := fun t ht =>
      (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x => (1 / 2 : ℝ) * (Real.log x) ^ 2) hab hcont hdiff
    have hfc : deriv (fun x => (1 / 2 : ℝ) * (Real.log x) ^ 2) c = Real.log c / c :=
      (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
    rw [hfc] at hslope
    have hle : Real.log b / b ≤ Real.log c / c :=
      hlog_div_anti (le_trans ha (le_of_lt hc.1)) (le_trans ha (le_of_lt hab)) (le_of_lt hc.2)
    have hpos : 0 < b - a := sub_pos.mpr hab
    have heq : (b - a) * (Real.log c / c) = (1 / 2 : ℝ) * ((Real.log b) ^ 2 - (Real.log a) ^ 2) := by
      rw [hslope]; field_simp [ne_of_gt hpos]
    nlinarith
  have hsumK : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1),
      Real.log ((2 * k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * (Real.log ((2 * j + 1 : ℕ) : ℝ)) ^ 2 + 1 / 2 := by
    intro j
    cases j with
    | zero => simp
    | succ j =>
      induction j with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [zero_add, mul_zero, Nat.cast_one, Real.log_one, zero_div, mul_one]
        norm_num
        have hlog3_le : Real.log 3 ≤ 3 / 2 := by
          have hsq : (3 : ℝ) < Real.exp (3 / 2) := by
            have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have h3 : (3 : ℝ) ^ 2 < (Real.exp (3 / 2)) ^ 2 := by
              rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
              have : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
              norm_num at this ⊢; linarith
            nlinarith [Real.exp_pos (3 / 2)]
          have hlt := Real.log_lt_log (by norm_num) hsq
          rw [Real.log_exp] at hlt; linarith
        nlinarith [sq_nonneg (Real.log 3)]
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have ha : (3 : ℝ) ≤ ((2 * (j + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * (j + 1) + 1)
        have hab : ((2 * (j + 1) + 1 : ℕ) : ℝ) < ((2 * (j + 2) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (j + 1) + 1 < 2 * (j + 2) + 1)
        have hm := hstep_mvt ((2 * (j + 1) + 1 : ℕ) : ℝ) ((2 * (j + 2) + 1 : ℕ) : ℝ) ha hab
        have hdiff2 : ((2 * (j + 2) + 1 : ℕ) : ℝ) - ((2 * (j + 1) + 1 : ℕ) : ℝ) = 2 := by push_cast; ring
        rw [hdiff2] at hm
        linarith
  have h2K1_le : ((2 * K + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * K + 1 ≤ N)
  have hlog_le : Real.log ((2 * K + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h2K1_le
  have hlog_nn : 0 ≤ Real.log ((2 * K + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * K + 1))
  have hsq_le : (Real.log ((2 * K + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  linarith [hsumK K]

/- ### 2. Elementary Euler-Maclaurin Ztilde(s) for s ∈ (0, 1) -/

private lemma rpow_mvt_step {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hab : a < b) :
    (b - a) * b ^ (-s) ≤ (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) ∧
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) ≤ (b - a) * a ^ (-s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun x : ℝ => x ^ (1 - s) / (1 - s)) (t ^ (-s)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hd := (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos)) (p := 1 - s)).div_const (1 - s)
    exact hd.congr_deriv (by
      have h1 : (1 - s) - 1 = -s := by ring
      rw [h1]; field_simp [ne_of_gt h1s])
  have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - s) / (1 - s)) (Set.Icc a b) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ (1 - s) / (1 - s)) (Set.Ioo a b) := fun t ht =>
    (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ => x ^ (1 - s) / (1 - s)) hab hcont hdiff
  have hfc : deriv (fun x : ℝ => x ^ (1 - s) / (1 - s)) c = c ^ (-s) :=
    (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
  rw [hfc] at hslope
  have hpos : 0 < b - a := sub_pos.mpr hab
  have heq : (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) = (b - a) * c ^ (-s) := by
    rw [sub_div, hslope]; field_simp [ne_of_gt hpos]
  have hc_pos : 0 < c := lt_trans ha hc.1
  have hlo : b ^ (-s) ≤ c ^ (-s) := by
    rw [Real.rpow_neg (le_of_lt (lt_trans ha hab)), Real.rpow_neg (le_of_lt hc_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos s)
      (Real.rpow_le_rpow (le_of_lt hc_pos) (le_of_lt hc.2) (le_of_lt hs0))
  have hhi : c ^ (-s) ≤ a ^ (-s) := by
    rw [Real.rpow_neg (le_of_lt hc_pos), Real.rpow_neg (le_of_lt ha)]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha s)
      (Real.rpow_le_rpow (le_of_lt ha) (le_of_lt hc.1) (le_of_lt hs0))
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_left hlo (le_of_lt hpos), mul_le_mul_of_nonneg_left hhi (le_of_lt hpos)⟩

lemma Ztilde_props {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 ≤ Ztilde s ∧ Ztilde s ≤ 1 ∧
    ∀ Y : ℝ, 1 ≤ Y →
      |(∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (k : ℝ) ^ (-s)) - ((Y ^ (1 - s) - 1) / (1 - s) + Ztilde s)| ≤
        2 * Y ^ (-s) := by
  let a : ℕ → ℝ := fun N =>
    (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s)) - ((N : ℝ) ^ (1 - s) - 1) / (1 - s)
  have hstep : ∀ N : ℕ, 1 ≤ N →
      a (N + 1) ≤ a N ∧ a N - a (N + 1) ≤ (N : ℝ) ^ (-s) - ((N + 1 : ℕ) : ℝ) ^ (-s) := by
    intro N hN
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hdiff_eq : a N - a (N + 1) =
        (((N + 1 : ℕ) : ℝ) ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (1 - s) - ((N + 1 : ℕ) : ℝ) ^ (-s) := by
      dsimp [a]; rw [hIcc, Finset.sum_insert (by simp)]; ring
    have hm := rpow_mvt_step hs0 hs1 (a := (N : ℝ)) (b := ((N + 1 : ℕ) : ℝ))
      (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast Nat.lt_succ_self N)
    have h1 : ((N + 1 : ℕ) : ℝ) - (N : ℝ) = 1 := by push_cast; ring
    rw [h1, one_mul] at hm
    constructor <;> linarith
  have hdiff_le : ∀ {N1 N2 : ℕ}, 1 ≤ N1 → N1 ≤ N2 →
      0 ≤ a N1 - a N2 ∧ a N1 - a N2 ≤ (N1 : ℝ) ^ (-s) - (N2 : ℝ) ^ (-s) := by
    intro N1 N2 hN1 hle
    induction N2, hle using Nat.le_induction with
    | base => simp
    | succ N2 hle ih =>
      have hs := hstep N2 (le_trans hN1 hle)
      constructor <;> linarith
  have ha1 : a 1 = 1 := by simp [a]
  have ha_ge0 : ∀ N : ℕ, 1 ≤ N → 0 ≤ a N := by
    intro N hN
    have h := (hdiff_le le_rfl hN).2
    rw [ha1, Nat.cast_one, Real.one_rpow] at h
    have hpos : 0 ≤ (N : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg N) (-s)
    linarith
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (-s)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hs0).comp tendsto_natCast_atTop_atTop
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨max N0 1, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · have hd := hdiff_le (le_trans (le_max_right N0 1) hm) hmn
      have h2 := hN0 m (le_trans (le_max_left N0 1) hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) (-s))] at h2
      have hpos : 0 ≤ (n : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg n) (-s)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hd := hdiff_le (le_trans (le_max_right N0 1) hn) hnm
      have h2 := hN0 n (le_trans (le_max_left N0 1) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (-s))] at h2
      have hpos : 0 ≤ (m : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg m) (-s)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hZeq : Ztilde s = Z := hZ.limUnder_eq
  rw [hZeq]
  have hZ_nn : 0 ≤ Z := by
    refine ge_of_tendsto hZ ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact ha_ge0 N hN
  have hZ_le1 : Z ≤ 1 := by
    refine le_of_tendsto hZ ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    linarith [(hdiff_le le_rfl hN).1, ha1]
  have ha_Z : ∀ N : ℕ, 1 ≤ N → 0 ≤ a N - Z ∧ a N - Z ≤ (N : ℝ) ^ (-s) := by
    intro N hN
    constructor
    · have ht : Tendsto (fun M : ℕ => a N - a M) atTop (nhds (a N - Z)) := tendsto_const_nhds.sub hZ
      refine ge_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N] with M hM
      exact (hdiff_le hN hM).1
    · have ht : Tendsto (fun M : ℕ => a N - a M) atTop (nhds (a N - Z)) := tendsto_const_nhds.sub hZ
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop N] with M hM
      have hpos : 0 ≤ (M : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg M) (-s)
      linarith [(hdiff_le hN hM).2]
  refine ⟨hZ_nn, hZ_le1, fun Y hY => ?_⟩
  set N : ℕ := ⌊Y⌋₊
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by intro h0; linarith [(Nat.floor_eq_zero).mp h0])
  have hN_le : (N : ℝ) ≤ Y := Nat.floor_le (le_trans zero_le_one hY)
  have hY_lt : Y < (N : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hYN : 0 ≤ (Y ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (1 - s) ∧
      (Y ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (1 - s) ≤ (N : ℝ) ^ (-s) := by
    rcases eq_or_lt_of_le hN_le with heq | hlt
    · rw [heq]; simp; exact Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hY)) (-s)
    · have hm := rpow_mvt_step hs0 hs1 hN_pos hlt
      have hpos1 : 0 ≤ (Y - (N : ℝ)) * Y ^ (-s) :=
        mul_nonneg (sub_nonneg.mpr hN_le) (Real.rpow_nonneg (le_trans zero_le_one hY) (-s))
      have hle1 : (Y - (N : ℝ)) * (N : ℝ) ^ (-s) ≤ (N : ℝ) ^ (-s) := by
        have h1 : Y - (N : ℝ) ≤ 1 := by linarith
        have h2 : 0 ≤ (N : ℝ) ^ (-s) := Real.rpow_nonneg (le_of_lt hN_pos) (-s)
        nlinarith
      exact ⟨le_trans hpos1 hm.1, le_trans hm.2 hle1⟩
  have hident : (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-s)) - ((Y ^ (1 - s) - 1) / (1 - s) + Z) =
      (a N - Z) - (Y ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (1 - s) := by
    dsimp [a]; ring
  rw [hident]
  have habs_le_N : |(a N - Z) - (Y ^ (1 - s) - (N : ℝ) ^ (1 - s)) / (1 - s)| ≤ (N : ℝ) ^ (-s) := by
    have h1 := ha_Z N hN1
    rw [abs_le]; constructor <;> linarith
  have hN_le_2Y : (N : ℝ) ^ (-s) ≤ 2 * Y ^ (-s) := by
    have hY_le_2N : Y ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have hpow : Y ^ s ≤ (2 * (N : ℝ)) ^ s := Real.rpow_le_rpow (le_trans zero_le_one hY) hY_le_2N (le_of_lt hs0)
    rw [Real.mul_rpow (by norm_num) (le_of_lt hN_pos)] at hpow
    have h2s : (2 : ℝ) ^ s ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hs1)
    have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
    rw [Real.rpow_neg (le_of_lt hN_pos), Real.rpow_neg (le_of_lt hY_pos)]
    have h1 : Y ^ s ≤ 2 * (N : ℝ) ^ s := by nlinarith [Real.rpow_pos_of_pos hN_pos s]
    have hpos := Real.rpow_pos_of_pos hY_pos s
    have hposN := Real.rpow_pos_of_pos hN_pos s
    have hle : 1 / (N : ℝ) ^ s ≤ 2 / Y ^ s := by
      rw [div_le_div_iff₀ hposN hpos]; linarith
    simpa [one_div, div_eq_mul_inv] using hle
  exact le_trans habs_le_N hN_le_2Y

/- ### 3. Unimodal Abel summation for g(t) = (Y^(1-s)/t - t^(-s)) / (1-s) -/

private lemma abel_summation' (f g : ℕ → ℝ) (A B : ℕ) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Icc A B, f m * g m =
      (∑ k ∈ Finset.range (B + 1), f k) * g B - (∑ k ∈ Finset.range A, f k) * g A +
      ∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
      Finset.sum_range_succ]
    ring
  | succ B hAB ih =>
    have hIcc : Finset.Icc A (B + 1) = insert (B + 1) (Finset.Icc A B) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico A (B + 1) = insert B (Finset.Ico A B) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ (f := f) (B + 1)]
    ring

private lemma sum_Ico_sub' (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ico A B, (g m - g (m + 1)) = g A - g B := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    have hIco : Finset.Ico A (B + 1) = insert B (Finset.Ico A B) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]; ring

private lemma abel_unimodal_tail_bound {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, f k| ≤ M)
    {g : ℝ → ℝ} {A : ℕ} {t0 : ℝ} (hA_le_t0 : (A : ℝ) ≤ t0)
    (hgA_nn : 0 ≤ g (A : ℝ))
    (hgt0_np : g t0 ≤ 0)
    (hanti : AntitoneOn g (Set.Icc (A : ℝ) t0))
    (hmono : MonotoneOn g (Set.Ici t0))
    (hg_np_hi : ∀ t : ℝ, t0 ≤ t → g t ≤ 0)
    {N : ℕ} (hAN : A ≤ N) :
    |∑ m ∈ Finset.Icc A N, f m * g (m : ℝ)| ≤ M * (2 * g (A : ℝ) + 2 * (-g t0)) := by
  rw [abel_summation' f (fun m => g (m : ℝ)) A N hAN]
  have hvar : ∑ m ∈ Finset.Ico A N, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| + |g (N : ℝ)| ≤
      g (A : ℝ) + 2 * (-g t0) := by
    by_cases hN_le : (N : ℝ) ≤ t0
    · -- All of [A, N] is on the antitone side
      have hsum : ∑ m ∈ Finset.Ico A N, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| = g (A : ℝ) - g (N : ℝ) := by
        have hcongr : ∑ m ∈ Finset.Ico A N, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| =
            ∑ m ∈ Finset.Ico A N, (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmA : A ≤ m := (Finset.mem_Ico.mp hm).1
          have hmN : m < N := (Finset.mem_Ico.mp hm).2
          have hAm : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmA
          have hmNr : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hmN
          have hm1Nr : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
          have hle := hanti ⟨hAm, le_trans hmNr hN_le⟩
            ⟨by exact_mod_cast (by omega : A ≤ m + 1), le_trans hm1Nr hN_le⟩
            (by exact_mod_cast Nat.le_succ m)
          exact abs_of_nonneg (sub_nonneg.mpr hle)
        rw [hcongr, sum_Ico_sub' (fun m => g (m : ℝ)) hAN]
      have hANr : (A : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAN
      have hgt0_le_gN : g t0 ≤ g (N : ℝ) := hanti ⟨hANr, hN_le⟩ ⟨hA_le_t0, le_rfl⟩ hN_le
      have hgN_le_gA : g (N : ℝ) ≤ g (A : ℝ) := hanti ⟨le_rfl, hA_le_t0⟩ ⟨hANr, hN_le⟩ hANr
      rw [hsum]
      rcases le_or_gt 0 (g (N : ℝ)) with hnn | hneg
      · rw [abs_of_nonneg hnn]; linarith
      · rw [abs_of_neg hneg]; linarith
    · -- Split at K = ⌊t0⌋₊ (so A ≤ K < N, K ≤ t0 < K + 1)
      set K : ℕ := ⌊t0⌋₊
      have ht0_nn : 0 ≤ t0 := le_trans (Nat.cast_nonneg A) hA_le_t0
      have hK_le : (K : ℝ) ≤ t0 := Nat.floor_le ht0_nn
      have ht0_lt : t0 < ((K + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t0
      have hAK : A ≤ K := Nat.le_floor hA_le_t0
      have hKN : K < N := by
        by_contra h; push Not at h
        have : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
        linarith
      have hunion : Finset.Ico A N = Finset.Ico A K ∪ insert K (Finset.Ico (K + 1) N) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
      have hdisj : Disjoint (Finset.Ico A K) (insert K (Finset.Ico (K + 1) N)) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Ico, Finset.mem_insert] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hleft : ∑ m ∈ Finset.Ico A K, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| = g (A : ℝ) - g (K : ℝ) := by
        have hc : ∑ m ∈ Finset.Ico A K, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| =
            ∑ m ∈ Finset.Ico A K, (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmA : A ≤ m := (Finset.mem_Ico.mp hm).1
          have hmK : m < K := (Finset.mem_Ico.mp hm).2
          have hAm : (A : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmA
          have hmKr : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt hmK
          have hm1Kr : ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK
          have hle := hanti ⟨hAm, le_trans hmKr hK_le⟩
            ⟨by exact_mod_cast (by omega : A ≤ m + 1), le_trans hm1Kr hK_le⟩
            (by exact_mod_cast Nat.le_succ m)
          exact abs_of_nonneg (sub_nonneg.mpr hle)
        rw [hc, sum_Ico_sub' (fun m => g (m : ℝ)) hAK]
      have hright : ∑ m ∈ Finset.Ico (K + 1) N, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| =
          g (N : ℝ) - g ((K + 1 : ℕ) : ℝ) := by
        have hc : ∑ m ∈ Finset.Ico (K + 1) N, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| =
            ∑ m ∈ Finset.Ico (K + 1) N, (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmK1 : K + 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hK1m : ((K + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmK1
          have hK1m1 : ((K + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ m + 1)
          have hle := hmono (Set.mem_Ici.mpr (le_trans (le_of_lt ht0_lt) hK1m))
            (Set.mem_Ici.mpr (le_trans (le_of_lt ht0_lt) hK1m1))
            (by exact_mod_cast Nat.le_succ m)
          rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hle)
        rw [hc]
        have hneg_sum := sum_Ico_sub' (fun m => -g (m : ℝ)) (by omega : K + 1 ≤ N)
        have hcongr : ∑ m ∈ Finset.Ico (K + 1) N, (g ((m + 1 : ℕ) : ℝ) - g (m : ℝ)) =
            ∑ m ∈ Finset.Ico (K + 1) N, (-g (m : ℝ) - -g ((m + 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hcongr, hneg_sum]; ring
      have hmid : |g (K : ℝ) - g ((K + 1 : ℕ) : ℝ)| ≤ (g (K : ℝ) - g t0) + (g ((K + 1 : ℕ) : ℝ) - g t0) := by
        have h1 : g t0 ≤ g (K : ℝ) := hanti ⟨by exact_mod_cast hAK, hK_le⟩ ⟨hA_le_t0, le_rfl⟩ hK_le
        have h2 : g t0 ≤ g ((K + 1 : ℕ) : ℝ) :=
          hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt ht0_lt)) (le_of_lt ht0_lt)
        rw [abs_le]; constructor <;> linarith
      have hgN_np : g (N : ℝ) ≤ 0 := hg_np_hi (N : ℝ) (le_of_lt (lt_of_lt_of_le ht0_lt (by exact_mod_cast hKN)))
      rw [hleft, hright, abs_of_nonpos hgN_np]
      linarith
  have h1 : |(∑ k ∈ Finset.range (N + 1), f k) * g (N : ℝ)| ≤ M * |g (N : ℝ)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF (N + 1)) (abs_nonneg _)
  have h2 : |(∑ k ∈ Finset.range A, f k) * g (A : ℝ)| ≤ M * g (A : ℝ) := by
    rw [abs_mul, abs_of_nonneg hgA_nn]; exact mul_le_mul_of_nonneg_right (hF A) hgA_nn
  have h3 : |∑ m ∈ Finset.Ico A N, (∑ k ∈ Finset.range (m + 1), f k) * (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ))| ≤
      M * ∑ m ∈ Finset.Ico A N, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| := by
    calc
      |∑ m ∈ Finset.Ico A N, (∑ k ∈ Finset.range (m + 1), f k) * (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ))|
          ≤ ∑ m ∈ Finset.Ico A N, |(∑ k ∈ Finset.range (m + 1), f k) * (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico A N, M * |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF (m + 1)) (abs_nonneg _)
      _ = M * ∑ m ∈ Finset.Ico A N, |g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)| := (Finset.mul_sum _ _ _).symm
  have htri : |(∑ k ∈ Finset.range (N + 1), f k) * g (N : ℝ) - (∑ k ∈ Finset.range A, f k) * g (A : ℝ) +
      ∑ m ∈ Finset.Ico A N, (∑ k ∈ Finset.range (m + 1), f k) * (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ))| ≤
      |(∑ k ∈ Finset.range (N + 1), f k) * g (N : ℝ)| + |(∑ k ∈ Finset.range A, f k) * g (A : ℝ)| +
      |∑ m ∈ Finset.Ico A N, (∑ k ∈ Finset.range (m + 1), f k) * (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ))| := by
    have ha := abs_add_le ((∑ k ∈ Finset.range (N + 1), f k) * g (N : ℝ) - (∑ k ∈ Finset.range A, f k) * g (A : ℝ))
      (∑ m ∈ Finset.Ico A N, (∑ k ∈ Finset.range (m + 1), f k) * (g (m : ℝ) - g ((m + 1 : ℕ) : ℝ)))
    have hb := abs_sub ((∑ k ∈ Finset.range (N + 1), f k) * g (N : ℝ)) ((∑ k ∈ Finset.range A, f k) * g (A : ℝ))
    linarith
  nlinarith

/- ### 4. Master Lemma for A1(Y, s) = ∑_{m ≤ Y} convOne f m * m^(-s) -/

private lemma abel_dec_bound' {f g : ℕ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, f k| ≤ M)
    {A B : ℕ} (hAB : A ≤ B)
    (hanti : ∀ m ∈ Finset.Ico A B, g (m + 1) ≤ g m)
    (hgB : 0 ≤ g B) :
    |∑ m ∈ Finset.Icc A B, f m * g m| ≤ 2 * M * g A := by
  rw [abel_summation' f g A B hAB]
  have hgA : 0 ≤ g A := by
    have hmono : ∀ d, A + d ≤ B → g (A + d) ≤ g A := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        have hstep := hanti (A + d) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        simpa [Nat.add_assoc] using le_trans hstep (ih (by omega))
    have := hmono (B - A) (by omega)
    rw [Nat.add_sub_cancel' hAB] at this
    exact le_trans hgB this
  have h1 : |(∑ k ∈ Finset.range (B + 1), f k) * g B| ≤ M * g B := by
    rw [abs_mul, abs_of_nonneg hgB]; exact mul_le_mul_of_nonneg_right (hF (B + 1)) hgB
  have h2 : |(∑ k ∈ Finset.range A, f k) * g A| ≤ M * g A := by
    rw [abs_mul, abs_of_nonneg hgA]; exact mul_le_mul_of_nonneg_right (hF A) hgA
  have h3 : |∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| ≤
      M * (g A - g B) := by
    calc
      |∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))|
          ≤ ∑ m ∈ Finset.Ico A B, |(∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico A B, M * (g m - g (m + 1)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hnn : 0 ≤ g m - g (m + 1) := sub_nonneg.mpr (hanti m hm)
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_right (hF (m + 1)) hnn
      _ = M * ∑ m ∈ Finset.Ico A B, (g m - g (m + 1)) := (Finset.mul_sum _ _ _).symm
      _ = M * (g A - g B) := by rw [sum_Ico_sub' g hAB]
  have htri : |(∑ k ∈ Finset.range (B + 1), f k) * g B - (∑ k ∈ Finset.range A, f k) * g A +
      ∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| ≤
      |(∑ k ∈ Finset.range (B + 1), f k) * g B| + |(∑ k ∈ Finset.range A, f k) * g A| +
      |∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1))| := by
    have ha := abs_add_le ((∑ k ∈ Finset.range (B + 1), f k) * g B - (∑ k ∈ Finset.range A, f k) * g A)
      (∑ m ∈ Finset.Ico A B, (∑ k ∈ Finset.range (m + 1), f k) * (g m - g (m + 1)))
    have hb := abs_sub ((∑ k ∈ Finset.range (B + 1), f k) * g B) ((∑ k ∈ Finset.range A, f k) * g A)
    linarith
  linarith

private lemma hyperbola_split_sum (f : ℕ → ℤ) (s : ℝ) (N T : ℕ) (hT : 1 ≤ T) (hTN : T ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (convOne f m : ℝ) * (m : ℝ) ^ (-s) =
      (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) *
          ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) +
      (∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) *
          ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)) := by
  -- Bijection between {(m, a) | 1 ≤ m ≤ N, a ∣ m} and {(a, b) | 1 ≤ a, 1 ≤ b, a * b ≤ N}
  let Pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
  have h1 : ∑ m ∈ Finset.Icc 1 N, (convOne f m : ℝ) * (m : ℝ) ^ (-s) =
      ∑ p ∈ Pairs, (f p.1 : ℝ) * (p.1 : ℝ) ^ (-s) * (p.2 : ℝ) ^ (-s) := by
    have hconv : ∀ m ∈ Finset.Icc 1 N,
        (convOne f m : ℝ) * (m : ℝ) ^ (-s) =
        ∑ a ∈ m.divisors, (f a : ℝ) * (a : ℝ) ^ (-s) * ((m / a : ℕ) : ℝ) ^ (-s) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      unfold convOne; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hdvd : a ∣ m := (Nat.mem_divisors.mp ha).1
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hmul_eq : (m : ℝ) = (a : ℝ) * ((m / a : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hmul_eq, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg _)]; ring
    rw [Finset.sum_congr rfl hconv]
    let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N).biUnion fun m => m.divisors.image fun a => (a, m / a)
    have hS_eq : S = Pairs := by
      ext ⟨a, b⟩
      simp only [S, Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨m, ⟨hm1, hmN⟩, a1, ⟨hdvd, _⟩, heq⟩
        have ha_eq : a1 = a := (Prod.mk.inj heq).1
        have hb_eq : m / a1 = b := (Prod.mk.inj heq).2
        subst a1; subst hb_eq
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hmul : a * (m / a) = m := Nat.mul_div_cancel' hdvd
        have hb_pos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) ha_pos
        exact ⟨⟨⟨ha_pos, by nlinarith⟩, ⟨hb_pos, by nlinarith⟩⟩, by nlinarith⟩
      · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩
        refine ⟨a * b, ⟨by nlinarith, hab⟩, a, ⟨dvd_mul_right a b, by positivity⟩, ?_⟩
        ext <;> [rfl; exact Nat.mul_div_cancel_left b (by omega)]
    rw [← hS_eq]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hinj : Set.InjOn (fun a => (a, m / a)) (m.divisors : Set ℕ) := fun a1 _ a2 _ h => by
        injection h
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    · intro m1 hm1 m2 hm2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1' h2'
      obtain ⟨a1, ha1, he1⟩ := Finset.mem_image.mp h1'
      obtain ⟨a2, ha2, he2⟩ := Finset.mem_image.mp h2'
      injection he1 with ha1_eq hb1_eq
      injection he2 with ha2_eq hb2_eq
      have hm1_eq : a * b = m1 := by
        rw [← ha1_eq, ← hb1_eq]; exact Nat.mul_div_cancel' (Nat.mem_divisors.mp ha1).1
      have hm2_eq : a * b = m2 := by
        rw [← ha2_eq, ← hb2_eq]; exact Nat.mul_div_cancel' (Nat.mem_divisors.mp ha2).1
      exact hne (hm1_eq.symm.trans hm2_eq)
  rw [h1]
  let P1 : Finset (ℕ × ℕ) := Pairs.filter (fun p => p.1 ≤ T)
  let P2 : Finset (ℕ × ℕ) := Pairs.filter (fun p => T < p.1)
  have hpart : Pairs = P1 ∪ P2 := by
    ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
    by_cases h : p.1 ≤ T
    · simp [h, show ¬ T < p.1 by omega]
    · simp [h, show T < p.1 by omega]
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_filter]; intro p _ h1' h2'; omega
  rw [hpart, Finset.sum_union hdisj]
  have hP1 : ∑ p ∈ P1, (f p.1 : ℝ) * (p.1 : ℝ) ^ (-s) * (p.2 : ℝ) ^ (-s) =
      ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) * ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s) := by
    have hP1_eq : P1 = (Finset.Icc 1 T).biUnion fun a => (Finset.Icc 1 (N / a)).image fun b => (a, b) := by
      ext ⟨a, b⟩
      simp only [P1, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, haT⟩
        refine ⟨a, ⟨ha1, haT⟩, b, ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hab)⟩, rfl⟩
      · rintro ⟨a1, ⟨ha1, haT⟩, b1, ⟨hb1, hbN⟩, heq⟩
        have ha_eq : a1 = a := (Prod.mk.inj heq).1
        have hb_eq : b1 = b := (Prod.mk.inj heq).2
        subst a1; subst b1
        have hab : a * b ≤ N := by
          have := (Nat.le_div_iff_mul_le (by omega)).mp hbN; linarith
        exact ⟨⟨⟨⟨ha1, by omega⟩, ⟨hb1, by nlinarith⟩⟩, hab⟩, haT⟩
    rw [hP1_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
    · intro a1 _ a2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1' h2'
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨_, _, h2''⟩ := Finset.mem_image.mp h2'
      exact hne (Prod.mk.inj h2'').1.symm
  have hP2 : ∑ p ∈ P2, (f p.1 : ℝ) * (p.1 : ℝ) ^ (-s) * (p.2 : ℝ) ^ (-s) =
      ∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) *
        ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s) := by
    have hP2_eq : P2 = (Finset.Icc 1 (N / T)).biUnion fun b => (Finset.Icc (T + 1) (N / b)).image fun a => (a, b) := by
      ext ⟨a, b⟩
      simp only [P2, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab⟩, haT⟩
        have hbT : b ≤ N / T := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        have haB : a ≤ N / b := (Nat.le_div_iff_mul_le (by omega)).mpr hab
        exact ⟨b, ⟨hb1, hbT⟩, a, ⟨by omega, haB⟩, rfl⟩
      · rintro ⟨b1, ⟨hb1, hbT⟩, a1, ⟨haT, haB⟩, heq⟩
        have ha_eq : a1 = a := (Prod.mk.inj heq).1
        have hb_eq : b1 = b := (Prod.mk.inj heq).2
        subst a1; subst b1
        have hab : a * b ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp haB
        exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨hb1, by nlinarith⟩⟩, hab⟩, by omega⟩
    rw [hP2_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    · intro b1 _ b2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1' h2'
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨_, _, h2''⟩ := Finset.mem_image.mp h2'
      exact hne (Prod.mk.inj h2'').2.symm
  rw [hP1, hP2]

set_option maxHeartbeats 800000 in
lemma master_A1_bound {f : ℕ → ℤ} {M : ℝ} (hM : 2 ≤ M)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, (f k : ℝ)| ≤ M)
    (habs : ∀ m : ℕ, |(f m : ℝ)| ≤ 1)
    (hL_conv : ∀ {s : ℝ}, 0 < s →
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s) atTop (nhds (Lχ f s)) ∧
      ∀ N : ℕ, 1 ≤ N → |Lχ f s - ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s| ≤
        2 * M / ((N + 1 : ℕ) : ℝ) ^ s)
    {s Y : ℝ} (hs_lo : (1 / 2 : ℝ) ≤ s) (hs_hi : s < 1) (hY : 4 * M ≤ Y) :
    |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (convOne f m : ℝ) * (m : ℝ) ^ (-s)) -
      (Y ^ (1 - s) / (1 - s) * Lχ f 1 + (Ztilde s - 1 / (1 - s)) * Lχ f s)| ≤
      Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) * (4 * Real.log Y + 8) := by
  have hM_pos : 0 < M := by linarith
  have hs0 : 0 < s := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs_hi
  have hY_ge8 : 8 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  set N : ℕ := ⌊Y⌋₊
  have hN_le_Y : (N : ℝ) ≤ Y := Nat.floor_le (le_of_lt hY_pos)
  have hY_lt_N1 : Y < (N : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hMY_ge16 : 16 ≤ M * Y := by nlinarith
  have hsMY_ge4 : 4 ≤ Real.sqrt (M * Y) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt hMY_ge16
  set T : ℕ := ⌈Real.sqrt (M * Y)⌉₊
  have hsMY_le_T : Real.sqrt (M * Y) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_lt : (T : ℝ) < Real.sqrt (M * Y) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hT_ge4 : 4 ≤ T := by
    have : (4 : ℝ) ≤ (T : ℝ) := le_trans hsMY_ge4 hsMY_le_T
    exact_mod_cast this
  have hT_le_N : T ≤ N := by
    have hMY_le : M * Y ≤ (Y / 2) ^ 2 := by nlinarith
    have hs_le : Real.sqrt (M * Y) ≤ Y / 2 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ Y / 2)]
      exact Real.sqrt_le_sqrt hMY_le
    have hT_lt_Y : (T : ℝ) < Y := by linarith
    have : (T : ℝ) < (N : ℝ) + 1 := lt_trans hT_lt_Y hY_lt_N1
    have hnat : T < N + 1 := by exact_mod_cast this
    omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  -- Apply corner-free Dirichlet hyperbola split
  rw [hyperbola_split_sum f s N T (by omega) hT_le_N]
  -- Bound Region II
  have hII : |∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) *
      ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)| ≤
      2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) * (Real.log Y + 1) := by
    set U : ℕ := N / T
    have hU_le : (U : ℝ) ≤ Y / (T : ℝ) := by
      have h1 : T * U ≤ N := Nat.mul_div_le N T
      have h2 : (T : ℝ) * (U : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      exact (le_div_iff₀' hT_pos).mpr (le_trans h2 hN_le_Y)
    have hinner : ∀ b ∈ Finset.Icc 1 U,
        |∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)| ≤ 2 * M * (T : ℝ) ^ (-s) := by
      intro b _
      by_cases hle : T + 1 ≤ N / b
      · have hb := abel_dec_bound' (f := fun k => (f k : ℝ)) (g := fun k => (k : ℝ) ^ (-s))
          (le_of_lt hM_pos) hF hle (fun m hm => by
            have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hm_pos)]
            exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos s)
              (Real.rpow_le_rpow (le_of_lt hm_pos) (by exact_mod_cast Nat.le_succ m) (le_of_lt hs0)))
          (Real.rpow_nonneg (Nat.cast_nonneg _) (-s))
        have hT1_le : ((T + 1 : ℕ) : ℝ) ^ (-s) ≤ (T : ℝ) ^ (-s) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hT_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hT_pos s)
            (Real.rpow_le_rpow (le_of_lt hT_pos) (by exact_mod_cast Nat.le_succ T) (le_of_lt hs0))
        nlinarith
      · have hemp : Finset.Icc (T + 1) (N / b) = ∅ := by
          ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, abs_zero]
        have : 0 ≤ (T : ℝ) ^ (-s) := Real.rpow_nonneg (le_of_lt hT_pos) (-s)
        positivity
    by_cases hU0 : U = 0
    · rw [hU0]; simp
      have : 0 ≤ Real.log Y := Real.log_nonneg hY_ge1
      positivity
    · have hU1 : 1 ≤ U := Nat.pos_of_ne_zero hU0
      have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hsum_b : ∑ b ∈ Finset.Icc 1 U, (b : ℝ) ^ (-s) ≤ (U : ℝ) ^ (1 - s) * (Real.log Y + 1) := by
        have hterm : ∀ b ∈ Finset.Icc 1 U, (b : ℝ) ^ (-s) ≤ (U : ℝ) ^ (1 - s) * (1 / (b : ℝ)) := by
          intro b hb
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          have hbU : b ≤ U := (Finset.mem_Icc.mp hb).2
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
          have hpow : (b : ℝ) ^ (1 - s) ≤ (U : ℝ) ^ (1 - s) :=
            Real.rpow_le_rpow (le_of_lt hb_pos) (by exact_mod_cast hbU) (le_of_lt h1s)
          have hid : (b : ℝ) ^ (-s) = (b : ℝ) ^ (1 - s) * (1 / (b : ℝ)) := by
            rw [Real.rpow_sub hb_pos, Real.rpow_one, Real.rpow_neg (le_of_lt hb_pos)]
            field_simp [ne_of_gt hb_pos, ne_of_gt (Real.rpow_pos_of_pos hb_pos s)]
          rw [hid]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
        calc
          ∑ b ∈ Finset.Icc 1 U, (b : ℝ) ^ (-s)
              ≤ ∑ b ∈ Finset.Icc 1 U, (U : ℝ) ^ (1 - s) * (1 / (b : ℝ)) := Finset.sum_le_sum hterm
          _ = (U : ℝ) ^ (1 - s) * ∑ b ∈ Finset.Icc 1 U, (1 / (b : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (U : ℝ) ^ (1 - s) * (Real.log (U : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (sum_inv_le_log_add_one hU1) (Real.rpow_nonneg (le_of_lt hU_pos) _)
          _ ≤ (U : ℝ) ^ (1 - s) * (Real.log Y + 1) := by
                have hU_le_Y : (U : ℝ) ≤ Y := le_trans (by exact_mod_cast Nat.div_le_self N T) hN_le_Y
                exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_log hU_pos hU_le_Y])
                  (Real.rpow_nonneg (le_of_lt hU_pos) _)
      have hU_pow : (U : ℝ) ^ (1 - s) ≤ (Y / (T : ℝ)) ^ (1 - s) :=
        Real.rpow_le_rpow (le_of_lt hU_pos) hU_le (le_of_lt h1s)
      have hT_comb : 2 * M * (T : ℝ) ^ (-s) * (Y / (T : ℝ)) ^ (1 - s) ≤
          2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
        rw [Real.div_rpow (le_of_lt hY_pos) (le_of_lt hT_pos)]
        have hT_cancel : (T : ℝ) ^ (-s) / (T : ℝ) ^ (1 - s) = (T : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_sub hT_pos]; congr 1; ring
        have heq1 : 2 * M * (T : ℝ) ^ (-s) * (Y ^ (1 - s) / (T : ℝ) ^ (1 - s)) =
            2 * M * Y ^ (1 - s) / (T : ℝ) := by
          have : (T : ℝ) ^ (-s) * (Y ^ (1 - s) / (T : ℝ) ^ (1 - s)) = Y ^ (1 - s) * ((T : ℝ) ^ (-s) / (T : ℝ) ^ (1 - s)) := by ring
          rw [mul_assoc, this, hT_cancel, Real.rpow_neg_one]; ring
        rw [heq1]
        have hT_ge : 2 * M * Y ^ (1 - s) / (T : ℝ) ≤ 2 * M * Y ^ (1 - s) / Real.sqrt (M * Y) :=
          div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (mul_pos hM_pos hY_pos)) hsMY_le_T
        have heq2 : 2 * M * Y ^ (1 - s) / Real.sqrt (M * Y) = 2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
          rw [Real.sqrt_mul (le_of_lt hM_pos), Real.sqrt_eq_rpow Y]
          have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
          have hY_eq : Y ^ (1 - s) / Y ^ (1 / 2 : ℝ) = Y ^ ((1 / 2 : ℝ) - s) := by
            rw [← Real.rpow_sub hY_pos]; congr 1; ring
          rw [← hY_eq]
          have h2M : 2 * M = 2 * Real.sqrt M * Real.sqrt M := by linarith
          rw [h2M]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hM_pos), ne_of_gt (Real.rpow_pos_of_pos hY_pos (1/2))]
        linarith
      calc
        |∑ b ∈ Finset.Icc 1 U, (b : ℝ) ^ (-s) * ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)|
            ≤ ∑ b ∈ Finset.Icc 1 U, |(b : ℝ) ^ (-s) * ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.Icc 1 U, (b : ℝ) ^ (-s) * (2 * M * (T : ℝ) ^ (-s)) := by
              refine Finset.sum_le_sum fun b hb => ?_
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) (-s))]
              exact mul_le_mul_of_nonneg_left (hinner b hb) (Real.rpow_nonneg (Nat.cast_nonneg b) (-s))
        _ = (2 * M * (T : ℝ) ^ (-s)) * ∑ b ∈ Finset.Icc 1 U, (b : ℝ) ^ (-s) := by
              rw [← Finset.sum_mul, mul_comm]
        _ ≤ (2 * M * (T : ℝ) ^ (-s)) * ((Y / (T : ℝ)) ^ (1 - s) * (Real.log Y + 1)) := by
              have hlog1 : 0 ≤ Real.log Y + 1 := by linarith [Real.log_nonneg hY_ge1]
              have h1 := le_trans hsum_b (mul_le_mul_of_nonneg_right hU_pow hlog1)
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * M * (T : ℝ) ^ (-s) * (Y / (T : ℝ)) ^ (1 - s)) * (Real.log Y + 1) := by ring
        _ ≤ 2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) * (Real.log Y + 1) :=
              mul_le_mul_of_nonneg_right hT_comb (by linarith [Real.log_nonneg hY_ge1])
  -- Now Region I: apply Ztilde_props to each inner sum ∑_{b ≤ N/a} b^(-s)
  obtain ⟨hZ0, hZ1, hZapprox⟩ := Ztilde_props hs0 hs_hi
  have hfl_eq : ∀ a ∈ Finset.Icc 1 T, ⌊Y / (a : ℝ)⌋₊ = N / a := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ ha_pos]
      have h1 : (N / a) * a ≤ N := Nat.div_mul_le_self N a
      exact le_trans (by exact_mod_cast h1) hN_le_Y
    · rw [div_lt_iff₀ ha_pos]
      have h1 : N + 1 ≤ (N / a + 1) * a := by
        have hlt := Nat.lt_div_mul_add (a := N) (b := a) (by omega : 0 < a)
        have hmul : (N / a + 1) * a = N / a * a + a := by ring
        omega
      have h2 : (N : ℝ) + 1 ≤ (((N / a : ℕ) : ℝ) + 1) * (a : ℝ) := by exact_mod_cast h1
      linarith
  let g : ℝ → ℝ := fun t => (Y ^ (1 - s) / t - t ^ (-s)) / (1 - s)
  -- Region I.c: remainder from Euler-Maclaurin
  have hIc : |(∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) *
      ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
      (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ) +
       Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s))| ≤
      3 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
    have hdiff_eq : (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) *
        ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
        (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ) +
         Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s)) =
        ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) *
          ((∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
            (((Y / (a : ℝ)) ^ (1 - s) - 1) / (1 - s) + Ztilde s)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hpow : (a : ℝ) ^ (-s) * (Y / (a : ℝ)) ^ (1 - s) = Y ^ (1 - s) / (a : ℝ) := by
        rw [Real.div_rpow (le_of_lt hY_pos) (le_of_lt ha_pos)]
        have h1 : (a : ℝ) ^ (-s) / (a : ℝ) ^ (1 - s) = (a : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_sub ha_pos]; congr 1; ring
        have h2 : (a : ℝ) ^ (-s) * (Y ^ (1 - s) / (a : ℝ) ^ (1 - s)) =
            Y ^ (1 - s) * ((a : ℝ) ^ (-s) / (a : ℝ) ^ (1 - s)) := by ring
        rw [h2, h1, Real.rpow_neg_one, div_eq_mul_inv]
      dsimp [g]
      have h3 : (a : ℝ) ^ (-s) * (((Y / (a : ℝ)) ^ (1 - s) - 1) / (1 - s)) =
          (Y ^ (1 - s) / (a : ℝ) - (a : ℝ) ^ (-s)) / (1 - s) := by
        rw [← mul_div_assoc, mul_sub, hpow, mul_one]
      linear_combination (f a : ℝ) * h3
    rw [hdiff_eq]
    calc
      |∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) *
          ((∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
            (((Y / (a : ℝ)) ^ (1 - s) - 1) / (1 - s) + Ztilde s))|
          ≤ ∑ a ∈ Finset.Icc 1 T, |(f a : ℝ) * (a : ℝ) ^ (-s) *
              ((∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
                (((Y / (a : ℝ)) ^ (1 - s) - 1) / (1 - s) + Ztilde s))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.Icc 1 T, (2 * Y ^ (-s)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have haT : a ≤ T := (Finset.mem_Icc.mp ha).2
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
            have hYa : 1 ≤ Y / (a : ℝ) := by
              rw [one_le_div ha_pos]
              exact le_trans (by exact_mod_cast (le_trans haT hT_le_N)) hN_le_Y
            have hza := hZapprox (Y / (a : ℝ)) hYa
            rw [hfl_eq a ha] at hza
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt ha_pos) (-s))]
            have hcancel : (a : ℝ) ^ (-s) * (2 * (Y / (a : ℝ)) ^ (-s)) = 2 * Y ^ (-s) := by
              rw [Real.div_rpow (le_of_lt hY_pos) (le_of_lt ha_pos)]
              have ha_ne : (a : ℝ) ^ (-s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha_pos (-s))
              field_simp [ha_ne]
            have h1 : |(f a : ℝ)| * (a : ℝ) ^ (-s) ≤ 1 * (a : ℝ) ^ (-s) :=
              mul_le_mul_of_nonneg_right (habs a) (Real.rpow_nonneg (le_of_lt ha_pos) (-s))
            have h2 := mul_le_mul h1 hza (abs_nonneg _) (by positivity)
            linarith
      _ = 2 * (T : ℝ) * Y ^ (-s) := by rw [Finset.sum_const, Nat.card_Icc]; simp; ring
      _ ≤ 3 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
            have hT_le : (T : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (M * Y) := by linarith
            have heq : 3 * Real.sqrt (M * Y) * Y ^ (-s) = 3 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
              rw [Real.sqrt_mul (le_of_lt hM_pos), Real.sqrt_eq_rpow Y,
                show 3 * (Real.sqrt M * Y ^ (1 / 2 : ℝ)) * Y ^ (-s) =
                  3 * Real.sqrt M * (Y ^ (1 / 2 : ℝ) * Y ^ (-s)) by ring,
                ← Real.rpow_add hY_pos, show (1 / 2 : ℝ) + -s = (1 / 2 : ℝ) - s by ring]
            have hmul := mul_le_mul_of_nonneg_right (show 2 * (T : ℝ) ≤ 3 * Real.sqrt (M * Y) by linarith)
              (Real.rpow_nonneg (le_of_lt hY_pos) (-s))
            linarith
  -- Region I.b: Ztilde s * tail of Lχ f s
  have hIb : |Ztilde s * Lχ f s - Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s)| ≤
      2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hZ0]
    have htail := (hL_conv hs0).2 T (by omega)
    have hcongr : ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) =
        ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) / (a : ℝ) ^ s :=
      Finset.sum_congr rfl fun a _ => by rw [Real.rpow_neg (Nat.cast_nonneg a), div_eq_mul_inv]
    rw [hcongr]
    have hle1 : Ztilde s * |Lχ f s - ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) / (a : ℝ) ^ s| ≤
        2 * M / ((T + 1 : ℕ) : ℝ) ^ s := by
      have := mul_le_mul hZ1 htail (abs_nonneg _) (by norm_num); linarith
    have hT_le : 2 * M / ((T + 1 : ℕ) : ℝ) ^ s ≤ 2 * M / (Real.sqrt (M * Y)) ^ s := by
      refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) s) ?_
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (by push_cast; linarith) (le_of_lt hs0)
    have hMY_le : 2 * M / (Real.sqrt (M * Y)) ^ s ≤ 2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
      rw [Real.sqrt_eq_rpow (M * Y), ← Real.rpow_mul (by positivity),
        Real.mul_rpow (le_of_lt hM_pos) (le_of_lt hY_pos)]
      have hM_le_Y : M ^ ((1 - s) / 2) ≤ Y ^ ((1 - s) / 2) :=
        Real.rpow_le_rpow (le_of_lt hM_pos) (by linarith) (by linarith)
      have hlhs : 2 * M / (M ^ ((1 / 2 : ℝ) * s) * Y ^ ((1 / 2 : ℝ) * s)) =
          2 * Real.sqrt M * (M ^ ((1 - s) / 2) * Y ^ (-(s / 2))) := by
        rw [Real.sqrt_eq_rpow M]
        have h1 : M ^ ((1 / 2 : ℝ) + (1 - s) / 2) = M * M ^ (-((1 / 2 : ℝ) * s)) := by
          conv_rhs => lhs; rw [← Real.rpow_one M]
          rw [← Real.rpow_add hM_pos]; congr 1; ring
        have h2 : M * (M ^ ((1 / 2 : ℝ) * s))⁻¹ = M ^ (1 / 2 : ℝ) * M ^ ((1 - s) / 2) := by
          rw [← Real.rpow_neg (le_of_lt hM_pos), ← Real.rpow_add hM_pos, h1]
        rw [div_eq_mul_inv, mul_inv, Real.rpow_neg (le_of_lt hY_pos)]
        have : (1 / 2 : ℝ) * s = s / 2 := by ring
        rw [this] at h2 ⊢
        linear_combination 2 * (Y ^ (s / 2))⁻¹ * h2
      have hrhs : 2 * Real.sqrt M * (Y ^ ((1 - s) / 2) * Y ^ (-(s / 2))) =
          2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
        rw [← Real.rpow_add hY_pos]; congr 2; ring
      rw [hlhs, ← hrhs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hM_le_Y (Real.rpow_nonneg (le_of_lt hY_pos) _)) (by positivity)
    linarith
  -- Region I.a: tail of ∑_{a > T} f(a) * g(a) using unimodal Abel bound
  have hIa : |(Y ^ (1 - s) / (1 - s) * Lχ f 1 - 1 / (1 - s) * Lχ f s) -
      ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ)| ≤
      Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) * (2 * Real.log Y + 1) := by
    let t0 : ℝ := Y * s ^ (-(1 / (1 - s)))
    have hs_inv_gt1 : 1 < s ^ (-(1 / (1 - s))) := by
      rw [Real.rpow_neg (le_of_lt hs0), one_lt_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos hs0 _, Real.rpow_lt_one (le_of_lt hs0) hs_hi (by positivity)⟩
    have hY_lt_t0 : Y < t0 := by dsimp [t0]; nlinarith
    have hT1_le_Y : ((T + 1 : ℕ) : ℝ) ≤ Y := by
      have hMY_le : M * Y ≤ (Y / 2) ^ 2 := by nlinarith
      have hs_le : Real.sqrt (M * Y) ≤ Y / 2 := by
        rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ Y / 2)]
        exact Real.sqrt_le_sqrt hMY_le
      push_cast; linarith
    have hT1_le_t0 : ((T + 1 : ℕ) : ℝ) ≤ t0 := le_of_lt (lt_of_le_of_lt hT1_le_Y hY_lt_t0)
    have hderiv_g : ∀ t : ℝ, 0 < t →
        HasDerivAt g ((s - (Y / t) ^ (1 - s)) * t ^ (-s - 1) / (1 - s)) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => Y ^ (1 - s) / x) (-(Y ^ (1 - s) / t ^ 2)) t := by
        have := (hasDerivAt_inv (ne_of_gt ht)).const_mul (Y ^ (1 - s))
        exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring) |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ => x ^ (-s)) ((-s) * t ^ (-s - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
      have hd := (h1.sub h2).div_const (1 - s)
      refine hd.congr_deriv ?_
      have hpow : Y ^ (1 - s) / t ^ 2 = (Y / t) ^ (1 - s) * t ^ (-s - 1) := by
        rw [Real.div_rpow (le_of_lt hY_pos) (le_of_lt ht)]
        have ht2 : (t ^ 2 : ℝ)⁻¹ = t ^ (-2 : ℝ) := by rw [Real.rpow_neg (le_of_lt ht), Real.rpow_two]
        rw [div_eq_mul_inv, ht2, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg (le_of_lt ht), ← Real.rpow_add ht]
        congr 2; ring
      rw [hpow]; ring
    have ht0_pos : 0 < t0 := lt_trans hY_pos hY_lt_t0
    have hratio_t0 : (Y / t0) ^ (1 - s) = s := by
      have hYt0 : Y / t0 = s ^ (1 / (1 - s)) := by
        dsimp [t0]
        rw [div_mul_eq_div_div, div_self (ne_of_gt hY_pos), one_div, Real.rpow_neg (le_of_lt hs0), inv_inv]
      rw [hYt0, ← Real.rpow_mul (le_of_lt hs0), one_div_mul_cancel (ne_of_gt h1s), Real.rpow_one]
    have hanti_g : AntitoneOn g (Set.Icc ((T + 1 : ℕ) : ℝ) t0) := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha.1
        have hcont : ContinuousOn g (Set.Icc a b) := fun t ht =>
          (hderiv_g t (lt_of_lt_of_le ha_pos ht.1)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) := fun t ht =>
          (hderiv_g t (lt_trans ha_pos ht.1)).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
        have hc_pos : 0 < c := lt_trans ha_pos hc.1
        have hfc : deriv g c = (s - (Y / c) ^ (1 - s)) * c ^ (-s - 1) / (1 - s) :=
          (hderiv_g c hc_pos).deriv
        rw [hfc] at hslope
        have hle_ratio : s ≤ (Y / c) ^ (1 - s) := by
          conv_lhs => rw [← hratio_t0]
          exact Real.rpow_le_rpow (div_nonneg (le_of_lt hY_pos) (le_of_lt ht0_pos))
            (div_le_div_of_nonneg_left (le_of_lt hY_pos) hc_pos (le_trans (le_of_lt hc.2) hb.2)) (le_of_lt h1s)
        have hnp : (s - (Y / c) ^ (1 - s)) * c ^ (-s - 1) / (1 - s) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hc_pos) _)) (le_of_lt h1s)
        have hpos : 0 < b - a := sub_pos.mpr hlt
        have heq : g b - g a = (b - a) * ((s - (Y / c) ^ (1 - s)) * c ^ (-s - 1) / (1 - s)) := by
          rw [hslope]; field_simp [ne_of_gt hpos]
        nlinarith
    have hmono_g : MonotoneOn g (Set.Ici t0) := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · have ha_pos : 0 < a := lt_of_lt_of_le ht0_pos ha
        have hcont : ContinuousOn g (Set.Icc a b) := fun t ht =>
          (hderiv_g t (lt_of_lt_of_le ha_pos ht.1)).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) := fun t ht =>
          (hderiv_g t (lt_trans ha_pos ht.1)).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
        have hc_pos : 0 < c := lt_trans ha_pos hc.1
        have hfc : deriv g c = (s - (Y / c) ^ (1 - s)) * c ^ (-s - 1) / (1 - s) :=
          (hderiv_g c hc_pos).deriv
        rw [hfc] at hslope
        have hle_ratio : (Y / c) ^ (1 - s) ≤ s := by
          conv_rhs => rw [← hratio_t0]
          exact Real.rpow_le_rpow (div_nonneg (le_of_lt hY_pos) (le_of_lt hc_pos))
            (div_le_div_of_nonneg_left (le_of_lt hY_pos) ht0_pos (le_trans ha (le_of_lt hc.1))) (le_of_lt h1s)
        have hnn : 0 ≤ (s - (Y / c) ^ (1 - s)) * c ^ (-s - 1) / (1 - s) :=
          div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hc_pos) _)) (le_of_lt h1s)
        have hpos : 0 < b - a := sub_pos.mpr hlt
        have heq : g b - g a = (b - a) * ((s - (Y / c) ^ (1 - s)) * c ^ (-s - 1) / (1 - s)) := by
          rw [hslope]; field_simp [ne_of_gt hpos]
        nlinarith
    have hg_T1_nn : 0 ≤ g ((T + 1 : ℕ) : ℝ) := by
      dsimp [g]
      refine div_nonneg ?_ (le_of_lt h1s)
      have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ (Y / ((T + 1 : ℕ) : ℝ)) ^ (1 - s) :=
        Real.one_le_rpow ((one_le_div hT1_pos).mpr hT1_le_Y) (le_of_lt h1s)
      rw [Real.div_rpow (le_of_lt hY_pos) (le_of_lt hT1_pos), one_le_div (Real.rpow_pos_of_pos hT1_pos _)] at h1
      have h2 : ((T + 1 : ℕ) : ℝ) ^ (-s) = ((T + 1 : ℕ) : ℝ) ^ (1 - s) / ((T + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_sub hT1_pos, Real.rpow_one, Real.rpow_neg (le_of_lt hT1_pos)]
        field_simp [ne_of_gt hT1_pos, ne_of_gt (Real.rpow_pos_of_pos hT1_pos s)]
      rw [h2]
      linarith [div_le_div_of_nonneg_right h1 (le_of_lt hT1_pos)]
    have hg_t0_eq : g t0 = -(t0 ^ (-s)) := by
      dsimp [g]
      have ht0_pos : 0 < t0 := lt_trans hY_pos hY_lt_t0
      have h1 : Y ^ (1 - s) / t0 = s * t0 ^ (-s) := by
        have h2 := hratio_t0
        rw [Real.div_rpow (le_of_lt hY_pos) (le_of_lt ht0_pos), div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos ht0_pos _))] at h2
        rw [h2, mul_div_assoc, Real.rpow_sub ht0_pos, Real.rpow_one, Real.rpow_neg (le_of_lt ht0_pos)]
        field_simp [ne_of_gt ht0_pos, ne_of_gt (Real.rpow_pos_of_pos ht0_pos s)]
      rw [h1]; field_simp [ne_of_gt h1s]; ring
    have hg_np_hi : ∀ t : ℝ, t0 ≤ t → g t ≤ 0 := by
      intro t ht
      dsimp [g]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt h1s)
      have ht_pos : 0 < t := lt_of_lt_of_le (lt_trans hY_pos hY_lt_t0) ht
      have h1 : Y ^ (1 - s) ≤ t ^ (1 - s) :=
        Real.rpow_le_rpow (le_of_lt hY_pos) (le_trans (le_of_lt hY_lt_t0) ht) (le_of_lt h1s)
      have h2 : t ^ (-s) = t ^ (1 - s) / t := by
        rw [Real.rpow_sub ht_pos, Real.rpow_one, Real.rpow_neg (le_of_lt ht_pos)]
        field_simp [ne_of_gt ht_pos, ne_of_gt (Real.rpow_pos_of_pos ht_pos s)]
      rw [h2]; linarith [div_le_div_of_nonneg_right h1 (le_of_lt ht_pos)]
    have hg_T1_le : g ((T + 1 : ℕ) : ℝ) ≤ Y ^ (1 - s) / (T : ℝ) * Real.log Y := by
      have hT1_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
      have hrew : g ((T + 1 : ℕ) : ℝ) = ((T + 1 : ℕ) : ℝ) ^ (-s) *
          (((Y / ((T + 1 : ℕ) : ℝ)) ^ (1 - s) - 1) / (1 - s)) := by
        dsimp [g]
        rw [Real.div_rpow (le_of_lt hY_pos) (le_of_lt hT1_pos)]
        have h1 : ((T + 1 : ℕ) : ℝ) ^ (-s) * (Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) ^ (1 - s)) =
            Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) := by
          have : ((T + 1 : ℕ) : ℝ) ^ (-s) / ((T + 1 : ℕ) : ℝ) ^ (1 - s) = ((T + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_sub hT1_pos]; congr 1; ring
          calc
            ((T + 1 : ℕ) : ℝ) ^ (-s) * (Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) ^ (1 - s))
                = Y ^ (1 - s) * (((T + 1 : ℕ) : ℝ) ^ (-s) / ((T + 1 : ℕ) : ℝ) ^ (1 - s)) := by ring
            _ = Y ^ (1 - s) * ((T + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by rw [this]
            _ = Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
        rw [← mul_div_assoc, mul_sub, h1, mul_one]
      rw [hrew]
      have hge1 : 1 ≤ Y / ((T + 1 : ℕ) : ℝ) := (one_le_div hT1_pos).mpr hT1_le_Y
      have hrp := rpow_sub_one_div_le hge1 h1s
      have hmul := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg (le_of_lt hT1_pos) (-s))
      have h1 : ((T + 1 : ℕ) : ℝ) ^ (-s) * ((Y / ((T + 1 : ℕ) : ℝ)) ^ (1 - s) * Real.log (Y / ((T + 1 : ℕ) : ℝ))) =
          Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) * Real.log (Y / ((T + 1 : ℕ) : ℝ)) := by
        rw [← mul_assoc, Real.div_rpow (le_of_lt hY_pos) (le_of_lt hT1_pos)]
        congr 1
        have : ((T + 1 : ℕ) : ℝ) ^ (-s) / ((T + 1 : ℕ) : ℝ) ^ (1 - s) = ((T + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_sub hT1_pos]; congr 1; ring
        calc
          ((T + 1 : ℕ) : ℝ) ^ (-s) * (Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) ^ (1 - s))
              = Y ^ (1 - s) * (((T + 1 : ℕ) : ℝ) ^ (-s) / ((T + 1 : ℕ) : ℝ) ^ (1 - s)) := by ring
          _ = Y ^ (1 - s) * ((T + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by rw [this]
          _ = Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      have hlog_le : Real.log (Y / ((T + 1 : ℕ) : ℝ)) ≤ Real.log Y :=
        Real.log_le_log (by positivity) (div_le_self (le_of_lt hY_pos) (by exact_mod_cast (by omega : 1 ≤ T + 1)))
      have hdiv_le : Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) ≤ Y ^ (1 - s) / (T : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hT_pos (by exact_mod_cast Nat.le_succ T)
      calc
        ((T + 1 : ℕ) : ℝ) ^ (-s) * (((Y / ((T + 1 : ℕ) : ℝ)) ^ (1 - s) - 1) / (1 - s))
            ≤ Y ^ (1 - s) / ((T + 1 : ℕ) : ℝ) * Real.log (Y / ((T + 1 : ℕ) : ℝ)) := h1 ▸ hmul
        _ ≤ Y ^ (1 - s) / (T : ℝ) * Real.log Y :=
              mul_le_mul hdiv_le hlog_le (Real.log_nonneg hge1) (by positivity)
    have htail_N : ∀ K : ℕ, T + 1 ≤ K →
        |∑ a ∈ Finset.Icc (T + 1) K, (f a : ℝ) * g (a : ℝ)| ≤
          Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) * (2 * Real.log Y + 1) := by
      intro K hK
      have hb := abel_unimodal_tail_bound (le_of_lt hM_pos) hF hT1_le_t0 hg_T1_nn
        (by rw [hg_t0_eq]; linarith [Real.rpow_nonneg (le_of_lt (lt_trans hY_pos hY_lt_t0)) (-s)])
        hanti_g hmono_g hg_np_hi hK
      have hneg_t0 : -g t0 ≤ Y ^ (-s) := by
        rw [hg_t0_eq, neg_neg, Real.rpow_neg (le_of_lt (lt_trans hY_pos hY_lt_t0)), Real.rpow_neg (le_of_lt hY_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hY_pos s) (Real.rpow_le_rpow (le_of_lt hY_pos) (le_of_lt hY_lt_t0) (le_of_lt hs0))
      have hterm1 : 2 * M * g ((T + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) * Real.log Y := by
        have h1 : 2 * M * (Y ^ (1 - s) / (T : ℝ)) ≤ 2 * M * (Y ^ (1 - s) / Real.sqrt (M * Y)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hsMY_le_T) (by positivity)
        have h2 : 2 * M * (Y ^ (1 - s) / Real.sqrt (M * Y)) = 2 * Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
          rw [Real.sqrt_mul (le_of_lt hM_pos), Real.sqrt_eq_rpow Y]
          have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
          have hY_eq : Y ^ (1 - s) / Y ^ (1 / 2 : ℝ) = Y ^ ((1 / 2 : ℝ) - s) := by
            rw [← Real.rpow_sub hY_pos]; congr 1; ring
          rw [← hY_eq]
          have h2M : 2 * M = 2 * Real.sqrt M * Real.sqrt M := by linarith
          rw [h2M]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hM_pos), ne_of_gt (Real.rpow_pos_of_pos hY_pos (1/2))]
        have h3 := mul_le_mul_of_nonneg_left hg_T1_le (show 0 ≤ 2 * M by positivity)
        have h4 := mul_le_mul_of_nonneg_right (le_trans h1 (le_of_eq h2)) (Real.log_nonneg hY_ge1)
        linarith
      have hterm2 : 2 * M * (-g t0) ≤ Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
        have h1 : 2 * M * Y ^ (-s) ≤ Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
          have hsq : 2 * Real.sqrt M ≤ Real.sqrt Y := by
            rw [show 2 * Real.sqrt M = Real.sqrt (4 * M) by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
            exact Real.sqrt_le_sqrt hY
          have heq1 : 2 * M * Y ^ (-s) = Real.sqrt M * (2 * Real.sqrt M) * Y ^ (-s) := by
            have hMsq := Real.mul_self_sqrt (le_of_lt hM_pos)
            linear_combination -2 * Y ^ (-s) * hMsq
          have heq2 : Real.sqrt M * Real.sqrt Y * Y ^ (-s) = Real.sqrt M * Y ^ ((1 / 2 : ℝ) - s) := by
            rw [Real.sqrt_eq_rpow Y, mul_assoc, ← Real.rpow_add hY_pos, show (1 / 2 : ℝ) + -s = (1 / 2 : ℝ) - s by ring]
          rw [heq1, ← heq2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg M)) (Real.rpow_nonneg (le_of_lt hY_pos) (-s))
        nlinarith
      nlinarith
    -- Pass to the limit K → ∞
    have htend_full : Tendsto (fun K : ℕ => ∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * g (a : ℝ)) atTop
        (nhds (Y ^ (1 - s) / (1 - s) * Lχ f 1 - 1 / (1 - s) * Lχ f s)) := by
      have ht1 := (hL_conv zero_lt_one).1.const_mul (Y ^ (1 - s) / (1 - s))
      have ht2 := (hL_conv hs0).1.const_mul (1 / (1 - s))
      have ht := ht1.sub ht2
      refine ht.congr fun K => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [g]; rw [Real.rpow_one, Real.rpow_neg (Nat.cast_nonneg a)]; ring
    have htend_tail : Tendsto (fun K : ℕ => |∑ a ∈ Finset.Icc (T + 1) K, (f a : ℝ) * g (a : ℝ)|) atTop
        (nhds |(Y ^ (1 - s) / (1 - s) * Lχ f 1 - 1 / (1 - s) * Lχ f s) -
          ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ)|) := by
      have ht_sub := (htend_full.sub
        (tendsto_const_nhds (x := ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ)))).abs
      refine ht_sub.congr' ?_
      filter_upwards [eventually_ge_atTop (T + 1)] with K hK
      have hunion : Finset.Icc 1 K = Finset.Icc 1 T ∪ Finset.Icc (T + 1) K := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 T) (Finset.Icc (T + 1) K) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    refine le_of_tendsto htend_tail ?_
    filter_upwards [eventually_ge_atTop (T + 1)] with K hK
    exact htail_N K hK
  -- Combine Region II + I.c + I.b + I.a!
  have hcombine :
      ((∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) * ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) +
       (∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) * ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s))) -
      (Y ^ (1 - s) / (1 - s) * Lχ f 1 + (Ztilde s - 1 / (1 - s)) * Lχ f s) =
      ((∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) * ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
       (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ) + Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s))) +
      (∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) * ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)) -
      ((Y ^ (1 - s) / (1 - s) * Lχ f 1 - 1 / (1 - s) * Lχ f s) - ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ)) -
      (Ztilde s * Lχ f s - Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s)) := by ring
  rw [hcombine]
  have ht1 := abs_sub
    (((∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) * ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
       (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ) + Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s))) +
      (∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) * ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)) -
      ((Y ^ (1 - s) / (1 - s) * Lχ f 1 - 1 / (1 - s) * Lχ f s) - ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ)))
    (Ztilde s * Lχ f s - Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s))
  have ht2 := abs_sub
    (((∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) * ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
       (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ) + Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s))) +
      (∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) * ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s)))
    ((Y ^ (1 - s) / (1 - s) * Lχ f 1 - 1 / (1 - s) * Lχ f s) - ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ))
  have ht3 := abs_add_le
    ((∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s) * ∑ b ∈ Finset.Icc 1 (N / a), (b : ℝ) ^ (-s)) -
       (∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * g (a : ℝ) + Ztilde s * ∑ a ∈ Finset.Icc 1 T, (f a : ℝ) * (a : ℝ) ^ (-s)))
    (∑ b ∈ Finset.Icc 1 (N / T), (b : ℝ) ^ (-s) * ∑ a ∈ Finset.Icc (T + 1) (N / b), (f a : ℝ) * (a : ℝ) ^ (-s))
  linarith

/- ### 5. Landau positivity 0 < Lχ f 1 (elementary 25-line proof!) -/

lemma L_one_pos {f : ℕ → ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, (f k : ℝ)| ≤ M)
    (habs : ∀ m : ℕ, |(f m : ℝ)| ≤ 1)
    (hnn : ∀ m : ℕ, 0 ≤ convOne f m)
    (hsq : ∀ k : ℕ, 0 < k → 1 ≤ convOne f (k ^ 2))
    (hL_conv : ∀ {s : ℝ}, 0 < s →
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s) atTop (nhds (Lχ f s)) ∧
      ∀ N : ℕ, 1 ≤ N → |Lχ f s - ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s| ≤
        2 * M / ((N + 1 : ℕ) : ℝ) ^ s)
    (hhyp : Tendsto (fun X : ℕ => (∑ m ∈ Finset.Icc 1 X, (convOne f m : ℝ)) / (X : ℝ))
      atTop (nhds (Lχ f 1))) :
    0 < Lχ f 1 := by
  have hge0 : 0 ≤ Lχ f 1 := by
    refine ge_of_tendsto hhyp ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    exact div_nonneg (Finset.sum_nonneg fun m _ => by exact_mod_cast hnn m) (Nat.cast_nonneg X)
  rcases eq_or_lt_of_le hge0 with hzero | hpos
  · exfalso
    have hL0 : Lχ f 1 = 0 := hzero.symm
    obtain ⟨hZ0, hZ1, hZapprox⟩ := Ztilde_props (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    -- Show ∑_{m=1}^{K^2} a(m)/√m ≤ 14 * M + 2 for every K ≥ 2
    have hupper : ∀ K : ℕ, 2 ≤ K →
        ∑ m ∈ Finset.Icc 1 (K ^ 2), (convOne f m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 14 * M + 2 := by
      intro K hK2
      have hK_le : K ≤ K ^ 2 := by nlinarith
      rw [hyperbola_split_sum f (1 / 2 : ℝ) (K ^ 2) K (by omega) hK_le]
      have hK2_div : K ^ 2 / K = K := by rw [sq, Nat.mul_div_cancel_left K (by omega)]
      rw [hK2_div]
      -- Region II bound ≤ 4 * M
      have hII : ∑ b ∈ Finset.Icc 1 K, (b : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ a ∈ Finset.Icc (K + 1) (K ^ 2 / b), (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 * M := by
        have hinner : ∀ b ∈ Finset.Icc 1 K,
            |∑ a ∈ Finset.Icc (K + 1) (K ^ 2 / b), (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ))| ≤
              2 * M / Real.sqrt (K : ℝ) := by
          intro b _
          by_cases hle : K + 1 ≤ K ^ 2 / b
          · have hb := abel_dec_bound' (f := fun k => (f k : ℝ)) (g := fun k => (k : ℝ) ^ (-(1 / 2 : ℝ)))
              hM hF hle (fun m hm => by
                have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
                have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
                rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hm_pos)]
                exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos (1/2))
                  (Real.rpow_le_rpow (le_of_lt hm_pos) (by exact_mod_cast Nat.le_succ m) (by norm_num)))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            have hK1 : ((K + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt (K : ℝ) := by
              rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
              exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ K))
            have hmul := mul_le_mul_of_nonneg_left hK1 (show 0 ≤ 2 * M by linarith)
            rw [mul_one_div] at hmul
            linarith
          · have hemp : Finset.Icc (K + 1) (K ^ 2 / b) = ∅ := by
              ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.sum_empty, abs_zero]; positivity
        calc
          ∑ b ∈ Finset.Icc 1 K, (b : ℝ) ^ (-(1 / 2 : ℝ)) *
              ∑ a ∈ Finset.Icc (K + 1) (K ^ 2 / b), (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ ∑ b ∈ Finset.Icc 1 K, (1 / Real.sqrt (b : ℝ)) * (2 * M / Real.sqrt (K : ℝ)) := by
                refine Finset.sum_le_sum fun b hb => ?_
                have hbp : (b : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (b : ℝ) := by
                  rw [Real.rpow_neg (Nat.cast_nonneg b), ← Real.sqrt_eq_rpow, one_div]
                rw [hbp]
                exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hinner b hb)) (by positivity)
          _ = (2 * M / Real.sqrt (K : ℝ)) * ∑ b ∈ Finset.Icc 1 K, (1 / Real.sqrt (b : ℝ)) := by
                rw [← Finset.sum_mul, mul_comm]
          _ ≤ (2 * M / Real.sqrt (K : ℝ)) * (2 * Real.sqrt (K : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_sqrt_le K) (by positivity)
          _ = 4 * M := by field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (K : ℝ)))]; ring
      -- Region I bound ≤ 10 * M + 2
      have hI : ∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ b ∈ Finset.Icc 1 (K ^ 2 / a), (b : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 10 * M + 2 := by
        have hfl : ∀ a ∈ Finset.Icc 1 K, ⌊((K ^ 2 : ℕ) : ℝ) / (a : ℝ)⌋₊ = K ^ 2 / a := by
          intro a ha
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
          refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
          · rw [le_div_iff₀ ha_pos]; exact_mod_cast Nat.div_mul_le_self (K ^ 2) a
          · rw [div_lt_iff₀ ha_pos]
            have hlt := Nat.lt_div_mul_add (a := K ^ 2) (b := a) (by omega : 0 < a)
            have hmul : (K ^ 2 / a + 1) * a = K ^ 2 / a * a + a := by ring
            have : K ^ 2 < (K ^ 2 / a + 1) * a := by omega
            exact_mod_cast this
        have hI_split : ∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ b ∈ Finset.Icc 1 (K ^ 2 / a), (b : ℝ) ^ (-(1 / 2 : ℝ)) =
            2 * (K : ℝ) * (∑ a ∈ Finset.Icc 1 K, (f a : ℝ) / (a : ℝ)) +
            (Ztilde (1 / 2 : ℝ) - 2) * (∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ))) +
            ∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((∑ b ∈ Finset.Icc 1 (K ^ 2 / a), (b : ℝ) ^ (-(1 / 2 : ℝ))) -
                (((((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - (1 / 2 : ℝ)) + Ztilde (1 / 2 : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
          have hpow : (a : ℝ) ^ (-(1 / 2 : ℝ)) * ((((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) ^ (1 - (1 / 2 : ℝ))) =
              (K : ℝ) / (a : ℝ) := by
            rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
              Real.div_rpow (by positivity) (le_of_lt ha_pos), ← Real.sqrt_eq_rpow,
              show ((K ^ 2 : ℕ) : ℝ) = (K : ℝ) ^ 2 by push_cast; ring,
              Real.sqrt_sq (Nat.cast_nonneg K), Real.rpow_neg (le_of_lt ha_pos), ← Real.sqrt_eq_rpow]
            calc
              (Real.sqrt (a : ℝ))⁻¹ * ((K : ℝ) / Real.sqrt (a : ℝ))
                  = (K : ℝ) / (Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ)) := by ring
              _ = (K : ℝ) / (a : ℝ) := by rw [Real.mul_self_sqrt (le_of_lt ha_pos)]
          have h12 : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
          rw [h12] at hpow ⊢
          linear_combination 2 * (f a : ℝ) * hpow
        rw [hI_split]
        have hIa : 2 * (K : ℝ) * |∑ a ∈ Finset.Icc 1 K, (f a : ℝ) / (a : ℝ)| ≤ 4 * M := by
          have ht := (hL_conv zero_lt_one).2 K (by omega)
          simp only [Real.rpow_one, hL0, zero_sub, abs_neg] at ht
          have h1 : 2 * (K : ℝ) * (2 * M / ((K + 1 : ℕ) : ℝ)) ≤ 4 * M := by
            have hK_le_K1 : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
            have : (K : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hK_le_K1
            have : 2 * (K : ℝ) * (2 * M / ((K + 1 : ℕ) : ℝ)) = 4 * M * ((K : ℝ) / ((K + 1 : ℕ) : ℝ)) := by ring
            nlinarith
          nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * (K : ℝ) by positivity)]
        have hIb : |(Ztilde (1 / 2 : ℝ) - 2) * ∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ))| ≤ 4 * M := by
          have hb := abel_dec_bound' (f := fun k => (f k : ℝ)) (g := fun k => (k : ℝ) ^ (-(1 / 2 : ℝ)))
            hM hF (by omega : 1 ≤ K) (fun m hm => by
              have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hm_pos)]
              exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos (1/2))
                (Real.rpow_le_rpow (le_of_lt hm_pos) (by exact_mod_cast Nat.le_succ m) (by norm_num)))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          simp only [Nat.cast_one, Real.one_rpow, mul_one] at hb
          rw [abs_mul, abs_of_nonpos (by linarith)]
          nlinarith
        have hIc : |∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((∑ b ∈ Finset.Icc 1 (K ^ 2 / a), (b : ℝ) ^ (-(1 / 2 : ℝ))) -
              (((((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - (1 / 2 : ℝ)) + Ztilde (1 / 2 : ℝ)))| ≤ 2 := by
          calc
            |∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
                ((∑ b ∈ Finset.Icc 1 (K ^ 2 / a), (b : ℝ) ^ (-(1 / 2 : ℝ))) -
                  (((((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - (1 / 2 : ℝ)) + Ztilde (1 / 2 : ℝ)))|
                ≤ ∑ a ∈ Finset.Icc 1 K, |(f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
                    ((∑ b ∈ Finset.Icc 1 (K ^ 2 / a), (b : ℝ) ^ (-(1 / 2 : ℝ))) -
                      (((((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - (1 / 2 : ℝ)) + Ztilde (1 / 2 : ℝ)))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a ∈ Finset.Icc 1 K, (2 / (K : ℝ)) := by
                  refine Finset.sum_le_sum fun a ha => ?_
                  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
                  have haK : a ≤ K := (Finset.mem_Icc.mp ha).2
                  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
                  have hge1 : 1 ≤ ((K ^ 2 : ℕ) : ℝ) / (a : ℝ) := by
                    rw [one_le_div ha_pos]; exact_mod_cast (by nlinarith : a ≤ K ^ 2)
                  have hz := hZapprox (((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) hge1
                  rw [hfl a ha] at hz
                  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt ha_pos) _)]
                  have hcancel : (a : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) ^ (-(1 / 2 : ℝ))) = 2 / (K : ℝ) := by
                    rw [Real.div_rpow (by positivity) (le_of_lt ha_pos)]
                    have ha_ne : (a : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha_pos _)
                    have h1' : (a : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (((K ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (a : ℝ) ^ (-(1 / 2 : ℝ)))) =
                        2 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by field_simp [ha_ne]
                    rw [h1', Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
                      show ((K ^ 2 : ℕ) : ℝ) = (K : ℝ) ^ 2 by push_cast; ring,
                      Real.sqrt_sq (Nat.cast_nonneg K), div_eq_mul_inv]
                  have h1 : |(f a : ℝ)| * (a : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 * (a : ℝ) ^ (-(1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_right (habs a) (Real.rpow_nonneg (le_of_lt ha_pos) _)
                  have h2 := mul_le_mul h1 hz (abs_nonneg _) (by positivity)
                  linarith
            _ = 2 := by
                  rw [Finset.sum_const, Nat.card_Icc]; simp
                  field_simp [ne_of_gt (show (0 : ℝ) < (K : ℝ) by positivity)]
        have hIa' : 2 * (K : ℝ) * (∑ a ∈ Finset.Icc 1 K, (f a : ℝ) / (a : ℝ)) ≤ 4 * M := by
          have := mul_le_mul_of_nonneg_left (le_abs_self (∑ a ∈ Finset.Icc 1 K, (f a : ℝ) / (a : ℝ)))
            (show 0 ≤ 2 * (K : ℝ) by positivity)
          linarith
        linarith [le_abs_self ((Ztilde (1 / 2 : ℝ) - 2) * ∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ))),
          le_abs_self (∑ a ∈ Finset.Icc 1 K, (f a : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((∑ b ∈ Finset.Icc 1 (K ^ 2 / a), (b : ℝ) ^ (-(1 / 2 : ℝ))) -
              (((((K ^ 2 : ℕ) : ℝ) / (a : ℝ)) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - (1 / 2 : ℝ)) + Ztilde (1 / 2 : ℝ))))]
      linarith
    -- Lower bound: ∑_{m=1}^{(2^R)^2} a(m)/√m ≥ ∑_{k=1}^{2^R} 1/k ≥ 1 + R / 2
    have hharm : ∀ R : ℕ, 1 + (R : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ R), (1 : ℝ) / (k : ℝ) := by
      intro R
      induction R with
      | zero => simp
      | succ R ih =>
        have hunion : Finset.Icc (1 : ℕ) (2 ^ (R + 1)) =
            Finset.Icc (1 : ℕ) (2 ^ R) ∪ Finset.Icc (2 ^ R + 1) (2 ^ (R + 1)) := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]
          have : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by norm_num)
          have : 2 ^ (R + 1) = 2 * 2 ^ R := by rw [pow_succ']
          omega
        have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ R)) (Finset.Icc (2 ^ R + 1) (2 ^ (R + 1))) := by
          rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hunion, Finset.sum_union hdisj]
        have hblock : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Icc (2 ^ R + 1 : ℕ) (2 ^ (R + 1)), (1 : ℝ) / (k : ℝ) := by
          calc
            (1 / 2 : ℝ) = ∑ _k ∈ Finset.Icc (2 ^ R + 1 : ℕ) (2 ^ (R + 1)), (1 : ℝ) / ((2 ^ (R + 1) : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc]
              have hcard : 2 ^ (R + 1) + 1 - (2 ^ R + 1) = 2 ^ R := by rw [pow_succ']; omega
              rw [hcard]; simp only [nsmul_eq_mul, pow_succ']; push_cast
              field_simp [ne_of_gt (show (0 : ℝ) < (2 : ℝ) ^ R by positivity)]
            _ ≤ ∑ k ∈ Finset.Icc (2 ^ R + 1 : ℕ) (2 ^ (R + 1)), (1 : ℝ) / (k : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := by
                have := (Finset.mem_Icc.mp hk).1
                have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
                omega
              have hk2 : k ≤ 2 ^ (R + 1) := (Finset.mem_Icc.mp hk).2
              exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk2)
        push_cast; linarith
    let R : ℕ := ⌈2 * (14 * M + 2)⌉₊ + 1
    have hR1 : 1 ≤ R := by omega
    have h2R_ge2 : 2 ≤ 2 ^ R := by
      have : 2 ^ 1 ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR1
      omega
    have hlow : 1 + (R : ℝ) / 2 ≤
        ∑ m ∈ Finset.Icc 1 ((2 ^ R) ^ 2), (convOne f m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      let Ssq : Finset ℕ := (Finset.Icc (1 : ℕ) (2 ^ R)).image (fun k => k ^ 2)
      have hsub : Ssq ⊆ Finset.Icc 1 ((2 ^ R) ^ 2) := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by nlinarith, Nat.pow_le_pow_left hk2 2⟩
      have hsum_ge : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ R), (1 : ℝ) / (k : ℝ) ≤
          ∑ m ∈ Ssq, (convOne f m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.sum_image (fun a _ b _ h => by nlinarith)]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have ha_ge1 : (1 : ℝ) ≤ (convOne f (k ^ 2) : ℝ) := by exact_mod_cast hsq k (by omega)
        have hpow : ((k ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (k : ℝ) := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
            show ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 by push_cast; ring,
            Real.sqrt_sq (Nat.cast_nonneg k), one_div]
        rw [hpow]
        nlinarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun m : ℕ => (convOne f m : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) hsub
        (fun m _ _ => mul_nonneg (show (0 : ℝ) ≤ (convOne f m : ℝ) by exact_mod_cast hnn m)
          (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      linarith [hharm R]
    have hR_big : 14 * M + 2 < 1 + (R : ℝ) / 2 := by
      have h1 : 2 * (14 * M + 2) ≤ (⌈2 * (14 * M + 2)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (R : ℝ) = (⌈2 * (14 * M + 2)⌉₊ : ℝ) + 1 := by dsimp [R]; push_cast; ring
      linarith
    linarith [hupper (2 ^ R) h2R_ge2]
  · exact hpos

/- ### 6. Continuity on [1/2, 1] and IVT zero existence -/

lemma Lχ_continuousOn {f : ℕ → ℤ} {M : ℝ} (hM : 0 ≤ M)
    (hL_conv : ∀ {s : ℝ}, 0 < s →
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s) atTop (nhds (Lχ f s)) ∧
      ∀ N : ℕ, 1 ≤ N → |Lχ f s - ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s| ≤
        2 * M / ((N + 1 : ℕ) : ℝ) ^ s) :
    ContinuousOn (Lχ f) (Set.Icc (1 / 2 : ℝ) 1) := by
  let S : ℕ → ℝ → ℝ := fun N s => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s
  have hS_cont : ∀ N : ℕ, ContinuousOn (S N) (Set.Icc (1 / 2 : ℝ) 1) := by
    intro N
    refine continuousOn_finsetSum _ fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    refine continuousOn_const.div ?_ (fun s _ => ne_of_gt (Real.rpow_pos_of_pos hm_pos s))
    exact continuousOn_const.rpow continuousOn_id (fun _ _ => Or.inl (ne_of_gt hm_pos))
  have hunif : TendstoUniformlyOn S (Lχ f) atTop (Set.Icc (1 / 2 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ => 2 * M / Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hsq : Tendsto (fun N : ℕ => Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have := (tendsto_inv_atTop_zero.comp hsq).const_mul (2 * M)
      simpa [mul_zero, div_eq_mul_inv] using this
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    filter_upwards [eventually_ge_atTop (max N0 1)] with N hN s hs
    rw [Real.dist_eq]
    have hs_pos : 0 < s := by linarith [hs.1]
    have htail := (hL_conv hs_pos).2 N (le_trans (le_max_right N0 1) hN)
    have hpow : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ s := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N + 1)) hs.1
    have hdiv : 2 * M / ((N + 1 : ℕ) : ℝ) ^ s ≤ 2 * M / Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hpow
    have h2 := hN0 N (le_trans (le_max_left N0 1) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact lt_of_le_of_lt (le_trans htail hdiv) h2
  exact hunif.continuousOn (Filter.Eventually.of_forall hS_cont).frequently

lemma exists_zero_Ioo_of_neg_pos {f : ℕ → ℤ}
    (hcont : ContinuousOn (Lχ f) (Set.Icc (1 / 2 : ℝ) 1))
    (hneg : Lχ f (49 / 50 : ℝ) < 0) (hpos : 0 < Lχ f 1) :
    ∃ β : ℝ, (49 / 50 : ℝ) < β ∧ β < 1 ∧ Lχ f β = 0 := by
  have hsub : Set.Icc (49 / 50 : ℝ) 1 ⊆ Set.Icc (1 / 2 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hmem : (0 : ℝ) ∈ Set.Ioo (Lχ f (49 / 50 : ℝ)) (Lχ f 1) := ⟨hneg, hpos⟩
  obtain ⟨β, hβ_mem, hβ0⟩ := intermediate_value_Ioo (by norm_num : (49 / 50 : ℝ) ≤ 1) (hcont.mono hsub) hmem
  exact ⟨β, hβ_mem.1, hβ_mem.2, hβ0⟩

/- ### 7. Direct difference-quotient bound for 0 < 1 - β < 1 / 2000 -/

lemma diff_quot_bound {f : ℕ → ℤ} {M_nat : ℕ} (hM_ge2 : 2 ≤ M_nat)
    (hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, (f k : ℝ)| ≤ (M_nat : ℝ))
    (habs : ∀ m : ℕ, |(f m : ℝ)| ≤ 1)
    (heven : ∀ m : ℕ, 2 ∣ m → f m = 0)
    (hL_conv : ∀ {s : ℝ}, 0 < s →
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s) atTop (nhds (Lχ f s)) ∧
      ∀ N : ℕ, 1 ≤ N → |Lχ f s - ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ s| ≤
        2 * (M_nat : ℝ) / ((N + 1 : ℕ) : ℝ) ^ s)
    {β : ℝ} (hβ_lo : 1 - (1 / 2000 : ℝ) < β) (hβ_hi : β < 1) (hzero : Lχ f β = 0) :
    let U : ℝ := 4 * (M_nat : ℝ)
    Lχ f 1 / (1 - β) ≤ U ^ (1 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log U) ^ 2 + (1 / 2 : ℝ) * Real.log U + 1) := by
  intro U
  have hd_pos : 0 < 1 - β := sub_pos.mpr hβ_hi
  have hd_lt : 1 - β < 1 / 2000 := by linarith
  have hβ_gt_half : (1 / 2 : ℝ) < β := by linarith
  have hβ_pos : 0 < β := by linarith
  set Unat : ℕ := 4 * M_nat
  have hUnat_ge8 : 8 ≤ Unat := by omega
  have hU_eq : U = (Unat : ℝ) := by dsimp [U, Unat]; push_cast; ring
  have hU_ge8 : 8 ≤ U := by rw [hU_eq]; exact_mod_cast hUnat_ge8
  have hU_pos : 0 < U := by linarith
  let h : ℝ → ℝ := fun t => (t ^ (-β) - t ^ (-1 : ℝ)) / (1 - β)
  -- Show h is antitone on [U, ∞) using log 8 > 2 ≥ (1 - β) / β / (1 - β) = 1 / β
  have hlog8_gt2 : 2 < Real.log 8 := by
    rw [← Real.log_exp 2]
    refine Real.log_lt_log (Real.exp_pos 2) ?_
    have he : Real.exp 1 < 28 / 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hanti_h : AntitoneOn h (Set.Ici U) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · have ha_pos : 0 < a := lt_of_lt_of_le hU_pos ha
      have hderiv : ∀ t ∈ Set.Icc a b,
          HasDerivAt h ((1 - β * t ^ (1 - β)) / (t ^ 2 * (1 - β))) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
        have h1 : HasDerivAt (fun x : ℝ => x ^ (-β)) ((-β) * t ^ (-β - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos))
        have h2 : HasDerivAt (fun x : ℝ => x ^ (-1 : ℝ)) ((-1) * t ^ ((-1 : ℝ) - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos))
        refine ((h1.sub h2).div_const (1 - β)).congr_deriv ?_
        have hp1 : t ^ (-β - 1) = t ^ (1 - β) / t ^ 2 := by
          rw [show (t ^ 2 : ℝ) = t ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_sub ht_pos]
          congr 1; ring
        have hp2 : t ^ ((-1 : ℝ) - 1) = 1 / t ^ 2 := by
          rw [show ((-1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt ht_pos), Real.rpow_two, one_div]
        rw [hp1, hp2]; field_simp [ne_of_gt ht_pos, ne_of_gt hd_pos]; ring
      have hcont : ContinuousOn h (Set.Icc a b) := fun t ht =>
        (hderiv t ht).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ h (Set.Ioo a b) := fun t ht =>
        (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h hlt hcont hdiff
      have hfc : deriv h c = (1 - β * c ^ (1 - β)) / (c ^ 2 * (1 - β)) :=
        (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
      rw [hfc] at hslope
      have hc8 : 8 ≤ c := le_trans hU_ge8 (le_trans ha (le_of_lt hc.1))
      have hβc_ge1 : 1 ≤ β * c ^ (1 - β) := by
        have hlog_pos : 0 ≤ Real.log (β * c ^ (1 - β)) := by
          rw [Real.log_mul (ne_of_gt hβ_pos) (ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)),
            Real.log_rpow (by linarith)]
          have hlogβ : Real.log (1 / β) ≤ (1 - β) / β := by
            have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hβ_pos)
            have heq : 1 / β - 1 = (1 - β) / β := by field_simp [ne_of_gt hβ_pos]
            linarith
          have hlogβ' : -Real.log β ≤ 2 * (1 - β) := by
            rw [one_div, Real.log_inv] at hlogβ
            have : (1 - β) / β ≤ 2 * (1 - β) := by
              rw [div_le_iff₀ hβ_pos]; nlinarith
            linarith
          have hlogc : 2 ≤ Real.log c := le_trans (le_of_lt hlog8_gt2) (Real.log_le_log (by norm_num) hc8)
          nlinarith
        conv_lhs => rw [← Real.exp_zero]
        conv_rhs => rw [← Real.exp_log (mul_pos hβ_pos (Real.rpow_pos_of_pos (by linarith) _))]
        exact Real.exp_le_exp.mpr hlog_pos
      have hnp : (1 - β * c ^ (1 - β)) / (c ^ 2 * (1 - β)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      have heq : h b - h a = (b - a) * ((1 - β * c ^ (1 - β)) / (c ^ 2 * (1 - β))) := by
        rw [hslope]; field_simp [ne_of_gt hpos]
      nlinarith
  have hh_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ h t := fun t ht => by
    dsimp [h]
    refine div_nonneg ?_ (le_of_lt hd_pos)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [Real.rpow_neg (le_of_lt ht_pos), Real.rpow_neg (le_of_lt ht_pos)]
    exact sub_nonneg.mpr (inv_anti₀ (Real.rpow_pos_of_pos ht_pos β)
      (Real.rpow_le_rpow_of_exponent_le ht (le_of_lt hβ_hi)))
  have hh_le : ∀ t : ℝ, 1 ≤ t → t ≤ U → h t ≤ U ^ (1 / 2000 : ℝ) * (Real.log t / t) := by
    intro t ht htU
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hrew : h t = (1 / t) * ((t ^ (1 - β) - 1) / (1 - β)) := by
      dsimp [h]
      rw [Real.rpow_neg_one, Real.rpow_sub ht_pos, Real.rpow_one, Real.rpow_neg (le_of_lt ht_pos)]
      field_simp [ne_of_gt ht_pos, ne_of_gt hd_pos, ne_of_gt (Real.rpow_pos_of_pos ht_pos β)]
    rw [hrew]
    have h1 := rpow_sub_one_div_le ht hd_pos
    have h2 : t ^ (1 - β) ≤ U ^ (1 / 2000 : ℝ) := by
      calc
        t ^ (1 - β) ≤ U ^ (1 - β) := Real.rpow_le_rpow (le_of_lt ht_pos) htU (le_of_lt hd_pos)
        _ ≤ U ^ (1 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hd_lt)
    have h3 : (1 / t) * (t ^ (1 - β) * Real.log t) ≤ U ^ (1 / 2000 : ℝ) * (Real.log t / t) := by
      have : (1 / t) * (t ^ (1 - β) * Real.log t) = t ^ (1 - β) * (Real.log t / t) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h2 (div_nonneg (Real.log_nonneg ht) (le_of_lt ht_pos))
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) h3
  -- Head bound for m ∈ Icc 1 Unat
  have hhead : |∑ m ∈ Finset.Icc 1 Unat, (f m : ℝ) * h (m : ℝ)| ≤
      U ^ (1 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log U) ^ 2 + 1 / 2) := by
    calc
      |∑ m ∈ Finset.Icc 1 Unat, (f m : ℝ) * h (m : ℝ)|
          = |∑ m ∈ (Finset.Icc 1 Unat).filter (fun m => m % 2 = 1), (f m : ℝ) * h (m : ℝ)| := by
            congr 1; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
            simp only [Finset.mem_filter] at hnot
            have hm_not_odd : ¬ m % 2 = 1 := fun h => hnot ⟨hm, h⟩
            have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
            simp [heven m h2m]
      _ ≤ ∑ m ∈ (Finset.Icc 1 Unat).filter (fun m => m % 2 = 1), |(f m : ℝ) * h (m : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ (Finset.Icc 1 Unat).filter (fun m => m % 2 = 1),
            U ^ (1 / 2000 : ℝ) * (Real.log (m : ℝ) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            have hmU : m ≤ Unat := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
            have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            rw [abs_mul, abs_of_nonneg (hh_nn (m : ℝ) hm_r)]
            have h1 : |(f m : ℝ)| * h (m : ℝ) ≤ 1 * h (m : ℝ) :=
              mul_le_mul_of_nonneg_right (habs m) (hh_nn (m : ℝ) hm_r)
            have h2 := hh_le (m : ℝ) hm_r (by rw [hU_eq]; exact_mod_cast hmU)
            linarith
      _ = U ^ (1 / 2000 : ℝ) * ∑ m ∈ (Finset.Icc 1 Unat).filter (fun m => m % 2 = 1),
            Real.log (m : ℝ) / (m : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ U ^ (1 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log U) ^ 2 + 1 / 2) := by
            rw [hU_eq]
            exact mul_le_mul_of_nonneg_left (sum_odd_log_div_le (by omega)) (by positivity)
  -- Tail bound for m ∈ Icc (Unat + 1) N
  have htail : ∀ N : ℕ, Unat + 1 ≤ N →
      |∑ m ∈ Finset.Icc (Unat + 1) N, (f m : ℝ) * h (m : ℝ)| ≤
        U ^ (1 / 2000 : ℝ) * ((1 / 2 : ℝ) * Real.log U) := by
    intro N hN
    have hb := abel_dec_bound' (f := fun k => (f k : ℝ)) (g := fun k => h (k : ℝ))
      (Nat.cast_nonneg M_nat) hF hN (fun m hm => by
        have hmU : Unat + 1 ≤ m := (Finset.mem_Ico.mp hm).1
        exact hanti_h (Set.mem_Ici.mpr (by rw [hU_eq]; exact_mod_cast (by omega : Unat ≤ m)))
          (Set.mem_Ici.mpr (by rw [hU_eq]; exact_mod_cast (by omega : Unat ≤ m + 1)))
          (by exact_mod_cast Nat.le_succ m))
      (hh_nn (N : ℝ) (by exact_mod_cast (by omega : 1 ≤ N)))
    have hU1_le : h ((Unat + 1 : ℕ) : ℝ) ≤ h U :=
      hanti_h (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr (by rw [hU_eq]; exact_mod_cast Nat.le_succ Unat))
        (by rw [hU_eq]; exact_mod_cast Nat.le_succ Unat)
    have hU_bound := hh_le U (by linarith) le_rfl
    have h2MU : 2 * (M_nat : ℝ) * (Real.log U / U) = (1 / 2 : ℝ) * Real.log U := by
      dsimp [U]; field_simp [ne_of_gt (show (0 : ℝ) < (M_nat : ℝ) by positivity)]; ring
    calc
      |∑ m ∈ Finset.Icc (Unat + 1) N, (f m : ℝ) * h (m : ℝ)|
          ≤ 2 * (M_nat : ℝ) * h ((Unat + 1 : ℕ) : ℝ) := hb
      _ ≤ 2 * (M_nat : ℝ) * h U := mul_le_mul_of_nonneg_left hU1_le (by positivity)
      _ ≤ 2 * (M_nat : ℝ) * (U ^ (1 / 2000 : ℝ) * (Real.log U / U)) :=
            mul_le_mul_of_nonneg_left hU_bound (by positivity)
      _ = U ^ (1 / 2000 : ℝ) * ((1 / 2 : ℝ) * Real.log U) := by
            rw [← mul_assoc, mul_comm (2 * (M_nat : ℝ)), mul_assoc, h2MU]
  -- Pass to the limit N → ∞
  have htend : Tendsto (fun N : ℕ => |∑ m ∈ Finset.Icc 1 N, (f m : ℝ) * h (m : ℝ)|) atTop
      (nhds |Lχ f 1 / (1 - β)|) := by
    have h1 := ((hL_conv hβ_pos).1.sub (hL_conv zero_lt_one).1).div_const (1 - β)
    have h2 : (Lχ f β - Lχ f 1) / (1 - β) = -(Lχ f 1 / (1 - β)) := by rw [hzero]; ring
    rw [h2] at h1
    have h3 : Tendsto (fun N : ℕ => |(∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ β -
        ∑ m ∈ Finset.Icc 1 N, (f m : ℝ) / (m : ℝ) ^ (1 : ℝ)) / (1 - β)|) atTop (nhds |Lχ f 1 / (1 - β)|) := by
      simpa [abs_neg] using h1.abs
    refine h3.congr fun N => ?_
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [h]
    rw [Real.rpow_one, Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_neg_one]; ring
  have habs_bound : |Lχ f 1 / (1 - β)| ≤
      U ^ (1 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log U) ^ 2 + (1 / 2 : ℝ) * Real.log U + 1) := by
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (Unat + 1)] with N hN
    have hunion : Finset.Icc 1 N = Finset.Icc 1 Unat ∪ Finset.Icc (Unat + 1) N := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 Unat) (Finset.Icc (Unat + 1) N) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have htri := abs_add_le (∑ m ∈ Finset.Icc 1 Unat, (f m : ℝ) * h (m : ℝ))
      (∑ m ∈ Finset.Icc (Unat + 1) N, (f m : ℝ) * h (m : ℝ))
    have hpos : 0 ≤ U ^ (1 / 2000 : ℝ) := by positivity
    linarith [hhead, htail N hN]
  exact le_trans (le_abs_self _) habs_bound
end Part4A

namespace Part4B
open Filter Topology

/- Shared definitions matching Modules 3B, 3D, 4A (unified on assembly). -/

def dirConv (f g : ℕ → ℤ) (m : ℕ) : ℤ := ∑ d ∈ m.divisors, f d * g (m / d)

def b2Seq (χ1 χ2 : ℕ → ℤ) (m : ℕ) : ℤ := dirConv χ2 (fun k => χ1 k * χ2 k) m

def cSeq (χ1 χ2 : ℕ → ℤ) (m : ℕ) : ℤ := dirConv (convOne χ1) (b2Seq χ1 χ2) m

/- ### 1. Multiplicativity, nonnegativity, and 2-power values of b2 and c -/

private lemma divisors_mul_image_coprime {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hcop : Nat.Coprime a b) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hd, _⟩
    refine ⟨Nat.gcd d a, Nat.gcd d b, ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
    have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
    have hmul_dvd : Nat.gcd d a * Nat.gcd d b ∣ d :=
      hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have hd_dvd : d ∣ Nat.gcd d a * Nat.gcd d b := by
      have hcop_da : Nat.Coprime (d / Nat.gcd d a) (a / Nat.gcd d a) :=
        Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0))
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_left d a
      have hg_pos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
      have hk_dvd_b : k ∣ b := by
        have hka : k ∣ a * b / Nat.gcd d a := by
          have h1' : Nat.gcd d a * k ∣ a * b := hk ▸ hd
          have h2' : a * b = Nat.gcd d a * (a / Nat.gcd d a * b) := by
            rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
          rw [h2', Nat.mul_div_cancel_left _ hg_pos]
          exact (Nat.mul_dvd_mul_iff_left hg_pos).mp (h2' ▸ h1')
        have hk_eq : k = d / Nat.gcd d a := by
          calc
            k = Nat.gcd d a * k / Nat.gcd d a := (Nat.mul_div_cancel_left k hg_pos).symm
            _ = d / Nat.gcd d a := by rw [← hk]
        rw [hk_eq] at hka ⊢
        have hdiv_eq : a * b / Nat.gcd d a = (a / Nat.gcd d a) * b :=
          (Nat.div_mul_right_comm (Nat.gcd_dvd_right d a) b).symm
        rw [hdiv_eq] at hka
        exact hcop_da.dvd_of_dvd_mul_left hka
      have hk_dvd_g : k ∣ Nat.gcd d b := Nat.dvd_gcd ⟨Nat.gcd d a, by rw [mul_comm, ← hk]⟩ hk_dvd_b
      have hmul_g : Nat.gcd d a * k ∣ Nat.gcd d a * Nat.gcd d b := mul_dvd_mul_left (Nat.gcd d a) hk_dvd_g
      rwa [← hk] at hmul_g
    exact Nat.dvd_antisymm hmul_dvd hd_dvd
  · rintro ⟨d1, d2, ⟨⟨h1, _⟩, ⟨h2, _⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul h1 h2, mul_ne_zero ha0 hb0⟩

lemma dirConv_mul_coprime {f g : ℕ → ℤ}
    (hf : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b)
    (hg : ∀ a b, Nat.Coprime a b → g (a * b) = g a * g b)
    {a b : ℕ} (hcop : Nat.Coprime a b) :
    dirConv f g (a * b) = dirConv f g a * dirConv f g b := by
  unfold dirConv
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((a.divisors ×ˢ b.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
    dsimp only at heq
    have hc12 : Nat.Coprime a1 b2 := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
    have hc21 : Nat.Coprime a2 b1 := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
    have ha_eq : a1 = a2 := Nat.dvd_antisymm (hc12.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩)
      (hc21.dvd_of_dvd_mul_right ⟨b2, heq⟩)
    have ha_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero ha0)
    exact Prod.ext ha_eq (Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [← ha_eq] at heq))
  rw [divisors_mul_image_coprime ha0 hb0 hcop, Finset.sum_image (fun x hx y hy h => hinj hx hy h),
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
  have hd1' : d1 ∣ a := (Nat.mem_divisors.mp hd1).1
  have hd2' : d2 ∣ b := (Nat.mem_divisors.mp hd2).1
  have hcop_d : Nat.Coprime d1 d2 := hcop.coprime_dvd_left hd1' |>.coprime_dvd_right hd2'
  have hcop_q : Nat.Coprime (a / d1) (b / d2) :=
    hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1') |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd2')
  have hdiv_eq : a * b / (d1 * d2) = (a / d1) * (b / d2) := by
    have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1' (Nat.pos_of_ne_zero ha0)
    have hd2_pos : 0 < d2 := Nat.pos_of_dvd_of_pos hd2' (Nat.pos_of_ne_zero hb0)
    obtain ⟨q1, hq1⟩ := hd1'
    obtain ⟨q2, hq2⟩ := hd2'
    rw [hq1, hq2, Nat.mul_div_cancel_left _ hd1_pos, Nat.mul_div_cancel_left _ hd2_pos]
    have : d1 * q1 * (d2 * q2) = (d1 * d2) * (q1 * q2) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hdiv_eq, hf d1 d2 hcop_d, hg (a / d1) (b / d2) hcop_q]; ring

lemma dirConv_prime_pow (f g : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    dirConv f g (p ^ e) = ∑ j ∈ Finset.range (e + 1), f (p ^ j) * g (p ^ (e - j)) := by
  unfold dirConv
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change f (p ^ j) * g (p ^ e / p ^ j) = f (p ^ j) * g (p ^ (e - j))
  rw [Nat.pow_div hj_le hp.pos]

lemma b2Seq_eq_mul_convOne {χ1 χ2 : ℕ → ℤ} (hmul2 : ∀ a b, χ2 (a * b) = χ2 a * χ2 b)
    {m : ℕ} (hm : 0 < m) :
    b2Seq χ1 χ2 m = χ2 m * convOne χ1 m := by
  unfold b2Seq dirConv convOne
  have h1 : ∑ d ∈ m.divisors, χ2 d * (χ1 (m / d) * χ2 (m / d)) =
      χ2 m * ∑ d ∈ m.divisors, χ1 (m / d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hmul_eq : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    calc
      χ2 d * (χ1 (m / d) * χ2 (m / d)) = (χ2 d * χ2 (m / d)) * χ1 (m / d) := by ring
      _ = χ2 (d * (m / d)) * χ1 (m / d) := by rw [← hmul2]
      _ = χ2 m * χ1 (m / d) := by rw [hmul_eq]
  rw [h1]
  congr 1
  exact Finset.sum_bij (fun d _ => m / d)
    (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩)
    (fun d1 hd1 d2 hd2 heq => by
      have h1' := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd1).1
      have h2' := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd2).1
      have hq_pos : 0 < m / d2 := Nat.div_pos (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd2).1)
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd2).1 hm)
      rw [heq] at h1'
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1'.trans h2'.symm))
    (fun q hq => ⟨m / q, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hq).1, by omega⟩,
      Nat.div_div_self (Nat.mem_divisors.mp hq).1 (by omega)⟩)
    (fun _ _ => rfl)

private lemma sum_neg_one_pow_even' (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have ho : Odd (2 * k + 1) := ⟨k, by omega⟩
    have he : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
    rw [ho.neg_one_pow, he.neg_one_pow]; ring

private lemma sum_neg_one_pow_odd' (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 2), (-1 : ℤ) ^ j = 0 := by
  rw [Finset.sum_range_succ, sum_neg_one_pow_even']
  have ho : Odd (2 * k + 1) := ⟨k, by omega⟩
  rw [ho.neg_one_pow]; ring

private lemma sum_alt_prod_even (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), ((j + 1 : ℕ) : ℤ) * ((2 * m - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * m - j) =
      (m : ℤ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- Compare m + 1 with m: shift index or evaluate directly by splitting off last 2 terms
    have hsplit : ∑ j ∈ Finset.range (2 * (m + 1) + 1),
        ((j + 1 : ℕ) : ℤ) * ((2 * (m + 1) - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * (m + 1) - j) =
        ∑ j ∈ Finset.range (2 * m + 1),
          ((j + 1 : ℕ) : ℤ) * (((2 * m - j + 1 : ℕ) : ℤ) + 2) * (-1 : ℤ) ^ (2 * m - j) -
        ((2 * m + 2 : ℕ) : ℤ) * 2 + ((2 * m + 3 : ℕ) : ℤ) * 1 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have ht1 : 2 * (m + 1) - (2 * m + 1) = 1 := by omega
      have ht2 : 2 * (m + 1) - (2 * m + 1 + 1) = 0 := by omega
      have hcongr : ∑ j ∈ Finset.range (2 * m + 1),
          ((j + 1 : ℕ) : ℤ) * ((2 * (m + 1) - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * (m + 1) - j) =
          ∑ j ∈ Finset.range (2 * m + 1),
          ((j + 1 : ℕ) : ℤ) * (((2 * m - j + 1 : ℕ) : ℤ) + 2) * (-1 : ℤ) ^ (2 * m - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have heq1 : 2 * (m + 1) - j = (2 * m - j) + 2 := by omega
        rw [heq1, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one]
        push_cast; ring
      rw [hcongr, ht1, ht2]
      push_cast; ring
    have hlin : ∑ j ∈ Finset.range (2 * m + 1), ((j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * m - j) = (m : ℤ) + 1 := by
      clear ih hsplit
      induction m with
      | zero => simp
      | succ k ihk =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
        have hcongr : ∑ j ∈ Finset.range (2 * k + 1), ((j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * (k + 1) - j) =
            ∑ j ∈ Finset.range (2 * k + 1), ((j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * k - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show 2 * (k + 1) - j = (2 * k - j) + 2 by omega, pow_add, show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one]
        rw [hcongr, ihk, show 2 * (k + 1) - (2 * k + 1) = 1 by omega, show 2 * (k + 1) - (2 * k + 1 + 1) = 0 by omega]
        push_cast; ring
    rw [hsplit]
    have hexp : ∑ j ∈ Finset.range (2 * m + 1),
        ((j + 1 : ℕ) : ℤ) * (((2 * m - j + 1 : ℕ) : ℤ) + 2) * (-1 : ℤ) ^ (2 * m - j) =
        (∑ j ∈ Finset.range (2 * m + 1),
          ((j + 1 : ℕ) : ℤ) * ((2 * m - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * m - j)) +
        2 * ∑ j ∈ Finset.range (2 * m + 1), ((j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * m - j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, ih, hlin]; push_cast; ring

private lemma sum_alt_prod_odd (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), ((j + 1 : ℕ) : ℤ) * ((2 * m + 1 - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * m + 1 - j) = 0 := by
  let f : ℕ → ℤ := fun j => ((j + 1 : ℕ) : ℤ) * ((2 * m + 1 - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (2 * m + 1 - j)
  have hrev : ∑ j ∈ Finset.range (2 * m + 2), f j = ∑ j ∈ Finset.range (2 * m + 2), f (2 * m + 1 - j) :=
    (Finset.sum_range_reflect f (2 * m + 2)).symm
  have hneg : ∀ j ∈ Finset.range (2 * m + 2), f (2 * m + 1 - j) = -f j := by
    intro j hj
    have hj_le : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    dsimp [f]
    rw [show 2 * m + 1 - (2 * m + 1 - j) = j by omega]
    have hpow : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (2 * m + 1 - j) = -1 := by
      rw [← pow_add, show j + (2 * m + 1 - j) = 2 * m + 1 by omega]
      have ho : Odd (2 * m + 1) := ⟨m, by omega⟩
      exact ho.neg_one_pow
    have hpow_eq : (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (2 * m + 1 - j)) := by
      have hsq : (-1 : ℤ) ^ (2 * m + 1 - j) * (-1 : ℤ) ^ (2 * m + 1 - j) = 1 := by
        rw [← pow_add, ← two_mul]; exact (even_two_mul _).neg_one_pow
      linear_combination (-1 : ℤ) ^ (2 * m + 1 - j) * hpow + (-1 : ℤ) ^ j * (-hsq)
    rw [hpow_eq]; ring
  have hsum_neg : ∑ j ∈ Finset.range (2 * m + 2), f (2 * m + 1 - j) = -∑ j ∈ Finset.range (2 * m + 2), f j := by
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  linarith

lemma cSeq_nonneg_and_two_pow {χ1 χ2 : ℕ → ℤ}
    (h1_1 : χ1 1 = 1) (hmul1 : ∀ a b, χ1 (a * b) = χ1 a * χ1 b)
    (hrange1 : ∀ m, χ1 m = -1 ∨ χ1 m = 0 ∨ χ1 m = 1) (h2_1 : χ1 2 = 0)
    (h1_2 : χ2 1 = 1) (hmul2 : ∀ a b, χ2 (a * b) = χ2 a * χ2 b)
    (hrange2 : ∀ m, χ2 m = -1 ∨ χ2 m = 0 ∨ χ2 m = 1) (h2_2 : χ2 2 = 0)
    (ha1_mul : ∀ a b, Nat.Coprime a b → convOne χ1 (a * b) = convOne χ1 a * convOne χ1 b)
    (ha1_pp : ∀ {p : ℕ}, p.Prime → ∀ e : ℕ, convOne χ1 (p ^ e) = ∑ j ∈ Finset.range (e + 1), (χ1 p) ^ j)
    (ha1_nn : ∀ m, 0 ≤ convOne χ1 m) :
    (∀ m : ℕ, 0 ≤ cSeq χ1 χ2 m) ∧ (∀ e : ℕ, cSeq χ1 χ2 (2 ^ e) = 1) := by
  have hb2_mul : ∀ a b, Nat.Coprime a b → b2Seq χ1 χ2 (a * b) = b2Seq χ1 χ2 a * b2Seq χ1 χ2 b := fun a b hcop =>
    dirConv_mul_coprime (fun x y _ => hmul2 x y)
      (fun x y _ => by rw [hmul1, hmul2]; ring) hcop
  have hc_mul : ∀ a b, Nat.Coprime a b → cSeq χ1 χ2 (a * b) = cSeq χ1 χ2 a * cSeq χ1 χ2 b := fun a b hcop =>
    dirConv_mul_coprime ha1_mul hb2_mul hcop
  have hpow2 : ∀ {p : ℕ} (j : ℕ), χ2 (p ^ j) = (χ2 p) ^ j := by
    intro p j; induction j with
    | zero => simpa using h1_2
    | succ k ih => rw [pow_succ, hmul2, ih, pow_succ]
  have hc_pp : ∀ {p : ℕ} (hp : p.Prime) (e : ℕ), 0 ≤ cSeq χ1 χ2 (p ^ e) := by
    intro p hp e
    unfold cSeq
    rw [dirConv_prime_pow _ _ hp e]
    have hterm_eq : ∀ j ∈ Finset.range (e + 1),
        convOne χ1 (p ^ j) * b2Seq χ1 χ2 (p ^ (e - j)) =
        convOne χ1 (p ^ j) * (χ2 p) ^ (e - j) * convOne χ1 (p ^ (e - j)) := by
      intro j _
      rw [b2Seq_eq_mul_convOne hmul2 (Nat.pow_pos hp.pos), hpow2]; ring
    rw [Finset.sum_congr rfl hterm_eq]
    rcases hrange2 p with hv | hv | hv
    · -- v = -1
      rw [hv]
      rcases hrange1 p with hu | hu | hu
      · -- u = -1, v = -1
        have ha1_val : ∀ k : ℕ, convOne χ1 (p ^ k) = if Even k then 1 else 0 := by
          intro k
          rw [ha1_pp hp k, hu]
          rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [if_pos ⟨r, hr⟩, show k + 1 = 2 * r + 1 by omega, sum_neg_one_pow_even']
          · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨r, hr⟩), show k + 1 = 2 * r + 2 by omega, sum_neg_one_pow_odd']
        refine Finset.sum_nonneg fun j hj => ?_
        rw [ha1_val j, ha1_val (e - j)]
        split_ifs with h1 h2
        · rw [h2.neg_one_pow]; norm_num
        · norm_num
        · norm_num
        · norm_num
      · -- u = 0, v = -1
        have ha1_val : ∀ k : ℕ, convOne χ1 (p ^ k) = 1 := by
          intro k; rw [ha1_pp hp k, hu, Finset.sum_range_succ']; simp [zero_pow]
        simp_rw [ha1_val, one_mul, mul_one]
        have hrev : ∑ j ∈ Finset.range (e + 1), (-1 : ℤ) ^ (e - j) = ∑ j ∈ Finset.range (e + 1), (-1 : ℤ) ^ j :=
          Finset.sum_range_reflect (fun j => (-1 : ℤ) ^ j) (e + 1)
        rw [hrev]
        rcases Nat.even_or_odd e with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [show e + 1 = 2 * r + 1 by omega, sum_neg_one_pow_even']; norm_num
        · rw [show e + 1 = 2 * r + 2 by omega, sum_neg_one_pow_odd']
      · -- u = 1, v = -1
        have ha1_val : ∀ k : ℕ, convOne χ1 (p ^ k) = ((k + 1 : ℕ) : ℤ) := by
          intro k; rw [ha1_pp hp k, hu]; simp
        simp_rw [ha1_val]
        have hcongr : ∑ j ∈ Finset.range (e + 1), ((j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (e - j) * ((e - j + 1 : ℕ) : ℤ) =
            ∑ j ∈ Finset.range (e + 1), ((j + 1 : ℕ) : ℤ) * ((e - j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ (e - j) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [hcongr]
        rcases Nat.even_or_odd e with ⟨r, hr⟩ | ⟨r, hr⟩
        · have heq : e = 2 * r := by omega
          subst heq; rw [sum_alt_prod_even r]; omega
        · have heq : e = 2 * r + 1 := by omega
          subst heq; rw [sum_alt_prod_odd r]
    · -- v = 0
      rw [hv]
      refine Finset.sum_nonneg fun j _ => ?_
      rcases eq_or_ne (e - j) 0 with h0 | hne
      · rw [h0, pow_zero, mul_one]; exact mul_nonneg (ha1_nn _) (ha1_nn _)
      · rw [zero_pow hne, mul_zero, zero_mul]
    · -- v = 1
      rw [hv]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [one_pow, mul_one]; exact mul_nonneg (ha1_nn _) (ha1_nn _)
  constructor
  · intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [cSeq, dirConv]
      rcases eq_or_ne m 1 with rfl | hm1
      · simp [cSeq, dirConv, b2Seq, convOne, h1_1, h1_2]
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      let e := m.factorization p
      have he_pos : 0 < e := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      let r := m / p ^ e
      have hm_eq : m = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
      have hcop : Nat.Coprime (p ^ e) r := by
        rw [Nat.coprime_pow_left_iff he_pos]
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm0)
      have hr_lt : r < m := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpe_dvd) (Nat.pow_pos hp.pos)
        nlinarith
      rw [hm_eq, hc_mul (p ^ e) r hcop]
      exact mul_nonneg (hc_pp hp e) (ih r hr_lt)
  · intro e
    unfold cSeq
    rw [dirConv_prime_pow _ _ Nat.prime_two e, Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range e, convOne χ1 (2 ^ j) * b2Seq χ1 χ2 (2 ^ (e - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < e := Finset.mem_range.mp hj
      rw [b2Seq_eq_mul_convOne hmul2 (Nat.pow_pos (by norm_num : 0 < 2)), hpow2, h2_2,
        zero_pow (by omega), zero_mul, mul_zero]
    rw [hzero, zero_add, Nat.sub_self, pow_zero]
    have hb1 : b2Seq χ1 χ2 1 = 1 := by simp [b2Seq, dirConv, h1_1, h1_2]
    have ha2 : convOne χ1 (2 ^ e) = 1 := by
      rw [ha1_pp Nat.prime_two e, h2_1, Finset.sum_range_succ']; simp [zero_pow]
    rw [hb1, ha2, mul_one]

lemma sum_seq_ge_199 {g : ℕ → ℤ} (hnn : ∀ m, 0 ≤ g m) (h2pow : ∀ e, g (2 ^ e) = 1)
    {Y s : ℝ} (hY : 256 ≤ Y) (hs : s ≤ 1) :
    (199 / 100 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (g m : ℝ) * (m : ℝ) ^ (-s) := by
  let S2 : Finset ℕ := (Finset.range 9).image (fun e => 2 ^ e)
  have hsub : S2 ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro m hm
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
    have he_le : e ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hpow_le : 2 ^ e ≤ 256 := by
      calc 2 ^ e ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he_le
      _ = 256 := by norm_num
    have h256_fl : 256 ≤ ⌊Y⌋₊ := Nat.le_floor hY
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow e 2 (by norm_num), le_trans hpow_le h256_fl⟩
  have hsum_ge : ∑ e ∈ Finset.range 9, ((1 / 2 : ℝ) ^ e) ≤
      ∑ m ∈ S2, (g m : ℝ) * (m : ℝ) ^ (-s) := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by norm_num) h)]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [h2pow e, Int.cast_one, one_mul]
    have h2e_ge1 : (1 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow e 2 (by norm_num)
    have h1 : ((2 ^ e : ℕ) : ℝ) ^ (-1 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le h2e_ge1 (by linarith)
    have h2 : (1 / 2 : ℝ) ^ e = ((2 ^ e : ℕ) : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, one_div_pow, one_div]; push_cast; rfl
    linarith
  have h511 : (199 / 100 : ℝ) ≤ ∑ e ∈ Finset.range 9, ((1 / 2 : ℝ) ^ e) := by
    norm_num [Finset.sum_range_succ]
  have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun m : ℕ => (g m : ℝ) * (m : ℝ) ^ (-s)) hsub
    (fun m _ _ => mul_nonneg (show (0 : ℝ) ≤ (g m : ℝ) by exact_mod_cast hnn m)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _))
  linarith

/- ### 2. B2(T) hyperbola bound, tail bounds, and |L(1, chi12)| bound -/

lemma B2_bound {χ1 χ2 : ℕ → ℤ} {M2 M12 : ℝ}
    (hM2_ge1 : 1 ≤ M2) (hM2_le : M2 ≤ M12) (hM12_le : M12 ≤ M2 ^ 2)
    (hF2 : ∀ N : ℕ, |∑ k ∈ Finset.range N, (χ2 k : ℝ)| ≤ M2)
    (hF12 : ∀ N : ℕ, |∑ k ∈ Finset.range N, ((χ1 k * χ2 k : ℤ) : ℝ)| ≤ M12)
    (habs2 : ∀ m : ℕ, |(χ2 m : ℝ)| ≤ 1)
    (habs12 : ∀ m : ℕ, |((χ1 m * χ2 m : ℤ) : ℝ)| ≤ 1)
    (hzero2 : χ2 0 = 0) (hzero12 : χ1 0 * χ2 0 = 0)
    (hinv_sqrt : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ))
    (T : ℕ) (hT : 1 ≤ T) :
    |∑ d ∈ Finset.Icc 1 T, (b2Seq χ1 χ2 d : ℝ)| ≤ 5 * Real.sqrt (M2 * M12 * (T : ℝ)) := by
  have hM2_pos : 0 < M2 := by linarith
  have hM12_pos : 0 < M12 := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  let χ12 : ℕ → ℤ := fun k => χ1 k * χ2 k
  -- Helper: Icc 1 N sum bound from range (N + 1) sum bound when f 0 = 0
  have hIcc_bound2 : ∀ N : ℕ, |∑ k ∈ Finset.Icc 1 N, (χ2 k : ℝ)| ≤ M2 := by
    intro N
    have heq : ∑ k ∈ Finset.Icc 1 N, (χ2 k : ℝ) = ∑ k ∈ Finset.range (N + 1), (χ2 k : ℝ) := by
      rw [Finset.sum_range_succ']
      have h0 : (χ2 0 : ℝ) = 0 := by exact_mod_cast hzero2
      rw [h0, add_zero]
      exact (Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun _ _ => rfl)).symm
    rw [heq]; exact hF2 (N + 1)
  have hIcc_bound12 : ∀ N : ℕ, |∑ k ∈ Finset.Icc 1 N, (χ12 k : ℝ)| ≤ M12 := by
    intro N
    have heq : ∑ k ∈ Finset.Icc 1 N, (χ12 k : ℝ) = ∑ k ∈ Finset.range (N + 1), (χ12 k : ℝ) := by
      rw [Finset.sum_range_succ']
      have h0 : (χ12 0 : ℝ) = 0 := by dsimp [χ12]; exact_mod_cast hzero12
      rw [h0, add_zero]
      exact (Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun _ _ => rfl)).symm
    rw [heq]; exact hF12 (N + 1)
  -- Express ∑_{d=1}^T b2(d) as sum over Pairs = {(e, f) | 1 ≤ e, 1 ≤ f, e * f ≤ T}
  let Pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p => p.1 * p.2 ≤ T)
  have hsum_pairs : ∑ d ∈ Finset.Icc 1 T, (b2Seq χ1 χ2 d : ℝ) =
      ∑ p ∈ Pairs, (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ) := by
    let S : Finset (ℕ × ℕ) := (Finset.Icc 1 T).biUnion fun d => d.divisors.image fun e => (e, d / e)
    have hS_eq : S = Pairs := by
      ext ⟨e, f⟩
      simp only [S, Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨d, ⟨hd1, hdT⟩, e1, ⟨hdvd, _⟩, heq⟩
        have he_eq : e1 = e := (Prod.mk.inj heq).1
        have hf_eq : d / e1 = f := (Prod.mk.inj heq).2
        subst e1; subst hf_eq
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hmul : e * (d / e) = d := Nat.mul_div_cancel' hdvd
        have hf_pos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) he_pos
        exact ⟨⟨⟨he_pos, by nlinarith⟩, ⟨hf_pos, by nlinarith⟩⟩, by nlinarith⟩
      · rintro ⟨⟨⟨he1, _⟩, ⟨hf1, _⟩⟩, hef⟩
        refine ⟨e * f, ⟨by nlinarith, hef⟩, e, ⟨dvd_mul_right e f, by positivity⟩, ?_⟩
        ext <;> [rfl; exact Nat.mul_div_cancel_left f (by omega)]
    rw [← hS_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      unfold b2Seq dirConv; push_cast
      rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
      refine Finset.sum_congr rfl fun e _ => by dsimp [χ12]; push_cast; ring
    · intro d1 _ d2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro ⟨e, f⟩ h1' h2'
      obtain ⟨e1, he1, heq1⟩ := Finset.mem_image.mp h1'
      obtain ⟨e2, he2, heq2⟩ := Finset.mem_image.mp h2'
      have h1_mul : e * f = d1 := by
        rw [← (Prod.mk.inj heq1).1, ← (Prod.mk.inj heq1).2]
        exact Nat.mul_div_cancel' (Nat.mem_divisors.mp he1).1
      have h2_mul : e * f = d2 := by
        rw [← (Prod.mk.inj heq2).1, ← (Prod.mk.inj heq2).2]
        exact Nat.mul_div_cancel' (Nat.mem_divisors.mp he2).1
      exact hne (h1_mul.symm.trans h2_mul)
  rw [hsum_pairs]
  by_cases hsmall : M2 * (T : ℝ) ≤ M12
  · -- Small T: |∑ Pairs| ≤ 2 * T^(3/2) ≤ 2 * √(M2 * M12 * T) ≤ 5 * √(M2 * M12 * T)
    have hP_eq : Pairs = (Finset.Icc 1 T).biUnion fun e => (Finset.Icc 1 (T / e)).image fun f => (e, f) := by
      ext ⟨e, f⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨he1, heT⟩, ⟨hf1, _⟩⟩, hef⟩
        exact ⟨e, ⟨he1, heT⟩, f, ⟨hf1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hef)⟩, rfl⟩
      · rintro ⟨e1, ⟨he1, heT⟩, f1, ⟨hf1, hfT⟩, heq⟩
        have he_eq : e1 = e := (Prod.mk.inj heq).1
        have hf_eq : f1 = f := (Prod.mk.inj heq).2
        subst e1; subst f1
        have hef : e * f ≤ T := by have := (Nat.le_div_iff_mul_le (by omega)).mp hfT; linarith
        exact ⟨⟨⟨he1, heT⟩, ⟨hf1, by nlinarith⟩⟩, hef⟩
    have hcard_le : |∑ p ∈ Pairs, (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ)| ≤ 2 * (T : ℝ) * Real.sqrt (T : ℝ) := by
      calc
        |∑ p ∈ Pairs, (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ)|
            ≤ ∑ p ∈ Pairs, |(χ2 p.1 : ℝ) * (χ12 p.2 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Pairs, (1 : ℝ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [abs_mul]; nlinarith [habs2 p.1, habs12 p.2, abs_nonneg (χ2 p.1 : ℝ), abs_nonneg (χ12 p.2 : ℝ)]
        _ = ∑ e ∈ Finset.Icc 1 T, ((T / e : ℕ) : ℝ) := by
              rw [hP_eq, Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.sum_const, Nat.card_Icc]; simp
              · intro e1 _ e2 _ hne
                change Disjoint _ _; rw [Finset.disjoint_left]
                intro p h1 h2
                obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
                obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
                exact hne ((Prod.mk.inj h2').1.symm)
        _ ≤ ∑ e ∈ Finset.Icc 1 T, (T : ℝ) * (1 / Real.sqrt (e : ℝ)) := by
              refine Finset.sum_le_sum fun e he => ?_
              have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
              have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
              have h1 : ((T / e : ℕ) : ℝ) ≤ (T : ℝ) / (e : ℝ) := by
                rw [le_div_iff₀' he_pos]; exact_mod_cast Nat.mul_div_le T e
              have h2 : (1 : ℝ) / (e : ℝ) ≤ 1 / Real.sqrt (e : ℝ) := by
                refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr he_pos) ?_
                have hge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
                have hsq : Real.sqrt (e : ℝ) ^ 2 = (e : ℝ) := Real.sq_sqrt (le_of_lt he_pos)
                nlinarith [Real.sqrt_nonneg (e : ℝ)]
              have := mul_le_mul_of_nonneg_left h2 (le_of_lt hT_pos)
              rw [mul_one_div] at this; linarith
        _ = (T : ℝ) * ∑ e ∈ Finset.Icc 1 T, (1 / Real.sqrt (e : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (T : ℝ) * (2 * Real.sqrt (T : ℝ)) := mul_le_mul_of_nonneg_left (hinv_sqrt T) (le_of_lt hT_pos)
        _ = 2 * (T : ℝ) * Real.sqrt (T : ℝ) := by ring
    have hT2_le : (T : ℝ) ^ 2 ≤ M2 * M12 := by
      have hT_le_M2 : (T : ℝ) ≤ M2 := by nlinarith
      nlinarith
    have hTsqrt : (T : ℝ) * Real.sqrt (T : ℝ) ≤ Real.sqrt (M2 * M12 * (T : ℝ)) := by
      have hsqT : (T : ℝ) = Real.sqrt ((T : ℝ) ^ 2) := (Real.sqrt_sq (le_of_lt hT_pos)).symm
      calc
        (T : ℝ) * Real.sqrt (T : ℝ) = Real.sqrt ((T : ℝ) ^ 2) * Real.sqrt (T : ℝ) := by rw [← hsqT]
        _ = Real.sqrt ((T : ℝ) ^ 2 * (T : ℝ)) := (Real.sqrt_mul (sq_nonneg (T : ℝ)) _).symm
        _ ≤ Real.sqrt (M2 * M12 * (T : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hT2_le (le_of_lt hT_pos))
    have h2eq : 2 * (T : ℝ) * Real.sqrt (T : ℝ) = 2 * ((T : ℝ) * Real.sqrt (T : ℝ)) := by ring
    linarith [Real.sqrt_nonneg (M2 * M12 * (T : ℝ))]
  · -- Large T: M12 < M2 * T; split at A = ⌊√(M2 * T / M12)⌋₊ ∈ [1, T]
    push Not at hsmall
    have hrad_gt1 : 1 < Real.sqrt (M2 * (T : ℝ) / M12) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hM12_pos).mpr hsmall)
    set A : ℕ := ⌊Real.sqrt (M2 * (T : ℝ) / M12)⌋₊
    have hA_ge1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by intro h0; linarith [(Nat.floor_eq_zero).mp h0])
    have hA_le_rad : (A : ℝ) ≤ Real.sqrt (M2 * (T : ℝ) / M12) := Nat.floor_le (Real.sqrt_nonneg _)
    have hrad_lt_A1 : Real.sqrt (M2 * (T : ℝ) / M12) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
    have hA_le_T : A ≤ T := by
      have h1 : M2 * (T : ℝ) / M12 ≤ (T : ℝ) ^ 2 := by
        rw [div_le_iff₀ hM12_pos]; nlinarith
      have h2 : Real.sqrt (M2 * (T : ℝ) / M12) ≤ (T : ℝ) := by
        calc Real.sqrt (M2 * (T : ℝ) / M12) ≤ Real.sqrt ((T : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (T : ℝ) := Real.sqrt_sq (le_of_lt hT_pos)
      exact_mod_cast le_trans hA_le_rad h2
    -- Corner-free partition of Pairs at A
    let P1 : Finset (ℕ × ℕ) := Pairs.filter (fun p => p.1 ≤ A)
    let P2 : Finset (ℕ × ℕ) := Pairs.filter (fun p => A < p.1)
    have hpart : Pairs = P1 ∪ P2 := by
      ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp; by_cases h : p.1 ≤ A; exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint P1 P2 := by rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
    -- Part 1 bound ≤ √(M2 * M12 * T)
    have hP1 : |∑ p ∈ P1, (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ)| ≤ Real.sqrt (M2 * M12 * (T : ℝ)) := by
      have hP1_eq : P1 = (Finset.Icc 1 A).biUnion fun e => (Finset.Icc 1 (T / e)).image fun f => (e, f) := by
        ext ⟨e, f⟩
        simp only [P1, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨⟨he1, _⟩, ⟨hf1, _⟩⟩, hef⟩, heA⟩
          exact ⟨e, ⟨he1, heA⟩, f, ⟨hf1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hef)⟩, rfl⟩
        · rintro ⟨e1, ⟨he1, heA⟩, f1, ⟨hf1, hfT⟩, heq⟩
          have he_eq : e1 = e := (Prod.mk.inj heq).1; have hf_eq : f1 = f := (Prod.mk.inj heq).2
          subst e1; subst f1
          have hef : e * f ≤ T := by have := (Nat.le_div_iff_mul_le (by omega)).mp hfT; linarith
          exact ⟨⟨⟨⟨he1, by omega⟩, ⟨hf1, by nlinarith⟩⟩, hef⟩, heA⟩
      rw [hP1_eq, Finset.sum_biUnion]
      · have hrew : ∑ e ∈ Finset.Icc 1 A, ∑ p ∈ (Finset.Icc 1 (T / e)).image (fun f => (e, f)), (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ) =
            ∑ e ∈ Finset.Icc 1 A, (χ2 e : ℝ) * ∑ f ∈ Finset.Icc 1 (T / e), (χ12 f : ℝ) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
        rw [hrew]
        calc
          |∑ e ∈ Finset.Icc 1 A, (χ2 e : ℝ) * ∑ f ∈ Finset.Icc 1 (T / e), (χ12 f : ℝ)|
              ≤ ∑ e ∈ Finset.Icc 1 A, |(χ2 e : ℝ) * ∑ f ∈ Finset.Icc 1 (T / e), (χ12 f : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ Finset.Icc 1 A, M12 := by
                refine Finset.sum_le_sum fun e _ => ?_
                rw [abs_mul]
                have := mul_le_mul (habs2 e) (hIcc_bound12 (T / e)) (abs_nonneg _) (by norm_num)
                linarith
          _ = (A : ℝ) * M12 := by rw [Finset.sum_const, Nat.card_Icc]; simp
          _ ≤ Real.sqrt (M2 * (T : ℝ) / M12) * M12 := mul_le_mul_of_nonneg_right hA_le_rad (le_of_lt hM12_pos)
          _ = Real.sqrt (M2 * M12 * (T : ℝ)) := by
                have hM12_sq : M12 = Real.sqrt (M12 ^ 2) := (Real.sqrt_sq (le_of_lt hM12_pos)).symm
                calc Real.sqrt (M2 * (T : ℝ) / M12) * M12
                    = Real.sqrt (M2 * (T : ℝ) / M12) * Real.sqrt (M12 ^ 2) := by rw [← hM12_sq]
                  _ = Real.sqrt (M2 * (T : ℝ) / M12 * M12 ^ 2) := (Real.sqrt_mul (by positivity) _).symm
                  _ = Real.sqrt (M2 * M12 * (T : ℝ)) := by
                        congr 1; field_simp [ne_of_gt hM12_pos]
      · intro e1 _ e2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h2').1.symm)
    -- Part 2 bound ≤ 4 * √(M2 * M12 * T)
    have hP2 : |∑ p ∈ P2, (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ)| ≤ 4 * Real.sqrt (M2 * M12 * (T : ℝ)) := by
      have hP2_eq : P2 = (Finset.Icc 1 (T / A)).biUnion fun f => (Finset.Icc (A + 1) (T / f)).image fun e => (e, f) := by
        ext ⟨e, f⟩
        simp only [P2, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨⟨he1, _⟩, ⟨hf1, _⟩⟩, hef⟩, heA⟩
          have hfA : f ≤ T / A := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
          have heF : e ≤ T / f := (Nat.le_div_iff_mul_le (by omega)).mpr hef
          exact ⟨f, ⟨hf1, hfA⟩, e, ⟨by omega, heF⟩, rfl⟩
        · rintro ⟨f1, ⟨hf1, _⟩, e1, ⟨heA, heF⟩, heq⟩
          have he_eq : e1 = e := (Prod.mk.inj heq).1; have hf_eq : f1 = f := (Prod.mk.inj heq).2
          subst e1; subst f1
          have hef : e * f ≤ T := (Nat.le_div_iff_mul_le (by omega)).mp heF
          exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨hf1, by nlinarith⟩⟩, hef⟩, by omega⟩
      rw [hP2_eq, Finset.sum_biUnion]
      · have hrew : ∑ f ∈ Finset.Icc 1 (T / A), ∑ p ∈ (Finset.Icc (A + 1) (T / f)).image (fun e => (e, f)),
            (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ) =
            ∑ f ∈ Finset.Icc 1 (T / A), (χ12 f : ℝ) * ∑ e ∈ Finset.Icc (A + 1) (T / f), (χ2 e : ℝ) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
        rw [hrew]
        have hinner : ∀ f : ℕ, |∑ e ∈ Finset.Icc (A + 1) (T / f), (χ2 e : ℝ)| ≤ 2 * M2 := by
          intro f
          by_cases hle : A + 1 ≤ T / f
          · have hunion : Finset.Icc 1 (T / f) = Finset.Icc 1 A ∪ Finset.Icc (A + 1) (T / f) := by
              ext e; simp only [Finset.mem_union, Finset.mem_Icc]; omega
            have hdisj' : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) (T / f)) := by
              rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            have hdiff : ∑ e ∈ Finset.Icc (A + 1) (T / f), (χ2 e : ℝ) =
                (∑ e ∈ Finset.Icc 1 (T / f), (χ2 e : ℝ)) - (∑ e ∈ Finset.Icc 1 A, (χ2 e : ℝ)) := by
              rw [hunion, Finset.sum_union hdisj']; ring
            rw [hdiff]
            linarith [abs_sub (∑ e ∈ Finset.Icc 1 (T / f), (χ2 e : ℝ)) (∑ e ∈ Finset.Icc 1 A, (χ2 e : ℝ)),
              hIcc_bound2 (T / f), hIcc_bound2 A]
          · have hemp : Finset.Icc (A + 1) (T / f) = ∅ := by
              ext e; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.sum_empty, abs_zero]; linarith
        have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
        have hA_ge_half : Real.sqrt (M2 * (T : ℝ) / M12) / 2 ≤ (A : ℝ) := by
          have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge1
          linarith
        calc
          |∑ f ∈ Finset.Icc 1 (T / A), (χ12 f : ℝ) * ∑ e ∈ Finset.Icc (A + 1) (T / f), (χ2 e : ℝ)|
              ≤ ∑ f ∈ Finset.Icc 1 (T / A), |(χ12 f : ℝ) * ∑ e ∈ Finset.Icc (A + 1) (T / f), (χ2 e : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _f ∈ Finset.Icc 1 (T / A), (2 * M2) := by
                refine Finset.sum_le_sum fun f _ => ?_
                rw [abs_mul]
                have := mul_le_mul (habs12 f) (hinner f) (abs_nonneg _) (by norm_num)
                linarith
          _ = ((T / A : ℕ) : ℝ) * (2 * M2) := by rw [Finset.sum_const, Nat.card_Icc]; simp
          _ ≤ ((T : ℝ) / (A : ℝ)) * (2 * M2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [le_div_iff₀' hA_pos]; exact_mod_cast Nat.mul_div_le T A
          _ ≤ ((T : ℝ) / (Real.sqrt (M2 * (T : ℝ) / M12) / 2)) * (2 * M2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (le_of_lt hT_pos) (by positivity) hA_ge_half
          _ = 4 * Real.sqrt (M2 * M12 * (T : ℝ)) := by
                have hsq : Real.sqrt (M2 * (T : ℝ) / M12) * Real.sqrt (M2 * M12 * (T : ℝ)) = M2 * (T : ℝ) := by
                  rw [← Real.sqrt_mul (by positivity)]
                  have : M2 * (T : ℝ) / M12 * (M2 * M12 * (T : ℝ)) = (M2 * (T : ℝ)) ^ 2 := by
                    field_simp [ne_of_gt hM12_pos]
                  rw [this, Real.sqrt_sq (by positivity)]
                have hpos1 : 0 < Real.sqrt (M2 * (T : ℝ) / M12) := Real.sqrt_pos.mpr (by positivity)
                rw [div_div_eq_mul_div, mul_comm (T : ℝ) 2, div_mul_eq_mul_div, div_eq_iff (ne_of_gt hpos1)]
                linear_combination 4 * (-hsq)
      · intro f1 _ f2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((Prod.mk.inj h2').2.symm)
    linarith [abs_add_le (∑ p ∈ P1, (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ)) (∑ p ∈ P2, (χ2 p.1 : ℝ) * (χ12 p.2 : ℝ))]

private lemma abel_b2_rpow_tail {b : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ T : ℕ, 1 ≤ T → |∑ d ∈ Finset.Icc 1 T, b d| ≤ K * Real.sqrt (T : ℝ))
    {β : ℝ} (hβ_lo : (49 / 50 : ℝ) ≤ β) (hβ_hi : β ≤ 1)
    {W N : ℕ} (hW : 1 ≤ W) (hWN : W + 1 ≤ N) :
    |∑ d ∈ Finset.Icc (W + 1) N, b d * (d : ℝ) ^ (-β)| ≤
      5 * K * (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by
  -- Use Abel summation directly on Icc (W + 1) N with B(m) = ∑_{d=1}^m b d
  let B : ℕ → ℝ := fun m => ∑ d ∈ Finset.Icc 1 m, b d
  have habel : ∑ d ∈ Finset.Icc (W + 1) N, b d * (d : ℝ) ^ (-β) =
      B N * (N : ℝ) ^ (-β) - B W * ((W + 1 : ℕ) : ℝ) ^ (-β) +
      ∑ d ∈ Finset.Ico (W + 1) N, B d * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β)) := by
    induction N, hWN using Nat.le_induction with
    | base =>
      have hBstep : B (W + 1) - B W = b (W + 1) := by
        dsimp [B]
        have hIcc : Finset.Icc 1 (W + 1) = insert (W + 1) (Finset.Icc 1 W) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]; ring
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
      linear_combination ((W + 1 : ℕ) : ℝ) ^ (-β) * (-hBstep)
    | succ N hWN ih =>
      have hIcc : Finset.Icc (W + 1) (N + 1) = insert (N + 1) (Finset.Icc (W + 1) N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (W + 1) (N + 1) = insert N (Finset.Ico (W + 1) N) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hBstep : B (N + 1) - B N = b (N + 1) := by
        dsimp [B]
        have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]; ring
      rw [hIcc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ih]
      linear_combination ((N + 1 : ℕ) : ℝ) ^ (-β) * (-hBstep)
  rw [habel]
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hβ_pos : 0 < β := by linarith
  have hhalf_neg : (1 / 2 : ℝ) - β < 0 := by linarith
  have h1 : |B N * (N : ℝ) ^ (-β)| ≤ K * (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hN_pos) _)]
    have hBN := hB N (by omega)
    have heq : Real.sqrt (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ ((1 / 2 : ℝ) - β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; congr 1
    have hdec : (N : ℝ) ^ ((1 / 2 : ℝ) - β) ≤ (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by
      rw [show (1 / 2 : ℝ) - β = -(β - 1 / 2) by ring, Real.rpow_neg (le_of_lt hN_pos),
        Real.rpow_neg (le_of_lt hW_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hW_pos _)
        (Real.rpow_le_rpow (le_of_lt hW_pos) (by exact_mod_cast (by omega : W ≤ N)) (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hBN (Real.rpow_nonneg (le_of_lt hN_pos) (-β))
    rw [mul_assoc, heq] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_left hdec hK)
  have h2 : |B W * ((W + 1 : ℕ) : ℝ) ^ (-β)| ≤ K * (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hBW := hB W hW
    have hW1 : ((W + 1 : ℕ) : ℝ) ^ (-β) ≤ (W : ℝ) ^ (-β) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hW_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hW_pos β)
        (Real.rpow_le_rpow (le_of_lt hW_pos) (by exact_mod_cast Nat.le_succ W) (le_of_lt hβ_pos))
    have heq : Real.sqrt (W : ℝ) * (W : ℝ) ^ (-β) = (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hW_pos]; congr 1
    calc
      |B W| * ((W + 1 : ℕ) : ℝ) ^ (-β) ≤ (K * Real.sqrt (W : ℝ)) * (W : ℝ) ^ (-β) :=
        mul_le_mul hBW hW1 (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = K * (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by rw [mul_assoc, heq]
  have hβ_half : 0 < β - 1 / 2 := by linarith
  have hstep_diff : ∀ d : ℕ, 2 ≤ d →
      0 ≤ (d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β) ∧
      Real.sqrt (d : ℝ) * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β)) ≤
        (1 / (β - 1 / 2)) * (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β)) := by
    intro d hd2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hnn : 0 ≤ (d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β) := by
      rw [sub_nonneg, Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hd_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos β)
        (Real.rpow_le_rpow (le_of_lt hd_pos) (by exact_mod_cast Nat.le_succ d) (le_of_lt hβ_pos))
    -- MVT 1: d^(-β) - (d+1)^(-β) ≤ β * d^(-β - 1) ≤ d^(-β - 1)
    have hmvt1 : (d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β) ≤ (d : ℝ) ^ (-β - 1) := by
      have hderiv : ∀ t ∈ Set.Icc (d : ℝ) ((d + 1 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => -(x ^ (-β))) (β * t ^ (-β - 1)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht.1
        exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos)) (p := -β)).neg.congr_deriv (by ring)
      have hlt : (d : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self d
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ => -(x ^ (-β))) hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      have hfc : deriv (fun x : ℝ => -(x ^ (-β))) c = β * c ^ (-β - 1) :=
        (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
      rw [hfc] at hslope
      have hdiff1 : ((d + 1 : ℕ) : ℝ) - (d : ℝ) = 1 := by push_cast; ring
      have heq : (d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β) = β * c ^ (-β - 1) := by
        rw [hdiff1, div_one] at hslope; linarith
      have hc_pos : 0 < c := lt_trans hd_pos hc.1
      have hcle : c ^ (-β - 1) ≤ (d : ℝ) ^ (-β - 1) := by
        rw [show -β - 1 = -(β + 1) by ring, Real.rpow_neg (le_of_lt hc_pos), Real.rpow_neg (le_of_lt hd_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos _)
          (Real.rpow_le_rpow (le_of_lt hd_pos) (le_of_lt hc.1) (by linarith))
      rw [heq]
      calc β * c ^ (-β - 1) ≤ 1 * (d : ℝ) ^ (-β - 1) :=
            mul_le_mul hβ_hi hcle (Real.rpow_nonneg (le_of_lt hc_pos) _) (by norm_num)
        _ = (d : ℝ) ^ (-β - 1) := one_mul _
    -- MVT 2: d^(-β - 1/2) ≤ ((d-1)^(1/2 - β) - d^(1/2 - β)) / (β - 1/2)
    have hmvt2 : (d : ℝ) ^ (-β - (1 / 2 : ℝ)) ≤
        (1 / (β - 1 / 2)) * (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β)) := by
      have hderiv : ∀ t ∈ Set.Icc ((d - 1 : ℕ) : ℝ) (d : ℝ),
          HasDerivAt (fun x : ℝ => -(x ^ ((1 / 2 : ℝ) - β) / (β - 1 / 2))) (t ^ (-β - (1 / 2 : ℝ))) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hdm1_pos ht.1
        have hd := ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos)) (p := (1 / 2 : ℝ) - β)).div_const (β - 1 / 2)).neg
        refine hd.congr_deriv ?_
        have hexp : (1 / 2 : ℝ) - β - 1 = -β - (1 / 2 : ℝ) := by ring
        rw [hexp, show (1 / 2 : ℝ) - β = -(β - 1 / 2) by ring, neg_mul, neg_div, neg_neg,
          mul_div_cancel_left₀ _ (ne_of_gt hβ_half)]
      have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ => -(x ^ ((1 / 2 : ℝ) - β) / (β - 1 / 2))) hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      have hfc : deriv (fun x : ℝ => -(x ^ ((1 / 2 : ℝ) - β) / (β - 1 / 2))) c = c ^ (-β - (1 / 2 : ℝ)) :=
        (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
      rw [hfc] at hslope
      have hdiff1 : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
        have : (d - 1) + 1 = d := by omega
        have : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast this
        linarith
      have heq : (1 / (β - 1 / 2)) * (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β)) =
          c ^ (-β - (1 / 2 : ℝ)) := by
        rw [hdiff1, div_one] at hslope
        have : (1 / (β - 1 / 2)) * (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β)) =
            -((d : ℝ) ^ ((1 / 2 : ℝ) - β) / (β - 1 / 2)) - -(((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) / (β - 1 / 2)) := by ring
        linarith
      rw [heq]
      have hc_pos : 0 < c := lt_trans hdm1_pos hc.1
      rw [show -β - (1 / 2 : ℝ) = -(β + 1 / 2) by ring, Real.rpow_neg (le_of_lt hd_pos), Real.rpow_neg (le_of_lt hc_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _)
        (Real.rpow_le_rpow (le_of_lt hc_pos) (le_of_lt hc.2) (by linarith))
    have hmul_eq : Real.sqrt (d : ℝ) * (d : ℝ) ^ (-β - 1) = (d : ℝ) ^ (-β - (1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; congr 1; ring
    exact ⟨hnn, by linarith [mul_le_mul_of_nonneg_left hmvt1 (Real.sqrt_nonneg (d : ℝ))]⟩
  -- Telescope variation sum over Ico (W + 1) N
  have hvar : |∑ d ∈ Finset.Ico (W + 1) N, B d * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β))| ≤
      (1 / (β - 1 / 2)) * K * (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by
    have htel : ∀ M : ℕ, W + 1 ≤ M →
        ∑ d ∈ Finset.Ico (W + 1) M, (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β)) =
        (W : ℝ) ^ ((1 / 2 : ℝ) - β) - ((M - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) := by
      intro M hWM
      induction M, hWM using Nat.le_induction with
      | base => simp
      | succ M hWM ih =>
        have hIco : Finset.Ico (W + 1) (M + 1) = insert M (Finset.Ico (W + 1) M) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    calc
      |∑ d ∈ Finset.Ico (W + 1) N, B d * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β))|
          ≤ ∑ d ∈ Finset.Ico (W + 1) N, |B d * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Ico (W + 1) N,
            (K * (1 / (β - 1 / 2))) * (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd2 : 2 ≤ d := by have := (Finset.mem_Ico.mp hd).1; omega
            have hs := hstep_diff d hd2
            rw [abs_mul, abs_of_nonneg hs.1]
            calc
              |B d| * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β))
                  ≤ (K * Real.sqrt (d : ℝ)) * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β)) :=
                    mul_le_mul_of_nonneg_right (hB d (by omega)) hs.1
              _ = K * (Real.sqrt (d : ℝ) * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β))) := by ring
              _ ≤ K * ((1 / (β - 1 / 2)) * (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β))) :=
                    mul_le_mul_of_nonneg_left hs.2 hK
              _ = (K * (1 / (β - 1 / 2))) * (((d - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) - (d : ℝ) ^ ((1 / 2 : ℝ) - β)) := by ring
      _ = (K * (1 / (β - 1 / 2))) * ((W : ℝ) ^ ((1 / 2 : ℝ) - β) - ((N - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β)) := by
            rw [← Finset.mul_sum, htel N hWN]
      _ ≤ (1 / (β - 1 / 2)) * K * (W : ℝ) ^ ((1 / 2 : ℝ) - β) := by
            have hnn_N : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - β) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            have hcoeff : 0 ≤ K * (1 / (β - 1 / 2)) := by positivity
            nlinarith
  have htri : |B N * (N : ℝ) ^ (-β) - B W * ((W + 1 : ℕ) : ℝ) ^ (-β) +
      ∑ d ∈ Finset.Ico (W + 1) N, B d * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β))| ≤
      |B N * (N : ℝ) ^ (-β)| + |B W * ((W + 1 : ℕ) : ℝ) ^ (-β)| +
      |∑ d ∈ Finset.Ico (W + 1) N, B d * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β))| := by
    have ha := abs_add_le (B N * (N : ℝ) ^ (-β) - B W * ((W + 1 : ℕ) : ℝ) ^ (-β))
      (∑ d ∈ Finset.Ico (W + 1) N, B d * ((d : ℝ) ^ (-β) - ((d + 1 : ℕ) : ℝ) ^ (-β)))
    have hb := abs_sub (B N * (N : ℝ) ^ (-β)) (B W * ((W + 1 : ℕ) : ℝ) ^ (-β))
    linarith
  have hW_nn : 0 ≤ (W : ℝ) ^ ((1 / 2 : ℝ) - β) := Real.rpow_nonneg (le_of_lt hW_pos) _
  have hinv_le : 1 / (β - 1 / 2) ≤ 3 := by rw [div_le_iff₀ hβ_half]; linarith
  have hmul : (1 / (β - 1 / 2)) * (K * (W : ℝ) ^ ((1 / 2 : ℝ) - β)) ≤
      3 * (K * (W : ℝ) ^ ((1 / 2 : ℝ) - β)) :=
    mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hK hW_nn)
  nlinarith

lemma b2_div_tail_and_prod {χ1 χ2 : ℕ → ℤ} {M2 M12 : ℝ}
    (hM2_ge1 : 1 ≤ M2) (hM2_le : M2 ≤ M12) (hM12_le : M12 ≤ M2 ^ 2)
    (hF2 : ∀ N : ℕ, |∑ k ∈ Finset.range N, (χ2 k : ℝ)| ≤ M2)
    (hF12 : ∀ N : ℕ, |∑ k ∈ Finset.range N, ((χ1 k * χ2 k : ℤ) : ℝ)| ≤ M12)
    (habs2 : ∀ m : ℕ, |(χ2 m : ℝ)| ≤ 1)
    (habs12 : ∀ m : ℕ, |((χ1 m * χ2 m : ℤ) : ℝ)| ≤ 1)
    (hzero2 : χ2 0 = 0) (hzero12 : χ1 0 * χ2 0 = 0)
    (hL2_conv : Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (χ2 m : ℝ) / (m : ℝ)) atTop (nhds (Lχ χ2 1)))
    (hL12_conv : Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, ((χ1 m * χ2 m : ℤ) : ℝ) / (m : ℝ))
      atTop (nhds (Lχ (fun m => χ1 m * χ2 m) 1)))
    (habel_dec : ∀ {f g : ℕ → ℝ} {M : ℝ}, 0 ≤ M → (∀ N, |∑ k ∈ Finset.range N, f k| ≤ M) →
      ∀ {A B : ℕ}, A ≤ B → (∀ m ∈ Finset.Ico A B, g (m + 1) ≤ g m) → 0 ≤ g B →
        |∑ m ∈ Finset.Icc A B, f m * g m| ≤ 2 * M * g A)
    (hinv_sqrt : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ))
    {W : ℕ} (hW : 1 ≤ W) :
    |Lχ χ2 1 * Lχ (fun m => χ1 m * χ2 m) 1 -
      ∑ d ∈ Finset.Icc 1 W, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)| ≤
      5 * (5 * Real.sqrt (M2 * M12)) / Real.sqrt (W : ℝ) := by
  have hM2_pos : 0 < M2 := by linarith
  have hM12_pos : 0 < M12 := by linarith
  let χ12 : ℕ → ℤ := fun m => χ1 m * χ2 m
  let K2 : ℝ := 5 * Real.sqrt (M2 * M12)
  have hB2 : ∀ T : ℕ, 1 ≤ T → |∑ d ∈ Finset.Icc 1 T, (b2Seq χ1 χ2 d : ℝ)| ≤ K2 * Real.sqrt (T : ℝ) := by
    intro T hT
    have hb := B2_bound hM2_ge1 hM2_le hM12_le hF2 hF12 habs2 habs12 hzero2 hzero12 hinv_sqrt T hT
    rwa [Real.sqrt_mul (by positivity : 0 ≤ M2 * M12), ← mul_assoc] at hb
  -- First show ∑_{d=1}^N b2(d)/d → Lχ χ2 1 * Lχ χ12 1
  have htend_prod : Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc 1 N, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ))
      atTop (nhds (Lχ χ2 1 * Lχ χ12 1)) := by
    have hsqrt_tend : Tendsto (fun N : ℕ => Nat.sqrt N) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro b; exact ⟨b * b, fun N hN => Nat.le_sqrt.mpr hN⟩
    have hsq_prod : Tendsto (fun N : ℕ =>
        (∑ e ∈ Finset.Icc 1 (Nat.sqrt N), (χ2 e : ℝ) / (e : ℝ)) *
        (∑ f ∈ Finset.Icc 1 (Nat.sqrt N), (χ12 f : ℝ) / (f : ℝ))) atTop (nhds (Lχ χ2 1 * Lχ χ12 1)) :=
      (hL2_conv.comp hsqrt_tend).mul (hL12_conv.comp hsqrt_tend)
    have hdiff_bound : ∀ N : ℕ, 4 ≤ N →
        |(∑ d ∈ Finset.Icc 1 N, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)) -
          (∑ e ∈ Finset.Icc 1 (Nat.sqrt N), (χ2 e : ℝ) / (e : ℝ)) *
          (∑ f ∈ Finset.Icc 1 (Nat.sqrt N), (χ12 f : ℝ) / (f : ℝ))| ≤
        4 * (M2 + M12) / Real.sqrt (Nat.sqrt N : ℝ) := by
      intro N hN4
      set K : ℕ := Nat.sqrt N
      have hK2 : 2 ≤ K := Nat.le_sqrt.mpr (by omega)
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      let Pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
      let Sq : Finset (ℕ × ℕ) := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
      let R1 : Finset (ℕ × ℕ) := (Finset.Icc 1 K).biUnion fun e => (Finset.Icc (K + 1) (N / e)).image fun f => (e, f)
      let R2 : Finset (ℕ × ℕ) := (Finset.Icc 1 K).biUnion fun f => (Finset.Icc (K + 1) (N / f)).image fun e => (e, f)
      have hPairs_eq : ∑ d ∈ Finset.Icc 1 N, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ) =
          ∑ p ∈ Pairs, ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ)) := by
        let S : Finset (ℕ × ℕ) := (Finset.Icc 1 N).biUnion fun d => d.divisors.image fun e => (e, d / e)
        have hS_eq : S = Pairs := by
          ext ⟨e, f⟩
          simp only [S, Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨d, ⟨hd1, hdN⟩, e1, ⟨hdvd, _⟩, heq⟩
            have he_eq : e1 = e := (Prod.mk.inj heq).1; have hf_eq : d / e1 = f := (Prod.mk.inj heq).2
            subst e1; subst hf_eq
            have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hdvd (by omega)
            have hmul : e * (d / e) = d := Nat.mul_div_cancel' hdvd
            have hf_pos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) he_pos
            exact ⟨⟨⟨he_pos, by nlinarith⟩, ⟨hf_pos, by nlinarith⟩⟩, by nlinarith⟩
          · rintro ⟨⟨⟨he1, _⟩, ⟨hf1, _⟩⟩, hef⟩
            refine ⟨e * f, ⟨by nlinarith, hef⟩, e, ⟨dvd_mul_right e f, by positivity⟩, ?_⟩
            ext <;> [rfl; exact Nat.mul_div_cancel_left f (by omega)]
        rw [← hS_eq, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          unfold b2Seq dirConv; push_cast; rw [Finset.sum_div]
          rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
          refine Finset.sum_congr rfl fun e he => ?_
          have hdvd : e ∣ d := (Nat.mem_divisors.mp he).1
          have hdm : (d : ℝ) = (e : ℝ) * ((d / e : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
          dsimp [χ12]; push_cast; rw [hdm]; ring
        · intro d1 _ d2 _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro ⟨e, f⟩ h1' h2'
          obtain ⟨e1, he1, heq1⟩ := Finset.mem_image.mp h1'
          obtain ⟨e2, he2, heq2⟩ := Finset.mem_image.mp h2'
          have h1m : e * f = d1 := by
            rw [← (Prod.mk.inj heq1).1, ← (Prod.mk.inj heq1).2]
            exact Nat.mul_div_cancel' (Nat.mem_divisors.mp he1).1
          have h2m : e * f = d2 := by
            rw [← (Prod.mk.inj heq2).1, ← (Prod.mk.inj heq2).2]
            exact Nat.mul_div_cancel' (Nat.mem_divisors.mp he2).1
          exact hne (h1m.symm.trans h2m)
      have hSq_eq : (∑ e ∈ Finset.Icc 1 K, (χ2 e : ℝ) / (e : ℝ)) *
          (∑ f ∈ Finset.Icc 1 K, (χ12 f : ℝ) / (f : ℝ)) =
          ∑ p ∈ Sq, ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ)) := by
        rw [Finset.sum_mul_sum]; dsimp only [Sq]; exact (Finset.sum_product' _ _ _).symm
      have hdecomp : Pairs = Sq ∪ (R1 ∪ R2) := by
        ext ⟨e, f⟩
        simp only [Pairs, Sq, R1, R2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image]
        have hKsq : K * K ≤ N := Nat.sqrt_le N
        have hK1sq : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
        constructor
        · rintro ⟨⟨⟨he1, _⟩, ⟨hf1, _⟩⟩, hef⟩
          by_cases heK : e ≤ K
          · by_cases hfK : f ≤ K
            · left; exact ⟨⟨he1, heK⟩, ⟨hf1, hfK⟩⟩
            · right; left
              exact ⟨e, ⟨he1, heK⟩, f, ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hef)⟩, rfl⟩
          · have hfK : f ≤ K := by nlinarith
            right; right
            exact ⟨f, ⟨hf1, hfK⟩, e, ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr hef⟩, rfl⟩
        · rintro (⟨⟨he1, heK⟩, ⟨hf1, hfK⟩⟩ | ⟨e1, ⟨he1, heK⟩, f1, ⟨hf1, hfN⟩, heq⟩ | ⟨f1, ⟨hf1, hfK⟩, e1, ⟨he1, heN⟩, heq⟩)
          · exact ⟨⟨⟨he1, by nlinarith⟩, ⟨hf1, by nlinarith⟩⟩, by nlinarith⟩
          · have : e1 = e := (Prod.mk.inj heq).1; have : f1 = f := (Prod.mk.inj heq).2; subst e1; subst f1
            have hef : e * f ≤ N := by have := (Nat.le_div_iff_mul_le (by omega)).mp hfN; linarith
            exact ⟨⟨⟨he1, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hef⟩
          · have : e1 = e := (Prod.mk.inj heq).1; have : f1 = f := (Prod.mk.inj heq).2; subst e1; subst f1
            have hef : e * f ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp heN
            exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨hf1, by nlinarith⟩⟩, hef⟩
      have hd_sq : Disjoint Sq (R1 ∪ R2) := by
        rw [Finset.disjoint_left]; intro ⟨e, f⟩ hsq hrr
        simp only [Sq, R1, R2, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_image] at hsq hrr
        rcases hrr with ⟨e1, _, f1, ⟨hf1, _⟩, heq⟩ | ⟨f1, _, e1, ⟨he1, _⟩, heq⟩
        · have := (Prod.mk.inj heq).2; omega
        · have := (Prod.mk.inj heq).1; omega
      have hd_r12 : Disjoint R1 R2 := by
        rw [Finset.disjoint_left]; intro ⟨e, f⟩ h1 h2
        simp only [R1, R2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc] at h1 h2
        obtain ⟨e1, ⟨_, heK⟩, f1, ⟨hf1, _⟩, heq1⟩ := h1
        obtain ⟨f2, ⟨_, hfK⟩, e2, ⟨he2, _⟩, heq2⟩ := h2
        have := (Prod.mk.inj heq1).1; have := (Prod.mk.inj heq1).2
        have := (Prod.mk.inj heq2).1; have := (Prod.mk.inj heq2).2
        omega
      rw [hPairs_eq, hSq_eq, hdecomp, Finset.sum_union hd_sq, Finset.sum_union hd_r12, add_sub_cancel_left]
      have hR1 : |∑ p ∈ R1, ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ))| ≤
          4 * M12 / Real.sqrt (K : ℝ) := by
        dsimp [R1]
        rw [Finset.sum_biUnion]
        · have hrew : ∑ e ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Icc (K + 1) (N / e)).image (fun f => (e, f)),
              ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ)) =
              ∑ e ∈ Finset.Icc 1 K, ((χ2 e : ℝ) / (e : ℝ)) * ∑ f ∈ Finset.Icc (K + 1) (N / e), (χ12 f : ℝ) * (1 / (f : ℝ)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => by ring
          rw [hrew]
          have hinner : ∀ e : ℕ, |∑ f ∈ Finset.Icc (K + 1) (N / e), (χ12 f : ℝ) * (1 / (f : ℝ))| ≤ 2 * M12 / (K : ℝ) := by
            intro e
            by_cases hle : K + 1 ≤ N / e
            · have hb := habel_dec (g := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (by linarith : 0 ≤ M12) hF12 hle
                (fun m hm => by
                  have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
                  exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast Nat.le_succ m))
                (by positivity)
              have hleK : 1 / ((K + 1 : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
                one_div_le_one_div_of_le hK_pos (by exact_mod_cast Nat.le_succ K)
              have := mul_le_mul_of_nonneg_left hleK (show 0 ≤ 2 * M12 by linarith)
              rw [mul_one_div, mul_one_div] at this; rw [mul_one_div] at hb; linarith
            · have hemp : Finset.Icc (K + 1) (N / e) = ∅ := by
                ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty, abs_zero]; positivity
          calc
            |∑ e ∈ Finset.Icc 1 K, ((χ2 e : ℝ) / (e : ℝ)) * ∑ f ∈ Finset.Icc (K + 1) (N / e), (χ12 f : ℝ) * (1 / (f : ℝ))|
                ≤ ∑ e ∈ Finset.Icc 1 K, |((χ2 e : ℝ) / (e : ℝ)) * ∑ f ∈ Finset.Icc (K + 1) (N / e), (χ12 f : ℝ) * (1 / (f : ℝ))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ e ∈ Finset.Icc 1 K, (1 / Real.sqrt (e : ℝ)) * (2 * M12 / (K : ℝ)) := by
                  refine Finset.sum_le_sum fun e he => ?_
                  have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
                  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
                  rw [abs_mul, abs_div, abs_of_pos he_pos]
                  have h1 : |(χ2 e : ℝ)| / (e : ℝ) ≤ 1 / Real.sqrt (e : ℝ) := by
                    have hge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
                    have hsq : Real.sqrt (e : ℝ) ^ 2 = (e : ℝ) := Real.sq_sqrt (le_of_lt he_pos)
                    have hsle : Real.sqrt (e : ℝ) ≤ (e : ℝ) := by nlinarith [Real.sqrt_nonneg (e : ℝ)]
                    calc |(χ2 e : ℝ)| / (e : ℝ) ≤ 1 / (e : ℝ) := div_le_div_of_nonneg_right (habs2 e) (le_of_lt he_pos)
                      _ ≤ 1 / Real.sqrt (e : ℝ) := one_div_le_one_div_of_le (Real.sqrt_pos.mpr he_pos) hsle
                  exact mul_le_mul h1 (hinner e) (abs_nonneg _) (by positivity)
            _ = (2 * M12 / (K : ℝ)) * ∑ e ∈ Finset.Icc 1 K, (1 / Real.sqrt (e : ℝ)) := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ (2 * M12 / (K : ℝ)) * (2 * Real.sqrt (K : ℝ)) := mul_le_mul_of_nonneg_left (hinv_sqrt K) (by positivity)
            _ = 4 * M12 / Real.sqrt (K : ℝ) := by
                  have hs_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
                  field_simp [ne_of_gt hK_pos, ne_of_gt hs_pos]
                  rw [Real.sq_sqrt (le_of_lt hK_pos)]; ring
        · intro e1 _ e2 _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p h1 h2; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj h2').1.symm
      have hR2 : |∑ p ∈ R2, ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ))| ≤
          4 * M2 / Real.sqrt (K : ℝ) := by
        dsimp [R2]
        rw [Finset.sum_biUnion]
        · have hrew : ∑ f ∈ Finset.Icc 1 K, ∑ p ∈ (Finset.Icc (K + 1) (N / f)).image (fun e => (e, f)),
              ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ)) =
              ∑ f ∈ Finset.Icc 1 K, ((χ12 f : ℝ) / (f : ℝ)) * ∑ e ∈ Finset.Icc (K + 1) (N / f), (χ2 e : ℝ) * (1 / (e : ℝ)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
          rw [hrew]
          have hinner : ∀ f : ℕ, |∑ e ∈ Finset.Icc (K + 1) (N / f), (χ2 e : ℝ) * (1 / (e : ℝ))| ≤ 2 * M2 / (K : ℝ) := by
            intro f
            by_cases hle : K + 1 ≤ N / f
            · have hb := habel_dec (g := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (by linarith : 0 ≤ M2) hF2 hle
                (fun m hm => by
                  have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
                  exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast Nat.le_succ m))
                (by positivity)
              have hleK : 1 / ((K + 1 : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
                one_div_le_one_div_of_le hK_pos (by exact_mod_cast Nat.le_succ K)
              have := mul_le_mul_of_nonneg_left hleK (show 0 ≤ 2 * M2 by linarith)
              rw [mul_one_div, mul_one_div] at this; rw [mul_one_div] at hb; linarith
            · have hemp : Finset.Icc (K + 1) (N / f) = ∅ := by
                ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty, abs_zero]; positivity
          calc
            |∑ f ∈ Finset.Icc 1 K, ((χ12 f : ℝ) / (f : ℝ)) * ∑ e ∈ Finset.Icc (K + 1) (N / f), (χ2 e : ℝ) * (1 / (e : ℝ))|
                ≤ ∑ f ∈ Finset.Icc 1 K, |((χ12 f : ℝ) / (f : ℝ)) * ∑ e ∈ Finset.Icc (K + 1) (N / f), (χ2 e : ℝ) * (1 / (e : ℝ))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ f ∈ Finset.Icc 1 K, (1 / Real.sqrt (f : ℝ)) * (2 * M2 / (K : ℝ)) := by
                  refine Finset.sum_le_sum fun f hf => ?_
                  have hf1 : 1 ≤ f := (Finset.mem_Icc.mp hf).1
                  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
                  rw [abs_mul, abs_div, abs_of_pos hf_pos]
                  have h1 : |(χ12 f : ℝ)| / (f : ℝ) ≤ 1 / Real.sqrt (f : ℝ) := by
                    have hge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf1
                    have hsq : Real.sqrt (f : ℝ) ^ 2 = (f : ℝ) := Real.sq_sqrt (le_of_lt hf_pos)
                    have hsle : Real.sqrt (f : ℝ) ≤ (f : ℝ) := by nlinarith [Real.sqrt_nonneg (f : ℝ)]
                    calc |(χ12 f : ℝ)| / (f : ℝ) ≤ 1 / (f : ℝ) := div_le_div_of_nonneg_right (habs12 f) (le_of_lt hf_pos)
                      _ ≤ 1 / Real.sqrt (f : ℝ) := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hf_pos) hsle
                  exact mul_le_mul h1 (hinner f) (abs_nonneg _) (by positivity)
            _ = (2 * M2 / (K : ℝ)) * ∑ f ∈ Finset.Icc 1 K, (1 / Real.sqrt (f : ℝ)) := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ (2 * M2 / (K : ℝ)) * (2 * Real.sqrt (K : ℝ)) := mul_le_mul_of_nonneg_left (hinv_sqrt K) (by positivity)
            _ = 4 * M2 / Real.sqrt (K : ℝ) := by
                  have hs_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
                  field_simp [ne_of_gt hK_pos, ne_of_gt hs_pos]
                  rw [Real.sq_sqrt (le_of_lt hK_pos)]; ring
        · intro f1 _ f2 _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]
          intro p h1 h2; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          exact hne (Prod.mk.inj h2').2.symm
      have htri := abs_add_le
        (∑ p ∈ R1, ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ)))
        (∑ p ∈ R2, ((χ2 p.1 : ℝ) / (p.1 : ℝ)) * ((χ12 p.2 : ℝ) / (p.2 : ℝ)))
      have hsum_rhs : 4 * M12 / Real.sqrt (K : ℝ) + 4 * M2 / Real.sqrt (K : ℝ) =
          4 * (M2 + M12) / Real.sqrt (K : ℝ) := by ring
      linarith
    -- Combine hsq_prod and hdiff_bound → 0
    have hzero_tend : Tendsto (fun N : ℕ =>
        (∑ d ∈ Finset.Icc 1 N, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)) -
        (∑ e ∈ Finset.Icc 1 (Nat.sqrt N), (χ2 e : ℝ) / (e : ℝ)) *
        (∑ f ∈ Finset.Icc 1 (Nat.sqrt N), (χ12 f : ℝ) / (f : ℝ))) atTop (nhds 0) := by
      have hbound_zero : Tendsto (fun N : ℕ => 4 * (M2 + M12) / Real.sqrt (Nat.sqrt N : ℝ)) atTop (nhds 0) := by
        have hsq : Tendsto (fun N : ℕ => Real.sqrt (Nat.sqrt N : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hsqrt_tend)
        have := (tendsto_inv_atTop_zero.comp hsq).const_mul (4 * (M2 + M12))
        simpa [mul_zero, div_eq_mul_inv] using this
      rw [Metric.tendsto_atTop] at hbound_zero ⊢
      intro ε hε
      obtain ⟨N0, hN0⟩ := hbound_zero ε hε
      refine ⟨max N0 4, fun N hN => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have h1 := hdiff_bound N (le_trans (le_max_right N0 4) hN)
      have h2 := hN0 N (le_trans (le_max_left N0 4) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact lt_of_le_of_lt h1 h2
    have hadd := hzero_tend.add hsq_prod
    simpa [zero_add] using hadd
  -- Pass finite tail bound from abel_b2_rpow_tail (at β = 1) to the limit N → ∞
  have ht_abs : Tendsto (fun N : ℕ =>
      |∑ d ∈ Finset.Icc (W + 1) N, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)|) atTop
      (nhds |Lχ χ2 1 * Lχ χ12 1 - ∑ d ∈ Finset.Icc 1 W, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)|) := by
    refine (htend_prod.sub tendsto_const_nhds).abs.congr' ?_
    filter_upwards [eventually_ge_atTop (W + 1)] with N hN
    have hunion : Finset.Icc 1 N = Finset.Icc 1 W ∪ Finset.Icc (W + 1) N := by
      ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 W) (Finset.Icc (W + 1) N) := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  refine le_of_tendsto ht_abs ?_
  filter_upwards [eventually_ge_atTop (W + 1)] with N hN
  have hb := abel_b2_rpow_tail (b := fun d => (b2Seq χ1 χ2 d : ℝ)) (K := K2) (by positivity) hB2
    (β := 1) (by norm_num) le_rfl hW hN
  have hcongr : ∑ d ∈ Finset.Icc (W + 1) N, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ) =
      ∑ d ∈ Finset.Icc (W + 1) N, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-1 : ℝ) :=
    Finset.sum_congr rfl fun d _ => by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hW_eq : (W : ℝ) ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt (W : ℝ) := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg W),
      ← Real.sqrt_eq_rpow, one_div]
  rw [hcongr]
  dsimp only [K2] at hb
  rw [hW_eq, mul_one_div] at hb
  exact hb

lemma sum_abs_b2_div_sqrt {χ1 χ2 : ℕ → ℤ}
    (habs2 : ∀ m : ℕ, |(χ2 m : ℝ)| ≤ 1)
    (habs12 : ∀ m : ℕ, |((χ1 m * χ2 m : ℤ) : ℝ)| ≤ 1)
    (hinv_sqrt : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ))
    (hinv_log : ∀ N : ℕ, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ Real.log (N : ℝ) + 1)
    {W : ℕ} (hW : 1 ≤ W) :
    ∑ d ∈ Finset.Icc 1 W, |(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ) ≤
      2 * Real.sqrt (W : ℝ) * (Real.log (W : ℝ) + 1) := by
  let Pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 W ×ˢ Finset.Icc 1 W).filter (fun p => p.1 * p.2 ≤ W)
  have h1 : ∑ d ∈ Finset.Icc 1 W, |(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ) ≤
      ∑ p ∈ Pairs, (1 / Real.sqrt (p.1 : ℝ)) * (1 / Real.sqrt (p.2 : ℝ)) := by
    have hterm : ∀ d ∈ Finset.Icc 1 W, |(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ) ≤
        ∑ e ∈ d.divisors, (1 / Real.sqrt (e : ℝ)) * (1 / Real.sqrt ((d / e : ℕ) : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hb_le : |(b2Seq χ1 χ2 d : ℝ)| ≤ (d.divisors.card : ℝ) := by
        unfold b2Seq dirConv; push_cast
        calc
          |∑ e ∈ d.divisors, (χ2 e : ℝ) * ((χ1 (d / e) : ℝ) * (χ2 (d / e) : ℝ))|
              ≤ ∑ e ∈ d.divisors, |(χ2 e : ℝ) * ((χ1 (d / e) : ℝ) * (χ2 (d / e) : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e ∈ d.divisors, (1 : ℝ) := by
                refine Finset.sum_le_sum fun e _ => ?_
                have h12 : |(χ1 (d / e) : ℝ) * (χ2 (d / e) : ℝ)| ≤ 1 := by
                  simpa using habs12 (d / e)
                rw [abs_mul]; nlinarith [habs2 e, abs_nonneg (χ2 e : ℝ), abs_nonneg ((χ1 (d / e) : ℝ) * (χ2 (d / e) : ℝ))]
          _ = (d.divisors.card : ℝ) := by rw [Finset.sum_const]; simp
      have hrhs : ∑ e ∈ d.divisors, (1 / Real.sqrt (e : ℝ)) * (1 / Real.sqrt ((d / e : ℕ) : ℝ)) =
          (d.divisors.card : ℝ) / Real.sqrt (d : ℝ) := by
        have hcongr : ∀ e ∈ d.divisors, (1 / Real.sqrt (e : ℝ)) * (1 / Real.sqrt ((d / e : ℕ) : ℝ)) =
            1 / Real.sqrt (d : ℝ) := by
          intro e he
          have hdm : (d : ℝ) = (e : ℝ) * ((d / e : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp he).1).symm
          rw [hdm, Real.sqrt_mul (Nat.cast_nonneg e)]; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hrhs]
      exact div_le_div_of_nonneg_right hb_le (Real.sqrt_nonneg _)
    have hS_eq : (Finset.Icc 1 W).biUnion (fun d => d.divisors.image fun e => (e, d / e)) = Pairs := by
      ext ⟨e, f⟩
      simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨d, ⟨hd1, hdW⟩, e1, ⟨hdvd, _⟩, heq⟩
        have : e1 = e := (Prod.mk.inj heq).1; have : d / e1 = f := (Prod.mk.inj heq).2; subst e1; subst f
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hmul : e * (d / e) = d := Nat.mul_div_cancel' hdvd
        have hf_pos : 0 < d / e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) he_pos
        exact ⟨⟨⟨he_pos, by nlinarith⟩, ⟨hf_pos, by nlinarith⟩⟩, by nlinarith⟩
      · rintro ⟨⟨⟨he1, _⟩, ⟨hf1, _⟩⟩, hef⟩
        refine ⟨e * f, ⟨by nlinarith, hef⟩, e, ⟨dvd_mul_right e f, by positivity⟩, ?_⟩
        ext <;> [rfl; exact Nat.mul_div_cancel_left f (by omega)]
    calc
      ∑ d ∈ Finset.Icc 1 W, |(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 W, ∑ e ∈ d.divisors, (1 / Real.sqrt (e : ℝ)) * (1 / Real.sqrt ((d / e : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = ∑ p ∈ Pairs, (1 / Real.sqrt (p.1 : ℝ)) * (1 / Real.sqrt (p.2 : ℝ)) := by
            rw [← hS_eq, Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_image (fun _ _ _ _ h => by injection h)]
            · intro d1 _ d2 _ hne
              change Disjoint _ _; rw [Finset.disjoint_left]
              intro ⟨e, f⟩ h1' h2'
              obtain ⟨e1, he1, heq1⟩ := Finset.mem_image.mp h1'
              obtain ⟨e2, he2, heq2⟩ := Finset.mem_image.mp h2'
              have h1m : e * f = d1 := by
                rw [← (Prod.mk.inj heq1).1, ← (Prod.mk.inj heq1).2]
                exact Nat.mul_div_cancel' (Nat.mem_divisors.mp he1).1
              have h2m : e * f = d2 := by
                rw [← (Prod.mk.inj heq2).1, ← (Prod.mk.inj heq2).2]
                exact Nat.mul_div_cancel' (Nat.mem_divisors.mp he2).1
              exact hne (h1m.symm.trans h2m)
  have hP_eq : Pairs = (Finset.Icc 1 W).biUnion fun e => (Finset.Icc 1 (W / e)).image fun f => (e, f) := by
    ext ⟨e, f⟩
    simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨he1, heW⟩, ⟨hf1, _⟩⟩, hef⟩
      exact ⟨e, ⟨he1, heW⟩, f, ⟨hf1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hef)⟩, rfl⟩
    · rintro ⟨e1, ⟨he1, heW⟩, f1, ⟨hf1, hfW⟩, heq⟩
      have : e1 = e := (Prod.mk.inj heq).1; have : f1 = f := (Prod.mk.inj heq).2; subst e1; subst f1
      have hef : e * f ≤ W := by have := (Nat.le_div_iff_mul_le (by omega)).mp hfW; linarith
      exact ⟨⟨⟨he1, heW⟩, ⟨hf1, by nlinarith⟩⟩, hef⟩
  have h2 : ∑ p ∈ Pairs, (1 / Real.sqrt (p.1 : ℝ)) * (1 / Real.sqrt (p.2 : ℝ)) ≤
      2 * Real.sqrt (W : ℝ) * (Real.log (W : ℝ) + 1) := by
    rw [hP_eq, Finset.sum_biUnion]
    · have hrew : ∑ e ∈ Finset.Icc 1 W, ∑ p ∈ (Finset.Icc 1 (W / e)).image (fun f => (e, f)),
          (1 / Real.sqrt (p.1 : ℝ)) * (1 / Real.sqrt (p.2 : ℝ)) =
          ∑ e ∈ Finset.Icc 1 W, (1 / Real.sqrt (e : ℝ)) * ∑ f ∈ Finset.Icc 1 (W / e), (1 / Real.sqrt (f : ℝ)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
      rw [hrew]
      calc
        ∑ e ∈ Finset.Icc 1 W, (1 / Real.sqrt (e : ℝ)) * ∑ f ∈ Finset.Icc 1 (W / e), (1 / Real.sqrt (f : ℝ))
            ≤ ∑ e ∈ Finset.Icc 1 W, (1 / Real.sqrt (e : ℝ)) * (2 * Real.sqrt ((W / e : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hinv_sqrt (W / e)) (by positivity)
        _ ≤ ∑ e ∈ Finset.Icc 1 W, (2 * Real.sqrt (W : ℝ)) * (1 / (e : ℝ)) := by
              refine Finset.sum_le_sum fun e he => ?_
              have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
              have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
              have hdiv_le : ((W / e : ℕ) : ℝ) ≤ (W : ℝ) / (e : ℝ) := by
                rw [le_div_iff₀' he_pos]; exact_mod_cast Nat.mul_div_le W e
              have hs_le : Real.sqrt ((W / e : ℕ) : ℝ) ≤ Real.sqrt (W : ℝ) / Real.sqrt (e : ℝ) := by
                rw [← Real.sqrt_div (Nat.cast_nonneg W)]; exact Real.sqrt_le_sqrt hdiv_le
              have heq : (1 / Real.sqrt (e : ℝ)) * (2 * (Real.sqrt (W : ℝ) / Real.sqrt (e : ℝ))) =
                  (2 * Real.sqrt (W : ℝ)) * (1 / (e : ℝ)) := by
                have hs_pos : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr he_pos
                field_simp [ne_of_gt he_pos, ne_of_gt hs_pos]
                rw [Real.sq_sqrt (le_of_lt he_pos)]
              have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_le (by norm_num : (0 : ℝ) ≤ 2))
                (show 0 ≤ 1 / Real.sqrt (e : ℝ) by positivity)
              linarith
        _ = (2 * Real.sqrt (W : ℝ)) * ∑ e ∈ Finset.Icc 1 W, (1 / (e : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Real.sqrt (W : ℝ) * (Real.log (W : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (hinv_log W hW) (by positivity)
    · intro e1 _ e2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1' h2'; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, h2''⟩ := Finset.mem_image.mp h2'
      exact hne (Prod.mk.inj h2'').1.symm
  linarith

lemma L_chi12_upper {f : ℕ → ℤ} {M_nat : ℕ} (hM : 1 ≤ M_nat)
    (habs : ∀ m : ℕ, |(f m : ℝ)| ≤ 1)
    (heven : ∀ m : ℕ, 2 ∣ m → f m = 0)
    (htail : |Lχ f 1 - ∑ m ∈ Finset.Icc 1 M_nat, (f m : ℝ) / (m : ℝ)| ≤ 2 * (M_nat : ℝ) / ((M_nat + 1 : ℕ) : ℝ))
    (hodd_inv : ∑ m ∈ (Finset.Icc 1 M_nat).filter (fun m => m % 2 = 1), (1 : ℝ) / (m : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (M_nat : ℝ) + 1) :
    |Lχ f 1| ≤ (1 / 2 : ℝ) * Real.log (M_nat : ℝ) + 3 := by
  have hhead : |∑ m ∈ Finset.Icc 1 M_nat, (f m : ℝ) / (m : ℝ)| ≤ (1 / 2 : ℝ) * Real.log (M_nat : ℝ) + 1 := by
    calc
      |∑ m ∈ Finset.Icc 1 M_nat, (f m : ℝ) / (m : ℝ)|
          = |∑ m ∈ (Finset.Icc 1 M_nat).filter (fun m => m % 2 = 1), (f m : ℝ) / (m : ℝ)| := by
            congr 1; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
            simp only [Finset.mem_filter] at hnot
            have hm_not_odd : ¬ m % 2 = 1 := fun h => hnot ⟨hm, h⟩
            have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
            simp [heven m h2m]
      _ ≤ ∑ m ∈ (Finset.Icc 1 M_nat).filter (fun m => m % 2 = 1), |(f m : ℝ) / (m : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ (Finset.Icc 1 M_nat).filter (fun m => m % 2 = 1), (1 : ℝ) / (m : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            rw [abs_div, abs_of_pos (by exact_mod_cast (by omega : 0 < m) : (0 : ℝ) < (m : ℝ))]
            exact div_le_div_of_nonneg_right (habs m) (Nat.cast_nonneg m)
      _ ≤ (1 / 2 : ℝ) * Real.log (M_nat : ℝ) + 1 := hodd_inv
  have htail2 : 2 * (M_nat : ℝ) / ((M_nat + 1 : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((M_nat + 1 : ℕ) : ℝ))]
    push_cast; linarith
  have htri : |Lχ f 1| ≤ |Lχ f 1 - ∑ m ∈ Finset.Icc 1 M_nat, (f m : ℝ) / (m : ℝ)| +
      |∑ m ∈ Finset.Icc 1 M_nat, (f m : ℝ) / (m : ℝ)| := by
    simpa [sub_add_cancel] using abs_add_le (Lχ f 1 - ∑ m ∈ Finset.Icc 1 M_nat, (f m : ℝ) / (m : ℝ))
      (∑ m ∈ Finset.Icc 1 M_nat, (f m : ℝ) / (m : ℝ))
  linarith

/- ### 3. Elementary numeric bounds and log^k / t^p monotonicity -/

private lemma log_pow_div_rpow_antitone {k : ℕ} {p x0 : ℝ} (hp : 0 < p)
    (hx0_gt1 : 1 < x0) (hx0 : Real.exp ((k : ℝ) / p) ≤ x0) :
    AntitoneOn (fun t : ℝ => (Real.log t) ^ k / t ^ p) (Set.Ici x0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · have ha_gt1 : 1 < a := lt_of_lt_of_le hx0_gt1 ha
    have ha_pos : 0 < a := lt_trans zero_lt_one ha_gt1
    cases k with
    | zero =>
      simp only [pow_zero]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha_pos p)
        (Real.rpow_le_rpow (le_of_lt ha_pos) (le_of_lt hlt) (le_of_lt hp))
    | succ k =>
      have hderiv : ∀ t ∈ Set.Icc a b,
          HasDerivAt (fun x : ℝ => (Real.log x) ^ (k + 1) / x ^ p)
            ((Real.log t) ^ k * (((k + 1 : ℕ) : ℝ) - p * Real.log t) / t ^ (p + 1)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
        have h1 : HasDerivAt (fun x : ℝ => (Real.log x) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (Real.log t) ^ k * (1 / t)) t := by
          have := (Real.hasDerivAt_log (ne_of_gt ht_pos)).pow (k + 1)
          exact this.congr_deriv (by simp [one_div])
        have h2 : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht_pos))
        refine (h1.div h2 (ne_of_gt (Real.rpow_pos_of_pos ht_pos p))).congr_deriv ?_
        have htp1 : t ^ (p + 1) = t ^ p * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
        have htm1 : t ^ p = t ^ (p - 1) * t := by rw [← Real.rpow_add_one (ne_of_gt ht_pos), sub_add_cancel]
        have htm_ne : t ^ (p - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht_pos (p - 1))
        rw [htp1, htm1, show (Real.log t) ^ (k + 1) = (Real.log t) ^ k * Real.log t from pow_succ _ k]
        field_simp [ne_of_gt ht_pos, htm_ne]
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ => (Real.log x) ^ (k + 1) / x ^ p) hlt
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
      have hfc : deriv (fun x : ℝ => (Real.log x) ^ (k + 1) / x ^ p) c =
          (Real.log c) ^ k * (((k + 1 : ℕ) : ℝ) - p * Real.log c) / c ^ (p + 1) :=
        (hderiv c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv
      rw [hfc] at hslope
      have hc_ge : Real.exp (((k + 1 : ℕ) : ℝ) / p) ≤ c := le_trans hx0 (le_trans ha (le_of_lt hc.1))
      have hlogc_ge : ((k + 1 : ℕ) : ℝ) / p ≤ Real.log c := by
        rw [← Real.log_exp (((k + 1 : ℕ) : ℝ) / p)]
        exact Real.log_le_log (Real.exp_pos _) hc_ge
      have hneg_fac : ((k + 1 : ℕ) : ℝ) - p * Real.log c ≤ 0 := by
        have := (div_le_iff₀ hp).mp hlogc_ge; linarith
      have hc_pos : 0 < c := lt_trans ha_pos hc.1
      have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg (le_of_lt (lt_trans ha_gt1 hc.1))
      have hnp : (Real.log c) ^ k * (((k + 1 : ℕ) : ℝ) - p * Real.log c) / c ^ (p + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hlogc_nn k) hneg_fac)
          (Real.rpow_nonneg (le_of_lt hc_pos) _)
      have hpos : 0 < b - a := sub_pos.mpr hlt
      have heq : (Real.log b) ^ (k + 1) / b ^ p - (Real.log a) ^ (k + 1) / a ^ p =
          (b - a) * ((Real.log c) ^ k * (((k + 1 : ℕ) : ℝ) - p * Real.log c) / c ^ (p + 1)) := by
        rw [hslope]; field_simp [ne_of_gt hpos]
      nlinarith

private lemma log_8e10_lt : Real.log (8 * (10 : ℝ) ^ 10) < 126 / 5 := by
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1 : (4034 / 10 : ℝ) < (Real.exp 1) ^ 6 := by
    calc (4034 / 10 : ℝ) < (271828 / 100000 : ℝ) ^ 6 := by norm_num
      _ < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h2 : (17 * (10 : ℝ) ^ 17) < (Real.exp 1) ^ 42 := by
    calc (17 * (10 : ℝ) ^ 17) < (4034 / 10 : ℝ) ^ 7 := by norm_num
      _ < ((Real.exp 1) ^ 6) ^ 7 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      _ = (Real.exp 1) ^ 42 := by rw [← pow_mul]
  have h3 : (8 * (10 : ℝ) ^ 10) ^ 5 < (Real.exp 1) ^ 126 := by
    calc (8 * (10 : ℝ) ^ 10) ^ 5 < (17 * (10 : ℝ) ^ 17) ^ 3 := by norm_num
      _ < ((Real.exp 1) ^ 42) ^ 3 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
      _ = (Real.exp 1) ^ 126 := by rw [← pow_mul]
  have hlog := Real.log_lt_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow, Real.log_exp, mul_one] at hlog
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have h126 : ((126 : ℕ) : ℝ) = 126 := by norm_num
  rw [h5, h126] at hlog
  exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 5)).mpr hlog

private lemma rpow_8e10_180_lt : (8 * (10 : ℝ) ^ 10) ^ (1 / 180 : ℝ) < 115 / 100 := by
  have h1 : (351 / 100 : ℝ) < (115 / 100 : ℝ) ^ 9 := by norm_num
  have h2 : (532 : ℝ) < (115 / 100 : ℝ) ^ 45 := by
    calc (532 : ℝ) < (351 / 100 : ℝ) ^ 5 := by norm_num
      _ < ((115 / 100 : ℝ) ^ 9) ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      _ = (115 / 100 : ℝ) ^ 45 := by rw [← pow_mul]
  have h3 : (8 * (10 : ℝ) ^ 10 : ℝ) < (115 / 100 : ℝ) ^ 180 := by
    calc (8 * (10 : ℝ) ^ 10 : ℝ) < (532 : ℝ) ^ 4 := by norm_num
      _ < ((115 / 100 : ℝ) ^ 45) ^ 4 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
      _ = (115 / 100 : ℝ) ^ 180 := by rw [← pow_mul]
  have hrp := Real.rpow_lt_rpow (by positivity) h3 (by norm_num : (0 : ℝ) < 1 / 180)
  rw [← Real.rpow_natCast (115 / 100 : ℝ) 180, ← Real.rpow_mul (by norm_num),
    show ((180 : ℕ) : ℝ) * (1 / 180 : ℝ) = 1 by norm_num, Real.rpow_one] at hrp
  exact hrp

private lemma rpow_8e10_two_fifths_gt : (22000 : ℝ) < (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ) := by
  have h : (22000 : ℝ) ^ 5 < (8 * (10 : ℝ) ^ 10 : ℝ) ^ 2 := by norm_num
  have hrp := Real.rpow_lt_rpow (by positivity) h (by norm_num : (0 : ℝ) < 1 / 5)
  rw [← Real.rpow_natCast (22000 : ℝ) 5, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast (8 * (10 : ℝ) ^ 10) 2, ← Real.rpow_mul (by positivity),
    show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
    show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num] at hrp
  exact hrp

private lemma sqrt_8e10_gt : (282842 : ℝ) < Real.sqrt (8 * (10 : ℝ) ^ 10) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 282842)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma log_8_gt_2 : (2 : ℝ) < Real.log 8 := by
  rw [← Real.log_exp 2]
  refine Real.log_lt_log (Real.exp_pos 2) ?_
  have he : Real.exp 1 < 28 / 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]; nlinarith [Real.exp_pos 1]

private lemma exp_nine_le_8e10 : Real.exp 9 ≤ 8 * (10 : ℝ) ^ 10 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h9]
  have hpow : (Real.exp 1) ^ 9 < (3 : ℝ) ^ 9 := pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  linarith [show (3 : ℝ) ^ 9 ≤ 8 * (10 : ℝ) ^ 10 by norm_num]

/- ### 4. Case 1 contradiction (L(49/50, chi1) ≥ 0, n1 > 10^10) -/

lemma case1_contradiction {χ1 : ℕ → ℤ} {n1 : ℕ} (hn1 : 10 ^ 10 < n1)
    (ha1_nn : ∀ m, 0 ≤ convOne χ1 m) (ha1_2pow : ∀ e, convOne χ1 (2 ^ e) = 1)
    (hL1_up : Lχ χ1 1 ≤ (405 / 100 : ℝ) * Real.log (8 * (n1 : ℝ)) / Real.sqrt (8 * (n1 : ℝ)))
    (hL1_ge0 : 0 ≤ Lχ χ1 (49 / 50 : ℝ))
    (hZ_le1 : Ztilde (49 / 50 : ℝ) ≤ 1)
    (hmaster : ∀ Y : ℝ, 4 * (2 * (n1 : ℝ)) ≤ Y →
      |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (convOne χ1 m : ℝ) * (m : ℝ) ^ (-(49 / 50 : ℝ))) -
        (Y ^ (1 - (49 / 50 : ℝ)) / (1 - (49 / 50 : ℝ)) * Lχ χ1 1 +
          (Ztilde (49 / 50 : ℝ) - 1 / (1 - (49 / 50 : ℝ))) * Lχ χ1 (49 / 50 : ℝ))| ≤
        Real.sqrt (2 * (n1 : ℝ)) * Y ^ ((1 / 2 : ℝ) - (49 / 50 : ℝ)) * (4 * Real.log Y + 8)) :
    False := by
  set D1 : ℝ := 8 * (n1 : ℝ)
  have hD1_ge : 8 * (10 : ℝ) ^ 10 ≤ D1 := by
    dsimp [D1]; have : ((10 ^ 10 : ℕ) : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast le_of_lt hn1
    push_cast at this; linarith
  have hD1_pos : 0 < D1 := by linarith
  have hD1_ge1 : 1 ≤ D1 := by linarith
  set X1 : ℝ := D1 ^ 3
  have hX1_ge : 4 * (2 * (n1 : ℝ)) ≤ X1 := by
    have h42 : 4 * (2 * (n1 : ℝ)) = D1 := by dsimp [D1]; ring
    rw [h42]; dsimp [X1]; nlinarith [sq_nonneg D1]
  have hX1_ge256 : 256 ≤ X1 := by dsimp [X1]; nlinarith
  have hLHS := sum_seq_ge_199 ha1_nn ha1_2pow hX1_ge256 (by norm_num : (49 / 50 : ℝ) ≤ 1)
  have hm := hmaster X1 hX1_ge
  have hm_up := (abs_le.mp hm).2
  have hZ_neg : (Ztilde (49 / 50 : ℝ) - 1 / (1 - (49 / 50 : ℝ))) * Lχ χ1 (49 / 50 : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hL1_ge0
  have hlogD1_le : Real.log D1 ≤ 10 * D1 ^ (1 / 10 : ℝ) := by
    have h1 : Real.log (D1 ^ (1 / 10 : ℝ)) ≤ D1 ^ (1 / 10 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hD1_pos _)
    rw [Real.log_rpow hD1_pos] at h1; linarith
  -- Bound Err1 < 1 / 100
  have hErr1 : Real.sqrt (2 * (n1 : ℝ)) * X1 ^ ((1 / 2 : ℝ) - (49 / 50 : ℝ)) * (4 * Real.log X1 + 8) < 1 / 100 := by
    have hlogX : 4 * Real.log X1 + 8 ≤ 200 * D1 ^ (1 / 10 : ℝ) := by
      have h1 : Real.log X1 = 3 * Real.log D1 := by dsimp [X1]; rw [Real.log_pow]; norm_num
      have h2 : (1 : ℝ) ≤ D1 ^ (1 / 10 : ℝ) := Real.one_le_rpow hD1_ge1 (by norm_num)
      linarith
    have hsM : Real.sqrt (2 * (n1 : ℝ)) = D1 ^ (1 / 2 : ℝ) / 2 := by
      have : 2 * (n1 : ℝ) = D1 / 4 := by dsimp [D1]; ring
      rw [this, Real.sqrt_div (le_of_lt hD1_pos), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow]
    have hXpow : X1 ^ ((1 / 2 : ℝ) - (49 / 50 : ℝ)) = D1 ^ (-(36 / 25 : ℝ)) := by
      dsimp [X1]; rw [← Real.rpow_natCast D1 3, ← Real.rpow_mul (le_of_lt hD1_pos)]; congr 1; norm_num
    have hprod : (D1 ^ (1 / 2 : ℝ) / 2) * D1 ^ (-(36 / 25 : ℝ)) * (200 * D1 ^ (1 / 10 : ℝ)) =
        100 * D1 ^ (-(21 / 25 : ℝ)) := by
      have : D1 ^ (1 / 2 : ℝ) * D1 ^ (-(36 / 25 : ℝ)) * D1 ^ (1 / 10 : ℝ) = D1 ^ (-(21 / 25 : ℝ)) := by
        rw [← Real.rpow_add hD1_pos, ← Real.rpow_add hD1_pos]; congr 1; norm_num
      linarith
    have hD_small : D1 ^ (-(21 / 25 : ℝ)) ≤ 1 / 10 ^ 5 := by
      have h1 : (10 ^ 5 : ℝ) ≤ D1 ^ (21 / 25 : ℝ) := by
        have h10 : (10 ^ 10 : ℝ) ≤ D1 := by linarith
        calc (10 ^ 5 : ℝ) = (10 ^ 10 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast 10 10, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ D1 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
          _ ≤ D1 ^ (21 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by norm_num)
      rw [Real.rpow_neg (le_of_lt hD1_pos), one_div]
      exact inv_anti₀ (by positivity) h1
    have hle1 : Real.sqrt (2 * (n1 : ℝ)) * X1 ^ ((1 / 2 : ℝ) - (49 / 50 : ℝ)) * (4 * Real.log X1 + 8) ≤
        (D1 ^ (1 / 2 : ℝ) / 2) * D1 ^ (-(36 / 25 : ℝ)) * (200 * D1 ^ (1 / 10 : ℝ)) := by
      rw [hsM, hXpow]
      exact mul_le_mul_of_nonneg_left hlogX (by positivity)
    linarith [show 100 * (1 / (10 : ℝ) ^ 5) < 1 / 100 by norm_num]
  -- Bound Main1 < 198 / 100
  have hMain1 : X1 ^ (1 - (49 / 50 : ℝ)) / (1 - (49 / 50 : ℝ)) * Lχ χ1 1 < 198 / 100 := by
    have h1 : X1 ^ (1 - (49 / 50 : ℝ)) / (1 - (49 / 50 : ℝ)) * Lχ χ1 1 ≤
        50 * D1 ^ (3 / 50 : ℝ) * ((405 / 100 : ℝ) * Real.log D1 / Real.sqrt D1) := by
      have hX_eq : X1 ^ (1 - (49 / 50 : ℝ)) / (1 - (49 / 50 : ℝ)) = 50 * D1 ^ (3 / 50 : ℝ) := by
        dsimp [X1]; rw [← Real.rpow_natCast D1 3, ← Real.rpow_mul (le_of_lt hD1_pos)]
        have : (3 : ℕ) * (1 - (49 / 50 : ℝ)) = (3 / 50 : ℝ) := by norm_num
        rw [this]; ring
      rw [hX_eq]; exact mul_le_mul_of_nonneg_left hL1_up (by positivity)
    have h2 : 50 * D1 ^ (3 / 50 : ℝ) * ((405 / 100 : ℝ) * Real.log D1 / Real.sqrt D1) ≤
        2025 * D1 ^ (-(17 / 50 : ℝ)) := by
      have hs : Real.sqrt D1 = D1 ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow D1
      rw [hs]
      have hmul_log : 50 * D1 ^ (3 / 50 : ℝ) * ((405 / 100 : ℝ) * Real.log D1 / D1 ^ (1 / 2 : ℝ)) ≤
          50 * D1 ^ (3 / 50 : ℝ) * ((405 / 100 : ℝ) * (10 * D1 ^ (1 / 10 : ℝ)) / D1 ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogD1_le (by norm_num)) (by positivity)) (by positivity)
      have heq : 50 * D1 ^ (3 / 50 : ℝ) * ((405 / 100 : ℝ) * (10 * D1 ^ (1 / 10 : ℝ)) / D1 ^ (1 / 2 : ℝ)) =
          2025 * D1 ^ (-(17 / 50 : ℝ)) := by
        have hpow : D1 ^ (3 / 50 : ℝ) * D1 ^ (1 / 10 : ℝ) / D1 ^ (1 / 2 : ℝ) = D1 ^ (-(17 / 50 : ℝ)) := by
          rw [← Real.rpow_add hD1_pos, ← Real.rpow_sub hD1_pos]; congr 1; norm_num
        have : 50 * D1 ^ (3 / 50 : ℝ) * ((405 / 100 : ℝ) * (10 * D1 ^ (1 / 10 : ℝ)) / D1 ^ (1 / 2 : ℝ)) =
            2025 * (D1 ^ (3 / 50 : ℝ) * D1 ^ (1 / 10 : ℝ) / D1 ^ (1 / 2 : ℝ)) := by ring
        rw [this, hpow]
      linarith
    have hD_inv : D1 ^ (-(17 / 50 : ℝ)) ≤ 1 / 2000 := by
      have h2000 : (2000 : ℝ) ≤ D1 ^ (17 / 50 : ℝ) := by
        calc (2000 : ℝ) = ((2000 : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_natCast 2000 3, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ D1 ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith [show (2000 : ℝ) ^ 3 ≤ 8 * 10 ^ 10 by norm_num]) (by norm_num)
          _ ≤ D1 ^ (17 / 50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by norm_num)
      rw [Real.rpow_neg (le_of_lt hD1_pos), one_div]
      exact inv_anti₀ (by norm_num) h2000
    linarith [show (2025 : ℝ) * (1 / 2000) < 198 / 100 by norm_num]
  linarith

/- ### 5. Case 2 contradiction (10^10 < n1 < n2, β ∈ (49/50, 1), L(β, chi1) = 0) -/

private lemma sum_c_split_W {χ1 χ2 : ℕ → ℤ} {X_nat W_nat : ℕ} (hW : 1 ≤ W_nat) (hWX : W_nat ≤ X_nat) (β : ℝ) :
    ∑ m ∈ Finset.Icc 1 X_nat, (cSeq χ1 χ2 m : ℝ) * (m : ℝ) ^ (-β) =
      (∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
        ∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β)) +
      (∑ k ∈ Finset.Icc 1 (X_nat / W_nat), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) *
        ∑ d ∈ Finset.Icc (W_nat + 1) (X_nat / k), (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β)) := by
  let Pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 X_nat ×ˢ Finset.Icc 1 X_nat).filter (fun p => p.1 * p.2 ≤ X_nat)
  have h1 : ∑ m ∈ Finset.Icc 1 X_nat, (cSeq χ1 χ2 m : ℝ) * (m : ℝ) ^ (-β) =
      ∑ p ∈ Pairs, ((convOne χ1 p.1 : ℝ) * (p.1 : ℝ) ^ (-β)) * ((b2Seq χ1 χ2 p.2 : ℝ) * (p.2 : ℝ) ^ (-β)) := by
    let S : Finset (ℕ × ℕ) := (Finset.Icc 1 X_nat).biUnion fun m => m.divisors.image fun k => (k, m / k)
    have hS_eq : S = Pairs := by
      ext ⟨k, d⟩
      simp only [S, Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨m, ⟨hm1, hmX⟩, k1, ⟨hdvd, _⟩, heq⟩
        have : k1 = k := (Prod.mk.inj heq).1; have : m / k1 = d := (Prod.mk.inj heq).2; subst k1; subst d
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hmul : k * (m / k) = m := Nat.mul_div_cancel' hdvd
        have hd_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hk_pos
        exact ⟨⟨⟨hk_pos, by nlinarith⟩, ⟨hd_pos, by nlinarith⟩⟩, by nlinarith⟩
      · rintro ⟨⟨⟨hk1, _⟩, ⟨hd1, _⟩⟩, hkd⟩
        refine ⟨k * d, ⟨by nlinarith, hkd⟩, k, ⟨dvd_mul_right k d, by positivity⟩, ?_⟩
        ext <;> [rfl; exact Nat.mul_div_cancel_left d (by omega)]
    rw [← hS_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      unfold cSeq dirConv; push_cast; rw [Finset.sum_mul, Finset.sum_image (fun _ _ _ _ h => by injection h)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdvd : k ∣ m := (Nat.mem_divisors.mp hk).1
      have hmul : (m : ℝ) = (k : ℝ) * ((m / k : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hmul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg _)]; ring
    · intro m1 _ m2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro ⟨k, d⟩ h1' h2'
      obtain ⟨k1, hk1, heq1⟩ := Finset.mem_image.mp h1'
      obtain ⟨k2, hk2, heq2⟩ := Finset.mem_image.mp h2'
      have h1m : k * d = m1 := by
        rw [← (Prod.mk.inj heq1).1, ← (Prod.mk.inj heq1).2]
        exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hk1).1
      have h2m : k * d = m2 := by
        rw [← (Prod.mk.inj heq2).1, ← (Prod.mk.inj heq2).2]
        exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hk2).1
      exact hne (h1m.symm.trans h2m)
  rw [h1]
  let P1 : Finset (ℕ × ℕ) := Pairs.filter (fun p => p.2 ≤ W_nat)
  let P2 : Finset (ℕ × ℕ) := Pairs.filter (fun p => W_nat < p.2)
  have hpart : Pairs = P1 ∪ P2 := by
    ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; by_cases h : p.2 ≤ W_nat; exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint P1 P2 := by rw [Finset.disjoint_filter]; intro p _ h1' h2'; omega
  rw [hpart, Finset.sum_union hdisj]
  have hP1 : ∑ p ∈ P1, ((convOne χ1 p.1 : ℝ) * (p.1 : ℝ) ^ (-β)) * ((b2Seq χ1 χ2 p.2 : ℝ) * (p.2 : ℝ) ^ (-β)) =
      ∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
        ∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) := by
    have hP1_eq : P1 = (Finset.Icc 1 W_nat).biUnion fun d => (Finset.Icc 1 (X_nat / d)).image fun k => (k, d) := by
      ext ⟨k, d⟩
      simp only [P1, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨hk1, _⟩, ⟨hd1, _⟩⟩, hkd⟩, hdW⟩
        exact ⟨d, ⟨hd1, hdW⟩, k, ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr hkd⟩, rfl⟩
      · rintro ⟨d1, ⟨hd1, hdW⟩, k1, ⟨hk1, hkX⟩, heq⟩
        have : k1 = k := (Prod.mk.inj heq).1; have : d1 = d := (Prod.mk.inj heq).2; subst k1; subst d1
        have hkd : k * d ≤ X_nat := (Nat.le_div_iff_mul_le (by omega)).mp hkX
        exact ⟨⟨⟨⟨hk1, by nlinarith⟩, ⟨hd1, by omega⟩⟩, hkd⟩, hdW⟩
    rw [hP1_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · intro d1 _ d2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1' h2'; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, h2''⟩ := Finset.mem_image.mp h2'
      exact hne (Prod.mk.inj h2'').2.symm
  have hP2 : ∑ p ∈ P2, ((convOne χ1 p.1 : ℝ) * (p.1 : ℝ) ^ (-β)) * ((b2Seq χ1 χ2 p.2 : ℝ) * (p.2 : ℝ) ^ (-β)) =
      ∑ k ∈ Finset.Icc 1 (X_nat / W_nat), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) *
        ∑ d ∈ Finset.Icc (W_nat + 1) (X_nat / k), (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) := by
    have hP2_eq : P2 = (Finset.Icc 1 (X_nat / W_nat)).biUnion fun k =>
        (Finset.Icc (W_nat + 1) (X_nat / k)).image fun d => (k, d) := by
      ext ⟨k, d⟩
      simp only [P2, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨⟨hk1, _⟩, ⟨hd1, _⟩⟩, hkd⟩, hdW⟩
        have hkW : k ≤ X_nat / W_nat := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        have hdK : d ≤ X_nat / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hkd)
        exact ⟨k, ⟨hk1, hkW⟩, d, ⟨by omega, hdK⟩, rfl⟩
      · rintro ⟨k1, ⟨hk1, _⟩, d1, ⟨hdW, hdK⟩, heq⟩
        have : k1 = k := (Prod.mk.inj heq).1; have : d1 = d := (Prod.mk.inj heq).2; subst k1; subst d1
        have hkd : k * d ≤ X_nat := by have := (Nat.le_div_iff_mul_le (by omega)).mp hdK; linarith
        exact ⟨⟨⟨⟨hk1, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hkd⟩, by omega⟩
    rw [hP2_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.mul_sum]
    · intro k1 _ k2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p h1' h2'; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, h2''⟩ := Finset.mem_image.mp h2'
      exact hne (Prod.mk.inj h2'').1.symm
  rw [hP1, hP2]

private lemma case2_EB_EC2_lt {D1 D2 M1 K2 X W β : ℝ}
    (hD1_ge : 8 * (10 : ℝ) ^ 10 ≤ D1) (hD1_le_D2 : D1 ≤ D2)
    (hM1_eq : M1 = D1 / 4) (hK2_eq : K2 = (5 / 16 : ℝ) * D1 ^ (1 / 2 : ℝ) * D2)
    (hX_eq : X = (D1 * D2) ^ 5) (hW_eq : W = (D1 * D2) ^ 3)
    (hβ_lo : (49 / 50 : ℝ) < β) :
    Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) * (2 * Real.sqrt W * (Real.log W + 1)) +
    5 * K2 * Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) < 1 / 100 := by
  set P : ℝ := D1 * D2
  have hD1_pos : 0 < D1 := by linarith
  have hD2_pos : 0 < D2 := by linarith
  have hP_pos : 0 < P := mul_pos hD1_pos hD2_pos
  have hP_ge : (8 * (10 : ℝ) ^ 10) ^ 2 ≤ P := by dsimp [P]; nlinarith
  have hP_ge1 : 1 ≤ P := by nlinarith
  have hP_ge_10_20 : (10 : ℝ) ^ 20 ≤ P := by nlinarith
  have hX_ge1 : 1 ≤ X := by rw [hX_eq]; exact one_le_pow₀ hP_ge1
  have hlogP_le : Real.log P ≤ 10 * P ^ (1 / 10 : ℝ) := by
    have h1 : Real.log (P ^ (1 / 10 : ℝ)) ≤ P ^ (1 / 10 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hP_pos _)
    rw [Real.log_rpow hP_pos] at h1; linarith
  have hX_pow : X ^ ((1 / 2 : ℝ) - β) ≤ P ^ (-(12 / 5 : ℝ)) := by
    rw [hX_eq, ← Real.rpow_natCast P 5, ← Real.rpow_mul (le_of_lt hP_pos)]
    exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by push_cast; linarith)
  have hlogX_le : 4 * Real.log X + 8 ≤ 208 * P ^ (1 / 10 : ℝ) := by
    have : Real.log X = 5 * Real.log P := by rw [hX_eq, Real.log_pow]; norm_num
    have h1 : (1 : ℝ) ≤ P ^ (1 / 10 : ℝ) := Real.one_le_rpow hP_ge1 (by norm_num)
    linarith
  have hlogW_le : Real.log W + 1 ≤ 31 * P ^ (1 / 10 : ℝ) := by
    have : Real.log W = 3 * Real.log P := by rw [hW_eq, Real.log_pow]; norm_num
    have h1 : (1 : ℝ) ≤ P ^ (1 / 10 : ℝ) := Real.one_le_rpow hP_ge1 (by norm_num)
    linarith
  have hM1_nn : 0 ≤ M1 := by linarith
  have hsM1 : Real.sqrt M1 ≤ P ^ (1 / 4 : ℝ) := by
    have hM1_sq : M1 ^ 2 ≤ P := by rw [hM1_eq]; dsimp [P]; nlinarith
    have hM1_le : M1 ≤ P ^ (1 / 2 : ℝ) := by
      calc M1 = Real.sqrt (M1 ^ 2) := (Real.sqrt_sq hM1_nn).symm
        _ ≤ Real.sqrt P := Real.sqrt_le_sqrt hM1_sq
        _ = P ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow P
    calc Real.sqrt M1 = M1 ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow M1
      _ ≤ (P ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hM1_nn hM1_le (by norm_num)
      _ = P ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (le_of_lt hP_pos)]; norm_num
  have hsW : Real.sqrt W = P ^ (3 / 2 : ℝ) := by
    rw [hW_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast P 3, ← Real.rpow_mul (le_of_lt hP_pos)]; congr 1; norm_num
  have hW_ge1 : 1 ≤ W := by rw [hW_eq]; exact one_le_pow₀ hP_ge1
  have hlogX_nn : 0 ≤ 4 * Real.log X + 8 := by have := Real.log_nonneg hX_ge1; linarith
  have hlogW_nn : 0 ≤ Real.log W + 1 := by have := Real.log_nonneg hW_ge1; linarith
  have hEB : Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) * (2 * Real.sqrt W * (Real.log W + 1)) ≤
      12896 * P ^ (-(9 / 20 : ℝ)) := by
    have h1 : Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) ≤ P ^ (1 / 4 : ℝ) * P ^ (-(12 / 5 : ℝ)) :=
      mul_le_mul hsM1 hX_pow (by positivity) (by positivity)
    have h2 : (4 * Real.log X + 8) * (2 * Real.sqrt W * (Real.log W + 1)) ≤
        (208 * P ^ (1 / 10 : ℝ)) * (2 * P ^ (3 / 2 : ℝ) * (31 * P ^ (1 / 10 : ℝ))) := by
      rw [hsW]
      exact mul_le_mul hlogX_le (mul_le_mul_of_nonneg_left hlogW_le (by positivity))
        (by positivity) (by positivity)
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    have heq : (P ^ (1 / 4 : ℝ) * P ^ (-(12 / 5 : ℝ))) *
        ((208 * P ^ (1 / 10 : ℝ)) * (2 * P ^ (3 / 2 : ℝ) * (31 * P ^ (1 / 10 : ℝ)))) =
        12896 * P ^ (-(9 / 20 : ℝ)) := by
      have hp : P ^ (1 / 4 : ℝ) * P ^ (-(12 / 5 : ℝ)) * P ^ (1 / 10 : ℝ) * P ^ (3 / 2 : ℝ) * P ^ (1 / 10 : ℝ) =
          P ^ (-(9 / 20 : ℝ)) := by
        rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]
        congr 1; norm_num
      linarith
    linarith
  have hK2_nn : 0 ≤ K2 := by rw [hK2_eq]; positivity
  have hEC2 : 5 * K2 * Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) ≤
      208 * P ^ (-(13 / 10 : ℝ)) := by
    have hK2M1 : 5 * K2 * Real.sqrt M1 ≤ P := by
      rw [hK2_eq]
      have hsM : Real.sqrt M1 = D1 ^ (1 / 2 : ℝ) / 2 := by
        rw [hM1_eq, Real.sqrt_div (le_of_lt hD1_pos), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hsM]
      have hD1s : D1 ^ (1 / 2 : ℝ) * D1 ^ (1 / 2 : ℝ) = D1 := by
        rw [← Real.rpow_add hD1_pos]; norm_num
      have : 5 * ((5 / 16 : ℝ) * D1 ^ (1 / 2 : ℝ) * D2) * (D1 ^ (1 / 2 : ℝ) / 2) = (25 / 32 : ℝ) * P := by
        dsimp [P]; linear_combination (25 / 32 : ℝ) * D2 * hD1s
      linarith
    have h1 : 5 * K2 * Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) ≤ P * P ^ (-(12 / 5 : ℝ)) :=
      mul_le_mul hK2M1 hX_pow (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hlogX_le hlogX_nn (by positivity)
    have heq : P * P ^ (-(12 / 5 : ℝ)) * (208 * P ^ (1 / 10 : ℝ)) = 208 * P ^ (-(13 / 10 : ℝ)) := by
      have hp : P * P ^ (-(12 / 5 : ℝ)) * P ^ (1 / 10 : ℝ) = P ^ (-(13 / 10 : ℝ)) := by
        calc P * P ^ (-(12 / 5 : ℝ)) * P ^ (1 / 10 : ℝ)
            = P ^ (1 : ℝ) * P ^ (-(12 / 5 : ℝ)) * P ^ (1 / 10 : ℝ) := by rw [Real.rpow_one]
          _ = P ^ (-(13 / 10 : ℝ)) := by rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; congr 1; norm_num
      linarith
    linarith
  have hP_m920 : P ^ (-(9 / 20 : ℝ)) ≤ 1 / 10 ^ 9 := by
    have h1 : (10 ^ 9 : ℝ) ≤ P ^ (9 / 20 : ℝ) := by
      calc (10 ^ 9 : ℝ) = ((10 : ℝ) ^ 20) ^ (9 / 20 : ℝ) := by
            rw [← Real.rpow_natCast 10 20, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ P ^ (9 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hP_ge_10_20 (by norm_num)
    rw [Real.rpow_neg (le_of_lt hP_pos), one_div]
    exact inv_anti₀ (by positivity) h1
  have hP_m13 : P ^ (-(13 / 10 : ℝ)) ≤ P ^ (-(9 / 20 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  linarith [show (12896 : ℝ) * (1 / 10 ^ 9) + 208 * (1 / 10 ^ 9) < 1 / 100 by norm_num]

private lemma case2a_bounds {D1 D2 X K2 W L1 L2 L12 β : ℝ}
    (hD1_ge : 8 * (10 : ℝ) ^ 10 ≤ D1) (hD1_le_D2 : D1 ≤ D2)
    (hX_eq : X = (D1 * D2) ^ 5)
    (hK2_div_W : 10 * K2 / Real.sqrt W = (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)))
    (hL1_pos : 0 < L1) (hL2_pos : 0 < L2)
    (hL1_up : L1 ≤ (405 / 100 : ℝ) * Real.log D1 / Real.sqrt D1)
    (hL2_up : L2 ≤ (405 / 100 : ℝ) * Real.log D2 / Real.sqrt D2)
    (hL12_clean : |L12| ≤ (1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1)
    (hβ_lo : (49 / 50 : ℝ) < β) (hβ_hi : β < 1) (hsplit : (1 / 2000 : ℝ) ≤ 1 - β) :
    10 * K2 / Real.sqrt W * (X ^ (1 - β) * (L1 / (1 - β))) < 1 / 100 ∧
    X ^ (1 - β) * (L1 / (1 - β)) * (L2 * |L12|) < 197 / 100 := by
  set P : ℝ := D1 * D2
  have hD2_ge : 8 * (10 : ℝ) ^ 10 ≤ D2 := le_trans hD1_ge hD1_le_D2
  have hD1_pos : 0 < D1 := by linarith
  have hD2_pos : 0 < D2 := by linarith
  have hD1_ge1 : 1 ≤ D1 := by linarith
  have hD2_ge1 : 1 ≤ D2 := by linarith
  have hP_pos : 0 < P := mul_pos hD1_pos hD2_pos
  have hP_ge1 : 1 ≤ P := by dsimp [P]; nlinarith
  have hd_pos : 0 < 1 - β := sub_pos.mpr hβ_hi
  have hX_pos : 0 < X := by rw [hX_eq]; positivity
  have hlogD1_le : Real.log D1 ≤ 10 * D1 ^ (1 / 10 : ℝ) := by
    have h1 : Real.log (D1 ^ (1 / 10 : ℝ)) ≤ D1 ^ (1 / 10 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hD1_pos _)
    rw [Real.log_rpow hD1_pos] at h1; linarith
  have hRatio : L1 / (1 - β) ≤ 2000 * ((405 / 100 : ℝ) * Real.log D1 / Real.sqrt D1) := by
    have h1 : L1 / (1 - β) ≤ L1 / (1 / 2000 : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hL1_pos) (by norm_num) hsplit
    linarith [mul_le_mul_of_nonneg_left hL1_up (by norm_num : (0 : ℝ) ≤ 2000)]
  have hX_pow : X ^ (1 - β) ≤ P ^ (1 / 10 : ℝ) := by
    rw [hX_eq, ← Real.rpow_natCast P 5, ← Real.rpow_mul (le_of_lt hP_pos)]
    exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by push_cast; linarith)
  have hP10 : P ^ (1 / 10 : ℝ) = D1 ^ (1 / 10 : ℝ) * D2 ^ (1 / 10 : ℝ) :=
    Real.mul_rpow (le_of_lt hD1_pos) (le_of_lt hD2_pos)
  constructor
  · -- EA_2a < 1 / 100
    rw [hK2_div_W]
    have hR_le : L1 / (1 - β) ≤ 81000 * D1 ^ (-(2 / 5 : ℝ)) := by
      have h1 : 2000 * ((405 / 100 : ℝ) * Real.log D1 / Real.sqrt D1) ≤
          2000 * ((405 / 100 : ℝ) * (10 * D1 ^ (1 / 10 : ℝ)) / D1 ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlogD1_le (by norm_num)) (by positivity)) (by norm_num)
      have h2 : 2000 * ((405 / 100 : ℝ) * (10 * D1 ^ (1 / 10 : ℝ)) / D1 ^ (1 / 2 : ℝ)) =
          81000 * D1 ^ (-(2 / 5 : ℝ)) := by
        have hp : D1 ^ (1 / 10 : ℝ) / D1 ^ (1 / 2 : ℝ) = D1 ^ (-(2 / 5 : ℝ)) := by
          rw [← Real.rpow_sub hD1_pos]; congr 1; norm_num
        calc 2000 * ((405 / 100 : ℝ) * (10 * D1 ^ (1 / 10 : ℝ)) / D1 ^ (1 / 2 : ℝ))
            = 81000 * (D1 ^ (1 / 10 : ℝ) / D1 ^ (1 / 2 : ℝ)) := by ring
          _ = 81000 * D1 ^ (-(2 / 5 : ℝ)) := by rw [hp]
      linarith
    have hmul1 : X ^ (1 - β) * (L1 / (1 - β)) ≤ P ^ (1 / 10 : ℝ) * (81000 * D1 ^ (-(2 / 5 : ℝ))) :=
      mul_le_mul hX_pow hR_le (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1
      (show 0 ≤ (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) by positivity)
    rw [hP10] at hmul2
    have heq : (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) *
        (D1 ^ (1 / 10 : ℝ) * D2 ^ (1 / 10 : ℝ) * (81000 * D1 ^ (-(2 / 5 : ℝ)))) =
        253125 * D1 ^ (-(13 / 10 : ℝ)) * D2 ^ (-(2 / 5 : ℝ)) := by
      have h1 : D1 ^ (-1 : ℝ) * D1 ^ (1 / 10 : ℝ) * D1 ^ (-(2 / 5 : ℝ)) = D1 ^ (-(13 / 10 : ℝ)) := by
        rw [← Real.rpow_add hD1_pos, ← Real.rpow_add hD1_pos]; congr 1; norm_num
      have h2 : D2 ^ (-(1 / 2 : ℝ)) * D2 ^ (1 / 10 : ℝ) = D2 ^ (-(2 / 5 : ℝ)) := by
        rw [← Real.rpow_add hD2_pos]; congr 1; norm_num
      calc (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) *
            (D1 ^ (1 / 10 : ℝ) * D2 ^ (1 / 10 : ℝ) * (81000 * D1 ^ (-(2 / 5 : ℝ))))
          = 253125 * (D1 ^ (-1 : ℝ) * D1 ^ (1 / 10 : ℝ) * D1 ^ (-(2 / 5 : ℝ))) *
            (D2 ^ (-(1 / 2 : ℝ)) * D2 ^ (1 / 10 : ℝ)) := by ring
        _ = 253125 * D1 ^ (-(13 / 10 : ℝ)) * D2 ^ (-(2 / 5 : ℝ)) := by rw [h1, h2]
    have hD1_le : D1 ^ (-(13 / 10 : ℝ)) ≤ 1 / (8 * (10 : ℝ) ^ 10) := by
      calc D1 ^ (-(13 / 10 : ℝ)) ≤ D1 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by norm_num)
        _ = 1 / D1 := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / (8 * (10 : ℝ) ^ 10) := one_div_le_one_div_of_le (by positivity) hD1_ge
    have hD2_le : D2 ^ (-(2 / 5 : ℝ)) ≤ 1 := by
      conv_rhs => rw [← Real.rpow_zero D2]
      exact Real.rpow_le_rpow_of_exponent_le hD2_ge1 (by norm_num)
    have hprod_le : 253125 * D1 ^ (-(13 / 10 : ℝ)) * D2 ^ (-(2 / 5 : ℝ)) ≤ 253125 * (1 / (8 * (10 : ℝ) ^ 10)) := by
      have h1 : 253125 * D1 ^ (-(13 / 10 : ℝ)) * D2 ^ (-(2 / 5 : ℝ)) ≤ 253125 * D1 ^ (-(13 / 10 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hD2_le (by positivity)
      linarith
    linarith [show (253125 : ℝ) * (1 / (8 * (10 : ℝ) ^ 10)) < 1 / 100 by norm_num]
  · -- Main_2a < 197 / 100
    have hL2_prod : L2 * |L12| ≤
        ((405 / 100 : ℝ) * Real.log D2 / Real.sqrt D2) * ((1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1) :=
      mul_le_mul hL2_up hL12_clean (abs_nonneg _) (by
        have : 0 ≤ Real.log D2 := Real.log_nonneg hD2_ge1; positivity)
    have hmul1 : X ^ (1 - β) * (L1 / (1 - β)) * (L2 * |L12|) ≤
        P ^ (1 / 10 : ℝ) * (2000 * ((405 / 100 : ℝ) * Real.log D1 / Real.sqrt D1)) *
          (((405 / 100 : ℝ) * Real.log D2 / Real.sqrt D2) * ((1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1)) :=
      mul_le_mul (mul_le_mul hX_pow hRatio (by positivity) (by positivity)) hL2_prod (by positivity) (by
        have : 0 ≤ Real.log D1 := Real.log_nonneg hD1_ge1; positivity)
    have hrew : P ^ (1 / 10 : ℝ) * (2000 * ((405 / 100 : ℝ) * Real.log D1 / Real.sqrt D1)) *
          (((405 / 100 : ℝ) * Real.log D2 / Real.sqrt D2) * ((1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1)) =
        32805 * ((1 / 2 : ℝ) * ((Real.log D1) ^ 2 / D1 ^ (2 / 5 : ℝ)) * (Real.log D2 / D2 ^ (2 / 5 : ℝ)) +
          (1 / 2 : ℝ) * (Real.log D1 / D1 ^ (2 / 5 : ℝ)) * ((Real.log D2) ^ 2 / D2 ^ (2 / 5 : ℝ)) +
          (Real.log D1 / D1 ^ (2 / 5 : ℝ)) * (Real.log D2 / D2 ^ (2 / 5 : ℝ))) := by
      rw [hP10, Real.sqrt_eq_rpow D1, Real.sqrt_eq_rpow D2]
      have h1 : D1 ^ (1 / 10 : ℝ) / D1 ^ (1 / 2 : ℝ) = 1 / D1 ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_sub hD1_pos, show (1 / 10 : ℝ) - 1 / 2 = -(2 / 5 : ℝ) by norm_num,
          Real.rpow_neg (le_of_lt hD1_pos), one_div]
      have h2 : D2 ^ (1 / 10 : ℝ) / D2 ^ (1 / 2 : ℝ) = 1 / D2 ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_sub hD2_pos, show (1 / 10 : ℝ) - 1 / 2 = -(2 / 5 : ℝ) by norm_num,
          Real.rpow_neg (le_of_lt hD2_pos), one_div]
      have hlhs : D1 ^ (1 / 10 : ℝ) * D2 ^ (1 / 10 : ℝ) * (2000 * ((405 / 100 : ℝ) * Real.log D1 / D1 ^ (1 / 2 : ℝ))) *
          ((405 / 100 : ℝ) * Real.log D2 / D2 ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1)) =
          32805 * (D1 ^ (1 / 10 : ℝ) / D1 ^ (1 / 2 : ℝ)) * (D2 ^ (1 / 10 : ℝ) / D2 ^ (1 / 2 : ℝ)) *
            Real.log D1 * Real.log D2 * ((1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1) := by ring
      rw [hlhs, h1, h2]; ring
    have hanti1 := log_pow_div_rpow_antitone (k := 1) (p := 2 / 5) (x0 := 8 * (10 : ℝ) ^ 10)
      (by norm_num) (by norm_num) (le_trans (Real.exp_le_exp.mpr (by norm_num : ((1 : ℕ) : ℝ) / (2 / 5 : ℝ) ≤ 9)) exp_nine_le_8e10)
    have hanti2 := log_pow_div_rpow_antitone (k := 2) (p := 2 / 5) (x0 := 8 * (10 : ℝ) ^ 10)
      (by norm_num) (by norm_num) (le_trans (Real.exp_le_exp.mpr (by norm_num : ((2 : ℕ) : ℝ) / (2 / 5 : ℝ) ≤ 9)) exp_nine_le_8e10)
    have hb1 : ∀ D : ℝ, 8 * (10 : ℝ) ^ 10 ≤ D → Real.log D / D ^ (2 / 5 : ℝ) ≤ (126 / 5 : ℝ) / 22000 := by
      intro D hD
      have h1 : Real.log D / D ^ (2 / 5 : ℝ) ≤ Real.log (8 * (10 : ℝ) ^ 10) / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ) := by
        simpa [pow_one] using hanti1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hD) hD
      have h2 : Real.log (8 * (10 : ℝ) ^ 10) / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ) ≤ (126 / 5 : ℝ) / 22000 := by
        calc Real.log (8 * (10 : ℝ) ^ 10) / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ)
            ≤ (126 / 5 : ℝ) / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ) :=
              div_le_div_of_nonneg_right (le_of_lt log_8e10_lt) (by positivity)
          _ ≤ (126 / 5 : ℝ) / 22000 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt rpow_8e10_two_fifths_gt)
      linarith
    have hb2 : ∀ D : ℝ, 8 * (10 : ℝ) ^ 10 ≤ D → (Real.log D) ^ 2 / D ^ (2 / 5 : ℝ) ≤ (126 / 5 : ℝ) ^ 2 / 22000 := by
      intro D hD
      have h1 : (Real.log D) ^ 2 / D ^ (2 / 5 : ℝ) ≤ (Real.log (8 * (10 : ℝ) ^ 10)) ^ 2 / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ) :=
        hanti2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hD) hD
      have hsq : (Real.log (8 * (10 : ℝ) ^ 10)) ^ 2 ≤ (126 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (le_of_lt log_8e10_lt) 2
      have h2 : (Real.log (8 * (10 : ℝ) ^ 10)) ^ 2 / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ) ≤ (126 / 5 : ℝ) ^ 2 / 22000 := by
        calc (Real.log (8 * (10 : ℝ) ^ 10)) ^ 2 / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ)
            ≤ (126 / 5 : ℝ) ^ 2 / (8 * (10 : ℝ) ^ 10) ^ (2 / 5 : ℝ) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ ≤ (126 / 5 : ℝ) ^ 2 / 22000 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt rpow_8e10_two_fifths_gt)
      linarith
    have h1a := hb1 D1 hD1_ge; have h1b := hb1 D2 hD2_ge
    have h2a := hb2 D1 hD1_ge; have h2b := hb2 D2 hD2_ge
    have hnn1a : 0 ≤ Real.log D1 / D1 ^ (2 / 5 : ℝ) := div_nonneg (Real.log_nonneg hD1_ge1) (by positivity)
    have hnn1b : 0 ≤ Real.log D2 / D2 ^ (2 / 5 : ℝ) := div_nonneg (Real.log_nonneg hD2_ge1) (by positivity)
    have hnn2a : 0 ≤ (Real.log D1) ^ 2 / D1 ^ (2 / 5 : ℝ) := div_nonneg (sq_nonneg _) (by positivity)
    have hnn2b : 0 ≤ (Real.log D2) ^ 2 / D2 ^ (2 / 5 : ℝ) := div_nonneg (sq_nonneg _) (by positivity)
    have hp1 := mul_le_mul h2a h1b hnn1b (by norm_num)
    have hp2 := mul_le_mul h1a h2b hnn2b (by norm_num)
    have hp3 := mul_le_mul h1a h1b hnn1b (by norm_num)
    rw [hrew] at hmul1
    have hnum : 32805 * ((1 / 2 : ℝ) * ((126 / 5 : ℝ) ^ 2 / 22000 * ((126 / 5 : ℝ) / 22000)) +
        (1 / 2 : ℝ) * ((126 / 5 : ℝ) / 22000 * ((126 / 5 : ℝ) ^ 2 / 22000)) +
        ((126 / 5 : ℝ) / 22000 * ((126 / 5 : ℝ) / 22000))) < 197 / 100 := by norm_num
    linarith

private lemma case2b_bounds {D1 D2 X K2 W L1 L2 L12 β : ℝ}
    (hD1_ge : 8 * (10 : ℝ) ^ 10 ≤ D1) (hD1_le_D2 : D1 ≤ D2)
    (hX_eq : X = (D1 * D2) ^ 5)
    (hK2_div_W : 10 * K2 / Real.sqrt W = (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)))
    (hL1_pos : 0 < L1) (hL2_pos : 0 < L2)
    (hL2_up : L2 ≤ (405 / 100 : ℝ) * Real.log D2 / Real.sqrt D2)
    (hL12_clean : |L12| ≤ (1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1)
    (hβ_hi : β < 1) (hsplit : 1 - β < (1 / 2000 : ℝ))
    (hRatio : L1 / (1 - β) ≤ D1 ^ (1 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log D1) ^ 2 + (1 / 2 : ℝ) * Real.log D1 + 1)) :
    10 * K2 / Real.sqrt W * (X ^ (1 - β) * (L1 / (1 - β))) < 1 / 100 ∧
    X ^ (1 - β) * (L1 / (1 - β)) * (L2 * |L12|) < 197 / 100 := by
  set P : ℝ := D1 * D2
  have hD2_ge : 8 * (10 : ℝ) ^ 10 ≤ D2 := le_trans hD1_ge hD1_le_D2
  have hD1_pos : 0 < D1 := by linarith
  have hD2_pos : 0 < D2 := by linarith
  have hD1_ge1 : 1 ≤ D1 := by linarith
  have hD2_ge1 : 1 ≤ D2 := by linarith
  have hP_pos : 0 < P := mul_pos hD1_pos hD2_pos
  have hP_ge1 : 1 ≤ P := by dsimp [P]; nlinarith
  have hd_pos : 0 < 1 - β := sub_pos.mpr hβ_hi
  have hX_pos : 0 < X := by rw [hX_eq]; positivity
  have hlogD1_le : Real.log D1 ≤ 10 * D1 ^ (1 / 10 : ℝ) := by
    have h1 : Real.log (D1 ^ (1 / 10 : ℝ)) ≤ D1 ^ (1 / 10 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hD1_pos _)
    rw [Real.log_rpow hD1_pos] at h1; linarith
  have hX_pow : X ^ (1 - β) ≤ P ^ (1 / 400 : ℝ) := by
    rw [hX_eq, ← Real.rpow_natCast P 5, ← Real.rpow_mul (le_of_lt hP_pos)]
    exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by push_cast; linarith)
  have hP400 : P ^ (1 / 400 : ℝ) = D1 ^ (1 / 400 : ℝ) * D2 ^ (1 / 400 : ℝ) :=
    Real.mul_rpow (le_of_lt hD1_pos) (le_of_lt hD2_pos)
  constructor
  · -- EA_2b < 1 / 100
    rw [hK2_div_W]
    have hR_le : L1 / (1 - β) ≤ 31 * D1 ^ (41 / 200 : ℝ) := by
      have h1 : (1 : ℝ) ≤ D1 ^ (1 / 10 : ℝ) := Real.one_le_rpow hD1_ge1 (by norm_num)
      have h2 : D1 ^ (1 / 10 : ℝ) ≤ D1 ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by norm_num)
      have hsq : (Real.log D1) ^ 2 ≤ 100 * D1 ^ (1 / 5 : ℝ) := by
        have := pow_le_pow_left₀ (Real.log_nonneg hD1_ge1) hlogD1_le 2
        rw [mul_pow, ← Real.rpow_natCast (D1 ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hD1_pos),
          show (1 / 10 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num,
          show (10 : ℝ) ^ 2 = 100 by norm_num] at this
        exact this
      have hpoly : (1 / 4 : ℝ) * (Real.log D1) ^ 2 + (1 / 2 : ℝ) * Real.log D1 + 1 ≤ 31 * D1 ^ (1 / 5 : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ D1 ^ (1 / 2000 : ℝ) by positivity)
      have heq : D1 ^ (1 / 2000 : ℝ) * (31 * D1 ^ (1 / 5 : ℝ)) = 31 * D1 ^ (401 / 2000 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hD1_pos]; congr 2; norm_num
      have hexp : D1 ^ (401 / 2000 : ℝ) ≤ D1 ^ (41 / 200 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by norm_num)
      linarith
    have hmul1 : X ^ (1 - β) * (L1 / (1 - β)) ≤ P ^ (1 / 400 : ℝ) * (31 * D1 ^ (41 / 200 : ℝ)) :=
      mul_le_mul hX_pow hR_le (by positivity) (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1
      (show 0 ≤ (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) by positivity)
    rw [hP400] at hmul2
    have heq : (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) *
        (D1 ^ (1 / 400 : ℝ) * D2 ^ (1 / 400 : ℝ) * (31 * D1 ^ (41 / 200 : ℝ))) =
        (775 / 8 : ℝ) * D1 ^ (-(317 / 400 : ℝ)) * D2 ^ (-(199 / 400 : ℝ)) := by
      have h1 : D1 ^ (-1 : ℝ) * D1 ^ (1 / 400 : ℝ) * D1 ^ (41 / 200 : ℝ) = D1 ^ (-(317 / 400 : ℝ)) := by
        rw [← Real.rpow_add hD1_pos, ← Real.rpow_add hD1_pos]; congr 1; norm_num
      have h2 : D2 ^ (-(1 / 2 : ℝ)) * D2 ^ (1 / 400 : ℝ) = D2 ^ (-(199 / 400 : ℝ)) := by
        rw [← Real.rpow_add hD2_pos]; congr 1; norm_num
      calc (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) *
            (D1 ^ (1 / 400 : ℝ) * D2 ^ (1 / 400 : ℝ) * (31 * D1 ^ (41 / 200 : ℝ)))
          = (775 / 8 : ℝ) * (D1 ^ (-1 : ℝ) * D1 ^ (1 / 400 : ℝ) * D1 ^ (41 / 200 : ℝ)) *
            (D2 ^ (-(1 / 2 : ℝ)) * D2 ^ (1 / 400 : ℝ)) := by ring
        _ = (775 / 8 : ℝ) * D1 ^ (-(317 / 400 : ℝ)) * D2 ^ (-(199 / 400 : ℝ)) := by rw [h1, h2]
    have hD1_le : D1 ^ (-(317 / 400 : ℝ)) ≤ 1 / 282842 := by
      calc D1 ^ (-(317 / 400 : ℝ)) ≤ D1 ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1_ge1 (by norm_num)
        _ = 1 / Real.sqrt D1 := by rw [Real.rpow_neg (le_of_lt hD1_pos), ← Real.sqrt_eq_rpow, one_div]
        _ ≤ 1 / Real.sqrt (8 * (10 : ℝ) ^ 10) := one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hD1_ge)
        _ ≤ 1 / 282842 := one_div_le_one_div_of_le (by norm_num) (le_of_lt sqrt_8e10_gt)
    have hD2_le : D2 ^ (-(199 / 400 : ℝ)) ≤ 1 := by
      conv_rhs => rw [← Real.rpow_zero D2]
      exact Real.rpow_le_rpow_of_exponent_le hD2_ge1 (by norm_num)
    have hprod_le : (775 / 8 : ℝ) * D1 ^ (-(317 / 400 : ℝ)) * D2 ^ (-(199 / 400 : ℝ)) ≤ (775 / 8 : ℝ) * (1 / 282842) := by
      have h1 : (775 / 8 : ℝ) * D1 ^ (-(317 / 400 : ℝ)) * D2 ^ (-(199 / 400 : ℝ)) ≤
          (775 / 8 : ℝ) * D1 ^ (-(317 / 400 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hD2_le (by positivity)
      linarith
    linarith [show (775 / 8 : ℝ) * (1 / 282842) < 1 / 100 by norm_num]
  · -- Main_2b < 197 / 100
    have hlog12 : Real.log D1 ≤ Real.log D2 := Real.log_le_log hD1_pos hD1_le_D2
    have hlog1_nn : 0 ≤ Real.log D1 := Real.log_nonneg hD1_ge1
    have hlog2_nn : 0 ≤ Real.log D2 := Real.log_nonneg hD2_ge1
    have hR_D2 : X ^ (1 - β) * (L1 / (1 - β)) ≤
        D2 ^ (11 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log D2) ^ 2 + (1 / 2 : ℝ) * Real.log D2 + 1) := by
      have h1 : P ^ (1 / 400 : ℝ) * D1 ^ (1 / 2000 : ℝ) ≤ D2 ^ (11 / 2000 : ℝ) := by
        rw [hP400]
        have hD1_pow : D1 ^ (1 / 400 : ℝ) * D1 ^ (1 / 2000 : ℝ) = D1 ^ (3 / 1000 : ℝ) := by
          rw [← Real.rpow_add hD1_pos]; congr 1; norm_num
        have hle : D1 ^ (3 / 1000 : ℝ) ≤ D2 ^ (3 / 1000 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hD1_pos) hD1_le_D2 (by norm_num)
        have hD2_pow : D2 ^ (3 / 1000 : ℝ) * D2 ^ (1 / 400 : ℝ) = D2 ^ (11 / 2000 : ℝ) := by
          rw [← Real.rpow_add hD2_pos]; congr 1; norm_num
        calc D1 ^ (1 / 400 : ℝ) * D2 ^ (1 / 400 : ℝ) * D1 ^ (1 / 2000 : ℝ)
            = (D1 ^ (1 / 400 : ℝ) * D1 ^ (1 / 2000 : ℝ)) * D2 ^ (1 / 400 : ℝ) := by ring
          _ = D1 ^ (3 / 1000 : ℝ) * D2 ^ (1 / 400 : ℝ) := by rw [hD1_pow]
          _ ≤ D2 ^ (3 / 1000 : ℝ) * D2 ^ (1 / 400 : ℝ) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = D2 ^ (11 / 2000 : ℝ) := hD2_pow
      have hpoly : (1 / 4 : ℝ) * (Real.log D1) ^ 2 + (1 / 2 : ℝ) * Real.log D1 + 1 ≤
          (1 / 4 : ℝ) * (Real.log D2) ^ 2 + (1 / 2 : ℝ) * Real.log D2 + 1 := by
        have hsq : (Real.log D1) ^ 2 ≤ (Real.log D2) ^ 2 := pow_le_pow_left₀ hlog1_nn hlog12 2
        linarith
      have hmul1 := mul_le_mul hX_pow hRatio (by positivity) (by positivity)
      have hmul2 : P ^ (1 / 400 : ℝ) * (D1 ^ (1 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log D1) ^ 2 + (1 / 2 : ℝ) * Real.log D1 + 1)) =
          (P ^ (1 / 400 : ℝ) * D1 ^ (1 / 2000 : ℝ)) * ((1 / 4 : ℝ) * (Real.log D1) ^ 2 + (1 / 2 : ℝ) * Real.log D1 + 1) := by ring
      have hmul3 := mul_le_mul h1 hpoly (by positivity) (by positivity)
      linarith
    have hL2_prod : L2 * |L12| ≤
        ((405 / 100 : ℝ) * Real.log D2 / Real.sqrt D2) * (Real.log D2 + 1) :=
      mul_le_mul hL2_up (by linarith [hL12_clean]) (abs_nonneg _) (by positivity)
    have hmul_all := mul_le_mul hR_D2 hL2_prod (by positivity) (by positivity)
    have hrew : D2 ^ (11 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log D2) ^ 2 + (1 / 2 : ℝ) * Real.log D2 + 1) *
          ((405 / 100 : ℝ) * Real.log D2 / Real.sqrt D2 * (Real.log D2 + 1)) =
        (405 / 100 : ℝ) * (
          (1 / 4 : ℝ) * ((Real.log D2) ^ 4 / D2 ^ (989 / 2000 : ℝ)) +
          (3 / 4 : ℝ) * ((Real.log D2) ^ 3 / D2 ^ (989 / 2000 : ℝ)) +
          (3 / 2 : ℝ) * ((Real.log D2) ^ 2 / D2 ^ (989 / 2000 : ℝ)) +
          (Real.log D2 / D2 ^ (989 / 2000 : ℝ))) := by
      rw [Real.sqrt_eq_rpow D2]
      have hpow : D2 ^ (11 / 2000 : ℝ) / D2 ^ (1 / 2 : ℝ) = 1 / D2 ^ (989 / 2000 : ℝ) := by
        rw [← Real.rpow_sub hD2_pos, show (11 / 2000 : ℝ) - 1 / 2 = -(989 / 2000 : ℝ) by norm_num,
          Real.rpow_neg (le_of_lt hD2_pos), one_div]
      have hlhs : D2 ^ (11 / 2000 : ℝ) * ((1 / 4 : ℝ) * (Real.log D2) ^ 2 + (1 / 2 : ℝ) * Real.log D2 + 1) *
          ((405 / 100 : ℝ) * Real.log D2 / D2 ^ (1 / 2 : ℝ) * (Real.log D2 + 1)) =
          (405 / 100 : ℝ) * (D2 ^ (11 / 2000 : ℝ) / D2 ^ (1 / 2 : ℝ)) *
            (((1 / 4 : ℝ) * (Real.log D2) ^ 2 + (1 / 2 : ℝ) * Real.log D2 + 1) * Real.log D2 * (Real.log D2 + 1)) := by ring
      rw [hlhs, hpow]; ring
    have hden_gt : (282842 : ℝ) / (115 / 100) < (8 * (10 : ℝ) ^ 10) ^ (989 / 2000 : ℝ) := by
      have h1 : (8 * (10 : ℝ) ^ 10) ^ ((1 / 2 : ℝ) - 1 / 180) ≤ (8 * (10 : ℝ) ^ 10) ^ (989 / 2000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (8 * (10 : ℝ) ^ 10) ^ ((1 / 2 : ℝ) - 1 / 180) =
          Real.sqrt (8 * (10 : ℝ) ^ 10) / (8 * (10 : ℝ) ^ 10) ^ (1 / 180 : ℝ) := by
        rw [Real.rpow_sub (by positivity), Real.sqrt_eq_rpow]
      have h3 : (282842 : ℝ) / (115 / 100) < Real.sqrt (8 * (10 : ℝ) ^ 10) / (8 * (10 : ℝ) ^ 10) ^ (1 / 180 : ℝ) := by
        calc (282842 : ℝ) / (115 / 100) < Real.sqrt (8 * (10 : ℝ) ^ 10) / (115 / 100) :=
              div_lt_div_of_pos_right sqrt_8e10_gt (by norm_num)
          _ < Real.sqrt (8 * (10 : ℝ) ^ 10) / (8 * (10 : ℝ) ^ 10) ^ (1 / 180 : ℝ) :=
              div_lt_div_of_pos_left (Real.sqrt_pos.mpr (by positivity)) (by positivity) rpow_8e10_180_lt
      linarith
    have hbk : ∀ k : ℕ, k ≤ 4 →
        (Real.log D2) ^ k / D2 ^ (989 / 2000 : ℝ) ≤ (126 / 5 : ℝ) ^ k / ((282842 : ℝ) / (115 / 100)) := by
      intro k hk4
      have hk_div : (k : ℝ) / (989 / 2000 : ℝ) ≤ 9 := by
        rw [div_le_iff₀ (by norm_num)]
        have : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
        linarith
      have hanti := log_pow_div_rpow_antitone (k := k) (p := 989 / 2000) (x0 := 8 * (10 : ℝ) ^ 10)
        (by norm_num) (by norm_num) (le_trans (Real.exp_le_exp.mpr hk_div) exp_nine_le_8e10)
      have h1 : (Real.log D2) ^ k / D2 ^ (989 / 2000 : ℝ) ≤
          (Real.log (8 * (10 : ℝ) ^ 10)) ^ k / (8 * (10 : ℝ) ^ 10) ^ (989 / 2000 : ℝ) :=
        hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hD2_ge) hD2_ge
      have hpow_le : (Real.log (8 * (10 : ℝ) ^ 10)) ^ k ≤ (126 / 5 : ℝ) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (le_of_lt log_8e10_lt) k
      calc (Real.log D2) ^ k / D2 ^ (989 / 2000 : ℝ)
          ≤ (126 / 5 : ℝ) ^ k / (8 * (10 : ℝ) ^ 10) ^ (989 / 2000 : ℝ) :=
            le_trans h1 (div_le_div_of_nonneg_right hpow_le (by positivity))
        _ ≤ (126 / 5 : ℝ) ^ k / ((282842 : ℝ) / (115 / 100)) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hden_gt)
    have hb1 : Real.log D2 / D2 ^ (989 / 2000 : ℝ) ≤ (126 / 5 : ℝ) / ((282842 : ℝ) / (115 / 100)) := by
      simpa [pow_one] using hbk 1 (by norm_num)
    have hb2 := hbk 2 (by norm_num)
    have hb3 := hbk 3 (by norm_num)
    have hb4 := hbk 4 (by norm_num)
    rw [hrew] at hmul_all
    have hnum : (405 / 100 : ℝ) * (
        (1 / 4 : ℝ) * ((126 / 5 : ℝ) ^ 4 / ((282842 : ℝ) / (115 / 100))) +
        (3 / 4 : ℝ) * ((126 / 5 : ℝ) ^ 3 / ((282842 : ℝ) / (115 / 100))) +
        (3 / 2 : ℝ) * ((126 / 5 : ℝ) ^ 2 / ((282842 : ℝ) / (115 / 100))) +
        ((126 / 5 : ℝ) / ((282842 : ℝ) / (115 / 100)))) < 197 / 100 := by norm_num
    linarith

set_option maxHeartbeats 600000 in
lemma case2_contradiction {χ1 χ2 : ℕ → ℤ} {n1 n2 : ℕ} (hn1 : 10 ^ 10 < n1) (hn12 : n1 < n2)
    (ha1_nn : ∀ m, 0 ≤ convOne χ1 m)
    (hc_nn : ∀ m, 0 ≤ cSeq χ1 χ2 m) (hc_2pow : ∀ e, cSeq χ1 χ2 (2 ^ e) = 1)
    (hL1_pos : 0 < Lχ χ1 1) (hL2_pos : 0 < Lχ χ2 1)
    (hL1_up : Lχ χ1 1 ≤ (405 / 100 : ℝ) * Real.log (8 * (n1 : ℝ)) / Real.sqrt (8 * (n1 : ℝ)))
    (hL2_up : Lχ χ2 1 ≤ (405 / 100 : ℝ) * Real.log (8 * (n2 : ℝ)) / Real.sqrt (8 * (n2 : ℝ)))
    (hL12_up : |Lχ (fun m => χ1 m * χ2 m) 1| ≤ (1 / 2 : ℝ) * Real.log ((n1 * n2 : ℕ) : ℝ) + 3)
    {β : ℝ} (hβ_lo : (49 / 50 : ℝ) < β) (hβ_hi : β < 1) (_hL1_zero : Lχ χ1 β = 0)
    (hmaster : ∀ Y : ℝ, 4 * (2 * (n1 : ℝ)) ≤ Y →
      |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (convOne χ1 m : ℝ) * (m : ℝ) ^ (-β)) -
        Y ^ (1 - β) / (1 - β) * Lχ χ1 1| ≤
        Real.sqrt (2 * (n1 : ℝ)) * Y ^ ((1 / 2 : ℝ) - β) * (4 * Real.log Y + 8))
    (hdiff_quot : 1 - (1 / 2000 : ℝ) < β →
      Lχ χ1 1 / (1 - β) ≤ (8 * (n1 : ℝ)) ^ (1 / 2000 : ℝ) *
        ((1 / 4 : ℝ) * (Real.log (8 * (n1 : ℝ))) ^ 2 + (1 / 2 : ℝ) * Real.log (8 * (n1 : ℝ)) + 1))
    (hB2 : ∀ T : ℕ, 1 ≤ T → |∑ d ∈ Finset.Icc 1 T, (b2Seq χ1 χ2 d : ℝ)| ≤
      (5 * Real.sqrt ((2 * (n2 : ℝ)) * ((n1 * n2 : ℕ) : ℝ))) * Real.sqrt (T : ℝ))
    (hb2_tail : ∀ W : ℕ, 1 ≤ W →
      |Lχ χ2 1 * Lχ (fun m => χ1 m * χ2 m) 1 - ∑ d ∈ Finset.Icc 1 W, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)| ≤
        5 * (5 * Real.sqrt ((2 * (n2 : ℝ)) * ((n1 * n2 : ℕ) : ℝ))) / Real.sqrt (W : ℝ))
    (hb2_abs_sqrt : ∀ W : ℕ, 1 ≤ W →
      ∑ d ∈ Finset.Icc 1 W, |(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ) ≤
        2 * Real.sqrt (W : ℝ) * (Real.log (W : ℝ) + 1)) :
    False := by
  set D1 : ℝ := 8 * (n1 : ℝ)
  set D2 : ℝ := 8 * (n2 : ℝ)
  set P : ℝ := D1 * D2
  have hD1_ge : 8 * (10 : ℝ) ^ 10 ≤ D1 := by
    dsimp [D1]; have : ((10 ^ 10 : ℕ) : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast le_of_lt hn1
    push_cast at this; linarith
  have hD1_le_D2 : D1 ≤ D2 := by
    dsimp [D1, D2]
    have : (n1 : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast le_of_lt hn12
    linarith
  have hD2_ge : 8 * (10 : ℝ) ^ 10 ≤ D2 := le_trans hD1_ge hD1_le_D2
  have hD1_pos : 0 < D1 := by linarith
  have hD2_pos : 0 < D2 := by linarith
  have hP_pos : 0 < P := mul_pos hD1_pos hD2_pos
  have hP_ge : (8 * (10 : ℝ) ^ 10) ^ 2 ≤ P := by dsimp [P]; nlinarith
  have hd_pos : 0 < 1 - β := sub_pos.mpr hβ_hi
  set P_nat : ℕ := 64 * n1 * n2
  set X_nat : ℕ := P_nat ^ 5
  set W_nat : ℕ := P_nat ^ 3
  have hP_cast : (P_nat : ℝ) = P := by dsimp [P_nat, P, D1, D2]; push_cast; ring
  set X : ℝ := (X_nat : ℝ)
  set W : ℝ := (W_nat : ℝ)
  have hX_eq : X = P ^ 5 := by dsimp [X, X_nat]; rw [Nat.cast_pow, hP_cast]
  have hW_eq : W = P ^ 3 := by dsimp [W, W_nat]; rw [Nat.cast_pow, hP_cast]
  have hP_nat_pos : 1 ≤ P_nat := by dsimp [P_nat]; nlinarith
  have hW_ge1 : 1 ≤ W_nat := Nat.one_le_pow 3 P_nat hP_nat_pos
  have hW_le_X : W_nat ≤ X_nat := Nat.pow_le_pow_right hP_nat_pos (by norm_num)
  have hX_ge256 : 256 ≤ X := by
    rw [hX_eq]; have : (10 : ℝ) ^ 20 ≤ P := by nlinarith
    have : (10 : ℝ) ^ 20 ≤ P ^ 5 := le_trans this (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have hX_pos : 0 < X := by linarith
  have hW_ge1_r : (1 : ℝ) ≤ W := by dsimp [W]; exact_mod_cast hW_ge1
  have hW_pos : 0 < W := by linarith
  -- LHS ≥ 199 / 100
  have hLHS : (199 / 100 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 X_nat, (cSeq χ1 χ2 m : ℝ) * (m : ℝ) ^ (-β) := by
    have h := sum_seq_ge_199 hc_nn hc_2pow hX_ge256 (le_of_lt hβ_hi)
    rwa [show ⌊X⌋₊ = X_nat from Nat.floor_natCast X_nat] at h
  rw [sum_c_split_W hW_ge1 hW_le_X β] at hLHS
  set M1 : ℝ := 2 * (n1 : ℝ)
  set K2 : ℝ := 5 * Real.sqrt ((2 * (n2 : ℝ)) * ((n1 * n2 : ℕ) : ℝ))
  have hK2_eq : K2 = (5 / 16 : ℝ) * D1 ^ (1 / 2 : ℝ) * D2 := by
    dsimp [K2]
    have hrad : (2 * (n2 : ℝ)) * ((n1 * n2 : ℕ) : ℝ) = (D1 / 256) * D2 ^ 2 := by
      dsimp [D1, D2]; push_cast; ring
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_div (le_of_lt hD1_pos),
      show Real.sqrt 256 = 16 by norm_num, Real.sqrt_sq (le_of_lt hD2_pos), Real.sqrt_eq_rpow]
    ring
  have hK2_nn : 0 ≤ K2 := by rw [hK2_eq]; positivity
  have hfl_div : ∀ d : ℕ, 1 ≤ d → ⌊X / (d : ℝ)⌋₊ = X_nat / d := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    refine Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ hd_pos]; dsimp only [X]; exact_mod_cast Nat.div_mul_le_self X_nat d
    · rw [div_lt_iff₀ hd_pos]
      have hlt := Nat.lt_div_mul_add (a := X_nat) (b := d) (by omega : 0 < d)
      have hmul : (X_nat / d + 1) * d = X_nat / d * d + d := by ring
      dsimp only [X]; exact_mod_cast (by omega : X_nat < (X_nat / d + 1) * d)
  have hPart1 : ∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
        ∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) ≤
      X ^ (1 - β) * (Lχ χ1 1 / (1 - β)) * (Lχ χ2 1 * |Lχ (fun m => χ1 m * χ2 m) 1| + 5 * K2 / Real.sqrt W) +
      Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) * (2 * Real.sqrt W * (Real.log W + 1)) := by
    have hsplit1 : ∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
        ∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) =
        X ^ (1 - β) * (Lχ χ1 1 / (1 - β)) * (∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)) +
        ∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
          ((∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β)) -
            (X / (d : ℝ)) ^ (1 - β) / (1 - β) * Lχ χ1 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hpow : (d : ℝ) ^ (-β) * (X / (d : ℝ)) ^ (1 - β) = X ^ (1 - β) / (d : ℝ) := by
        rw [Real.div_rpow (by positivity) (le_of_lt hd_pos)]
        have h1 : (d : ℝ) ^ (-β) / (d : ℝ) ^ (1 - β) = (d : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_sub hd_pos]; congr 1; ring
        calc
          (d : ℝ) ^ (-β) * (X ^ (1 - β) / (d : ℝ) ^ (1 - β))
              = X ^ (1 - β) * ((d : ℝ) ^ (-β) / (d : ℝ) ^ (1 - β)) := by ring
          _ = X ^ (1 - β) / (d : ℝ) := by rw [h1, Real.rpow_neg_one, div_eq_mul_inv]
      linear_combination (b2Seq χ1 χ2 d : ℝ) * (Lχ χ1 1 / (1 - β)) * hpow
    rw [hsplit1]
    have hmain_bound : X ^ (1 - β) * (Lχ χ1 1 / (1 - β)) * (∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ)) ≤
        X ^ (1 - β) * (Lχ χ1 1 / (1 - β)) * (Lχ χ2 1 * |Lχ (fun m => χ1 m * χ2 m) 1| + 5 * K2 / Real.sqrt W) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ht := hb2_tail W_nat hW_ge1
      have h1 : ∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) / (d : ℝ) ≤
          Lχ χ2 1 * Lχ (fun m => χ1 m * χ2 m) 1 + 5 * K2 / Real.sqrt W := by
        linarith [(abs_le.mp ht).1]
      have h2 : Lχ χ2 1 * Lχ (fun m => χ1 m * χ2 m) 1 ≤ Lχ χ2 1 * |Lχ (fun m => χ1 m * χ2 m) 1| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hL2_pos)
      linarith
    have hEB_bound : ∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
          ((∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β)) -
            (X / (d : ℝ)) ^ (1 - β) / (1 - β) * Lχ χ1 1) ≤
        Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) * (2 * Real.sqrt W * (Real.log W + 1)) := by
      calc
        ∑ d ∈ Finset.Icc 1 W_nat, (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
            ((∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β)) -
              (X / (d : ℝ)) ^ (1 - β) / (1 - β) * Lχ χ1 1)
            ≤ ∑ d ∈ Finset.Icc 1 W_nat, |(b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) *
                ((∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β)) -
                  (X / (d : ℝ)) ^ (1 - β) / (1 - β) * Lχ χ1 1)| :=
              Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ d ∈ Finset.Icc 1 W_nat,
              (Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8)) * (|(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ)) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hdW : d ≤ W_nat := (Finset.mem_Icc.mp hd).2
              have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
              have hYd_ge : 4 * M1 ≤ X / (d : ℝ) := by
                have hdW_r : (d : ℝ) ≤ W := by dsimp only [W]; exact_mod_cast hdW
                have hXW : X / W = P ^ 2 := by rw [hX_eq, hW_eq]; field_simp [ne_of_gt hP_pos]
                have hge1 : P ^ 2 ≤ X / (d : ℝ) := by
                  rw [← hXW]; exact div_le_div_of_nonneg_left (le_of_lt hX_pos) hd_pos hdW_r
                have h4M1 : 4 * M1 ≤ P ^ 2 := by dsimp [M1, P, D1, D2]; nlinarith
                linarith
              have hm := hmaster (X / (d : ℝ)) hYd_ge
              rw [hfl_div d hd1] at hm
              have hlog_le : 4 * Real.log (X / (d : ℝ)) + 8 ≤ 4 * Real.log X + 8 := by
                have := Real.log_le_log (div_pos hX_pos hd_pos)
                  (div_le_self (le_of_lt hX_pos) (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ)))
                linarith
              have hpow_d : (d : ℝ) ^ (-β) * (X / (d : ℝ)) ^ ((1 / 2 : ℝ) - β) = X ^ ((1 / 2 : ℝ) - β) / Real.sqrt (d : ℝ) := by
                rw [Real.div_rpow (le_of_lt hX_pos) (le_of_lt hd_pos)]
                have h1 : (d : ℝ) ^ (-β) / (d : ℝ) ^ ((1 / 2 : ℝ) - β) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
                  rw [← Real.rpow_sub hd_pos]; congr 1; ring
                calc
                  (d : ℝ) ^ (-β) * (X ^ ((1 / 2 : ℝ) - β) / (d : ℝ) ^ ((1 / 2 : ℝ) - β))
                      = X ^ ((1 / 2 : ℝ) - β) * ((d : ℝ) ^ (-β) / (d : ℝ) ^ ((1 / 2 : ℝ) - β)) := by ring
                  _ = X ^ ((1 / 2 : ℝ) - β) / Real.sqrt (d : ℝ) := by
                        rw [h1, Real.rpow_neg (le_of_lt hd_pos), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hd_pos) _)]
              have hm2 : |(∑ k ∈ Finset.Icc 1 (X_nat / d), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β)) -
                  (X / (d : ℝ)) ^ (1 - β) / (1 - β) * Lχ χ1 1| ≤
                  Real.sqrt M1 * (X / (d : ℝ)) ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) :=
                le_trans hm (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              have hmul := mul_le_mul_of_nonneg_left hm2
                (mul_nonneg (abs_nonneg (b2Seq χ1 χ2 d : ℝ)) (Real.rpow_nonneg (le_of_lt hd_pos) (-β)))
              have heq : |(b2Seq χ1 χ2 d : ℝ)| * (d : ℝ) ^ (-β) * (Real.sqrt M1 * (X / (d : ℝ)) ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8)) =
                  (Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8)) * (|(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ)) := by
                have : |(b2Seq χ1 χ2 d : ℝ)| * (d : ℝ) ^ (-β) * (Real.sqrt M1 * (X / (d : ℝ)) ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8)) =
                    Real.sqrt M1 * (4 * Real.log X + 8) * |(b2Seq χ1 χ2 d : ℝ)| * ((d : ℝ) ^ (-β) * (X / (d : ℝ)) ^ ((1 / 2 : ℝ) - β)) := by ring
                rw [this, hpow_d]; ring
              linarith
        _ = (Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8)) *
              ∑ d ∈ Finset.Icc 1 W_nat, |(b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) * (2 * Real.sqrt W * (Real.log W + 1)) := by
              have hlogX_nn : 0 ≤ 4 * Real.log X + 8 := by
                have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ X); linarith
              exact mul_le_mul_of_nonneg_left (hb2_abs_sqrt W_nat hW_ge1) (by positivity)
    linarith
  have hPart2 : ∑ k ∈ Finset.Icc 1 (X_nat / W_nat), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) *
        ∑ d ∈ Finset.Icc (W_nat + 1) (X_nat / k), (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) ≤
      5 * K2 / Real.sqrt W * (X ^ (1 - β) * (Lχ χ1 1 / (1 - β))) +
      5 * K2 * Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) := by
    have hinner : ∀ k : ℕ, |∑ d ∈ Finset.Icc (W_nat + 1) (X_nat / k), (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β)| ≤
        5 * K2 * W ^ ((1 / 2 : ℝ) - β) := by
      intro k
      by_cases hle : W_nat + 1 ≤ X_nat / k
      · exact abel_b2_rpow_tail hK2_nn hB2 (le_of_lt hβ_lo) (le_of_lt hβ_hi) hW_ge1 hle
      · have hemp : Finset.Icc (W_nat + 1) (X_nat / k) = ∅ := by
          ext d; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, abs_zero]; positivity
    have hstep1 : ∑ k ∈ Finset.Icc 1 (X_nat / W_nat), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) *
          ∑ d ∈ Finset.Icc (W_nat + 1) (X_nat / k), (b2Seq χ1 χ2 d : ℝ) * (d : ℝ) ^ (-β) ≤
        (5 * K2 * W ^ ((1 / 2 : ℝ) - β)) *
          ∑ k ∈ Finset.Icc 1 (X_nat / W_nat), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hnn : 0 ≤ (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) :=
        mul_nonneg (show (0 : ℝ) ≤ (convOne χ1 k : ℝ) by exact_mod_cast ha1_nn k)
          (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      have h1 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hinner k)) hnn
      linarith
    have hXW_ge : 4 * M1 ≤ X / W := by
      have hXW : X / W = P ^ 2 := by rw [hX_eq, hW_eq]; field_simp [ne_of_gt hP_pos]
      rw [hXW]; dsimp [M1, P, D1, D2]; nlinarith
    have hm := hmaster (X / W) hXW_ge
    rw [hfl_div W_nat hW_ge1] at hm
    have hA1_up : ∑ k ∈ Finset.Icc 1 (X_nat / W_nat), (convOne χ1 k : ℝ) * (k : ℝ) ^ (-β) ≤
        (X / W) ^ (1 - β) / (1 - β) * Lχ χ1 1 +
        Real.sqrt M1 * (X / W) ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) := by
      have hlog_le : 4 * Real.log (X / W) + 8 ≤ 4 * Real.log X + 8 := by
        have := Real.log_le_log (div_pos hX_pos hW_pos) (div_le_self (le_of_lt hX_pos) hW_ge1_r)
        linarith
      have h1 := (abs_le.mp hm).2
      have h2 := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ Real.sqrt M1 * (X / W) ^ ((1 / 2 : ℝ) - β) by positivity)
      linarith
    have hp1 : 5 * K2 * W ^ ((1 / 2 : ℝ) - β) * ((X / W) ^ (1 - β) / (1 - β) * Lχ χ1 1) =
        5 * K2 / Real.sqrt W * (X ^ (1 - β) * (Lχ χ1 1 / (1 - β))) := by
      rw [Real.div_rpow (le_of_lt hX_pos) (le_of_lt hW_pos)]
      have hW_c : W ^ ((1 / 2 : ℝ) - β) / W ^ (1 - β) = 1 / Real.sqrt W := by
        rw [← Real.rpow_sub hW_pos, show ((1 / 2 : ℝ) - β) - (1 - β) = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg (le_of_lt hW_pos), ← Real.sqrt_eq_rpow, one_div]
      calc
        5 * K2 * W ^ ((1 / 2 : ℝ) - β) * (X ^ (1 - β) / W ^ (1 - β) / (1 - β) * Lχ χ1 1)
            = 5 * K2 * (W ^ ((1 / 2 : ℝ) - β) / W ^ (1 - β)) * (X ^ (1 - β) * (Lχ χ1 1 / (1 - β))) := by ring
        _ = 5 * K2 / Real.sqrt W * (X ^ (1 - β) * (Lχ χ1 1 / (1 - β))) := by rw [hW_c]; ring
    have hp2 : 5 * K2 * W ^ ((1 / 2 : ℝ) - β) * (Real.sqrt M1 * (X / W) ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8)) =
        5 * K2 * Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) := by
      rw [Real.div_rpow (le_of_lt hX_pos) (le_of_lt hW_pos)]
      have hW_ne : W ^ ((1 / 2 : ℝ) - β) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hW_pos _)
      field_simp [hW_ne]
    have hmul := mul_le_mul_of_nonneg_left hA1_up (show 0 ≤ 5 * K2 * W ^ ((1 / 2 : ℝ) - β) by positivity)
    linarith
  have hdist : X ^ (1 - β) * (Lχ χ1 1 / (1 - β)) *
        (Lχ χ2 1 * |Lχ (fun m => χ1 m * χ2 m) 1| + 5 * K2 / Real.sqrt W) +
      5 * K2 / Real.sqrt W * (X ^ (1 - β) * (Lχ χ1 1 / (1 - β))) =
      X ^ (1 - β) * (Lχ χ1 1 / (1 - β)) * (Lχ χ2 1 * |Lχ (fun m => χ1 m * χ2 m) 1|) +
      10 * K2 / Real.sqrt W * (X ^ (1 - β) * (Lχ χ1 1 / (1 - β))) := by ring
  have hcomb : (199 / 100 : ℝ) ≤
      X ^ (1 - β) * (Lχ χ1 1 / (1 - β)) * (Lχ χ2 1 * |Lχ (fun m => χ1 m * χ2 m) 1|) +
      10 * K2 / Real.sqrt W * (X ^ (1 - β) * (Lχ χ1 1 / (1 - β))) +
      Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) * (2 * Real.sqrt W * (Real.log W + 1)) +
      5 * K2 * Real.sqrt M1 * X ^ ((1 / 2 : ℝ) - β) * (4 * Real.log X + 8) := by
    linarith
  have hL12_clean : |Lχ (fun m => χ1 m * χ2 m) 1| ≤ (1 / 2 : ℝ) * (Real.log D1 + Real.log D2) + 1 := by
    have h1 : ((n1 * n2 : ℕ) : ℝ) = D1 * D2 / 64 := by dsimp [D1, D2]; push_cast; ring
    rw [h1, Real.log_div (by positivity) (by norm_num), Real.log_mul (ne_of_gt hD1_pos) (ne_of_gt hD2_pos),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.log_pow] at hL12_up
    push_cast at hL12_up
    linarith [log_8_gt_2]
  have hM1_eq : M1 = D1 / 4 := by dsimp [M1, D1]; ring
  have hEB_EC2 := case2_EB_EC2_lt hD1_ge hD1_le_D2 hM1_eq hK2_eq hX_eq hW_eq hβ_lo
  have hK2_div_W : 10 * K2 / Real.sqrt W = (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) := by
    rw [hK2_eq, hW_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast P 3, ← Real.rpow_mul (le_of_lt hP_pos),
      show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num]
    dsimp [P]
    rw [Real.mul_rpow (le_of_lt hD1_pos) (le_of_lt hD2_pos)]
    have h1 : D1 ^ (1 / 2 : ℝ) / D1 ^ (3 / 2 : ℝ) = D1 ^ (-1 : ℝ) := by
      rw [← Real.rpow_sub hD1_pos]; congr 1; norm_num
    have h2 : D2 / D2 ^ (3 / 2 : ℝ) = D2 ^ (-(1 / 2 : ℝ)) := by
      calc D2 / D2 ^ (3 / 2 : ℝ) = D2 ^ (1 : ℝ) / D2 ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = D2 ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_sub hD2_pos]; congr 1; norm_num
    calc
      10 * ((5 / 16 : ℝ) * D1 ^ (1 / 2 : ℝ) * D2) / (D1 ^ (3 / 2 : ℝ) * D2 ^ (3 / 2 : ℝ))
          = (25 / 8 : ℝ) * (D1 ^ (1 / 2 : ℝ) / D1 ^ (3 / 2 : ℝ)) * (D2 / D2 ^ (3 / 2 : ℝ)) := by ring
      _ = (25 / 8 : ℝ) * D1 ^ (-1 : ℝ) * D2 ^ (-(1 / 2 : ℝ)) := by rw [h1, h2]
  by_cases hsplit : (1 / 2000 : ℝ) ≤ 1 - β
  · obtain ⟨hEA, hMain⟩ := case2a_bounds hD1_ge hD1_le_D2 hX_eq hK2_div_W hL1_pos hL2_pos
      hL1_up hL2_up hL12_clean hβ_lo hβ_hi hsplit
    linarith
  · push Not at hsplit
    obtain ⟨hEA, hMain⟩ := case2b_bounds hD1_ge hD1_le_D2 hX_eq hK2_div_W hL1_pos hL2_pos
      hL2_up hL12_clean hβ_hi hsplit (hdiff_quot (by linarith))
    linarith
end Part4B

/- Final assembly: combining Modules 1-4 to prove at most one exception > 199. -/

private lemma chi_partial_sum_bound {n : ℕ} (hnp : n.Prime) (hn2 : n ≠ 2) (N : ℕ) :
    |∑ k ∈ Finset.range N, (Part3A.chi n k : ℝ)| ≤ 2 * (n : ℝ) := by
  have hZ := Part3A.abs_partial_sum_le_of_periodic (P := 8 * n)
    (by have := hnp.pos; omega) ⟨4 * n, by ring⟩
    (Part3A.chi_periodic n) (Part3A.chi_range n) (Part3A.chi_even n)
    (Part3A.chi_period_sum_zero hnp hn2) N
  have hZ' : |∑ k ∈ Finset.range N, Part3A.chi n k| ≤ 2 * (n : ℤ) :=
    le_trans hZ (by push_cast; omega)
  have hR : ((|∑ k ∈ Finset.range N, Part3A.chi n k| : ℤ) : ℝ) ≤ ((2 * (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hZ'
  simpa [Int.cast_abs, Int.cast_sum] using hR

private lemma chi_prod_partial_sum_bound {n1 n2 : ℕ} (hp1 : n1.Prime) (hp2 : n2.Prime)
    (h1 : n1 % 8 = 5 ∨ n1 % 8 = 7) (h2 : n2 % 8 = 5 ∨ n2 % 8 = 7) (hne : n1 ≠ n2) (N : ℕ) :
    |∑ k ∈ Finset.range N, ((Part3A.chi n1 k * Part3A.chi n2 k : ℤ) : ℝ)| ≤ ((n1 * n2 : ℕ) : ℝ) := by
  have hrange : ∀ m, Part3A.chi n1 m * Part3A.chi n2 m = -1 ∨
      Part3A.chi n1 m * Part3A.chi n2 m = 0 ∨ Part3A.chi n1 m * Part3A.chi n2 m = 1 := by
    intro m
    rcases Part3A.chi_range n1 m with a | a | a <;> rcases Part3A.chi_range n2 m with b | b | b <;>
      simp [a, b]
  have heven : ∀ m, 2 ∣ m → Part3A.chi n1 m * Part3A.chi n2 m = 0 := fun m hm => by
    rw [Part3A.chi_even n1 m hm, zero_mul]
  have hZ := Part3A.abs_partial_sum_le_of_periodic (f := fun m => Part3A.chi n1 m * Part3A.chi n2 m)
    (P := 4 * n1 * n2) (by have := hp1.pos; have := hp2.pos; positivity)
    ⟨2 * n1 * n2, by ring⟩
    (Part3A.chi_prod_periodic n1 n2) hrange heven
    (Part3A.chi_prod_period_sum_zero hp1 hp2 h1 h2 hne) N
  have hdiv : ((4 * n1 * n2 : ℕ) : ℤ) / 4 = ((n1 * n2 : ℕ) : ℤ) := by
    rw [show ((4 * n1 * n2 : ℕ) : ℤ) = 4 * ((n1 * n2 : ℕ) : ℤ) by push_cast; ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have hZ' : |∑ k ∈ Finset.range N, Part3A.chi n1 k * Part3A.chi n2 k| ≤ ((n1 * n2 : ℕ) : ℤ) :=
    le_trans hZ (le_of_eq hdiv)
  have hR : ((|∑ k ∈ Finset.range N, Part3A.chi n1 k * Part3A.chi n2 k| : ℤ) : ℝ) ≤
      (((n1 * n2 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hZ'
  simpa [Int.cast_abs, Int.cast_sum] using hR

private lemma chi_abs_le_one (n m : ℕ) : |(Part3A.chi n m : ℝ)| ≤ 1 := by
  rcases Part3A.chi_range n m with h | h | h <;> simp [h]

private lemma per_exception_L_bounds {n : ℕ} (hn : Erdos1140.Erdos1140Prop n) (hn_gt : 10 ^ 10 < n) :
    n.Prime ∧ (n % 8 = 5 ∨ n % 8 = 7) ∧
    0 < Lχ (Part3A.chi n) 1 ∧
    Lχ (Part3A.chi n) 1 ≤ (405 / 100 : ℝ) * Real.log (8 * (n : ℝ)) / Real.sqrt (8 * (n : ℝ)) := by
  have hn199 : 199 < n := by omega
  obtain ⟨hnp, hshape_raw⟩ := Part12.shape_classification hn hn199
  have hn57 : n % 8 = 5 ∨ n % 8 = 7 := by
    rcases hshape_raw with ⟨h5, _⟩ | ⟨h7, _⟩
    · exact Or.inl h5
    · exact Or.inr h7
  have hn_odd : n % 2 = 1 := by omega
  have hn2 : n ≠ 2 := by omega
  have hshape : (∃ t : ℕ, 2 * n = t ^ 2 + 1 ∧ t % 2 = 1) ∨
      (∃ y : ℕ, n = 8 * y ^ 2 - 1 ∧ 1 ≤ y) := by
    rcases hshape_raw with ⟨_, t, ht_odd, ht_eq⟩ | ⟨_, y, hy_pos, hy_eq⟩
    · exact Or.inl ⟨t, ht_eq, Nat.odd_iff.mp ht_odd⟩
    · exact Or.inr ⟨y, hy_eq, by omega⟩
  have hF : ∀ N : ℕ, |∑ k ∈ Finset.range N, (Part3A.chi n k : ℝ)| ≤ 2 * (n : ℝ) :=
    chi_partial_sum_bound hnp hn2
  have habs : ∀ m : ℕ, |(Part3A.chi n m : ℝ)| ≤ 1 := chi_abs_le_one n
  have ha_nn : ∀ m, 0 ≤ convOne (Part3A.chi n) m :=
    Part3B.convOne_nonneg (Part3A.chi_one n) (Part3A.chi_mul n) (Part3A.chi_range n)
  have ha_sq : ∀ k, 0 < k → 1 ≤ convOne (Part3A.chi n) (k ^ 2) :=
    fun k hk => Part3B.convOne_sq_pos (Part3A.chi_one n) (Part3A.chi_mul n) (Part3A.chi_range n) hk
  have ha_mul2n : ∀ i j m, Nat.Coprime m (2 * n) →
      convOne (Part3A.chi n) (2 ^ i * n ^ j * m) = convOne (Part3A.chi n) m :=
    Part3B.convOne_mul_two_n_pow hnp hn2 (Part3A.chi_one n) (Part3A.chi_mul n)
      (Part3A.chi_even n 2 dvd_rfl) (Part3A.chi_dvd_n hnp dvd_rfl)
  have hL_pos : 0 < Lχ (Part3A.chi n) 1 :=
    Part4A.L_one_pos (M := 2 * (n : ℝ)) (by positivity) hF habs ha_nn ha_sq
      (fun hs => Part3D.Lχ_tendsto_and_tail (by positivity) hF hs)
      (Part3D.hyperbola_limit (by positivity) hF habs)
  obtain ⟨u0, v0, hu0, hv0, hpell, hε1, hε_lt⟩ := Part3D.exists_pell_unit hn199 hshape
  have hnz : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ n → Part3A.chi n p ≠ 0 := by
    intro p hp hp2 hpn
    have _ : Fact p.Prime := ⟨hp⟩
    have hleg := Part3A.chi_prime_eq_legendre hnp hn57 hp hp2 hpn
    rw [hleg]
    intro h0
    rw [legendreSym.eq_zero_iff] at h0
    have hdvd_int : (p : ℤ) ∣ 2 * (n : ℤ) := by
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hdvd_nat : p ∣ 2 * n := by exact_mod_cast hdvd_int
    rcases hp.dvd_mul.mp hdvd_nat with h2 | hn'
    · exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
    · exact hpn ((hnp.eq_one_or_self_of_dvd p hn').resolve_left hp.ne_one)
  have hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ n → Part3A.chi n p = 1 →
      ∃ b0 : ℕ, b0 ^ 2 % p = (2 * n) % p := by
    intro p hp hp2 hpn hchi1
    have _ : Fact p.Prime := ⟨hp⟩
    have hleg := Part3A.chi_prime_eq_legendre hnp hn57 hp hp2 hpn
    rw [hleg] at hchi1
    have hsq : IsSquare ((2 * (n : ℤ) : ℤ) : ZMod p) :=
      (legendreSym.eq_one_iff p (by
        intro h0
        have hdvd_int : (p : ℤ) ∣ 2 * (n : ℤ) := by
          rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        have hdvd_nat : p ∣ 2 * n := by exact_mod_cast hdvd_int
        rcases hp.dvd_mul.mp hdvd_nat with h2 | hn'
        · exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
        · exact hpn ((hnp.eq_one_or_self_of_dvd p hn').resolve_left hp.ne_one))).mp hchi1
    obtain ⟨r, hr⟩ := hsq
    refine ⟨r.val, ?_⟩
    have hz : ((r.val ^ 2 : ℕ) : ZMod p) = ((2 * n : ℕ) : ZMod p) := by
      push_cast
      rw [ZMod.natCast_zmod_val, sq, ← hr]
      push_cast; ring
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
  set ε : ℝ := (u0 : ℝ) + (v0 : ℝ) * Real.sqrt (2 * (n : ℝ))
  have hcop_bound : ∀ Y : ℕ, 1 ≤ Y →
      (∑ m' ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m (2 * n)),
        (convOne (Part3A.chi n) m' : ℝ)) ≤
        (Y : ℝ) * Real.log ε / Real.sqrt (2 * (n : ℝ)) + 4 * (ε + 2) * Real.sqrt (Y : ℝ) := by
    intro Y hY
    have hle1 : (∑ m' ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m (2 * n)),
          (convOne (Part3A.chi n) m' : ℝ)) ≤
        ∑ m' ∈ (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m (2 * n)), (rootConv n m' : ℝ) := by
      refine Finset.sum_le_sum fun m' hm' => ?_
      have hm'_mem := Finset.mem_filter.mp hm'
      have hm'_pos : 0 < m' := by have := (Finset.mem_Icc.mp hm'_mem.1).1; omega
      have hle_int := Part3B.convOne_le_rootConv hnp (Part3A.chi_one n) (Part3A.chi_mul n)
        (Part3A.chi_range n) hnz hroot hm'_pos hm'_mem.2
      exact_mod_cast hle_int
    have hle2 := Part3D.sum_coprime_rootConv_le hn199 hn_odd hY
      (fun hp hp2 hsize y => Part12.zero_split hn hp hp2 hsize y)
      (fun A B C hA hdisc => Part3B.sl2_reduce_to_small hn_odd A B C hA hdisc)
      hu0 hv0 hpell
      (fun hA hB hε hYr S hS => Part3C.sector_card_bound_x_odd hA hB hε hYr S hS)
      (fun hA hB hε hYr S hS => Part3C.sector_card_bound_y_odd hA hB hε hYr S hS)
    exact le_trans hle1 hle2
  have hasym : ∀ X : ℕ, 1 ≤ X →
      (∑ m ∈ Finset.Icc 1 X, (convOne (Part3A.chi n) m : ℝ)) ≤
        (4 * (n : ℝ) / ((n : ℝ) - 1) * Real.log ε / Real.sqrt (8 * (n : ℝ))) * (X : ℝ) +
        (32 * (ε + 2)) * Real.sqrt (X : ℝ) :=
    fun X hX => Part3D.sum_convOne_le_asymptotic hnp hn199 hε1 ha_nn ha_mul2n hcop_bound X hX
  have hL_up := Part3D.L_one_upper_from_asymptotic hn199 (M := 2 * (n : ℝ)) (by positivity)
    hε1 hε_lt hF habs hasym
  exact ⟨hnp, hn57, hL_pos, hL_up⟩

private lemma no_two_large_exceptions {n1 n2 : ℕ}
    (h1 : Erdos1140.Erdos1140Prop n1) (h2 : Erdos1140.Erdos1140Prop n2)
    (hn1 : 10 ^ 10 < n1) (hn12 : n1 < n2) : False := by
  have hn2 : 10 ^ 10 < n2 := lt_trans hn1 hn12
  obtain ⟨hp1, h1_57, hL1_pos, hL1_up⟩ := per_exception_L_bounds h1 hn1
  obtain ⟨hp2, h2_57, hL2_pos, hL2_up⟩ := per_exception_L_bounds h2 hn2
  have hn1_ne2 : n1 ≠ 2 := by omega
  have hn2_ne2 : n2 ≠ 2 := by omega
  have hne : n1 ≠ n2 := ne_of_lt hn12
  set χ1 : ℕ → ℤ := Part3A.chi n1
  set χ2 : ℕ → ℤ := Part3A.chi n2
  have hF1 : ∀ N : ℕ, |∑ k ∈ Finset.range N, (χ1 k : ℝ)| ≤ 2 * (n1 : ℝ) :=
    chi_partial_sum_bound hp1 hn1_ne2
  have hF2 : ∀ N : ℕ, |∑ k ∈ Finset.range N, (χ2 k : ℝ)| ≤ 2 * (n2 : ℝ) :=
    chi_partial_sum_bound hp2 hn2_ne2
  have hF12 : ∀ N : ℕ, |∑ k ∈ Finset.range N, ((χ1 k * χ2 k : ℤ) : ℝ)| ≤ ((n1 * n2 : ℕ) : ℝ) :=
    chi_prod_partial_sum_bound hp1 hp2 h1_57 h2_57 hne
  have habs1 : ∀ m : ℕ, |(χ1 m : ℝ)| ≤ 1 := chi_abs_le_one n1
  have habs2 : ∀ m : ℕ, |(χ2 m : ℝ)| ≤ 1 := chi_abs_le_one n2
  have habs12 : ∀ m : ℕ, |((χ1 m * χ2 m : ℤ) : ℝ)| ≤ 1 := by
    intro m
    rcases Part3A.chi_range n1 m with a | a | a <;> rcases Part3A.chi_range n2 m with b | b | b <;>
      simp [χ1, χ2, a, b]
  have hL1_conv : ∀ {s : ℝ}, 0 < s →
      Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (χ1 m : ℝ) / (m : ℝ) ^ s) atTop (nhds (Lχ χ1 s)) ∧
      ∀ N : ℕ, 1 ≤ N → |Lχ χ1 s - ∑ m ∈ Finset.Icc 1 N, (χ1 m : ℝ) / (m : ℝ) ^ s| ≤
        2 * (2 * (n1 : ℝ)) / ((N + 1 : ℕ) : ℝ) ^ s :=
    fun hs => Part3D.Lχ_tendsto_and_tail (by positivity) hF1 hs
  have hL2_conv := Part3D.Lχ_tendsto_and_tail (M := 2 * (n2 : ℝ)) (by positivity) hF2 zero_lt_one
  have hL12_conv := Part3D.Lχ_tendsto_and_tail (f := fun m => χ1 m * χ2 m)
    (M := ((n1 * n2 : ℕ) : ℝ)) (by positivity) hF12 zero_lt_one
  have ha1_nn : ∀ m, 0 ≤ convOne χ1 m :=
    Part3B.convOne_nonneg (Part3A.chi_one n1) (Part3A.chi_mul n1) (Part3A.chi_range n1)
  have ha1_2pow : ∀ e, convOne χ1 (2 ^ e) = 1 :=
    Part3B.convOne_two_pow (Part3A.chi_one n1) (Part3A.chi_mul n1) (Part3A.chi_even n1 2 dvd_rfl)
  have hM1_ge2 : (2 : ℝ) ≤ 2 * (n1 : ℝ) := by
    have : (1 : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hp1.pos
    linarith
  by_cases h49 : 0 ≤ Lχ χ1 (49 / 50 : ℝ)
  · have hZ := Part4A.Ztilde_props (s := (49 / 50 : ℝ)) (by norm_num) (by norm_num)
    exact Part4B.case1_contradiction hn1 ha1_nn ha1_2pow hL1_up h49 hZ.2.1
      (fun Y hY => Part4A.master_A1_bound hM1_ge2 hF1 habs1 hL1_conv (by norm_num) (by norm_num) hY)
  · have hcont : ContinuousOn (Lχ χ1) (Set.Icc (1 / 2 : ℝ) 1) :=
      Part4A.Lχ_continuousOn (M := 2 * (n1 : ℝ)) (by positivity) hL1_conv
    obtain ⟨β, hβ_lo, hβ_hi, hL1_zero⟩ :=
      Part4A.exists_zero_Ioo_of_neg_pos hcont (lt_of_not_ge h49) hL1_pos
    obtain ⟨hc_nn, hc_2pow⟩ := Part4B.cSeq_nonneg_and_two_pow
      (Part3A.chi_one n1) (Part3A.chi_mul n1) (Part3A.chi_range n1) (Part3A.chi_even n1 2 dvd_rfl)
      (Part3A.chi_one n2) (Part3A.chi_mul n2) (Part3A.chi_range n2) (Part3A.chi_even n2 2 dvd_rfl)
      (fun a b hcop => Part3B.convOne_mul_coprime (Part3A.chi_mul n1) hcop)
      (fun hp e => Part3B.convOne_prime_pow (Part3A.chi_one n1) (Part3A.chi_mul n1) hp e)
      ha1_nn
    have hM12_ge1 : 1 ≤ n1 * n2 := by have := hp1.pos; have := hp2.pos; nlinarith
    have hL12_up : |Lχ (fun m => χ1 m * χ2 m) 1| ≤ (1 / 2 : ℝ) * Real.log ((n1 * n2 : ℕ) : ℝ) + 3 := by
      refine Part4B.L_chi12_upper hM12_ge1 habs12
        (fun m hm => by dsimp only [χ1]; rw [Part3A.chi_even n1 m hm, zero_mul]) ?_
        (Part4A.sum_odd_inv_le hM12_ge1)
      simpa [Real.rpow_one] using hL12_conv.2 (n1 * n2) hM12_ge1
    have hmaster : ∀ Y : ℝ, 4 * (2 * (n1 : ℝ)) ≤ Y →
        |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (convOne χ1 m : ℝ) * (m : ℝ) ^ (-β)) -
          Y ^ (1 - β) / (1 - β) * Lχ χ1 1| ≤
          Real.sqrt (2 * (n1 : ℝ)) * Y ^ ((1 / 2 : ℝ) - β) * (4 * Real.log Y + 8) := by
      intro Y hY
      have hm := Part4A.master_A1_bound hM1_ge2 hF1 habs1 hL1_conv (by linarith) hβ_hi hY
      simpa [hL1_zero] using hm
    have hdiff_quot : 1 - (1 / 2000 : ℝ) < β →
        Lχ χ1 1 / (1 - β) ≤ (8 * (n1 : ℝ)) ^ (1 / 2000 : ℝ) *
          ((1 / 4 : ℝ) * (Real.log (8 * (n1 : ℝ))) ^ 2 + (1 / 2 : ℝ) * Real.log (8 * (n1 : ℝ)) + 1) := by
      intro hβ_close
      have hM_nat_cast : ((2 * n1 : ℕ) : ℝ) = 2 * (n1 : ℝ) := by push_cast; ring
      have hU_eq : 4 * ((2 * n1 : ℕ) : ℝ) = 8 * (n1 : ℝ) := by push_cast; ring
      have hdq := Part4A.diff_quot_bound (M_nat := 2 * n1) (by omega)
        (fun N => by rw [hM_nat_cast]; exact hF1 N) habs1 (Part3A.chi_even n1)
        (fun hs => by rw [hM_nat_cast]; exact hL1_conv hs) hβ_close hβ_hi hL1_zero
      dsimp only at hdq; rw [hU_eq] at hdq; exact hdq
    have hM2_ge1 : (1 : ℝ) ≤ 2 * (n2 : ℝ) := by
      have : (1 : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hp2.pos
      linarith
    have hM2_le : 2 * (n2 : ℝ) ≤ ((n1 * n2 : ℕ) : ℝ) := by
      have hnat : 2 * n2 ≤ n1 * n2 := by nlinarith
      have hR : ((2 * n2 : ℕ) : ℝ) ≤ ((n1 * n2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR ⊢; linarith
    have hM12_le : ((n1 * n2 : ℕ) : ℝ) ≤ (2 * (n2 : ℝ)) ^ 2 := by
      have hnat : n1 * n2 ≤ 4 * n2 * n2 := by nlinarith
      have hR : ((n1 * n2 : ℕ) : ℝ) ≤ ((4 * n2 * n2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hsq : (2 * (n2 : ℝ)) ^ 2 = 4 * (n2 : ℝ) * (n2 : ℝ) := by ring
      push_cast at hR ⊢; linarith
    have hzero2 : χ2 0 = 0 := Part3A.chi_even n2 0 (dvd_zero 2)
    have hzero12 : χ1 0 * χ2 0 = 0 := by dsimp only [χ1]; rw [Part3A.chi_even n1 0 (dvd_zero 2), zero_mul]
    have hB2 : ∀ T : ℕ, 1 ≤ T → |∑ d ∈ Finset.Icc 1 T, (Part4B.b2Seq χ1 χ2 d : ℝ)| ≤
        (5 * Real.sqrt ((2 * (n2 : ℝ)) * ((n1 * n2 : ℕ) : ℝ))) * Real.sqrt (T : ℝ) := by
      intro T hT
      have h := Part4B.B2_bound hM2_ge1 hM2_le hM12_le hF2 hF12 habs2 habs12 hzero2 hzero12
        Part4A.sum_inv_sqrt_le T hT
      rw [Real.sqrt_mul (by positivity), ← mul_assoc] at h
      exact h
    have hb2_tail : ∀ W : ℕ, 1 ≤ W →
        |Lχ χ2 1 * Lχ (fun m => χ1 m * χ2 m) 1 -
          ∑ d ∈ Finset.Icc 1 W, (Part4B.b2Seq χ1 χ2 d : ℝ) / (d : ℝ)| ≤
          5 * (5 * Real.sqrt ((2 * (n2 : ℝ)) * ((n1 * n2 : ℕ) : ℝ))) / Real.sqrt (W : ℝ) := by
      intro W hW
      exact Part4B.b2_div_tail_and_prod hM2_ge1 hM2_le hM12_le hF2 hF12 habs2 habs12 hzero2 hzero12
        (by simpa [Real.rpow_one] using hL2_conv.1)
        (by simpa [Real.rpow_one] using hL12_conv.1)
        (fun {_ _ _} hM hF' {_ _} hAB hanti hB => Part3D.abel_decreasing_bound hM hF' hAB hanti hB)
        Part4A.sum_inv_sqrt_le hW
    have hb2_abs_sqrt : ∀ W : ℕ, 1 ≤ W →
        ∑ d ∈ Finset.Icc 1 W, |(Part4B.b2Seq χ1 χ2 d : ℝ)| / Real.sqrt (d : ℝ) ≤
          2 * Real.sqrt (W : ℝ) * (Real.log (W : ℝ) + 1) :=
      fun W hW => Part4B.sum_abs_b2_div_sqrt habs2 habs12
        Part4A.sum_inv_sqrt_le (fun N hN => Part4A.sum_inv_le_log_add_one hN) hW
    exact Part4B.case2_contradiction hn1 hn12 ha1_nn hc_nn hc_2pow hL1_pos hL2_pos hL1_up hL2_up
      hL12_up hβ_lo hβ_hi hL1_zero hmaster hdiff_quot hB2 hb2_tail hb2_abs_sqrt

theorem erdos_1140_at_most_one_exception_proof :
    ({n : ℕ | Erdos1140.Erdos1140Prop n} \ {2, 5, 7, 13, 31, 61, 181, 199}).Subsingleton := by
  intro a ha b hb
  by_contra hne
  have ha_gt : 10 ^ 10 < a := by
    by_contra hle
    exact ha.2 (Part12.classified_le_1e10 ha.1 (not_lt.mp hle))
  have hb_gt : 10 ^ 10 < b := by
    by_contra hle
    exact hb.2 (Part12.classified_le_1e10 hb.1 (not_lt.mp hle))
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact no_two_large_exceptions ha.1 hb.1 ha_gt hab
  · exact no_two_large_exceptions hb.1 ha.1 hb_gt hba

end OMA.Erdos1140Proof

theorem OMA.solution : type_of% @Erdos1140.erdos_1140.variants.at_most_one_exception :=
  OMA.Erdos1140Proof.erdos_1140_at_most_one_exception_proof
