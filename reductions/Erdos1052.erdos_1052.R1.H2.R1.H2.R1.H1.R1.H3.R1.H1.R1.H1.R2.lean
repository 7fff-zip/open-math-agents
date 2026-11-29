import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
A bounded number of simple odd prime factors suffices in either dyadic stratum.
The admissibility inequality makes the abundancy of the repeated odd prime
powers tend uniformly to 1 as their number grows. With bounded simple support,
their abundancy product has a uniform gap below 2. For large 2-adic valuation
these two facts bound the repeated support, so fixed-rank finiteness applies.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2

open scoped BigOperators
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (finite_card_primeFactors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
  (adm_hY prod_one_add_mul_le)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n;
  Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    64 ∣ a →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    ((n.primeFactors.erase 2) \ S).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n;
  Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    (a % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧
       (128 ∣ n.factorization 65537 ∨ (n.factorization 65537 % 32 = 16 ∧
          4365089 ∈ S ∧ Even (n.factorization 4365089) ∧
          38899171806337 ∈ S ∧ 731762088686190817 ∈ S))) →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    ((n.primeFactors.erase 2) \ S).card ≤ A

section

-- Product separation argument from @Pixelstorm44 in
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R3.
private theorem product_tail_loss (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : ∀ p ∈ s, x ≤ f p) :
    x * (∏ p ∈ s, (f p+1)) ≤ x * (∏ p ∈ s, f p) + s.card * (∏ p ∈ s, (f p+1)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    have hi := ih (fun z hz => hx z (Finset.mem_insert_of_mem hz))
    have hxy := hx y (Finset.mem_insert_self ..)
    simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
    nlinarith only [Nat.mul_le_mul_right (f y) hi,
      Nat.mul_le_mul_right (∏ z ∈ s, (f z+1)) (show x ≤ f y+1 by omega),
      Nat.zero_le (s.card * ∏ z ∈ s, (f z+1))]

/-- Products of bounded length lying strictly below a fixed positive rational
have a uniform gap from it, even if the components are unbounded. -/
private theorem product_separation (k M : ℕ) : ∃ C : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ),
    s.card ≤ k → a ≤ M → b ≤ M →
    let U := ∏ p ∈ s, (f p+1)
    let V := ∏ p ∈ s, f p
    a*U < b*V → U ≤ C*(b*V-a*U) := by
  induction k generalizing M with
  | zero =>
    refine ⟨1, fun s f a b hk _ _ => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.prod_empty, mul_one, one_mul]
    omega
  | succ k ih =>
    let T := 2*(k+1)*M
    obtain ⟨C,hC⟩ := ih (M*(T+1))
    refine ⟨max 2 ((T+1)*C), fun s f a b hk ha hb => ?_⟩
    dsimp only
    intro h
    by_cases hex : ∃ p ∈ s, f p ≤ T
    · obtain ⟨p,hp,hpT⟩ := hex
      rw [← Finset.mul_prod_erase s (fun i => f i+1) hp,
          ← Finset.mul_prod_erase s f hp] at h ⊢
      have hrem := hC (s.erase p) f (a*(f p+1)) (b*f p)
        (by rw [Finset.card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
        (by simpa only [mul_assoc] using h)
      have hmul := Nat.mul_le_mul (show f p+1 ≤ T+1 by omega) hrem
      simp only [mul_assoc] at *
      exact hmul.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..))
    · let U := ∏ p ∈ s, (f p+1)
      let V := ∏ p ∈ s, f p
      change a*U < b*V at h
      change U ≤ _*(b*V-a*U)
      have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => Nat.le_succ (f p))
      have hab : a < b := by
        by_contra! hba
        exact (not_lt_of_ge (Nat.mul_le_mul hba hVU)) h
      have hcut := Nat.mul_le_mul_left (2*(k+1)) hb
      have hg := product_tail_loss s f (2*b*(k+1)) (fun p hp => by
        have hn : ¬ f p ≤ T := fun h => hex ⟨p,hp,h⟩
        dsimp [T] at hn
        nlinarith only [hn,hcut])
      change 2*b*(k+1)*U ≤ 2*b*(k+1)*V+s.card*U at hg
      have hcancel : (k+1)*(2*b*U) ≤ (k+1)*(2*b*V+U) := by
        nlinarith only [hg,Nat.mul_le_mul_right U hk]
      have h2 := Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos k)
      have h3 := Nat.mul_le_mul_right U (show a+1 ≤ b from hab)
      have hd := Nat.sub_add_cancel (Nat.le_of_lt h)
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 2 ((T+1)*C)))
      nlinarith only [h2,h3,hd]

private theorem repeated_product_bound {n D : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hD : 0 < D) (hcard : D ≤ S.card + 3)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ n.factorization z) ≤ 1 + 1 / (D : ℚ) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hY := adm_hY (N := S)
    (fun z hz => ⟨((hS z).mp hz).1, hadm z hz⟩) hprod
  calc
    _ ≤ ∏ z ∈ S, (1 + 1 / (D : ℚ) * (4 / (z : ℚ))) := by
      refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
      obtain ⟨hzp, _, hzd⟩ := (hS z).mp hz
      have he := (hzp.pow_dvd_iff_le_factorization hn).mp hzd
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hzD : (D : ℚ) ≤ z := by exact_mod_cast hcard.trans (hadm z hz).2
      have hz2 : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (z : ℚ) ^ 2) hz2
      have hsmall := one_div_le_one_div_of_le hDq hzD
      have hmul := mul_le_mul_of_nonneg_right hsmall (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
      rw [show (1 : ℚ) / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) by ring] at hinv
      have hnonneg : (0 : ℚ) ≤ (1 / (D : ℚ)) * (1 / (z : ℚ)) := by positivity
      rw [show (4 : ℚ) / (z : ℚ) = 4 * (1 / (z : ℚ)) by ring]
      linarith
    _ ≤ 1 + 1 / (D : ℚ) * ((∏ z ∈ S, (1 + 4 / (z : ℚ))) - 1) :=
      prod_one_add_mul_le S (fun z => 4 / (z : ℚ)) _ (by positivity)
        ((div_le_one hDq).2 (by exact_mod_cast show 1 ≤ D from hD)) (fun _ _ => by positivity)
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℚ) ≤ 1 / (D : ℚ))
      have : (0 : ℚ) ≤ 1 / (D : ℚ) := by positivity
      linarith

private theorem simple_support_bound (k : ℕ) : ∃ A : ℕ, ∀ {n : ℕ} {S : Finset ℕ},
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ((n.primeFactors.erase 2) \ S).card ≤ k → padicValNat 2 n ≤ A := by
  obtain ⟨C, hC⟩ := product_separation k 2
  let D := 4 * (C + 1)
  have hD : 0 < D := by omega
  have fin := (Set.finite_Iic (1 + D + k)).biUnion fun j _ => finite_card_primeFactors j
  obtain ⟨B, hB⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨max D B, fun {n S} hn hS hadm hprod hsmall => ?_⟩
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2) \ S
  have hn0 := hn.2.ne'
  have hcover : n.primeFactors ⊆ insert 2 (S ∪ P) := by
    intro p hp
    by_cases hp2 : p = 2
    · simp [hp2]
    by_cases hpS : p ∈ S
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hpS)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hp⟩, hpS⟩))
  by_cases ha : a ≤ D
  · exact ha.trans (le_max_left ..)
  by_cases hsc : S.card ≤ D
  · have hcard := (Finset.card_le_card hcover).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)))
    have hcard' : n.primeFactors.card ≤ 1 + D + k := by dsimp [P] at hcard; omega
    have hmem : n ∈ ⋃ j ∈ Set.Iic (1 + D + k),
        {m | Erdos1052.IsUnitaryPerfect m ∧ m.primeFactors.card = j} :=
      Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hcard') ⟨hn, rfl⟩
    exact (hB ⟨n, hmem, rfl⟩).trans (le_max_right ..)
  have h2 : 2 ∣ n := by
    apply (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr
    rw [Nat.factorization_def n Nat.prime_two]
    change 1 ≤ a
    omega
  have hS' : (n.primeFactors.erase 2).filter (fun z => z ∈ S) = S := by
    ext z
    refine ⟨fun hz => (Finset.mem_filter.mp hz).2, fun hz => ?_⟩
    obtain ⟨hzp, hz2, hzd⟩ := (hS z).mp hz
    have hzn : z ∣ n := (dvd_pow_self z (by decide : (2 : ℕ) ≠ 0)).trans hzd
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz2,
      Nat.mem_primeFactors.mpr ⟨hzp, hzn, hn0⟩⟩, hz⟩
  have hP' : (n.primeFactors.erase 2).filter (fun z => z ∉ S) = P := by ext z; simp [P]
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    have hrpos := hrp.factorization_pos_of_dvd hn0 hrd
    have hlt : ¬ 2 ≤ n.factorization r := fun he =>
      hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have hpP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors hpn, hp2⟩
  let K := ∏ z ∈ S, z ^ n.factorization z
  let L := ∏ z ∈ S, (1 + z ^ n.factorization z)
  let U := ∏ p ∈ P, (p + 1)
  let V := ∏ p ∈ P, p
  have hK : 0 < K := Finset.prod_pos fun z hz => pow_pos ((hS z).mp hz).1.pos _
  have hKL : K ≤ L := Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hV : 0 < V := Finset.prod_pos fun p hp => (hpP p hp).1.pos
  have bal := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance (N := S) hn h2 hs
  rw [hS', hP', Nat.factorization_def n Nat.prime_two] at bal
  change (2 ^ a + 1) * L * U = 2 ^ (a + 1) * K * V at bal
  have hUV : U < 2 * V := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hpP hK hKL bal
    (Subset.rfl : P ⊆ P)
  have hgap : (C + 1) * U ≤ 2 * C * V := by
    have h := hC P id 1 2 hsmall (by decide) (by decide)
    change 1 * U < 2 * V → U ≤ C * (2 * V - 1 * U) at h
    simp only [one_mul] at h
    have hh := h hUV
    have hsub := Nat.sub_add_cancel hUV.le
    nlinarith only [hh, congrArg (fun x : ℕ => C * x) hsub]
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hVq : (0 : ℚ) < V := by exact_mod_cast hV
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hgapq : (U : ℚ) / V ≤ 2 * C / ((C : ℚ) + 1) := by
    rw [div_le_div_iff₀ hVq (by positivity)]
    have := (show ((C : ℚ) + 1) * U ≤ 2 * C * V by exact_mod_cast hgap)
    linarith
  have hkern : (L : ℚ) / K ≤ 1 + 1 / (D : ℚ) := by
    calc
      (L : ℚ) / K = ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ n.factorization z) := by
        dsimp only [K, L]
        push_cast
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun z hz => ?_
        have hz0 : (0 : ℚ) < z := by exact_mod_cast ((hS z).mp hz).1.pos
        field_simp
        <;> ring
      _ ≤ _ := repeated_product_bound hn0 hD (by omega) hS hadm hprod
  have haD : D ≤ 2 ^ a := (le_of_lt (by omega : D < a)).trans
    (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
  have hpow : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hpowD : (D : ℚ) ≤ (2 : ℚ) ^ a := by exact_mod_cast haD
  have hpowKer : (1 : ℚ) + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (D : ℚ) :=
    add_le_add_right (one_div_le_one_div_of_le hDq hpowD) 1
  have er : (1 + 1 / (2 : ℚ) ^ a) * ((L : ℚ) / K) * ((U : ℚ) / V) = 2 := by
    have hbalq : ((2 : ℚ) ^ a + 1) * L * U = (2 : ℚ) ^ (a + 1) * K * V := by
      exact_mod_cast bal
    field_simp
    rw [pow_succ] at hbalq
    linarith
  have hupper : (1 + 1 / (2 : ℚ) ^ a) * ((L : ℚ) / K) * ((U : ℚ) / V) ≤
      (1 + 1 / (D : ℚ)) ^ 2 * (2 * C / ((C : ℚ) + 1)) := by
    rw [pow_two]
    exact mul_le_mul (mul_le_mul hpowKer hkern (by positivity) (by positivity)) hgapq
      (by positivity) (by positivity)
  have hstrict : (1 + 1 / (D : ℚ)) ^ 2 * (2 * C / ((C : ℚ) + 1)) < 2 := by
    have hDeq : (D : ℚ) = 4 * ((C : ℚ) + 1) := by dsimp [D]; push_cast; ring
    field_simp
    rw [hDeq]
    nlinarith [sq_nonneg (C : ℚ), Nat.cast_nonneg (α := ℚ) C]
  linarith

end

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  obtain ⟨A, hA⟩ := simple_support_bound (max K1 K2)
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hadm hprod hd4 h3 h5 h7 h19 hN hd16 hm h31 hlow
    h607 h223 h433 h991 h1213 h1783 h3967 hcase hs3967 hcut
  apply hA hn hS hadm hprod
  rcases hcase with h64 | h16
  · exact (h1 n hn hsq S hS hadm hprod hd4 h3 h5 h7 h19 hN hd16 hm h31 hlow
      h607 h223 h433 h991 h1213 h1783 h3967 h64 hs3967 hcut).trans (le_max_left ..)
  · exact (h2 n hn hsq S hS hadm hprod hd4 h3 h5 h7 h19 hN hd16 hm h31 hlow
      h607 h223 h433 h991 h1213 h1783 h3967 h16 hs3967 hcut).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2
