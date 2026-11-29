import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1

/-!
The dyadic exponent is already 896 modulo 1792, so modulo 1024 it is
128, 384, 640, or 896. Each residue gets its own upper bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1_H1_R1

private theorem mod1024_of_mod1792 {a : ℕ} (h : a % 1792 = 896) :
    a % 1024 = 128 ∨ a % 1024 = 384 ∨ a % 1024 = 640 ∨ a % 1024 = 896 := by
  have ha : a = 1792 * (a / 1792) + 896 := by
    have hdiv := (Nat.div_add_mod a 1792).symm
    rwa [h] at hdiv
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    (256 ∣ n.factorization 10753 ∧ n.factorization 10753 % 2048 ≠ 1024) →
    padicValNat 2 n % 1024 = 128 → padicValNat 2 n ≤ A
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    (256 ∣ n.factorization 10753 ∧ n.factorization 10753 % 2048 ≠ 1024) →
    padicValNat 2 n % 1024 = 384 → padicValNat 2 n ≤ A
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    (256 ∣ n.factorization 10753 ∧ n.factorization 10753 % 2048 ≠ 1024) →
    padicValNat 2 n % 1024 = 640 → padicValNat 2 n ≤ A
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card + 3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 →
      (∃ p ∈ T, p ∣ 2 ^ padicValNat 2 n + 1 ∧ p % 3 = 2) ∧
      ∀ p ∈ T, p % 3 = 2 → Even (n.factorization p)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ padicValNat 2 n →
    2501 / 2500 < (∏ p ∈ S, (1 + 5 / (p : ℚ))) → S.card ≤ 20 → 10753 ∈ S →
    10753 ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    9 ≤ S.card → S.card ≤ 17 → padicValNat 2 n % 1792 = 896 →
    ¬ 5 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → ¬ 19 ∣ padicValNat 2 n →
    (256 ∣ n.factorization 10753 ∧ n.factorization 10753 % 2048 ≠ 1024) →
    padicValNat 2 n % 1024 = 896 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hT h16 h64 h31 hsmall
    h223 h991 h1783 hge hthick hc20 hmem hdiv h256 hP h16f h128ne h256ne hQ h8f
    hc9 hc17 h1792 hn5 hn9 hn19 h10753
  rcases mod1024_of_mod1792 h1792 with h | h | h | h
  · exact (h1 n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hT h16 h64 h31 hsmall
    h223 h991 h1783 hge hthick hc20 hmem hdiv h256 hP h16f h128ne h256ne hQ h8f
    hc9 hc17 h1792 hn5 hn9 hn19 h10753 h).trans (le_max_left _ _)
  · exact (h2 n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hT h16 h64 h31 hsmall
    h223 h991 h1783 hge hthick hc20 hmem hdiv h256 hP h16f h128ne h256ne hQ h8f
    hc9 hc17 h1792 hn5 hn9 hn19 h10753 h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hT h16 h64 h31 hsmall
    h223 h991 h1783 hge hthick hc20 hmem hdiv h256 hP h16f h128ne h256ne hQ h8f
    hc9 hc17 h1792 hn5 hn9 hn19 h10753 h).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (h4 n hn hsq S hs hfloor hprod h4d h3n h5 h7 h19 hT h16 h64 h31 hsmall
    h223 h991 h1783 hge hthick hc20 hmem hdiv h256 hP h16f h128ne h256ne hQ h8f
    hc9 hc17 h1792 hn5 hn9 hn19 h10753 h).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H1_R1_H1_R1
