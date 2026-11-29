import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1

-- Credit: @peimanbb-dotcom
-- Divide 3^e + 1 by its forced factor 10. If the cofactor is prime,
-- descend once more to its successor. If composite, retain its own weights.
-- In both cases its 5-weight vanishes, which removes every prime divisor
-- q with 5 dividing q+1 and excludes e = 254 modulo 508.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a c : ℕ, 200 < e → e % 4 = 2 →
    5 ∣ 3 ^ e + 1 → a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    3 ^ e + 1 = 10 * c → 5 < c → c.Prime →
    (∀ q : ℕ, q.Prime → 5 ≤ q → 5 ∣ q + 1 → ¬ q ∣ c ∧ ¬ q ∣ 2 ^ a + 1) →
    e % 508 ≠ 254 →
    W 2 (2 ^ a + 1) + W 2 (c + 1) + 1 = a →
    W 3 (2 ^ a + 1) + W 3 (c + 1) + 1 = e →
    W 5 (2 ^ a + 1) = 0 → W 5 (c + 1) = 0 →
    (∀ p : ℕ, p.Prime → 5 < p →
      W p (2 ^ a + 1) + W p (c + 1) + (if p = c then 1 else 0) ≤ 1) → e ≤ K

def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a c : ℕ, 200 < e → e % 4 = 2 →
    5 ∣ 3 ^ e + 1 → a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    3 ^ e + 1 = 10 * c → 5 < c → ¬ c.Prime →
    (∀ q : ℕ, q.Prime → 5 ≤ q → 5 ∣ q + 1 → ¬ q ∣ c ∧ ¬ q ∣ 2 ^ a + 1) →
    e % 508 ≠ 254 →
    W 2 (2 ^ a + 1) + W 2 c + 1 = a →
    W 3 (2 ^ a + 1) + W 3 c + 1 = e →
    W 5 (2 ^ a + 1) = 0 → W 5 c = 0 →
    (∀ p : ℕ, p.Prime → 5 < p →
      W p (2 ^ a + 1) + W p c ≤ 1) → e ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro primeCase compositeCase W mult two three shift
  obtain ⟨kp, hp⟩ := primeCase W mult two three shift
  obtain ⟨kc, hk⟩ := compositeCase W mult two three shift
  refine ⟨max kp kc, ?_⟩
  intro e a he he4 h5 ha4 ha18 ha22 he3 he5 he7 he11 he13 sieveE sieveA bal2 bal3 cap
  have h10 : 10 ∣ 3 ^ e + 1 :=
    Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (x := 3) (d := 2) (by decide) he4
  obtain ⟨c, hc⟩ := h10
  have hpow : 81 ≤ 3 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ e)
  have hclarge : 5 < c := by omega
  have ten (b : ℕ) : W b 10 =
      (if b = 2 then 2 else 0) + (if b = 3 then 1 else 0) + (if b = 5 then 1 else 0) := by
    have hten : W b 10 = W b 2 + W b 5 := mult b 2 5 (by decide) (by decide)
    have hsix : W b 6 = W b 2 + W b 3 := mult b 2 3 (by decide) (by decide)
    have hfive : W b 5 = W b 6 + (if b = 5 then 1 else 0) := shift b 5 (by decide) (by decide)
    rw [hten, hfive, hsix, two, three]
    split_ifs <;> omega
  have expand (b : ℕ) : W b (3 ^ e + 1) = (if b = 2 then 2 else 0) +
      (if b = 3 then 1 else 0) + (if b = 5 then 1 else 0) + W b c := by
    rw [hc, mult b 10 c (by decide) (by omega), ten]
  have root2 : W 2 (3 ^ e + 1) = 2 + W 2 c := by simpa using expand 2
  have root3 : W 3 (3 ^ e + 1) = 1 + W 3 c := by simpa using expand 3
  have root5 : W 5 (3 ^ e + 1) = 1 + W 5 c := by simpa using expand 5
  have w2 : W 2 (2 ^ a + 1) + W 2 c + 1 = a := by omega
  have w3 : W 3 (2 ^ a + 1) + W 3 c + 1 = e := by omega
  have cap5 := cap 5 (by decide) (by decide)
  have left5 : W 5 (2 ^ a + 1) = 0 := by omega
  have right5 : W 5 c = 0 := by omega
  have largeCap (p : ℕ) (prime : p.Prime) (large : 5 < p) :
      W p (2 ^ a + 1) + W p c ≤ 1 := by
    have same : W p (3 ^ e + 1) = W p c := by
      simpa [show p ≠ 2 by omega, show p ≠ 3 by omega, show p ≠ 5 by omega] using expand p
    simpa [same] using cap p prime large.le
  have avoid (q : ℕ) (prime : q.Prime) (large : 5 ≤ q) (edge : 5 ∣ q + 1) :
      ¬ q ∣ c ∧ ¬ q ∣ 2 ^ a + 1 := by
    have pos5 := Erdos1052R2H1R1Helpers.W_prime_ge_one (W := W) (p := 5) shift (by decide) (by decide)
    have step := Erdos1052R2H1R1Helpers.W_step_dvd (b := 5) (p := q) (q := 5) mult shift prime large edge
    constructor
    · intro divides
      have := Erdos1052R2H1R1Helpers.weight_mono_dvd (b := 5) mult (by omega : c ≠ 0) divides
      omega
    · intro divides
      have := Erdos1052R2H1R1Helpers.weight_mono_dvd (b := 5) mult (by positivity : 2 ^ a + 1 ≠ 0) divides
      omega
  have ex254 : e % 508 ≠ 254 := by
    intro residue
    have factor := Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (x := 3) (d := 254) (by decide) residue
    have dvd509 : 509 ∣ 3 ^ e + 1 := dvd_trans (by decide : 509 ∣ 3 ^ (254 : ℕ) + 1) factor
    rw [hc] at dvd509
    have prime509 : Nat.Prime 509 := by norm_num
    rcases prime509.dvd_mul.mp dvd509 with small | big
    · exact (by decide : ¬ 509 ∣ 10) small
    · exact (avoid 509 prime509 (by decide) (by decide)).1 big
  by_cases prime : c.Prime
  · have c2 : W 2 c = W 2 (c + 1) := by
      simpa [show (2 : ℕ) ≠ c by omega] using shift 2 c prime hclarge.le
    have c3 : W 3 c = W 3 (c + 1) := by
      simpa [show (3 : ℕ) ≠ c by omega] using shift 3 c prime hclarge.le
    have c5 : W 5 c = W 5 (c + 1) := by
      simpa [show (5 : ℕ) ≠ c by omega] using shift 5 c prime hclarge.le
    have pCap (p : ℕ) (h : p.Prime) (gt : 5 < p) :
        W p (2 ^ a + 1) + W p (c + 1) + (if p = c then 1 else 0) ≤ 1 := by
      have hcap := largeCap p h gt
      rw [shift p c prime hclarge.le] at hcap
      simpa only [Nat.add_assoc] using hcap
    exact (hp e a c he he4 h5 ha4 ha18 ha22 he3 he5 he7 he11 he13 sieveE sieveA hc hclarge
      prime avoid ex254 (by rwa [← c2]) (by rwa [← c3]) left5 (by rwa [← c5]) pCap).trans
      (le_max_left kp kc)
  · exact (hk e a c he he4 h5 ha4 ha18 ha22 he3 he5 he7 he11 he13 sieveE sieveA hc hclarge
      prime avoid ex254 w2 w3 left5 right5 largeCap).trans (le_max_right kp kc)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1
