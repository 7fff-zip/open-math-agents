import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R2.H3
-- Credit: @davidiach

/-!
Write the supplier relation as r + 1 = t q. A multiplier with an odd prime
factor and no prime factor of at least 1899 accounts for at most three endpoints
in total. The product bound forces every repeated odd prime to exceed all eight
possible small odd divisors. Among these, 3, 5, 7, 31 and 223 are already used
by the known simple suppliers 5, 19, 223, 991 and 1783 respectively. This
leaves 19, 991 and 1783. Each can divide the successor of only one simple
supplier, and for such a multiplier q is the unique large prime dividing t q.

The remaining bounds concern powers of two and multipliers which themselves
have a large prime divisor. In both cases t is 2 modulo 6, since the large
simple primes q and r are both 1 modulo 6. Both cases also admit a square test. For B = 2^(j+1),
an endpoint is B y^2 - B + 1. If t B and t (B-1) + 1 are both squares,
the putative supplier is a difference of squares with two factors above one.
The Pell recurrence below gives arbitrarily large excluded multipliers for
each shift, independently of the Mersenne exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R2_H3_R1
open scoped Classical


theorem pellObstruction {b y s x q r : ℕ} (hb : 2 ≤ b) (hy : 2 ≤ y) (hs : 1 ≤ s)
    (hq : q + b = b * y ^ 2 + 1) (hx : x ^ 2 + b * s ^ 2 = b ^ 2 * s ^ 2 + 1)
    (hr : r + 1 = b * s ^ 2 * q) : ¬ r.Prime := by
  have hbs : 2 ≤ b * s := by nlinarith [Nat.mul_le_mul_left b hs]
  have hxx : x ≤ b * s := by
    have hs0 : 0 < s := hs
    have hb0 : 0 < b := by omega
    have h₁ : 0 < b * s ^ 2 := by positivity
    by_contra! h
    have hh := Nat.pow_le_pow_left (by omega : b * s + 1 ≤ x) 2
    nlinarith [hh]
  have gap : x + 2 ≤ b * s * y := by
    have := Nat.mul_le_mul_left (b * s) hy
    omega
  have hsq : r + x ^ 2 = (b * s * y) ^ 2 := by
    zify at hq hx hr ⊢
    linear_combination hr + hx + (b : ℤ) * s ^ 2 * hq
  have hfac : r = (b * s * y - x) * (b * s * y + x) := by
    zify [show x ≤ b * s * y by omega] at hsq ⊢
    nlinarith only [hsq]
  rw [hfac]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem unboundedPell {d u : ℕ} (hu : u ^ 2 = 4 * d + 1) (hu2 : 2 ≤ u) (L : ℕ) :
    ∃ s x : ℕ, L < s ∧ x ^ 2 = d * s ^ 2 + 1 := by
  induction L with
  | zero => exact ⟨2, u, by decide, by nlinarith⟩
  | succ L ih =>
    obtain ⟨s, x, hs, hx⟩ := ih
    refine ⟨u * s + 2 * x, u * x + 2 * d * s, ?_, ?_⟩
    · have := Nat.mul_le_mul_right s hu2
      omega
    · zify at hu hx ⊢
      linear_combination ((x : ℤ) ^ 2 - d * s ^ 2) * hu + hx

theorem endpoint {j h m q : ℕ} (hm : m = 2 ^ (2 * h + 1) - 1)
    (hq : q = 2 ^ j * (m - 1) + 1) :
    q + 2 ^ (j + 1) = 2 ^ (j + 1) * (2 ^ h) ^ 2 + 1 := by
  have ht : 2 ≤ 2 ^ (2 * h + 1) := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ (2 * h) := by positivity
    omega
  have hm' : m - 1 + 2 = 2 ^ (2 * h + 1) := by omega
  rw [pow_succ, pow_mul'] at hm'
  rw [hq, pow_succ]
  nlinarith [congrArg (fun t : ℕ => 2 ^ j * t) hm']

theorem arbitrarilyLargeForbidden {j h m q : ℕ} (hh : 1 ≤ h)
    (hm : m = 2 ^ (2 * h + 1) - 1) (hq : q = 2 ^ j * (m - 1) + 1) (L : ℕ) :
    ∃ t : ℕ, L < t ∧ 8 ≤ t ∧ ∀ r : ℕ, r + 1 = t * q → ¬ r.Prime := by
  let b := 2 ^ (j + 1)
  have hb : 2 ≤ b := by
    dsimp [b]
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ j := by positivity
    omega
  let d := b * (b - 1)
  let u := 2 * b - 1
  have hu : u ^ 2 = 4 * d + 1 := by
    dsimp [u, d]
    zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
    ring
  obtain ⟨s, x, hs, hx⟩ := unboundedPell hu (by dsimp [u]; omega) (max L 8)
  refine ⟨b * s ^ 2, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_max_left L 8, Nat.le_mul_self s, Nat.mul_le_mul_right (s ^ 2) hb]
  · nlinarith [Nat.le_max_right L 8, Nat.le_mul_self s, Nat.mul_le_mul_right (s ^ 2) hb]
  · intro r hr
    apply pellObstruction (x := x) hb (show 2 ≤ 2 ^ h by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      simpa using this) (by omega : 1 ≤ s) (endpoint hm hq) _ hr
    dsimp [d] at hx
    zify [show 1 ≤ b by omega] at hx ⊢
    linear_combination hx

theorem noSquarePair {b y t q r : ℕ} (hb : 2 ≤ b) (hy : 2 ≤ y) (ht : 8 ≤ t)
    (hq : q + b = b * y ^ 2 + 1) (hr : r + 1 = t * q) (pr : r.Prime) :
    ¬ (IsSquare (t * b) ∧ IsSquare (t * (b - 1) + 1)) := by
  rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  have hx2 : 2 ≤ x := by
    have htB : 16 ≤ t * b := Nat.mul_le_mul ht hb
    nlinarith
  have hzx : z ≤ x := by
    have hpred := Nat.sub_add_cancel (by omega : 1 ≤ b)
    nlinarith [congrArg (t * ·) hpred]
  have gap : z + 2 ≤ x * y := by
    have := Nat.mul_le_mul_left x hy
    omega
  have hsq : r + z ^ 2 = (x * y) ^ 2 := by
    zify [show 1 ≤ b by omega] at hz hr hx hq ⊢
    linear_combination hr - hz + (t : ℤ) * hq + (y : ℤ) ^ 2 * hx
  have fac : r = (x * y - z) * (x * y + z) := by
    zify [show z ≤ x * y by omega] at hsq ⊢
    nlinarith only [hsq]
  rw [fac] at pr
  exact Nat.not_prime_mul (by omega) (by omega) pr

theorem countSmallMixed (C T P : Finset ℕ) (cutoff : ℕ)
    (large : ∀ q ∈ C, q.Prime ∧ cutoff ≤ q)
    (distinct : ∀ p ∈ T, ∀ r ∈ T, ∀ v ∈ T, p ∣ r+1 → p ∣ v+1 → r = v)
    (sources : ∀ q ∈ C, ∃ r ∈ T, ∃ t p : ℕ, p ∈ P ∧ p ∈ T ∧ p ∣ t ∧ r+1 = t*q ∧
      ∀ l : ℕ, l.Prime → l ∣ t → l < cutoff) : C.card ≤ P.card := by
  classical
  choose r hr t p hpP hpT hpt eq smooth using fun q : C => sources q q.property
  apply Finset.card_le_card_of_injective (f := fun q : C => (⟨p q, hpP q⟩ : ↥P))
  intro a b hab
  have peq : p a = p b := congrArg Subtype.val hab
  have hd (q : C) : p q ∣ r q + 1 := (eq q) ▸ dvd_mul_of_dvd_left (hpt q) _
  have re := distinct (p a) (hpT a) (r a) (hr a) (r b) (hr b) (hd a) (peq ▸ hd b)
  have hdiv : (a : ℕ) ∣ t b * b := by
    rw [← eq b, ← re, eq a]
    exact dvd_mul_left _ _
  have ha := large a a.property
  have hb := large b b.property
  rcases ha.1.dvd_mul.mp hdiv with ht | hq
  · have := smooth b a ha.1 ht
    omega
  · exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq ha.1 hb.1).mp hq)

theorem endpointLarge {k m j q : ℕ} (hk : 11 ≤ k) (hm : m = mersenne k)
    (hq : 2^j * (m-1)+1 = q) : 1899 ≤ q := by
  have powBound := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  change m = 2^k-1 at hm
  have hz : 1 ≤ (2:ℕ)^j := one_le_pow₀ (by decide)
  have hmul := Nat.mul_le_mul_right (m-1) hz
  omega

theorem primeEndpointTest {k m j q t r : ℕ} (hk : 11 ≤ k) (pm : m.Prime) (hm : m = mersenne k)
    (hj : q = 2^j*(m-1)+1) (ht : 8 ≤ t) (eq : r+1 = t*q) (pr : r.Prime) :
    ¬ (IsSquare (t*2^(j+1)) ∧ IsSquare (t*(2^(j+1)-1)+1)) := by
  have pm' : (mersenne k).Prime := hm ▸ pm
  obtain ⟨h, hh⟩ := pm'.of_mersenne.odd_of_ne_two (by omega)
  have hge : 1 ≤ h := by omega
  have mform : m = 2^(2*h+1)-1 := by change m = 2^k-1 at hm; rwa [hh] at hm
  have bge := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
  have yge := Nat.pow_le_pow_right (by decide : 0 < 2) hge
  exact noSquarePair (by simpa using bge) (by simpa using yge) ht (endpoint mform hj) eq pr


theorem repeaterFloor {S : Finset ℕ}
    (floor : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (prod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (card : 2 ≤ S.card) {p : ℕ} (hp : p ∈ S) : 1899 ≤ p := by
  let f := fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have one {z : ℕ} (hz : z ∈ S) : 1 ≤ f z := by
    have a : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (floor z hz).2
    dsimp [f]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have sub := Finset.singleton_subset_iff.mpr hp
  have single : ∏ z ∈ ({p} : Finset ℕ), f z ≤ ∏ z ∈ S, f z :=
    Finset.prod_le_prod_of_subset_of_one_le sub
      (fun z hz => le_trans zero_le_one (one (sub hz))) (fun z hz _ => one hz)
  rw [Finset.prod_singleton] at single
  have hpbound := single.trans prod
  have a : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast (floor p hp).2
  have b : (2 : ℚ) ≤ S.card := by exact_mod_cast card
  change ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 at hpbound
  rw [div_le_iff₀ (by linarith)] at hpbound
  exact_mod_cast (show (1899 : ℚ) ≤ p by linarith)

theorem supplierLarge {q r : ℕ} (hq : 1899 ≤ q) (hr : 8*q ≤ r+1) : 1899 ≤ r := by omega

theorem residualSeed {T : Finset ℕ} {p r : ℕ}
    (uniqueSource : ∀ p ∈ T, ∀ r ∈ T, ∀ s ∈ T, p ∣ r+1 → p ∣ s+1 → r = s)
    (h5 : 5 ∈ T) (h19 : 19 ∈ T) (h223 : 223 ∈ T) (h991 : 991 ∈ T) (h1783 : 1783 ∈ T)
    (hr : r ∈ T) (large : 1899 ≤ r) (hp : p ∈ T) (hd : p ∣ r+1) (pn : p ≠ 2)
    (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 991 ∨ p = 1783) :
    p ∈ ({19,991,1783} : Finset ℕ) := by
  have excluded {s : ℕ} (hs : s ∈ T) (hsmall : s < 1899) (div : p ∣ s+1) : False := by
    have := uniqueSource p hp r hr s hs hd div
    omega
  rcases h with e | e | e | e | e | e | e | e | e
  · exact (pn e).elim
  · exact (excluded h5 (by decide) (e ▸ (by decide : 3 ∣ 5+1))).elim
  · exact (excluded h19 (by decide) (e ▸ (by decide : 5 ∣ 19+1))).elim
  · exact (excluded h223 (by decide) (e ▸ (by decide : 7 ∣ 223+1))).elim
  · exact e ▸ (by decide : 19 ∈ ({19,991,1783} : Finset ℕ))
  · exact (excluded h991 (by decide) (e ▸ (by decide : 31 ∣ 991+1))).elim
  · exact (excluded h1783 (by decide) (e ▸ (by decide : 223 ∣ 1783+1))).elim
  · exact e ▸ (by decide : 991 ∈ ({19,991,1783} : Finset ℕ))
  · exact e ▸ (by decide : 1783 ∈ ({19,991,1783} : Finset ℕ))



theorem simple_mod_three {T : Finset ℕ}
    (uniqueSource : ∀ p ∈ T, ∀ r ∈ T, ∀ s ∈ T, p ∣ r+1 → p ∣ s+1 → r = s)
    (h3 : 3 ∈ T) (h5 : 5 ∈ T) {q : ℕ} (hq : q ∈ T) (pr : q.Prime) (big : 5 < q) :
    q % 3 = 1 := by
  have nonzero : q % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have nontwo : q % 3 ≠ 2 := by
    intro h
    have div : 3 ∣ q+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have he := uniqueSource 3 h3 q hq 5 h5 div (by decide)
    omega
  omega

theorem multiplier_mod_six {T : Finset ℕ}
    (uniqueSource : ∀ p ∈ T, ∀ r ∈ T, ∀ s ∈ T, p ∣ r+1 → p ∣ s+1 → r = s)
    (h3 : 3 ∈ T) (h5 : 5 ∈ T) {q r t : ℕ}
    (hq : q ∈ T) (hr : r ∈ T) (pq : q.Prime) (pr : r.Prime)
    (bq : 5 < q) (br : 5 < r) (eq : r+1 = t*q) : t % 6 = 2 := by
  have q3 := simple_mod_three uniqueSource h3 h5 hq pq bq
  have r3 := simple_mod_three uniqueSource h3 h5 hr pr br
  have q2 := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
  have r2 := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have mod2 : (r+1)%2 = t%2 := by rw [eq,Nat.mul_mod, q2,mul_one,Nat.mod_mod]
  have mod3 : (r+1)%3 = t%3 := by rw [eq,Nat.mul_mod, q3,mul_one,Nat.mod_mod]
  omega


/-- Bound endpoints with a power-of-two multiplier that survives the square test. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    let X := T.filter fun m => let k := (1+m).factorization 2
                               11 ≤ k ∧ k % 2520 ≠ 1 ∧ m = mersenne k
    let E := T ∩ X.biUnion fun m => (Finset.range 7).image fun j => 2^j * (m-1) + 1
    let allowed := fun q t : ℕ => ∀ m ∈ X, ∀ j ∈ Finset.range 7, q = 2^j * (m-1) + 1 →
      ¬ (IsSquare (t * 2^(j+1)) ∧ IsSquare (t * (2^(j+1)-1) + 1))
    (E.filter fun q => ∃ r ∈ T, q ∣ r+1 ∧ 8*q ≤ r+1 ∧
      (let t := (r+1)/q
       t.primeFactors ⊆ {2} ∧ t % 6 = 2 ∧ allowed q t)).card ≤ A

/-- Bound endpoints whose multiplier has a prime factor of at least 128 and survives the square test. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    let X := T.filter fun m => let k := (1+m).factorization 2
                               11 ≤ k ∧ k % 2520 ≠ 1 ∧ m = mersenne k
    let E := T ∩ X.biUnion fun m => (Finset.range 7).image fun j => 2^j * (m-1) + 1
    let allowed := fun q t : ℕ => ∀ m ∈ X, ∀ j ∈ Finset.range 7, q = 2^j * (m-1) + 1 →
      ¬ (IsSquare (t * 2^(j+1)) ∧ IsSquare (t * (2^(j+1)-1) + 1))
    (E.filter fun q => ∃ r ∈ T, q ∣ r+1 ∧ 8*q ≤ r+1 ∧
      (let t := (r+1)/q
       (∃ p ∈ t.primeFactors, 1899 ≤ p) ∧ t % 6 = 2 ∧ allowed q t)).card ≤ A

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R2.H3 := by
  classical
  rintro ⟨A, pureBound⟩ ⟨B, largeBound⟩
  refine ⟨3 + (A+B), ?_⟩
  intro n hn nsq S hS floor prod h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h991 h1783 h48 mass card h128 fix
  let T := n.primeFactors \ insert 2 S
  let X := T.filter fun m => let k := (1+m).factorization 2
                             11 ≤ k ∧ k % 2520 ≠ 1 ∧ m = mersenne k
  let E := T ∩ X.biUnion fun m => (Finset.range 7).image fun j => 2^j*(m-1)+1
  let allowed := fun q t : ℕ => ∀ m ∈ X, ∀ j ∈ Finset.range 7, q = 2^j*(m-1)+1 →
    ¬ (IsSquare (t*2^(j+1)) ∧ IsSquare (t*(2^(j+1)-1)+1))
  let F := E.filter fun q => ∃ r ∈ T, q ∣ r+1 ∧ 8*q ≤ r+1 ∧
    (let t := (r+1)/q; t.primeFactors ⊆ {2} ∧ t % 6 = 2 ∧ allowed q t)
  let G := E.filter fun q => ∃ r ∈ T, q ∣ r+1 ∧ 8*q ≤ r+1 ∧
    (let t := (r+1)/q; (∃ p ∈ t.primeFactors, 1899 ≤ p) ∧ t % 6 = 2 ∧ allowed q t)
  let P : Finset ℕ := {19,991,1783}
  let C := E.filter fun q => ∃ r ∈ T, ∃ t p : ℕ, p ∈ P ∧ p ∈ T ∧ p ∣ t ∧ r+1 = t*q ∧
    ∀ l : ℕ, l.Prime → l ∣ t → l < 1899
  let J := E.filter fun q => ∃ r ∈ T, q ∣ r+1 ∧ 8*q ≤ r+1
  have prT {p : ℕ} (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have big {q : ℕ} (he : q ∈ E) : 1899 ≤ q := by
    obtain ⟨m, hm, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hj
    obtain ⟨_, hk, _, hm'⟩ := Finset.mem_filter.mp hm
    exact endpointLarge hk hm' heq
  have check {q t r : ℕ} (hr : r ∈ T) (ht : 8 ≤ t) (eq : r+1 = t*q) : allowed q t := by
    intro m hm j _ hj
    obtain ⟨hmT, hk, _, he⟩ := Finset.mem_filter.mp hm
    exact primeEndpointTest hk (prT hmT) he hj ht eq (prT hr)
  have fb : F.card ≤ A := pureBound n hn nsq S hS floor prod h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h991 h1783 h48 mass card h128 fix
  have gb : G.card ≤ B := largeBound n hn nsq S hS floor prod h4 h3 h5 h7 h19 hall h16 h64 h31 small h223 h991 h1783 h48 mass card h128 fix
  have uniqueSource : ∀ p ∈ T, ∀ r ∈ T, ∀ s ∈ T, p ∣ r+1 → p ∣ s+1 → r = s := by
    intro p hp r hr v hv hd he
    by_contra ne
    have dis := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.child_disjoint hn S hS hr hv ne
    exact (Finset.disjoint_left.mp dis) (Finset.mem_filter.mpr ⟨hp, by simpa [Nat.add_comm] using hd⟩)
      (Finset.mem_filter.mpr ⟨hp, by simpa [Nat.add_comm] using he⟩)
  have simpleSeed {p : ℕ} (pr : p.Prime) (pn : p ≠ 2) (low : p < 1899) (pd : p ∣ n) : p ∈ T := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pd,hn.2.ne'⟩, ?_⟩
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact pn h
    · exact (Nat.not_le_of_gt low) (repeaterFloor floor prod card h)
  have cb : C.card ≤ P.card := by
    apply countSmallMixed C T P 1899
    · intro q hq
      have he : q ∈ E := (Finset.mem_filter.mp hq).1
      exact ⟨prT (Finset.mem_inter.mp he).1, big he⟩
    · exact uniqueSource
    · intro q hq
      exact (Finset.mem_filter.mp hq).2
  have cover : J ⊆ C ∪ (F ∪ G) := by
    intro q hq
    obtain ⟨he, r, hr, hd, h8⟩ := Finset.mem_filter.mp hq
    let t := (r+1)/q
    have eq : r+1 = t*q := (Nat.div_mul_cancel hd).symm
    have hqpos : 0 < q := (prT (p := q) (Finset.mem_inter.mp he).1).pos
    have ht : 8 ≤ t := by
      rw [eq] at h8
      exact Nat.le_of_mul_le_mul_right h8 hqpos
    have valid : allowed q t := check (q := q) (r := r) (t := t) hr ht eq
    have modSix : t % 6 = 2 := multiplier_mod_six uniqueSource
      (simpleSeed (by norm_num) (by decide) (by decide) h3)
      (simpleSeed (by norm_num) (by decide) (by decide) h5)
      (Finset.mem_inter.mp he).1 hr (prT (Finset.mem_inter.mp he).1) (prT hr)
      (lt_of_lt_of_le (by decide : 5 < 1899) (big he))
      (lt_of_lt_of_le (by decide : 5 < 1899) (supplierLarge (big he) h8)) eq
    by_cases pure : t.primeFactors ⊆ {2}
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,r,hr,hd,h8,pure,modSix,valid⟩))
    by_cases high : ∃ p ∈ t.primeFactors, 1899 ≤ p
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,r,hr,hd,h8,high,modSix,valid⟩))
    apply Finset.mem_union_left _
    obtain ⟨p, hp, hout⟩ := Finset.not_subset.mp pure
    have pn : p ≠ 2 := by simpa using hout
    have pr := Nat.prime_of_mem_primeFactors hp
    have pt := Nat.dvd_of_mem_primeFactors hp
    have low : p < 1899 := by by_contra! h; exact high ⟨p,hp,h⟩
    have hrFac := Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) (Finset.mem_sdiff.mp hr).1
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R2.simple_exponent hn hS hr, pow_one, Nat.add_comm 1 r] at hrFac
    have pdR : p ∣ r+1 := by rw [eq]; exact dvd_mul_of_dvd_left pt q
    have pdiv : p ∣ n := (pr.dvd_mul.mp (pdR.trans hrFac)).resolve_left
      (fun h => pn ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    have pT := simpleSeed pr pn low pdiv
    have pmem : p ∈ P := residualSeed uniqueSource
      (simpleSeed (by norm_num) (by decide) (by decide) h5)
      (simpleSeed (by norm_num) (by decide) (by decide) h19)
      (simpleSeed (by norm_num) (by decide) (by decide) h223)
      (simpleSeed (by norm_num) (by decide) (by decide) h991)
      (simpleSeed (by norm_num) (by decide) (by decide) h1783)
      hr (supplierLarge (big he) h8) pT pdR pn (small p pr pdiv low)
    refine Finset.mem_filter.mpr ⟨he,r,hr,t,p,pmem,pT,pt,eq,?_⟩
    intro l pl dl
    by_contra! hl
    exact high ⟨l,Nat.mem_primeFactors.mpr ⟨pl,dl, Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 8) ht)⟩,hl⟩
  change J.card ≤ _
  have pc : ({19,991,1783} : Finset ℕ).card = 3 := by decide
  have three : C.card ≤ 3 := cb.trans_eq pc
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add three ((Finset.card_union_le _ _).trans (Nat.add_le_add fb gb))))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R2_H3_R1
