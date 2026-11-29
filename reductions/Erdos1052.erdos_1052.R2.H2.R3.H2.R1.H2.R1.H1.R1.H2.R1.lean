import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1

/-!
For a Cunningham successor t = 2q−1 dividing 2^a+1, consider q = 6hℓ+1
with ℓ prime and congruent to 5 or 7 modulo 8. Either ℓ divides a/2, or
t divides 2^(12h)−1. In the first case an Aurifeuillean factor gives a
prime w congruent to 2 modulo 3 with order of 4 modulo w equal to 2ℓ.
Distinct ℓ therefore use distinct witnesses. Balance charges each w to c
or to an odd shift divisible by 3.

For any fixed odd z ≥ 3, mark trees meeting a Mersenne prime below 2^z. Every remaining core-free tree lies uniformly close to dyadic powers at all depths. When the root deficit squared is smaller than the root, its set bits determine forced ordinary primes and the Mersenne leaf. A single bound now controls the product over arbitrary choices of descendants from distinct surviving roots. Near-dyadic descendants have no odd-square prefix of odd binary logarithm. For prime r ≥ 7 equal to 3 or 5 modulo 8, each primitive Gaussian half of 4^r+1 supplies a distinct missing prime of order 4r. These pairs are disjoint between indices. Above each prime-power layer of index r^j, j ≥ 2, an additional missing prime has exact order 4r^j. For odd m ≥ 7 and odd k the quotient (4^(mk)+1)/(4^m+1) needs Ω(k) omitted primes counted with multiplicity. Repeated omissions consume multiplicities of the fixed odd core. The complementary cofactor of any product of surviving roots obeys an explicit lower bound. The forest estimates build on the path bounds of futurum-dev (PR 65946) and VestigeClub (PR 46557).

For h in any fixed finite range this bounds the count independently of a.
In particular, when (q−1)/6 is prime the bound is ω(c)+v₃(c)+1, since the
exceptional seed 2^12−1 has only small prime divisors. The 5-adic budget eliminates all binary seeds for the odd cores 3^(4k+2). Both remaining estimates are open. Earlier local residue analysis appears in PR 45259.
-/

namespace OMA.GaussianWeight
open Finset
theorem rounding_majorant (l : List ℕ) : l.prod ≤ 2^(l.map (Nat.clog 2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) p) ih

section

variable {w : ℕ → ℕ}

theorem weight_mul (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x*y) = w x + w y := by
  rw [shape, shape, shape]
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).map (Nat.clog 2)).sum_eq

theorem weight_prime (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {p : ℕ} (hp : p.Prime) : w p = Nat.clog 2 p := by
  simp [shape, Nat.primeFactorsList_prime hp]

theorem le_weight_power (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    {n : ℕ} (hn : n ≠ 0) : n ≤ 2^(w n) := by
  rw [shape]
  simpa [Nat.prod_primeFactorsList hn] using rounding_majorant n.primeFactorsList

theorem shift_bound (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (p : ℕ) : Nat.clog 2 p ≤ w (1+p) :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((by omega : p ≤ 1+p).trans (le_weight_power shape (by omega)))

theorem weight_prod (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (S : Finset ℕ) (f : ℕ → ℕ) (hn : ∀ p ∈ S, f p ≠ 0) :
    w (∏ p ∈ S, f p) = ∑ p ∈ S, w (f p) := by
  induction S using Finset.induction_on with
  | empty => simp [shape]
  | @insert p S h ih =>
    have hS : ∀ q ∈ S, f q ≠ 0 := fun q hq => hn q (mem_insert_of_mem hq)
    rw [prod_insert h, sum_insert h, weight_mul shape (hn p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr hS), ih hS]

theorem weight_two_pow (shape : ∀ n : ℕ, w n = (n.primeFactorsList.map (Nat.clog 2)).sum)
    (a : ℕ) : w (2^a) = a := by
  induction a with
  | zero => simp [shape]
  | succ a ih =>
    rw [pow_succ, weight_mul shape (by positivity) (by decide), ih, weight_prime shape Nat.prime_two]
    rfl

end
end OMA.GaussianWeight
namespace OMA.GaussianWeight
open Finset
private theorem major (n : ℕ) (hn : n≠0) : n ≤ 2^((n.primeFactorsList.map (Nat.clog 2)).sum) := le_weight_power (fun _ => rfl) hn
/-- A nontrivial odd integer within a square-root gap below a dyadic
power can have additive ceiling weight at most that exponent only if prime. -/
theorem prime_near_dyadic {D delta M : ℕ} (nontriv : 1<D) (oddD : Odd D)
    (near : 2^M=D+delta) (gap : delta^2<D) (weight : (D.primeFactorsList.map (Nat.clog 2)).sum≤M) : D.Prime := by
  by_contra npr
  let t := D.minFac
  have pt : t.Prime := Nat.minFac_prime (by omega)
  have div : t∣D := Nat.minFac_dvd _
  have oddt := Nat.odd_iff.mp (oddD.of_dvd_nat div)
  let e := Nat.clog 2 t
  have major_t : t ≤ 2^e := Nat.le_pow_clog (by decide) _
  have posE : 0<e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at major_t
    have low := pt.two_le
    omega
  have evenpow : 2∣2^e := dvd_pow_self _ posE.ne'
  have fits : t+1 ≤ 2^e := by omega
  obtain ⟨k,hk⟩ := div
  have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by have h := hk; rw [z,mul_zero] at h; omega)
  have wt : (t.primeFactorsList.map (Nat.clog 2)).sum=e := weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt
  have wD : (D.primeFactorsList.map (Nat.clog 2)).sum=e+(k.primeFactorsList.map (Nat.clog 2)).sum := by rw [hk,weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _ => rfl) pt.ne_zero kpos.ne',wt]
  have prod_cap : 2^e * 2^((k.primeFactorsList.map (Nat.clog 2)).sum) ≤ D+delta := by
    rw [←pow_add,←wD,←near]
    exact Nat.pow_le_pow_right (by decide) weight
  have lower := Nat.mul_le_mul fits (major k kpos.ne')
  have kd : k≤delta := by nlinarith only [lower,prod_cap,hk]
  have mfac : t^2≤D := Nat.minFac_sq_le_self (by omega) npr
  have tk : t≤k := Nat.le_of_mul_le_mul_left (show t*t≤t*k by simpa [pow_two,hk] using mfac) pt.pos
  nlinarith only [Nat.mul_le_mul kd kd,Nat.mul_le_mul_right k tk,hk,gap]


end OMA.GaussianWeight
/- The dyadic component estimate is adapted from futurum-dev's proof in PR
65946. The forest traversal and balance are due to adammcarter; the component
construction and tail bound follow VestigeClub's PR 46557. We use the common
budget for a list of disjoint factors in dyadic intervals. -/
namespace OMA.LayerBudget
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h


theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩


end OMA.LayerBudget
namespace OMA.ElevenComponent
open Finset OMA.GaussianWeight

/-- The pure balance exhausts the rounding allowance of every shift. -/
theorem tight_pure_component {C m : ℕ} {T : Finset ℕ}
    (prime : ∀ q∈T,q.Prime) (close : 2^m<2*C)
    (eq : C*(∏q∈T,(q+1))=2^m*(∏q∈T,q)) :
    (C.primeFactorsList.map (Nat.clog 2)).sum=m ∧ (∀q∈T, ((1+q).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 q) ∧
    (∀r, r.Prime → Odd r → r∣C*(∏q∈T,(q+1)) → r∈T) := by
  classical
  have cnz : C≠0 := by rintro rfl; simp at close
  have round := le_weight_power (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz
  have amin : m≤(C.primeFactorsList.map (Nat.clog 2)).sum := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (C.primeFactorsList.map (Nat.clog 2)).sum+1 ≤ m)
    rw [pow_succ] at b
    omega
  have Qnz : (∏q∈T,(1+q))≠0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have Pnz : (∏q∈T,q)≠0 := Finset.prod_ne_zero_iff.mpr (fun q h => (prime q h).ne_zero)
  have h := congrArg (fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum) eq
  simp only [Nat.add_comm _ 1] at h
  rw [weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) cnz Qnz,
      weight_mul (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (by positivity : 2^m≠0) Pnz,
      weight_two_pow (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>1+q) (fun q _=>by omega),
      weight_prod (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) T (fun q=>q) (fun q h=>(prime q h).ne_zero)] at h
  have primes : (∑q∈T,(q.primeFactorsList.map (Nat.clog 2)).sum)=∑q∈T,Nat.clog 2 q :=
    Finset.sum_congr rfl (fun q h => weight_prime (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) (prime q h))
  rw [primes] at h
  have each (q : ℕ) := shift_bound (w:=(fun n : ℕ => (n.primeFactorsList.map (Nat.clog 2)).sum)) (fun _=>rfl) q
  have all := Finset.sum_le_sum (s:=T) (fun q _ => each q)
  refine ⟨by omega,?_,?_⟩
  · intro q hq
    rw [←Finset.add_sum_erase T (fun q=>((1+q).primeFactorsList.map (Nat.clog 2)).sum) hq,
        ←Finset.add_sum_erase T (fun q=>Nat.clog 2 q) hq] at h
    have e := each q
    have rest := Finset.sum_le_sum (s:=T.erase q) (fun q _=>each q)
    omega
  · intro r pr odd dvd
    rw [eq] at dvd
    rcases pr.dvd_mul.mp dvd with pow|p
    · have d := pr.dvd_of_dvd_pow pow
      have two := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d
      exact False.elim ((Nat.not_even_iff_odd.mpr odd) (two ▸ (by decide)))
    · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff _).mp p
      exact ((Nat.prime_dvd_prime_iff_eq pr (prime q hq)).mp d).symm ▸ hq

end OMA.ElevenComponent
/- A fixed charge for direct seed trees containing a shift of even
2-adic valuation. The prime-residue descent is adapted from adammcarter
(Erdos1052.erdos_1052.R1.H2.R1.H1.R1). The demand bound and odd-part
divisibility are from the parent reduction. -/
namespace Erdos1052.EvenRay
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide)

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

theorem flat_relations {a c U : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (∀r∈S,∀q∈S,∀t∈S,r∣1+q → r∣1+t → q=t) ∧
    (∀r∈S,r∣2^a+1 → ∀q∈S,¬r∣1+q) ∧
    (∀r,r.Prime → r≠2 → ¬r∣c → ∀q∈S,r∣1+q → r∈S) := by
  have two : 2∣2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have pr (r : ℕ) (rs : r∈S) : r.Prime ∧ r≠2 := ⟨(hp r rs).1,fun h=>(hp r rs).2 (h ▸ two)⟩
  have off (r : ℕ) (rs : r∈S) : r∉c.primeFactors := fun h=>(hp r rs).2
    (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h) _)
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by
    simpa only [Nat.add_comm 1] using flat
  obtain ⟨step,_,uni,st,_,_,_,_⟩ := OMA.LayerBudget.Generic.facts pr
    (fun r rr dv => Nat.mem_primeFactors.mpr ⟨rr,dv,hc.pos.ne'⟩) form
  refine ⟨fun r hr q hq t ht h1 h2=>uni r (pr r hr).1 (pr r hr).2 (off r hr) q hq t ht
    (by simpa only [Nat.add_comm 1] using h1) (by simpa only [Nat.add_comm 1] using h2),
    fun r hr d q hq hd => st r (pr r hr).1 (pr r hr).2 (off r hr) d q hq
    (by simpa only [Nat.add_comm 1] using hd),?_⟩
  intro r rr rt rc q qs dv
  exact step r rr rt (fun mem=>rc (Nat.dvd_of_mem_primeFactors mem)) q qs (by simpa only [Nat.add_comm 1] using dv)

/-- Each descendant can belong to the tree of only one seed root. -/
theorem unique_seed_of_descendant {a c U x t u : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (ht : t ∣ 2 ^ a + 1) (hu : u ∣ 2 ^ a + 1)
    (hxt : Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t) (hxu : Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x u) :
    t = u := by
  obtain ⟨single,seed,_⟩ := flat_relations ha hc hp flat
  have unique : Relator.RightUnique (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) := by
    intro p q r hq hr
    obtain ⟨hpS, hqS, hd⟩ := hq
    exact single p hpS q hqS r hr.2.1 hd hr.2.2
  have stop {y z : ℕ} (hy : y ∣ 2 ^ a + 1) (h : Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) y z) : y = z := by
    rcases h.cases_head with he | ⟨w, ⟨hyS, hwS, hdiv⟩, _⟩
    · exact he
    · exact False.elim (seed y hyS hy w hwS hdiv)
  rcases Relation.ReflTransGen.total_of_right_unique unique hxt hxu with he | he
  · exact stop ht he
  · exact (stop hu he).symm

/-- Counting marked descendants works even when a shifted prime has many odd
factors. Each marked prime is charged to at most one direct seed 2q−1. -/
theorem direct_roots_meeting_markers {a c U : ℕ} {S : Finset ℕ} (markers : Finset ℕ)
    (ha : 0 < a) (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (S.filter (fun q => 2 * q - 1 ∈ S ∧ 2 * q - 1 ∣ 2 ^ a + 1 ∧
      ∃ x ∈ markers, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2 * q - 1))).card ≤ markers.card := by
  classical
  let F := fun x : ℕ => S.filter (fun q => 2 * q - 1 ∈ S ∧
    2 * q - 1 ∣ 2 ^ a + 1 ∧ Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2 * q - 1))
  have hf (x : ℕ) : (F x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq r hr
    obtain ⟨hqS, _, hqd, hqr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrS, _, hrd, hrr⟩ := Finset.mem_filter.mp hr
    have he := unique_seed_of_descendant ha hc hp flat hqd hrd hqr hrr
    have hqp := (hp q hqS).1.pos
    have hrp := (hp r hrS).1.pos
    omega
  have hcover : S.filter (fun q => 2 * q - 1 ∈ S ∧ 2 * q - 1 ∣ 2 ^ a + 1 ∧
      ∃ x ∈ markers, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2 * q - 1)) ⊆ markers.biUnion F := by
    intro q hq
    obtain ⟨hqS, htS, hd, x, hx, hpath⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hqS, htS, hd, hpath⟩⟩
  exact (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum (fun x (_ : x ∈ markers) => hf x)).trans_eq (by simp)))

/-- If a seed's tree ever uses an odd prime in P, charge it to the supply
of P in c and S. The bound depends only on c and P. -/
private theorem direct_roots_using_supply {a c U : ℕ} {S : Finset ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (hb : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q∈S,(1+q)) = 2*(2^a*c)*(∏ q∈S,q)) (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (S.filter (fun q => 2 * q - 1 ∈ S ∧ 2 * q - 1 ∣ 2 ^ a + 1 ∧
      ∃ x ∈ S, (∃ p ∈ P, p ∣ ordCompl[2] (1 + x)) ∧
        Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2 * q - 1))).card ≤
      ∑ p ∈ P, (c.factorization p + if p ∣ c then 0 else 1) := by
  classical
  let D := fun p : ℕ => S.filter (fun x => p ∣ ordCompl[2] (1 + x))
  let B := P.biUnion D
  have bound (p : ℕ) (h : p ∈ P) : (D p).card ≤ c.factorization p + if p ∣ c then 0 else 1 := by
    have hcap := demand_budget hc.pos.ne' (fun x hx => (hp x hx).1)
      (fun x (_ : x ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1 + x ≠ 0)).ne')
      (odd_demands_divide hb) (hP p h)
    change (D p).card ≤ c.factorization p + (if p ∈ S then 1 else 0) at hcap
    by_cases hc' : p ∣ c
    · have hn : p ∉ S := fun hS => (hp p hS).2 (dvd_mul_of_dvd_right hc' _)
      simpa [hn, hc'] using hcap
    · split_ifs at * <;> omega
  calc
    _ ≤ (S.filter (fun q => 2 * q - 1 ∈ S ∧ 2 * q - 1 ∣ 2 ^ a + 1 ∧
      ∃ x ∈ B, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2 * q - 1))).card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqS, ht, hd, x, hx, ⟨p, hpP, hpx⟩, hpath⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqS, ht, hd, x,
        Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hx, hpx⟩⟩, hpath⟩
    _ ≤ B.card := direct_roots_meeting_markers B ha hc hp flat
    _ ≤ ∑ p ∈ P, (D p).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum bound

private theorem lift_charge {a c U x q : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ p∈S,p.Prime ∧ ¬p∣2^a*c) (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (qs : q∈S) (xs : x∈S) (path : Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2*q-1))
    (bad : ¬(x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c)) :
    ∃y∈S, (∃p∈insert 3 c.primeFactors,p∣ordCompl[2] (1+y)) ∧
      Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) y (2*q-1) := by
  classical
  have charge {y : ℕ} (ys : y∈S) (dv : 3∣1+y) (py : Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) y (2*q-1)) :
      ∃y∈S, (∃p∈insert 3 c.primeFactors,p∣ordCompl[2] (1+y)) ∧ Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) y (2*q-1) :=
    ⟨y,ys,⟨3,mem_insert_self ..,Nat.dvd_ordCompl_of_dvd_not_dvd dv (by decide : ¬2∣3)⟩,py⟩
  by_cases x3 : x%3=0
  · have eq := ((Nat.dvd_prime (pr x xs).1).mp (Nat.dvd_of_mod_eq_zero x3)).resolve_left (by decide : (3:ℕ)≠1)
    rcases path.cases_head with here | ⟨v,edge,tail⟩
    · have q2 : q≠2 := by rintro rfl; exact (pr 2 qs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
      omega
    · exact charge edge.2.1 (eq ▸ edge.2.2) tail
  by_cases xm : x%3=2
  · exact charge xs (by omega) path
  let d := ordCompl[2] (1+x)
  let s := (1+x).factorization 2
  have prod : 2^s*d=1+x := Nat.ordProj_mul_ordCompl_eq_self _ _
  by_cases cop : (1+x).Coprime c
  case neg =>
    obtain ⟨p,pp,pd,pc⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
    have ne : p≠2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr pc)
    have odd := pp.odd_of_ne_two ne
    have strip := Nat.dvd_ordCompl_of_dvd_not_dvd pd
      (fun d=>Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr d))
    exact ⟨x,xs,⟨p,mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨pp,pc,hc.pos.ne'⟩),strip⟩,path⟩
  have even := Nat.not_odd_iff_even.mp (fun o=>bad ⟨by omega,o,cop⟩)
  obtain ⟨k,hk⟩ := even
  have ev : s=2*k := by dsimp [s]; omega
  have mod : 2^s%3=1 := by
    rw [ev,pow_mul,Nat.pow_mod (2^2)]
    norm_num
  have dm : d%3=2 := by
    have rel := congrArg (fun z : ℕ=>z%3) prod
    change (2^s*d)%3=(1+x)%3 at rel
    rw [Nat.mul_mod,mod] at rel
    omega
  obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 d dm
  by_cases pc : p∣c
  · exact ⟨x,xs,⟨_,mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨pp,pc,hc.pos.ne'⟩),pd⟩,path⟩
  have nd : p≠2 := by
    rintro rfl
    have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+x≠0)
    exact this pd
  have ps := (flat_relations ha hc pr flat).2.2 p pp nd pc x xs (pd.trans (Nat.ordCompl_dvd _ _))
  have edge : p∈S ∧ x∈S ∧ p∣1+x := ⟨ps,xs,pd.trans (Nat.ordCompl_dvd _ _)⟩
  exact charge ps (by omega) (path.head edge)

/-- Across all direct predecessors 2q−1 of binary-seed targets, at most
Ω(c)+1 reach any ordinary vertex with an exceptional residue, shift valuation or core divisor. -/
theorem tree_count {a c U : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q∈S,(1+q)) = 2*(2^a*c)*(∏ q∈S,q)) (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣2^a+1 ∧ ∃x∈S, ¬(x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c) ∧
      Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2*q-1))).card ≤ (∑p∈c.primeFactors,c.factorization p)+1 := by
  classical
  let P := insert 3 c.primeFactors
  have hP (p : ℕ) (hp : p∈P) : p.Prime := by
    rcases mem_insert.mp hp with rfl|h
    · exact Nat.prime_three
    · exact Nat.prime_of_mem_primeFactors h
  have cap := direct_roots_using_supply P hP ha hc pr bal flat
  apply le_trans _ (cap.trans ?_)
  · apply card_le_card
    intro q h
    obtain ⟨hq,qt,ds,x,xs,ev,path⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq,qt,ds,lift_charge ha hc pr flat hq xs path ev⟩
  · have core : (∑p∈c.primeFactors,(c.factorization p+if p∣c then 0 else 1))=∑p∈c.primeFactors,c.factorization p := by
      apply sum_congr rfl
      intro p h
      simp [Nat.dvd_of_mem_primeFactors h]
    dsimp [P]
    by_cases h3 : 3∈c.primeFactors
    · rw [insert_eq_of_mem h3,core]; omega
    · rw [sum_insert h3,core]
      have off : ¬3∣c := fun h=>h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hc.pos.ne'⟩)
      simp [off,Nat.factorization_eq_zero_of_not_dvd off,Nat.add_comm]

theorem discarded_count {a c U : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ q∈S,(1+q)) = 2*(2^a*c)*(∏ q∈S,q))
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣2^a+1 ∧ ¬(∀x∈S, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2*q-1) → x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c))).card ≤
      (∑p∈c.primeFactors,c.factorization p)+1 := by
  apply le_trans _ (tree_count ha hc pr bal flat)
  apply card_le_card
  intro q h
  obtain ⟨qs,ts,td,no⟩ := mem_filter.mp h
  obtain ⟨x,bad⟩ := Classical.not_forall.mp no
  by_cases xs : x∈S
  · by_cases path : Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2*q-1)
    · exact mem_filter.mpr ⟨qs,ts,td,x,xs,fun pay=>bad (fun _ _=>pay),path⟩
    · exact (bad (fun _ px=>(path px).elim)).elim
  · exact (bad (fun hx _=>(xs hx).elim)).elim

end Erdos1052.EvenRay
/- Descendant sets rooted at an arbitrary ordinary prime. After all exceptional
core divisors have been excluded, the whole descendant set consumes a power of
two. Small Mersenne leaves are the only remaining loss in its dyadic estimate. -/
namespace Erdos1052.EvenRay
open Finset OMA.LayerBudget
open scoped Classical

theorem ordinary_subtree_output {a c U t : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (ts : t∈S)
    (clean : ∀x∈S, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t → (1+x).Coprime c) :
    ∃ T : Finset ℕ, T⊆S ∧
      (∀x∈S, x∈T ↔ Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t) ∧
      ∃k : ℕ, t*(∏q∈T,(q+1))=2^k*(∏q∈T,q) := by
  classical
  let T := S.filter (fun x => Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t)
  let X := t*(∏q∈T,(q+1))
  have sub : T⊆S := filter_subset ..
  have mem (x) (xs : x∈S) : x∈T ↔ Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t := by
    simp [T,xs]
  have pr (p) (ps : p∈S) : p.Prime ∧ p≠2 := ⟨(hp p ps).1, by
    rintro rfl; exact (hp 2 ps).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by simpa only [Nat.add_comm 1] using flat
  have ker (p : ℕ) (pp : p.Prime) (dv : p∣c) : p∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,dv,hc.pos.ne'⟩
  have step := (Generic.facts pr ker form).1
  have inside (r : ℕ) (rp : r.Prime) (nr : r≠2) (dv : r∣X) : r∈T := by
    rcases rp.dvd_mul.mp dv with root|d
    · have eq := (Nat.prime_dvd_prime_iff_eq rp (pr t ts).1).mp root
      exact eq ▸ (mem t ts).mpr .refl
    · obtain ⟨q,qt,d⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
      have path := (mem q (sub qt)).mp qt
      have d' : r∣1+q := by simpa only [Nat.add_comm] using d
      have nc : r∉c.primeFactors := fun rc => ((Nat.Prime.not_coprime_iff_dvd).mpr
        ⟨r,rp,d',Nat.dvd_of_mem_primeFactors rc⟩) (clean q (sub qt) path)
      have rs := step r rp nr nc q (sub qt) d
      exact (mem r rs).mpr (path.head ⟨rs,sub qt,d'⟩)
  have occurs (r : ℕ) (rt : r∈T) : r∣X := by
    rcases ((mem r (sub rt)).mp rt).cases_head with eq|⟨q,edge,path⟩
    · exact eq ▸ dvd_mul_right t _
    · have qt := (mem q edge.2.1).mpr path
      have d : r∣q+1 := by simpa only [Nat.add_comm] using edge.2.2
      exact (d.trans (dvd_prod_of_mem (fun q : ℕ=>q+1) qt)).mul_left _
  obtain ⟨H,out⟩ := Finset.prod_primes_dvd X (fun q h=>(pr q (sub h)).1.prime) occurs
  have increasing {x y : ℕ} (path : Relation.ReflTransGen (fun z v : ℕ=>z∈S ∧ v∈S ∧ z∣1+v) x y) : x≤y := by
    induction path with
    | refl => exact le_rfl
    | tail _ edge ih =>
      obtain ⟨sx,sy,d⟩ := edge
      have grow := two_mul_le (pr _ sx).1 (pr _ sx).2 (pr _ sy).1 (pr _ sy).2
        (by simpa only [Nat.add_comm 1] using d)
      have pos := (pr _ sx).1.pos
      omega
  obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=H) (by
    intro r rp nr rh
    have rt := inside r rp nr (out ▸ rh.mul_left _)
    have nc : r∉c.primeFactors := fun d=>(hp r (sub rt)).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors d) _)
    have rd := dvd_prod_of_mem (fun q : ℕ=>q) rt
    have sq : r*r∣X := out ▸ mul_dvd_mul rd rh
    change r*r∣t*(∏q∈T,(q+1)) at sq
    by_cases same : r=t
    · subst r
      have d := Nat.dvd_of_mul_dvd_mul_left rp.pos sq
      obtain ⟨q,qt,dq⟩ := (rp.prime.dvd_finsetProd_iff _).mp d
      have back := increasing ((mem q (sub qt)).mp qt)
      have grow := two_mul_le rp nr (pr q (sub qt)).1 (pr q (sub qt)).2 dq
      have := rp.two_le
      omega
    · have cop : r.Coprime t := rp.coprime_iff_not_dvd.mpr (fun d=>same ((Nat.prime_dvd_prime_iff_eq rp (pr t ts).1).mp d))
      have d := (cop.mul_left cop).dvd_of_dvd_mul_left sq
      have full := d.trans (Finset.prod_dvd_prod_of_subset T S (fun q : ℕ=>q+1) sub)
      exact Generic.S_sq pr ker form rp nr nc (full.mul_left _))
  refine ⟨T,sub,mem,k,?_⟩
  change X=_
  rw [out,hk,mul_comm]


theorem pure_tree_output {a c U t : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (ts : t∈S) (_seed : t∣2^a+1)
    (clean : ∀x∈S, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t → (1+x).Coprime c) :
    ∃ T : Finset ℕ, T⊆S ∧
      (∀x∈S, x∈T ↔ Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t) ∧
      ∃k : ℕ, t*(∏q∈T,(q+1))=2^k*(∏q∈T,q) := by
  exact ordinary_subtree_output ha hc hp flat ts clean

/-- If every Mersenne leaf in a pure component exceeds the cutoff, its
dyadic output fits inside the indicated narrow multiplicative interval. -/
theorem pure_tree_cutoff {b t k : ℕ} {T : Finset ℕ} (bo : Odd b) (b3 : 3≤b)
    (pr : ∀q∈T,q.Prime ∧ q≠2) (eq : t*(∏q∈T,(q+1))=2^k*(∏q∈T,q))
    (above : ∀r∈T,(∃e : ℕ,r+1=2^e) → 2^b<r) :
    (4*2^b-3)*2^(Nat.clog 2 t)≤(4*2^b)*t := by
  classical
  have form : t*1*(∏q∈T,(q+1))=2^k*1*(∏q∈T,q) := by simpa using eq
  have ker (r : ℕ) (rp : r.Prime) (d : r∣1) : r∈(∅:Finset ℕ) := (rp.not_dvd_one d).elim
  obtain ⟨step,_,uni,_,_,_,_,_⟩ := Generic.facts pr ker form
  obtain ⟨L,sub,leaves,path⟩ := forest_leaves T pr
    (fun q h r rp nr d=>step r rp nr (by simp) q h d)
    (fun r h=>uni r (pr r h).1 (pr r h).2 (by simp))
  have cap := path.trans (leaf_bound bo b3 L (fun r h=>⟨(leaves r h).1,above r (sub h) (leaves r h).2,(leaves r h).2⟩))
  rw [abundance (fun q h=>(pr q h).1)] at cap
  have prodpos : 0<∏q∈T,q := Finset.prod_pos (fun q h=>(pr q h).1.pos)
  have pos : (0:ℚ)<((∏q∈T,q : ℕ):ℚ) := by exact_mod_cast prodpos
  have cut : 3≤4*2^b := by have := Nat.one_le_pow b 2 (by decide); omega
  have cutq : (0:ℚ)<4*(2:ℚ)^b-3 := by
    have one : (1:ℚ)≤(2:ℚ)^b := one_le_pow₀ (by norm_num)
    linarith
  have raw := (div_le_div_iff₀ pos cutq).mp cap
  have num : (∏q∈T,(q+1))*(4*2^b-3)≤(4*2^b)*(∏q∈T,q) := by
    exact_mod_cast (by simpa only [Nat.cast_sub cut,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using raw :
      ((∏q∈T,(q+1) : ℕ):ℚ)*((4*2^b-3 : ℕ):ℚ)≤(4*(2:ℚ)^b)*((∏q∈T,q : ℕ):ℚ))
  have burst : (4*2^b-3)*2^k≤(4*2^b)*t := by
    apply Nat.le_of_mul_le_mul_right _ prodpos
    calc (4*2^b-3)*2^k*(∏q∈T,q) = (4*2^b-3)*(t*(∏q∈T,(q+1))) := by rw [eq]; ring
       _ ≤ (4*2^b)*t*(∏q∈T,q) := by nlinarith only [Nat.mul_le_mul_left t num]
  have major : t≤2^k := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left t (Finset.prod_le_prod' (s:=T) (fun q _=>Nat.le_succ q))).trans eq.le) prodpos
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) ((Nat.clog_le_iff_le_pow (by decide)).mpr major))).trans burst

/-- Count an excessive dyadic deficit anywhere below a core-free seed. -/
theorem clean_all_depth_exceptions {a c U b : ℕ} {S : Finset ℕ} (bo : Odd b) (b3 : 3≤b)
    (ha : 0<a) (hc : Odd c) (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (S.filter (fun q => 2*q-1∈S ∧ 2*q-1∣2^a+1 ∧
      (∀x∈S, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2*q-1) → (1+x).Coprime c) ∧
      (∃x∈S, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x (2*q-1) ∧
        (4*2^b)*x<(4*2^b-3)*2^(Nat.clog 2 x)))).card ≤
      (((Finset.range (b+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime).card := by
  classical
  let M := ((Finset.range (b+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime
  apply le_trans _ (direct_roots_meeting_markers M ha hc pr flat)
  apply card_le_card
  intro q h
  obtain ⟨qs,ts,seed,clean,x,xs,xtarget,bad⟩ := mem_filter.mp h
  obtain ⟨T,sub,reach,k,eq⟩ := ordinary_subtree_output ha hc pr flat xs (fun y ys path => clean y ys (path.trans xtarget))
  have pair (x : ℕ) (xt : x∈T) : x.Prime ∧ x≠2 := ⟨(pr x (sub xt)).1, by
    rintro rfl; exact (pr 2 (sub xt)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have fail : ¬(∀r∈T,(∃e : ℕ,r+1=2^e) → 2^b<r) := fun hl=>bad.not_ge (pure_tree_cutoff bo b3 pair eq hl)
  push Not at fail
  obtain ⟨r,rt,⟨e,he⟩,rs⟩ := fail
  have eb : e≤b := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤e by omega)
    have base := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b by omega)
    rw [pow_succ,←he] at le
    omega
  have rm : r∈M := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨e,Finset.mem_range.mpr (by omega),by omega⟩,(pair r rt).1⟩
  exact mem_filter.mpr ⟨qs,ts,seed,r,rm,((reach r (sub rt)).mp rt).trans xtarget⟩

theorem pure_tree_no_three {t k : ℕ} {T : Finset ℕ} (tr : t.Prime)
    (pr : ∀q∈T,q.Prime ∧ q≠2) (three : 3∉T)
    (eq : t*(∏q∈T,(q+1))=2^k*(∏q∈T,q)) :
    k=Nat.clog 2 t ∧ ∀q∈T, ((1+q).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 q := by
  classical
  have form : t*1*(∏q∈T,(q+1))=2^k*1*(∏q∈T,q) := by simpa using eq
  have ker (r : ℕ) (rp : r.Prime) (d : r∣1) : r∈(∅:Finset ℕ) := (rp.not_dvd_one d).elim
  obtain ⟨step,_,uni,_,_,_,_,_⟩ := Generic.facts pr ker form
  obtain ⟨L,sub,leaves,path⟩ := forest_leaves T pr
    (fun q h r rp nr d=>step r rp nr (by simp) q h d)
    (fun r h=>uni r (pr r h).1 (pr r h).2 (by simp))
  have tail := leaf_bound (b:=3) (by decide) (by decide) (L.erase 7) (by
    intro r h
    obtain ⟨nr,rl⟩ := mem_erase.mp h
    obtain ⟨rr,e,he⟩ := leaves r rl
    refine ⟨rr,?_,e,he⟩
    have rn : r≠3 := fun ht=>three (ht ▸ sub rl)
    by_contra! sz
    have m := mersenne_small rr he (by norm_num at sz; omega)
    norm_num at sz
    omega)
  have limit : (∏q∈L,(((q:ℚ)+1)/(q-1:ℚ))) < 2 := by
    by_cases h : 7∈L
    · rw [←Finset.mul_prod_erase L (fun q : ℕ => (((q:ℚ)+1)/(q-1:ℚ))) h]
      norm_num at tail ⊢
      linarith
    · rw [Finset.erase_eq_of_notMem h] at tail
      exact tail.trans_lt (by norm_num)
  have lt := path.trans_lt limit
  rw [abundance (fun q h=>(pr q h).1)] at lt
  have pp : 0<∏q∈T,q := Finset.prod_pos (fun q h=>(pr q h).1.pos)
  have pq : (0:ℚ)<((∏q∈T,q : ℕ):ℚ) := by exact_mod_cast pp
  have bound : (∏q∈T,(q+1))<2*(∏q∈T,q) := by exact_mod_cast (div_lt_iff₀ pq).mp lt
  have close : 2^k<2*t := by
    apply Nat.lt_of_mul_lt_mul_right
    calc 2^k*(∏q∈T,q)=t*(∏q∈T,(q+1)) := eq.symm
       _ < t*(2*(∏q∈T,q)) := Nat.mul_lt_mul_of_pos_left bound tr.pos
       _ = _ := by ring
  obtain ⟨wt,all,_⟩ := OMA.ElevenComponent.tight_pure_component (fun q h=>(pr q h).1) close eq
  have wp := OMA.GaussianWeight.weight_prime (w:=fun n : ℕ=>(n.primeFactorsList.map (Nat.clog 2)).sum) (fun _=>rfl) tr
  exact ⟨wt.symm.trans wp,all⟩

theorem tight_seed_tree {a c U t : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (ts : t∈S) (seed : t∣2^a+1)
    (clean : ∀x∈S, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t → x≠3 ∧ (1+x).Coprime c) :
    ∃ T : Finset ℕ, T⊆S ∧
      (∀x∈S, x∈T ↔ Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t) ∧
      t*(∏q∈T,(q+1))=2^(Nat.clog 2 t)*(∏q∈T,q) ∧
      ∀x∈T, ((1+x).primeFactorsList.map (Nat.clog 2)).sum=Nat.clog 2 x := by
  obtain ⟨T,sub,reach,k,eq⟩ := pure_tree_output ha hc hp flat ts seed (fun x h p=>(clean x h p).2)
  have prime (x : ℕ) (h : x∈T) : x.Prime ∧ x≠2 := ⟨(hp x (sub h)).1,by
    rintro rfl; exact (hp 2 (sub h)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have three : 3∉T := fun ht=>(clean 3 (sub ht) ((reach 3 (sub ht)).mp ht)).1 rfl
  obtain ⟨rfl,shifts⟩ := pure_tree_no_three (hp t ts).1 prime three eq
  exact ⟨T,sub,reach,eq,shifts⟩

end Erdos1052.EvenRay
/- Tight odd successors of 2^j-d follow the set bits of the deficit. -/
namespace OMA.NearDyadicTree
open OMA.GaussianWeight (weight_mul weight_two_pow prime_near_dyadic)

/-- A tight shift peels the lowest bit off a nontrivial odd deficit.
The remaining odd part is itself prime and still has a square-root gap. -/
theorem step {d j x : ℕ} (od : Odd d) (dt : 1<d) (near : x+d=2^j)
    (gap : d^2<x) (tight : ((1+x).primeFactorsList.map (Nat.clog 2)).sum≤Nat.clog 2 x) :
    let s := (d-1).factorization 2
    let e := ordCompl[2] (d-1)
    let y := ordCompl[2] (1+x)
    0<s ∧ s<j ∧ Odd e ∧ e<d ∧ d=2^s*e+1 ∧
      y.Prime ∧ Odd y ∧ y+e=2^(j-s) ∧ e^2<y ∧ 1+x=2^s*y ∧
      (1+x).factorization 2=s ∧ ∀p : ℕ, p.Prime → p≠2 → (p∣1+x ↔ p=y) := by
  intro s e child
  have dn : d-1≠0 := by omega
  have pos : 0<e := Nat.ordCompl_pos 2 dn
  have en : ¬2∣e := Nat.not_dvd_ordCompl Nat.prime_two dn
  have eo : Odd e := Nat.not_even_iff_odd.mp fun h=>en (even_iff_two_dvd.mp h)
  have dec : 2^s*e=d-1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have ds : d=2^s*e+1 := by omega
  have two : 2∣d-1 := by have := Nat.odd_iff.mp od; omega
  have sp : 0<s := Nat.prime_two.factorization_pos_of_dvd dn two
  have A := Nat.two_pow_pos s
  have elow := Nat.le_mul_of_pos_left e A
  have ed : e<d := by omega
  have sj : s<j := by
    by_contra! no
    have cap := Nat.pow_le_pow_right (by decide : 0<2) no
    have := Nat.le_mul_of_pos_right (2^s) pos
    omega
  have split : 2^s*2^(j-s)=2^j := by rw [←pow_add]; congr 1; omega
  have eb : e<2^(j-s) := by
    by_contra! no
    have := Nat.mul_le_mul_left (2^s) no
    omega
  let y := 2^(j-s)-e
  have ye : y+e=2^(j-s) := Nat.sub_add_cancel eb.le
  have vy : 1+x=2^s*y := by
    have z := congrArg (fun z : ℕ=>2^s*z) ye
    rw [Nat.mul_add] at z; omega
  have evenpow : 2∣2^(j-s) := dvd_pow_self 2 (by omega)
  have yo : Odd y := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp eo; omega)
  have yn : ¬2∣y := fun h=>Nat.not_even_iff_odd.mpr yo (even_iff_two_dvd.mpr h)
  have childEq : child=y := by
    change ordCompl[2] (1+x)=y
    rw [vy,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two yn]
  have yg : e^2<y := by
    by_contra! no
    have top := Nat.mul_le_mul_left (2^s) no
    have d2 := Nat.mul_le_mul (show 2^s*e≤d by omega) ed.le
    nlinarith only [d2,top,vy,gap]
  have nt : 1<y := by have := Nat.one_le_pow 2 e pos; omega
  have cp := Nat.clog_le_of_le_pow (show x≤2^j by omega)
  rw [vy,weight_mul (w:=fun n : ℕ=>(n.primeFactorsList.map (Nat.clog 2)).sum) (fun _=>rfl) A.ne' yo.pos.ne',weight_two_pow (w:=fun n : ℕ=>(n.primeFactorsList.map (Nat.clog 2)).sum) (fun _=>rfl)] at tight
  have yp := prime_near_dyadic nt yo ye.symm yg (show (y.primeFactorsList.map (Nat.clog 2)).sum≤j-s by omega)
  have fac : (1+x).factorization 2=s := by
    rw [vy,Nat.factorization_mul A.ne' yo.pos.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd yn,Nat.add_zero]
  rw [childEq]
  refine ⟨sp,sj,eo,ed,ds,yp,yo,ye,yg,vy,fac,?_⟩
  intro p pp n2
  constructor
  · intro dv; rw [vy] at dv
    rcases pp.dvd_mul.mp dv with t|h
    · exact (n2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow t))).elim
    · exact (Nat.prime_dvd_prime_iff_eq pp yp).mp h
  · rintro rfl; rw [vy]; exact dvd_mul_left ..

private theorem bits {d s e : ℕ} (sp : 0<s) (shape : d=2^s*e+1) :
    d.bitIndices=0::(e.bitIndices.map (·+s)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero sp.ne'
  rw [shape,pow_succ',mul_assoc,Nat.bitIndices_two_mul_add_one,Nat.bitIndices_two_pow_mul,
    List.map_map]
  rfl

private theorem log_step {d s e : ℕ} (sp : 0<s) (ep : 0<e) (shape : d=2^s*e+1) :
    Nat.log 2 d=s+Nat.log 2 e := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    exact (Nat.mul_le_mul_left (2^s) (Nat.pow_log_le_self 2 ep.ne')).trans (by omega)
  · rw [Nat.add_assoc,pow_add]
    have lo := Nat.lt_pow_succ_log_self (by decide : 1<2) e
    have A : 2≤2^s := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ s by omega)
    have up := Nat.mul_le_mul_left (2^s) (show e+1≤2^(Nat.log 2 e+1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at up; omega

/-- The chain has one vertex per set bit of d. Its sole terminal is the
Mersenne prime of exponent j-floor(log₂ d). Each other vertex has exactly
one odd prime divisor of its shift. -/
theorem chain {S : Finset ℕ} (prime : ∀x∈S,x.Prime)
    (closure : ∀x∈S,∀p,p.Prime → p≠2 → p∣1+x → p∈S)
    (tight : ∀x∈S,((1+x).primeFactorsList.map (Nat.clog 2)).sum≤Nat.clog 2 x) {d j x : ℕ} (od : Odd d)
    (near : x+d=2^j) (gap : d^2<x) (xs : x∈S) :
    ∃L : List ℕ, (x::L).length=d.bitIndices.length ∧
      (∀p∈x::L,p∈S) ∧ (x::L).IsChain (fun h z=>
        ordCompl[2] (1+h)=z ∧ ∀p : ℕ,p.Prime → p≠2 → (p∣1+h ↔ p=z)) ∧
      (x::L).getLast (by simp)+1=2^(j-Nat.log 2 d) ∧ (j-Nat.log 2 d).Prime := by
  induction d using Nat.strong_induction_on generalizing x j with
  | _ d ih =>
    by_cases one : d=1
    · subst d
      refine ⟨[],by simp,by simpa using xs,by simp,by simpa using near,?_⟩
      have xp : x=2^j-1 := by omega
      have mp : (mersenne j).Prime := by simpa only [mersenne,←xp] using prime x xs
      simpa using Nat.Prime.of_mersenne mp
    · have dp := od.pos
      let s := (d-1).factorization 2
      let e := ordCompl[2] (d-1)
      let y := ordCompl[2] (1+x)
      obtain ⟨sp,sj,eo,ed,ds,yp,yo,ye,yg,vy,fac,unique⟩ := step od (by omega) near gap (tight x xs)
      change d=2^s*e+1 at ds
      change 0<s at sp
      change Odd e at eo
      change e<d at ed
      change Odd y at yo
      change y+e=2^(j-s) at ye
      change e^2<y at yg
      have yn : y≠2 := by have := Nat.odd_iff.mp yo; omega
      have ys : y∈S := closure x xs y yp yn ((unique y yp yn).mpr rfl)
      obtain ⟨L,len,mem,links,last,ex⟩ := ih e ed eo ye yg ys
      have count := congrArg List.length (bits sp ds)
      simp only [List.length_cons,List.length_map] at count
      have lo := log_step sp eo.pos ds
      have exp : j-Nat.log 2 d=(j-s)-Nat.log 2 e := by rw [lo,Nat.sub_sub]
      refine ⟨y::L,?_,?_,List.isChain_cons_cons.mpr ⟨⟨rfl,unique⟩,links⟩,?_,?_⟩
      · simp only [List.length_cons] at len ⊢
        omega
      · intro p h; rcases List.mem_cons.mp h with rfl|h
        · exact xs
        · exact mem p h
      · simpa only [List.getLast_cons_cons,exp] using last
      · exact exp ▸ ex

/-- The set bits index explicit vertices, ready for residue tests at any
fixed modulus. If every shift has odd two-adic valuation, consecutive
set-bit positions of d must differ by an odd number. -/
theorem positions {S : Finset ℕ}
    (closure : ∀x∈S,∀p,p.Prime → p≠2 → p∣1+x → p∈S)
    (tight : ∀x∈S,((1+x).primeFactorsList.map (Nat.clog 2)).sum≤Nat.clog 2 x) {d j x : ℕ} (od : Odd d)
    (near : x+d=2^j) (gap : d^2<x) (xs : x∈S) :
    (∀i∈d.bitIndices,2^(j-i)-d/2^i∈S) ∧
    ((∀z∈S,Odd ((1+z).factorization 2)) → d.bitIndices.IsChain (fun a b=>Odd (b-a))) := by
  induction d using Nat.strong_induction_on generalizing x j with
  | _ d ih =>
    by_cases one : d=1
    · subst d
      constructor
      · intro i hi
        have : i=0 := by simpa using hi
        subst i; simpa [show 2^j-1=x by omega] using xs
      · simp
    · have dp := od.pos
      let s := (d-1).factorization 2
      let e := ordCompl[2] (d-1)
      let y := ordCompl[2] (1+x)
      obtain ⟨sp,sj,eo,ed,ds,yp,yo,ye,yg,vy,fac,unique⟩ := step od (by omega) near gap (tight x xs)
      change d=2^s*e+1 at ds
      change 0<s at sp
      change Odd e at eo
      change e<d at ed
      change Odd y at yo
      change y+e=2^(j-s) at ye
      change e^2<y at yg
      change (1+x).factorization 2=s at fac
      have yn : y≠2 := by have := Nat.odd_iff.mp yo; omega
      have ys : y∈S := closure x xs y yp yn ((unique y yp yn).mpr rfl)
      obtain ⟨vals,par⟩ := ih e ed eo ye yg ys
      have bit := bits sp ds
      have half : d/2^s=e := by
        rw [ds,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : s≠0)),Nat.add_zero]
      constructor
      · intro i hi
        rw [bit,List.mem_cons] at hi
        rcases hi with rfl|h
        · simpa only [Nat.sub_zero,pow_zero,Nat.div_one,show 2^j-d=x by omega] using xs
        · obtain ⟨k,km,rfl⟩ := List.mem_map.mp h
          have cut : d/2^(k+s)=e/2^k := by rw [Nat.add_comm k s,pow_add,←Nat.div_div_eq_div_mul,half]
          rw [cut,show j-(k+s)=j-s-k by omega]
          exact vals k km
      · intro cost
        have evenGap := cost x xs
        rw [fac] at evenGap
        have shifted : (e.bitIndices.map (·+s)).IsChain (fun a b=>Odd (b-a)) := by
          apply (List.isChain_map _).mpr
          simpa only [Nat.add_sub_add_right] using par cost
        have first : ∃l : List ℕ,e.bitIndices=0::l := by
          obtain ⟨z,ez⟩ := eo
          rw [show e=2*z+1 by omega,Nat.bitIndices_two_mul_add_one]
          exact ⟨_,rfl⟩
        obtain ⟨l,head⟩ := first
        rw [bit,head,List.map_cons,Nat.zero_add,List.isChain_cons_cons]
        exact ⟨by simpa using evenGap,by simpa only [head,List.map_cons,Nat.zero_add] using shifted⟩

end OMA.NearDyadicTree
namespace Erdos1052.EvenRay
open Finset

/-- Every near-dyadic direct seed in a clean component determines its
whole odd-prime chain. The digits of d identify reached primes and
the last digit identifies a Mersenne prime and its prime exponent. -/
theorem near_dyadic_seed {a c U t d j : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (ts : t∈S) (seed : t∣2^a+1)
    (clean : ∀x∈S, Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) x t →
      x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c)
    (od : Odd d) (near : t+d=2^j) (gap : d^2<t) :
    (∀i∈d.bitIndices, let v:=2^(j-i)-d/2^i
      v∈S ∧ Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) v t) ∧
    (2^(j-Nat.log 2 d)-1∈S ∧
      Relation.ReflTransGen (fun y z : ℕ=>y∈S ∧ z∈S ∧ y∣1+z) (2^(j-Nat.log 2 d)-1) t ∧
      (j-Nat.log 2 d).Prime) ∧
    d.bitIndices.IsChain (fun i k=>Odd (k-i)) := by
  obtain ⟨T,sub,reach,pure,all⟩ := tight_seed_tree ha hc hp flat ts seed (by
    intro x xs path
    obtain ⟨xm,_,xc⟩ := clean x xs path
    exact ⟨by omega,xc⟩)
  have pr (x : ℕ) (h : x∈T) : x.Prime ∧ x≠2 := ⟨(hp x (sub h)).1,by
    rintro rfl; exact (hp 2 (sub h)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have eq : t*1*(∏q∈T,(q+1))=2^(Nat.clog 2 t)*1*(∏q∈T,q) := by simpa only [mul_one] using pure
  have kernel (r : ℕ) (rp : r.Prime) (dv : r∣1) : r∈(∅:Finset ℕ) := (rp.not_dvd_one dv).elim
  obtain ⟨cl,_,_,_,_,_,_,_⟩ := OMA.LayerBudget.Generic.facts pr kernel eq
  have closed (x : ℕ) (xs : x∈T) (p : ℕ) (pp : p.Prime) (n2 : p≠2) (dv : p∣1+x) : p∈T :=
    cl p pp n2 (by simp) x xs (by simpa only [Nat.add_comm 1] using dv)
  have root := (reach t ts).mpr Relation.ReflTransGen.refl
  have tight (x : ℕ) (xs : x∈T) := (all x xs).le
  obtain ⟨values,gaps⟩ := OMA.NearDyadicTree.positions closed tight od near gap root
  obtain ⟨L,_,inside,_,last,ex⟩ := OMA.NearDyadicTree.chain (fun x h=>(pr x h).1) closed tight od near gap root
  have endpoint : 2^(j-Nat.log 2 d)-1∈T := by
    have fin := inside _ (List.getLast_mem (l:=t::L) (by simp))
    rwa [show 2^(j-Nat.log 2 d)-1=(t::L).getLast (by simp) by omega]
  refine ⟨fun i hi=>⟨sub (values i hi),(reach _ (sub (values i hi))).mp (values i hi)⟩,
    ⟨sub endpoint,(reach _ (sub endpoint)).mp endpoint,ex⟩,?_⟩
  exact gaps fun x h=>(clean x (sub h) ((reach x (sub h)).mp h)).2.1

/-- The deficit from the least dyadic majorant of an odd ordinary prime
automatically supplies both the parity and the exact split used above. -/
theorem canonical_deficit {t : ℕ} (tp : t.Prime) (n2 : t≠2) :
    Odd (2^(Nat.clog 2 t)-t) ∧ t+(2^(Nat.clog 2 t)-t)=2^(Nat.clog 2 t) := by
  have odd := Nat.odd_iff.mp (tp.odd_of_ne_two n2)
  have cap := Nat.le_pow_clog (by decide : 1<2) t
  have k : Nat.clog 2 t≠0 := by
    intro z; rw [z,pow_zero] at cap; have := tp.one_lt; omega
  have even : 2∣(2:ℕ)^(Nat.clog 2 t) := dvd_pow_self 2 k
  exact ⟨Nat.odd_iff.mpr (by omega),by omega⟩

end Erdos1052.EvenRay



/- Binary prefixes excluded throughout a direct seed tree. -/
namespace Erdos1052.FurtherTree
open Finset Erdos1052.EvenRay
open scoped Classical

/-- An odd Mersenne exponent and a square prefix of odd binary logarithm
make the prime attached to that prefix a nontrivial difference of squares. -/
private theorem square_obstruction {d j i k : ℕ} (hk : 2≤k)
    (leading : d/2^i=k^2) (width : Odd (Nat.log 2 (k^2)))
    (terminal : Odd (j-Nat.log 2 d)) (three : 3≤j-Nat.log 2 d)
    (pr : (2^(j-i)-d/2^i).Prime) : False := by
  let h := Nat.log 2 (k^2)
  have hi : h=Nat.log 2 d-i := by
    change Nat.log 2 (k^2)=_
    rw [←leading,Nat.log_div_base_pow]
  obtain ⟨u,hu⟩ := width
  change h=2*u+1 at hu
  obtain ⟨v,hv⟩ := terminal
  let n := u+v+1
  have nn : j-i=n+n := by dsimp [n]; omega
  let A := 2^n
  have power : (2:ℕ)^(j-i)=A^2 := by rw [nn,pow_add,pow_two]
  have before : k^2 < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have big := Nat.pow_le_pow_right (by decide : 0<2) (show h+1+2≤j-i by omega)
  rw [pow_add (2:ℕ) (h+1) 2, power] at big
  have large : 1+k<A := by
    by_contra! small
    have bound := Nat.pow_le_pow_left small 2
    nlinarith only [big,before,bound,show 0≤(k-2)^2 by positivity,hk]
  rw [leading,power,sq_tsub_sq] at pr
  exact Nat.not_prime_mul (by omega) (by omega) pr

/-- A near-dyadic node in any clean direct component has no odd-square
prefix with odd binary logarithm. The prefix 1001 is the smallest example. -/
theorem no_square_prefix {a c U t x d j : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (ts : t∈S) (seed : t∣2^a+1)
    (clean : ∀z∈S,Relation.ReflTransGen (fun y w : ℕ=>y∈S ∧ w∈S ∧ y∣1+w) z t →
      z≠3 ∧ (1+z).Coprime c)
    (xs : x∈S) (path : Relation.ReflTransGen (fun y w : ℕ=>y∈S ∧ w∈S ∧ y∣1+w) x t)
    (od : Odd d) (near : x+d=2^j) (gap : d^2<x)
    {i k : ℕ} (hk : 2≤k) (ko : Odd k) (width : Odd (Nat.log 2 (k^2))) : d/2^i≠k^2 := by
  intro leading
  obtain ⟨T,sub,reach,pure,tight⟩ := tight_seed_tree ha hc hp flat ts seed clean
  have pr (z : ℕ) (h : z∈T) : z.Prime ∧ z≠2 := ⟨(hp z (sub h)).1,by
    rintro rfl
    exact (hp 2 (sub h)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : t*1*(∏q∈T,(q+1))=2^(Nat.clog 2 t)*1*(∏q∈T,q) := by simpa using pure
  have ker (r : ℕ) (rp : r.Prime) (dv : r∣1) : r∈(∅:Finset ℕ) := (rp.not_dvd_one dv).elim
  have step := (OMA.LayerBudget.Generic.facts pr ker form).1
  have cl (z : ℕ) (zs : z∈T) (r : ℕ) (rp : r.Prime) (nr : r≠2) (dv : r∣1+z) : r∈T :=
    step r rp nr (by simp) z zs (by simpa only [Nat.add_comm 1] using dv)
  have xt := (reach x xs).mpr path
  have tw (z : ℕ) (h : z∈T) := (tight z h).le
  have vals := (OMA.NearDyadicTree.positions cl tw od near gap xt).1
  obtain ⟨L,_,inside,_,last,ep⟩ := OMA.NearDyadicTree.chain (fun z h=>(pr z h).1) cl tw od near gap xt
  have n2 : j-Nat.log 2 d≠2 := by
    intro eq
    rw [eq] at last
    have f := inside _ (List.getLast_mem (l:=x::L) (by simp))
    exact (clean _ (sub f) ((reach _ (sub f)).mp f)).1 (by omega)
  have bi : i∈d.bitIndices := by
    rw [Nat.mem_bitIndices,Nat.testBit_eq_decide_div_mod_eq,leading,decide_eq_true_eq]
    exact Nat.odd_iff.mp ko.pow
  exact square_obstruction hk leading width (ep.odd_of_ne_two n2) (by have := ep.two_le; omega) (pr _ (vals i bi)).1

/-- A uniform, core-only count at arbitrary depth. The excluded interval
for the leading four bits is [9·2^i,10·2^i) for any i. -/
theorem square_prefix_count {a c U : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))
      =2*(2^a*c)*(∏q∈S,q))
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣2^a+1 ∧ ∃x∈S,
      Relation.ReflTransGen (fun y w : ℕ=>y∈S ∧ w∈S ∧ y∣1+w) x (2*q-1) ∧
      let d:=2^(Nat.clog 2 x)-x
      d^2<x ∧ ∃i k : ℕ, 2≤k ∧ Odd k ∧ Odd (Nat.log 2 (k^2)) ∧ d/2^i=k^2)).card
       ≤ (∑p∈c.primeFactors,c.factorization p)+1 := by
  apply le_trans _ (discarded_count ha hc hp bal flat)
  apply card_le_card
  intro q h
  obtain ⟨qs,ts,seed,x,xs,path,gap,i,k,hk,ko,width,pref⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨qs,ts,seed,?_⟩
  intro clean
  have n2 : x≠2 := by
    rintro rfl
    exact (hp 2 xs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  obtain ⟨odd,eq⟩ := canonical_deficit (hp x xs).1 n2
  exact no_square_prefix ha hc hp flat ts seed (fun z zs p=>⟨by have := (clean z zs p).1; omega,(clean z zs p).2.2⟩)
    xs path odd eq gap hk ko width pref

end Erdos1052.FurtherTree


/- Convergence of the product of the worst dyadic gaps across disjoint seed trees. -/
namespace Erdos1052.FurtherTree
open Finset Erdos1052.EvenRay OMA.LayerBudget
open scoped Classical

private theorem subtree_ratio {a c U y : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (ys : y∈S) (clean : ∀r∈S,Relation.ReflTransGen (fun u v : ℕ=>u∈S ∧ v∈S ∧ u∣1+v) r y →
      (1+r).Coprime c) :
    (2:ℚ)^(Nat.clog 2 y)/y ≤
      ∏r∈S.filter (fun r=>Relation.ReflTransGen (fun u v : ℕ=>u∈S ∧ v∈S ∧ u∣1+v) r y),(1+1/(r:ℚ)) := by
  obtain ⟨T,sub,reach,k,eq⟩ := ordinary_subtree_output ha hc hp flat ys clean
  have repr : S.filter (fun r=>Relation.ReflTransGen (fun u v : ℕ=>u∈S ∧ v∈S ∧ u∣1+v) r y)=T := by
    ext r
    exact mem_filter.trans ⟨fun h=>(reach r h.1).mpr h.2,fun h=>⟨sub h,(reach r (sub h)).mp h⟩⟩
  rw [repr,abundance (fun p h=>(hp p (sub h)).1)]
  have den : 0<∏r∈T,r := prod_pos (fun p h=>(hp p (sub h)).1.pos)
  have major : y≤2^k := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left y (Finset.prod_le_prod' (s:=T) (fun r _=>Nat.le_succ r))).trans eq.le) den
  apply (div_le_div_iff₀ (by exact_mod_cast (hp y ys).1.pos) (by exact_mod_cast den)).mpr
  exact_mod_cast (show 2^(Nat.clog 2 y)*(∏r∈T,r) ≤ (∏r∈T,(r+1))*y by
    rw [Nat.mul_comm _ y,eq]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow major)))

/-- At most Ω(c)+1+M(b) exceptional roots suffice, simultaneously for every
choice of one descendant per remaining tree. The entire product tends to one
at the explicit rate 4·2^b/(4·2^b−3). -/
theorem collective_tail {a c U b : ℕ} {S : Finset ℕ} (bo : Odd b) (b3 : 3≤b)
    (ha : 0<a) (hc : Odd c) (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))
      =2*(2^a*c)*(∏q∈S,q))
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    ∃ E : Finset ℕ, E⊆S ∧ E.card≤(∑p∈c.primeFactors,c.factorization p)+1+
      (((range (b+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime).card ∧
    (∀q∈S\E, 2*q-1∈S → 2*q-1∣2^a+1 → ∀r∈S,
      Relation.ReflTransGen (fun y w : ℕ=>y∈S ∧ w∈S ∧ y∣1+w) r (2*q-1) → r%3=1 ∧ Odd ((1+r).factorization 2) ∧ (1+r).Coprime c) ∧
    ∀ (Q : Finset ℕ) (x : ℕ→ℕ), Q⊆S\E →
      (∀q∈Q, 2*q-1∈S ∧ 2*q-1∣2^a+1 ∧ x q∈S ∧
        Relation.ReflTransGen (fun u v : ℕ=>u∈S ∧ v∈S ∧ u∣1+v) (x q) (2*q-1)) →
      (∏q∈Q,((2:ℚ)^(Nat.clog 2 (x q))/(x q:ℚ))) ≤ 4*(2:ℚ)^b/(4*(2:ℚ)^b-3) := by
  let R (u v : ℕ) := Relation.ReflTransGen (fun u v : ℕ=>u∈S ∧ v∈S ∧ u∣1+v) u v
  let M := ((range (b+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime
  let D := S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣2^a+1 ∧ ¬∀r∈S,R r (2*q-1) →
    r%3=1 ∧ Odd ((1+r).factorization 2) ∧ (1+r).Coprime c)
  let B := S.filter (fun q=>2*q-1∈S ∧ 2*q-1∣2^a+1 ∧ ∃r∈M,R r (2*q-1))
  have cardD := discarded_count ha hc hp bal flat
  have cardB := direct_roots_meeting_markers M ha hc hp flat
  refine ⟨D∪B,Finset.union_subset (filter_subset ..) (filter_subset ..),
    (card_union_le _ _).trans (Nat.add_le_add cardD cardB),?_,?_⟩
  · intro q hq ts seed r rs reach
    have h := mem_sdiff.mp hq
    by_contra fail
    apply h.2
    apply mem_union_left
    apply mem_filter.mpr
    exact ⟨h.1,ts,seed,fun all=>fail (all r rs reach)⟩
  intro Q x sub roots
  let T (q : ℕ) := S.filter (fun r=>R r (x q))
  let P := Q.biUnion T
  have seen {q r : ℕ} (h : r∈T q) : r∈S ∧ R r (x q) := mem_filter.mp h
  have path {q r : ℕ} (hq : q∈Q) (h : r∈T q) : R r (2*q-1) := (seen h).2.trans (roots q hq).2.2.2
  have clean (q : ℕ) (hq : q∈Q) (r : ℕ) (rs : r∈S) (reach : R r (2*q-1)) : (1+r).Coprime c := by
    have ne := (mem_sdiff.mp (sub hq)).2
    have qs := (mem_sdiff.mp (sub hq)).1
    have all : ∀u∈S,R u (2*q-1) → u%3=1 ∧ Odd ((1+u).factorization 2) ∧ (1+u).Coprime c := by
      by_contra fail
      exact ne (mem_union_left _ (show q∈D from mem_filter.mpr ⟨qs,(roots q hq).1,(roots q hq).2.1,fail⟩))
    exact (all r rs reach).2.2
  have disj : (Q : Set ℕ).PairwiseDisjoint T := by
    intro p ps q qs diff
    apply Finset.disjoint_left.mpr
    intro r rp rq
    have eq := unique_seed_of_descendant ha hc hp flat (roots p ps).2.1 (roots q qs).2.1 (path ps rp) (path qs rq)
    have pp := (hp p (mem_sdiff.mp (sub ps)).1).1.pos
    have qp := (hp q (mem_sdiff.mp (sub qs)).1).1.pos
    exact diff (by omega)
  have sp : P⊆S := by
    intro r h
    obtain ⟨q,_,rt⟩ := mem_biUnion.mp h
    exact (seen rt).1
  have pr (r : ℕ) (rs : r∈P) : r.Prime ∧ r≠2 := ⟨(hp r (sp rs)).1,by
    rintro rfl
    exact (hp 2 (sp rs)).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  obtain ⟨single,_,step⟩ := flat_relations ha hc hp flat
  obtain ⟨L,ls,leaf,cap⟩ := forest_leaves P pr (by
    intro z h r rp n2 d
    obtain ⟨q,hq,zt⟩ := mem_biUnion.mp h
    have dv : r∣1+z := by simpa only [Nat.add_comm 1] using d
    have rc : ¬r∣c := fun t => ((Nat.Prime.not_coprime_iff_dvd).mpr ⟨r,rp,dv,t⟩) (clean q hq z (sp h) (path hq zt))
    have rs := step r rp n2 rc z (sp h) dv
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨rs,(seen zt).2.head ⟨rs,sp h,dv⟩⟩⟩) (by
    intro r hr p hp z hz d e
    exact single r (sp hr) p (sp hp) z (sp hz) (by simpa only [Nat.add_comm 1] using d) (by simpa only [Nat.add_comm 1] using e))
  have tail := leaf_bound bo b3 L (by
    intro r hr
    obtain ⟨rp,e,he⟩ := leaf r hr
    refine ⟨rp,?_,e,he⟩
    by_contra! small
    have eb : e≤b := by
      by_contra! no
      have low := Nat.pow_le_pow_right (by decide : 0<2) (show b+1≤e by omega)
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤b by omega)
      rw [pow_succ,←he] at low
      omega
    have rm : r∈M := mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_range.mpr (by omega),by omega⟩,rp⟩
    obtain ⟨q,hq,rt⟩ := mem_biUnion.mp (ls hr)
    have h := mem_sdiff.mp (sub hq)
    exact h.2 (mem_union_right _ (show q∈B from mem_filter.mpr ⟨h.1,(roots q hq).1,(roots q hq).2.1,r,rm,path hq rt⟩)))
  apply le_trans _ (cap.trans tail)
  change _ ≤ ∏r∈Q.biUnion T,(1+1/(r:ℚ))
  rw [prod_biUnion disj]
  apply prod_le_prod (fun q _=>by positivity)
  intro q hq
  exact subtree_ratio ha hc hp flat (roots q hq).2.2.1 (fun r rs reach=>clean q hq r rs (reach.trans (roots q hq).2.2.2))

end Erdos1052.FurtherTree


/- The product of well-rounded direct roots leaves a large complementary
divisor of the binary seed. -/
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical

/-- The next dyadic multiple of the cofactor lies at least 2^j above 2^a.
Comparing this exact integer spacing with the collective gap bounds the cofactor. -/
private theorem dyadic_cofactor {a b j k D : ℕ} (ha : 0<a) (b3 : 3≤b)
    (fact : k*D=2^a+1) (lower : D≤2^j)
    (upper : (4*2^b-3)*2^j≤4*2^b*D) :
    (4*2^b-3)*(D-1)≤3*k*D := by
  let C := 4*2^b-3
  have big := Nat.pow_le_pow_right (by decide : 0<2) b3
  have span : 4*2^b=C+3 := by dsimp [C]; omega
  have cb : 29≤C := by dsimp [C]; omega
  have ab : 2≤2^a := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤a by omega)
  have kp : 0<k := by by_contra! zero; simp [show k=0 by omega] at fact
  have dp : 0<D := by by_contra! zero; simp [show D=0 by omega] at fact
  have dn : D≤2^a+1 := fact ▸ Nat.le_mul_of_pos_left D kp
  change C*2^j≤4*2^b*D at upper
  rw [span] at upper
  have ja : j≤a := by
    by_contra! no
    have inc := Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤j by omega)
    rw [pow_succ] at inc
    have ub := (Nat.mul_le_mul_left C inc).trans (upper.trans (Nat.mul_le_mul_left (C+3) dn))
    have test : 29*(2^a-1)≤C*(2^a-1) := Nat.mul_le_mul_right _ cb
    have zz : 2^a-1+1=2^a := by omega
    nlinarith only [ub,test,zz,ab,show C*(2^a-1+1)=C*2^a by rw [zz]]
  have pow : 2^(a-j)*2^j=2^a := by rw [←pow_add,Nat.sub_add_cancel ja]
  have mult : 2^(a-j)<k := by
    by_contra! fail
    have lim := (Nat.mul_le_mul_left k lower).trans (Nat.mul_le_mul_right (2^j) fail)
    omega
  have step := Nat.mul_le_mul_right (2^j) (show 2^(a-j)+1≤k by omega)
  rw [Nat.add_mul,pow,one_mul] at step
  have cut := (Nat.mul_le_mul_left C step).trans (by
    simpa only [Nat.mul_left_comm C k,Nat.mul_left_comm k (C+3)] using Nat.mul_le_mul_left k upper :
    C*(k*2^j)≤(C+3)*(k*D))
  have nn : D-1+1=D := by omega
  have dl := Nat.mul_le_mul_left C lower
  have de : C*(D-1+1)=C*D := by rw [nn]
  change C*(D-1)≤3*k*D
  nlinarith only [cut,dl,fact,de,show C*(k*D)=C*(2^a+1) by rw [fact]]

/-- After at most Ω(c)+1+M(b) exceptions, any product D of remaining direct
roots which divides the binary seed leaves cofactor k with
(4·2^b−3)(D−1)≤3kD. In particular each nonempty product leaves k≥(4·2^b−3)/6. -/
theorem complementary_factor {a c U b : ℕ} {S : Finset ℕ} (bo : Odd b) (b3 : 3≤b)
    (ha : 0<a) (hc : Odd c) (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))
      =2*(2^a*c)*(∏q∈S,q))
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    ∃ E : Finset ℕ, E⊆S ∧ E.card≤(∑p∈c.primeFactors,c.factorization p)+1+
      (((range (b+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime).card ∧
    ∀ (Q : Finset ℕ), Q⊆S\E → (∀q∈Q, 2*q-1∈S ∧ 2*q-1∣2^a+1) →
      let D:=∏q∈Q,(2*q-1)
      ∀k : ℕ, k*D=2^a+1 → (4*2^b-3)*(D-1)≤3*k*D ∧ (Q.Nonempty → 4*2^b-3≤6*k) := by
  obtain ⟨E,sub,card,_,tail⟩ := collective_tail bo b3 ha hc hp bal flat
  refine ⟨E,sub,card,?_⟩
  intro Q qs roots D k fact
  let J := ∑q∈Q,Nat.clog 2 (2*q-1)
  have mass := tail Q (fun q=>2*q-1) qs (fun q h=>⟨(roots q h).1,(roots q h).2,(roots q h).1,.refl⟩)
  have pos : 0<D := prod_pos (fun q h=>(hp _ (roots q h).1).1.pos)
  have lower : D≤2^J := by
    have all := Finset.prod_le_prod' (s:=Q) (fun q (_ : q∈Q)=>Nat.le_pow_clog (by decide : 1<2) (2*q-1))
    simpa only [D,J,Finset.prod_pow_eq_pow_sum] using all
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,←Nat.cast_prod] at mass
  change (2:ℚ)^J/(D:ℚ) ≤ 4*(2:ℚ)^b/(4*(2:ℚ)^b-3) at mass
  have big := Nat.pow_le_pow_right (by decide : 0<2) b3
  have band : 3≤4*2^b := by omega
  have posC : 0<(4:ℚ)*2^b-3 := by
    have lower : (8:ℚ)≤2^b := by exact_mod_cast big
    linarith
  have ineq := (div_le_div_iff₀ (by exact_mod_cast pos) posC).mp mass
  have num : (4*2^b-3)*2^J≤4*2^b*D := by
    exact_mod_cast (show ((4*2^b-3 : ℕ):ℚ)*(2:ℚ)^J≤4*(2:ℚ)^b*(D:ℚ) by
      simpa only [Nat.cast_sub band,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_comm (_^J)] using ineq)
  have cost := dyadic_cofactor ha b3 fact lower num
  refine ⟨cost,?_⟩
  rintro ⟨q,h⟩
  have lip := Nat.le_of_dvd pos (dvd_prod_of_mem (s:=Q) (fun q : ℕ=>2*q-1) h)
  have two : 2≤D := (hp _ (roots q h).1).1.two_le.trans lip
  have nn : D-1+1=D := by omega
  have small : D≤2*(D-1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<D-1 by omega)
  exact cost.trans (by nlinarith only [Nat.mul_le_mul_left (3*k) small])

end Erdos1052.FurtherTree


/- The product of well-rounded direct roots leaves a large complementary
divisor of the binary seed. -/
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical

/-- After at most Ω(c)+1+M(b) exceptions, any product D of remaining direct
roots which divides any binary seed 2^n+1, including smaller order blocks, leaves cofactor k with
(4·2^b−3)(D−1)≤3kD. In particular each nonempty product leaves k≥(4·2^b−3)/6. -/
theorem order_block_cofactor {a c U b : ℕ} {S : Finset ℕ} (bo : Odd b) (b3 : 3≤b)
    (ha : 0<a) (hc : Odd c) (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))
      =2*(2^a*c)*(∏q∈S,q))
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    ∃ E : Finset ℕ, E⊆S ∧ E.card≤(∑p∈c.primeFactors,c.factorization p)+1+
      (((range (b+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime).card ∧
    ∀ (Q : Finset ℕ), Q⊆S\E → (∀q∈Q, 2*q-1∈S ∧ 2*q-1∣2^a+1) →
      let D:=∏q∈Q,(2*q-1)
      ∀n k : ℕ, 0<n → k*D=2^n+1 → (4*2^b-3)*(D-1)≤3*k*D ∧ (Q.Nonempty → 4*2^b-3≤6*k) := by
  obtain ⟨E,sub,card,_,tail⟩ := collective_tail bo b3 ha hc hp bal flat
  refine ⟨E,sub,card,?_⟩
  intro Q qs roots D n k hn fact
  let J := ∑q∈Q,Nat.clog 2 (2*q-1)
  have mass := tail Q (fun q=>2*q-1) qs (fun q h=>⟨(roots q h).1,(roots q h).2,(roots q h).1,.refl⟩)
  have pos : 0<D := prod_pos (fun q h=>(hp _ (roots q h).1).1.pos)
  have lower : D≤2^J := by
    have all := Finset.prod_le_prod' (s:=Q) (fun q (_ : q∈Q)=>Nat.le_pow_clog (by decide : 1<2) (2*q-1))
    simpa only [D,J,Finset.prod_pow_eq_pow_sum] using all
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,←Nat.cast_prod] at mass
  change (2:ℚ)^J/(D:ℚ) ≤ 4*(2:ℚ)^b/(4*(2:ℚ)^b-3) at mass
  have big := Nat.pow_le_pow_right (by decide : 0<2) b3
  have band : 3≤4*2^b := by omega
  have posC : 0<(4:ℚ)*2^b-3 := by
    have lower : (8:ℚ)≤2^b := by exact_mod_cast big
    linarith
  have ineq := (div_le_div_iff₀ (by exact_mod_cast pos) posC).mp mass
  have num : (4*2^b-3)*2^J≤4*2^b*D := by
    exact_mod_cast (show ((4*2^b-3 : ℕ):ℚ)*(2:ℚ)^J≤4*(2:ℚ)^b*(D:ℚ) by
      simpa only [Nat.cast_sub band,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_comm (_^J)] using ineq)
  have cost := dyadic_cofactor hn b3 fact lower num
  refine ⟨cost,?_⟩
  rintro ⟨q,h⟩
  have lip := Nat.le_of_dvd pos (dvd_prod_of_mem (s:=Q) (fun q : ℕ=>2*q-1) h)
  have two : 2≤D := (hp _ (roots q h).1).1.two_le.trans lip
  have nn : D-1+1=D := by omega
  have small : D≤2*(D-1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0<D-1 by omega)
  exact cost.trans (by nlinarith only [Nat.mul_le_mul_left (3*k) small])

theorem no_twentyfive {m : ℕ} (pm : m.Prime) (hm : m≠5) : ¬25∣4^m+1 := by
  have table : ∀ j : Fin 10, (4^j.val+1)%25=0 → j.val=5 := by decide
  have pow : 4^m%25=4^(m%10)%25 := by
    conv_lhs => rw [←Nat.mod_add_div m 10,pow_add,pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (4^10)]
    norm_num
  intro d
  have eq := Nat.mod_eq_zero_of_dvd d
  rw [Nat.add_mod, pow] at eq
  have five := table ⟨m%10,Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.add_mod] using eq)
  change m%10=5 at five
  have dv : 5∣m := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five pm).mp dv
  omega

private theorem order_four_times_divisor {n t : ℕ} (ht : t.Prime) (hlarge : 2 < t)
    (hd : t ∣ 4 ^ n + 1) :
    ∃ d : ℕ, d ∣ n ∧ orderOf (2 : ZMod t) = 4 * d := by
  have : Fact t.Prime := ⟨ht⟩
  let o := orderOf (2 : ZMod t)
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    exact (not_le.mpr hlarge) (Nat.le_of_dvd (by decide) dv)
  have hneg : (2 : ZMod t) ^ (2 * n) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hz := (ZMod.natCast_eq_zero_iff _ t).mpr hd
    push_cast at hz
    simpa [pow_mul, Nat.cast_ofNat, show (2 : ZMod t)^2 = 4 by ring] using hz
  have hfour : o ∣ 4 * n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*n = 2*n*2 by omega, pow_mul, hneg]; simp
  obtain ⟨k, hk⟩ := hfour
  have hodd : Odd k := by
    by_contra hk'
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hk'
    have he : 2*n = o*j := by nlinarith [hk]
    have hz : (2 : ZMod t) ^ (2*n) = 1 := orderOf_dvd_iff_pow_eq_one.mp ⟨j, he⟩
    rw [hneg] at hz
    apply htwo
    linear_combination -hz
  have h4o : 4 ∣ o := by
    have cp : Nat.Coprime 4 k := (Nat.coprime_two_left.mpr hodd).pow_left 2
    exact cp.dvd_of_dvd_mul_right (hk ▸ dvd_mul_right 4 n)
  obtain ⟨d, hd⟩ := h4o
  exact ⟨d, ⟨k, by nlinarith [hd, hk]⟩, hd⟩

private theorem root_dvd_order_block {d t : ℕ} (hd : 0 < d) (ht : t.Prime)
    (ho : orderOf (2 : ZMod t) = 4*d) : t ∣ 4^d+1 := by
  have : Fact t.Prime := ⟨ht⟩
  have hp : ((2 : ZMod t) ^ (2*d)) ^ 2 = 1 := by
    rw [← pow_mul, show 2*d*2 = 4*d by omega, ← ho, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hp with he | he
  · have dv := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [ho] at dv
    have := Nat.le_of_dvd (by omega) dv
    omega
  · apply (ZMod.natCast_eq_zero_iff _ t).mp
    push_cast
    rw [pow_mul, show (2 : ZMod t)^2 = 4 by ring] at he
    rw [he, neg_add_cancel]

/-- An odd prime divisor other than 5 of a prime-index block has exact order 4r. -/
theorem primitive_order {u r : ℕ} (up : u.Prime) (pr : r.Prime) (u5 : u≠5) (ur : u∣4^r+1) :
    orderOf (2 : ZMod u)=4*r ∧ 4*r+1≤u := by
  have u2 : u≠2 := by
    intro e
    have even : 2∣4^r := dvd_pow (by decide) pr.ne_zero
    rw [e] at ur
    omega
  have ug : 2<u := by have := up.two_le; omega
  obtain ⟨d,dr,ho⟩ := order_four_times_divisor up ug ur
  have dor : d=r := by
    refine ((Nat.dvd_prime pr).mp dr).resolve_left ?_
    rintro rfl
    have f := root_dvd_order_block (by decide : 0<1) up ho
    exact u5 ((Nat.prime_dvd_prime_iff_eq up Nat.prime_five).mp (by simpa using f))
  rw [dor] at ho
  have : Fact u.Prime := ⟨up⟩
  have unit : (2:ZMod u)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 u).mp (by simpa using z)
    exact (not_le_of_gt ug) (Nat.le_of_dvd (by decide) d)
  have order := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one unit)
  rw [ho] at order
  have high := Nat.le_of_dvd (by omega : 0<u-1) order
  exact ⟨ho,by omega⟩

/-- Simultaneously in each prime-order block, the surviving direct roots
cannot exhaust the primitive part. The missing prime either divides the
fixed core, or is a distinct ordinary seed prime in the very same order class. -/
theorem prime_block_witness {a c U : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))
      =2*(2^a*c)*(∏q∈S,q))
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    ∃ E : Finset ℕ, E⊆S ∧ E.card≤(∑p∈c.primeFactors,c.factorization p)+4 ∧
      ∀r : ℕ, r.Prime → 7≤r → 4^r+1∣2^a+1 →
      ∀Q : Finset ℕ, Q⊆S\E → (∀q∈Q, 2*q-1∈S ∧ 2*q-1≠5 ∧ 2*q-1∣4^r+1) →
      ∀k : ℕ, k*(∏q∈Q,(2*q-1))=4^r+1 →
      ∃u : ℕ, u.Prime ∧ orderOf (2 : ZMod u)=4*r ∧ 5*u∣k ∧
        (∀q∈Q,u≠2*q-1) ∧ 4*r+1≤u ∧ (u∣c ∨ u∈S) := by
  obtain ⟨E,sub,size,cut⟩ := order_block_cofactor (b:=5) (by decide) (by decide) ha hc hp bal flat
  have num : (((range (5+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime).card=3 := by decide
  rw [num] at size
  refine ⟨E,sub,by omega,?_⟩
  intro r pr r7 block Q qs members k fact
  have ro := pr.odd_of_ne_two (by omega)
  have d5 : 5∣4^r+1 := by simpa using ro.nat_add_dvd_pow_add_pow 4 1
  have k5 : 5∣k := by
    rw [←fact] at d5
    refine (Nat.prime_five.dvd_mul.mp d5).resolve_right ?_
    intro ds
    obtain ⟨q,mem,dv⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff _).mp ds
    exact (members q mem).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five (hp _ (members q mem).1).1).mp dv).symm
  have big : 5<k := by
    rcases Q.eq_empty_or_nonempty with rfl|hn
    · simp only [Finset.prod_empty,mul_one] at fact
      have := Nat.pow_le_pow_right (by decide : 0<4) r7
      omega
    · have power : 4^r=(2:ℕ)^(2*r) := by rw [pow_mul]; rfl
      have bound := (cut Q qs (fun q mem=>⟨(members q mem).1,(members q mem).2.2.trans block⟩)
        (2*r) k (by omega) (by rw [←power]; exact fact)).2 hn
      norm_num at bound
      omega
  obtain ⟨h,kh⟩ := k5
  have hn : h≠1 := by omega
  let u := h.minFac
  have up : u.Prime := Nat.minFac_prime hn
  have uk : 5*u∣k := kh ▸ Nat.mul_dvd_mul_left 5 (Nat.minFac_dvd _)
  have uk' : u∣k := (dvd_mul_left u 5).trans uk
  have bk : k∣4^r+1 := fact ▸ dvd_mul_right ..
  have ur := uk'.trans bk
  have u5 : u≠5 := fun e=>no_twentyfive pr (by omega) (by simpa [e] using uk.trans bk)
  obtain ⟨ho,high⟩ := primitive_order up pr u5 ur
  have u2 : u≠2 := by omega
  have pair z (h : z∈S) : z.Prime ∧ z≠2 := ⟨(hp z h).1,by
    rintro rfl; exact (hp 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by simpa only [Nat.add_comm 1] using flat
  have ker (z : ℕ) (pz : z.Prime) (dz : z∣c) : z∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pz,dz,hc.pos.ne'⟩
  obtain ⟨_,seed,_,_,square,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
  refine ⟨u,up,ho,uk,?_,by omega,?_⟩
  · intro q mem eq
    have us : u∈S := eq ▸ (members q mem).1
    have unc : u∉c.primeFactors := fun v=>(hp u us).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors v) _)
    have du : u∣∏q∈Q,(2*q-1) := eq ▸ dvd_prod_of_mem (fun q : ℕ=>2*q-1) mem
    exact square u up u2 unc ((by rw [←fact]; exact mul_dvd_mul uk' du : u*u∣4^r+1).trans block)
  · by_cases dc : u∣c
    · exact Or.inl dc
    · exact Or.inr (seed u up u2 (fun h=>dc (Nat.dvd_of_mem_primeFactors h)) (ur.trans block))

end Erdos1052.FurtherTree


namespace Erdos1052.FurtherTree
open Finset

private theorem seed_pair (l : ℕ) :
    (2^(l+1)*(2^l-1)+1)*(2^(2*l+1)+2^(l+1)+1)=2^(4*l+2)+1 := by
  have one := Nat.one_le_pow l 2 (by decide)
  have A : 2^(2*l+1) = 2*(2^l)^2 := by rw [pow_succ,pow_mul']; ring
  have B : 2^(4*l+2) = 4*(2^l)^4 := by rw [pow_add,pow_mul']; ring
  rw [A,B,pow_succ 2 l]
  obtain ⟨y,hy⟩ : ∃ y : ℕ, 2^l=y+1 := ⟨2^l-1,by omega⟩
  rw [hy]; simp only [Nat.add_sub_cancel]; ring

private theorem pow_mod_five (l : ℕ) : 2^l%5=2^(l%4)%5 := by
  conv_lhs => rw [←Nat.mod_add_div l 4,pow_add,pow_mul]
  rw [Nat.mul_mod,Nat.pow_mod (2^4)]; norm_num

/-- For indices 3 and 5 modulo eight the lower Gaussian half contains 5.
After removing it, both primitive halves lie strictly above a power of two
and at most seven quarters of that power. -/
theorem two_primitive_halves {r : ℕ} (r7 : 7≤r) (res : r%8=3 ∨ r%8=5) :
    ∃ F G : ℕ, 5*(F*G)=4^r+1 ∧ F.Coprime G ∧
      2^(r-3)<F ∧ 4*F≤7*2^(r-3) ∧ 2^r<G ∧ 4*G≤7*2^r := by
  let l:=r/2
  let A:ℕ:=2^l
  let X:ℕ:=2^(r-3)
  let Y:ℕ:=2^(l+1)
  let V:=Y*(A-1)+1
  let G:=2^r+Y+1
  have idx : r=2*l+1 := by dsimp [l];omega
  have large : 3≤l := by omega
  have ap : 1≤A := Nat.one_le_two_pow
  have yp : Y=2*A := by dsimp [Y,A]; rw [pow_succ]; ring
  have total : 2^r=8*X := by
    change 2^r=2^3*2^(r-3)
    rw [←pow_add];congr 1;omega
  have ya : Y≤2*X := by
    change 2^(l+1)≤2*2^(r-3)
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have loweq : V+Y=2^r+1 := by
    have z : A-1+1=A := by omega
    have top : (2:ℕ)^r=A*Y := by rw [idx,show 2*l+1=l+(l+1) by omega,pow_add]
    dsimp only [V]
    nlinarith only [congrArg (Y*·) z,top]
  have five : 5∣V := by
    have parity : l%4=1 ∨ l%4=2 := by omega
    have dec := pow_mod_five l
    have two : A%5=2 ∨ A%5=4 := by rcases parity with eq|eq <;> rw [eq] at dec <;> norm_num at dec <;> dsimp [A] <;> omega
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [V]
    rw [yp]
    rcases two with h|h
    · have modsub : (A-1)%5=1 := by omega
      simp [Nat.add_mod,Nat.mul_mod,h,modsub]
    · have modsub : (A-1)%5=3 := by omega
      simp [Nat.add_mod,Nat.mul_mod,h,modsub]
  obtain ⟨F,hF⟩ := five
  have product : V*G=4^r+1 := by
    have full := seed_pair l
    have rewrite4 : (4:ℕ)^r=2^(4*l+2) := by rw [show 4*l+2=2*r by omega,pow_mul]; rfl
    dsimp [V,G,Y,A]
    rw [rewrite4,idx]
    exact full
  have cop : F.Coprime G := by
    apply Nat.coprime_of_dvd
    intro u pu fu gu
    have vd : u∣V := hF ▸ fu.mul_left 5
    have diff := Nat.dvd_sub gu vd
    have dy : G-V=2^(l+2) := by
      change 2^r+Y+1-V=2^(l+1+1)
      rw [pow_succ]
      change 2^r+Y+1-V=Y*2
      omega
    rw [dy] at diff
    have e := (Nat.prime_dvd_prime_iff_eq pu Nat.prime_two).mp (pu.dvd_of_dvd_pow diff)
    subst u
    have even : 2∣4^r := dvd_pow (by decide) (by omega)
    have bad := gu.mul_left V
    rw [product] at bad
    omega
  refine ⟨F,G,?_,cop,?_,?_,?_,?_⟩
  · rw [←Nat.mul_assoc,←hF,product]
  · change X<F; omega
  · change 4*F≤7*X; omega
  · dsimp [G];omega
  · dsimp only [G];have xp : 0<X := by dsimp [X]; positivity
    omega

end Erdos1052.FurtherTree


/- Distinct primitive seed factors omitted by surviving direct trees. -/
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical

private theorem missing {N D s : ℕ} {Q : Finset ℕ} (Dpos : 0<D) (low : 2^s<D) (high : 4*D≤7*2^s)
    (part : D∣N) (pr : ∀q∈Q,(2*q-1).Prime) (sq : ∀q∈Q,¬(2*q-1)*(2*q-1)∣N)
    (combined : ∀A⊆Q, (∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    ∃u : ℕ, u.Prime ∧ u∣D ∧ ∀q∈Q,u≠2*q-1 := by
  by_contra! all
  let A:=Q.filter (fun q=>2*q-1∣D)
  have image : A.image (fun q=>2*q-1)=D.primeFactors := by
    ext u
    constructor
    · rintro h
      obtain ⟨q,qA,rfl⟩ := mem_image.mp h
      obtain ⟨qQ,dv⟩ := mem_filter.mp qA
      exact Nat.mem_primeFactors.mpr ⟨pr q qQ,dv,Dpos.ne'⟩
    · intro h
      obtain ⟨p,dv,_⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨q,qQ,e⟩ := all u p dv
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨qQ,e ▸ dv⟩,e.symm⟩
  have square : Squarefree D := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro u up div
    have ud := (dvd_mul_right u u).trans div
    obtain ⟨q,qQ,rfl⟩ := all u up ud
    exact sq q qQ (div.trans part))
  have prod : (∏q∈A,(2*q-1))=D := by
    have inj : Set.InjOn (fun q : ℕ=>2*q-1) A := by intro p hp q hq e;dsimp at e;omega
    have t := Nat.prod_primeFactors_of_squarefree square
    rwa [←image,Finset.prod_image inj] at t
  let j := ∑q∈A,Nat.clog 2 (2*q-1)
  have roof : D≤2^j := by
    have h := Finset.prod_le_prod' (s:=A) (fun q (_ : q∈A)=>Nat.le_pow_clog (by decide : 1<2) (2*q-1))
    simpa only [prod,j,Finset.prod_pow_eq_pow_sum] using h
  have beyond : 2^(s+1)≤2^j := by
    apply Nat.pow_le_pow_right (by decide)
    by_contra! no
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ s by omega)
    omega
  have budget := combined A (filter_subset ..)
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,←Nat.cast_prod,prod] at budget
  change (2:ℚ)^j/D≤32/29 at budget
  have bound : 29*2^j≤32*D := by
    have h := (div_le_div_iff₀ (by exact_mod_cast Dpos) (by norm_num)).mp budget
    exact_mod_cast (by simpa only [mul_comm (_^j)] using h : (29:ℚ)*2^j≤32*D)
  rw [pow_succ] at beyond
  have : 0<2^s := Nat.two_pow_pos _
  omega

/-- Two prime-index groups of ordinary factors are forced to contain separate
outsiders, one from each primitive Gaussian half. This version assumes only
the elementwise prime data, no repeated seed prime, and the joint bound on Q. -/
theorem two_missing_from_fiber {N r : ℕ} {Q : Finset ℕ} (pr : r.Prime) (r7 : 7≤r)
    (res : r%8=3 ∨ r%8=5) (block : 4^r+1∣N) (ord : ∀q∈Q,(2*q-1).Prime)
    (sq : ∀q∈Q,¬(2*q-1)*(2*q-1)∣N)
    (combined : ∀A⊆Q, (∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    ∃u v : ℕ, u≠v ∧ ∀w∈({u,v} : Finset ℕ),
      w.Prime ∧ w≠5 ∧ w∣4^r+1 ∧ orderOf (2 : ZMod w)=4*r ∧ 4*r+1≤w ∧ ∀q∈Q,w≠2*q-1 := by
  obtain ⟨F,G,decomp,cop,fl,fu,gl,gu⟩ := two_primitive_halves r7 res
  have fdiv : F∣4^r+1 := decomp ▸ (dvd_mul_right F G).mul_left 5
  have gdiv : G∣4^r+1 := decomp ▸ (dvd_mul_left G F).mul_left 5
  obtain ⟨u,up,uf,um⟩ := missing (by omega : 0<F) fl fu (fdiv.trans block) ord sq combined
  obtain ⟨v,vp,vg,vm⟩ := missing (by omega : 0<G) gl gu (gdiv.trans block) ord sq combined
  have spec (w : ℕ) (wp : w.Prime) (dv : w∣F*G) :
      w≠5 ∧ w∣4^r+1 ∧ orderOf (2 : ZMod w)=4*r ∧ 4*r+1≤w := by
    have wb := decomp ▸ dv.mul_left 5
    have no : w≠5 := by
      intro eq
      rw [eq] at dv
      exact no_twentyfive pr (by omega) (decomp ▸ Nat.mul_dvd_mul_left 5 dv)
    exact ⟨no,wb,primitive_order wp pr no wb⟩
  refine ⟨u,v,fun eq=>((Nat.Prime.not_coprime_iff_dvd).mpr ⟨u,up,uf,eq ▸ vg⟩) cop,?_⟩
  intro w h
  rcases mem_insert.mp h with rfl|h
  · obtain ⟨no,dv,exp,hi⟩ := spec _ up (uf.mul_right G)
    exact ⟨up,no,dv,exp,hi,um⟩
  · obtain rfl := mem_singleton.mp h
    obtain ⟨no,dv,exp,hi⟩ := spec _ vp (vg.mul_left F)
    exact ⟨vp,no,dv,exp,hi,vm⟩

theorem two_missing_count {N r : ℕ} {Q : Finset ℕ} (pr : r.Prime) (r7 : 7≤r)
    (res : r%8=3 ∨ r%8=5) (block : 4^r+1∣N) (ord : ∀q∈Q,(2*q-1).Prime)
    (sq : ∀q∈Q,¬(2*q-1)*(2*q-1)∣N)
    (combined : ∀A⊆Q, (∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    2≤((4^r+1).primeFactors.filter (fun w=>w≠5 ∧ ∀q∈Q,w≠2*q-1)).card := by
  obtain ⟨u,v,ne,all⟩ := two_missing_from_fiber pr r7 res block ord sq combined
  have sub : ({u,v}:Finset ℕ)⊆(4^r+1).primeFactors.filter (fun w=>w≠5 ∧ ∀q∈Q,w≠2*q-1) := by
    intro w h
    obtain ⟨wp,no,dv,_,_,missingPrime⟩ := all w h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨wp,dv,by positivity⟩,no,missingPrime⟩
  simpa [ne] using card_le_card sub

end Erdos1052.FurtherTree


/- Every qualifying prime index needs two separate missing primes.
Exact order makes these pairs disjoint between indices. -/
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical

theorem flat_order_count {a c U : ℕ} {S Q : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (roots : ∀q∈Q,2*q-1∈S)
    (budget : ∀A⊆Q, (∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29)
    (I : Finset ℕ) (idx : ∀r∈I, r.Prime ∧ 7≤r ∧ (r%8=3 ∨ r%8=5) ∧ 4^r+1∣2^a+1) :
    2*I.card ≤ (((c.primeFactors∪S)\(Q.image (fun q=>2*q-1))).filter
      (fun w=>∃r∈I,orderOf (2 : ZMod w)=4*r)).card := by
  let B := (c.primeFactors∪S)\(Q.image (fun q=>2*q-1))
  let T (r : ℕ) := B.filter (fun w=>orderOf (2 : ZMod w)=4*r)
  have pair z (h : z∈S) : z.Prime ∧ z≠2 := ⟨(hp z h).1,by
    rintro rfl; exact (hp 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by simpa only [Nat.add_comm 1] using flat
  have ker (z : ℕ) (pz : z.Prime) (dz : z∣c) : z∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pz,dz,hc.pos.ne'⟩
  obtain ⟨_,seed,_,_,sq,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
  have simple (q : ℕ) (h : q∈Q) : ¬(2*q-1)*(2*q-1)∣2^a+1 :=
    sq _ (pair _ (roots q h)).1 (pair _ (roots q h)).2 (fun rc=>(hp _ (roots q h)).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors rc) _))
  have lower (r : ℕ) (ri : r∈I) : 2≤(T r).card := by
    obtain ⟨rp,r7,res,block⟩ := idx r ri
    obtain ⟨u,v,ne,all⟩ := two_missing_from_fiber rp r7 res block (fun q h=>(pair _ (roots q h)).1) simple budget
    have sub : ({u,v} : Finset ℕ)⊆T r := by
      intro w h
      obtain ⟨wp,_,dv,ex,hi,abs⟩ := all w h
      apply mem_filter.mpr
      refine ⟨mem_sdiff.mpr ⟨?_,?_⟩,ex⟩
      · by_cases room : w∈c.primeFactors
        · exact mem_union_left _ room
        · exact mem_union_right _ (seed w wp (by omega) room (dv.trans block))
      · rintro wm
        obtain ⟨q,qQ,eq⟩ := mem_image.mp wm
        exact abs q qQ eq.symm
    simpa [ne] using card_le_card sub
  have disj : (I : Set ℕ).PairwiseDisjoint T := by
    intro r rr s ss ne
    apply Finset.disjoint_left.mpr
    intro w wr ws
    have a := (mem_filter.mp wr).2
    have b := (mem_filter.mp ws).2
    exact ne (by omega)
  have sub : I.biUnion T ⊆ B.filter (fun w=>∃r∈I,orderOf (2 : ZMod w)=4*r) := by
    intro w h
    obtain ⟨r,ri,mem⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp mem).1,r,ri,(mem_filter.mp mem).2⟩
  apply le_trans _ (card_le_card sub)
  rw [Finset.card_biUnion disj]
  simpa [Nat.mul_comm] using (Finset.sum_le_sum lower)

theorem cutoff_three {b : ℕ} (b3 : 3≤b) :
    (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) ≤ 32/29 := by
  have h : (8:ℚ)≤2^b := (show (2:ℚ)^3≤2^b from pow_le_pow_right₀ (by norm_num) b3)
  apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
  linarith

end Erdos1052.FurtherTree


/- A uniform count across all prime-index blocks with only two primitive primes. -/
namespace Erdos1052.FurtherTree
open Finset
open scoped Classical

theorem thin_fiber_count {a c U : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))
      =2*(2^a*c)*(∏q∈S,q))
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q)) :
    (S.filter (fun q=>let t:=2*q-1
      t∈S ∧ t≠5 ∧ ∃r : ℕ, r.Prime ∧ 7≤r ∧ (r%8=3 ∨ r%8=5) ∧
        t∣4^r+1 ∧ 4^r+1∣2^a+1 ∧ ((4^r+1).primeFactors.erase 5).card≤2)).card
        ≤ (∑p∈c.primeFactors,c.factorization p)+3 := by
  obtain ⟨E,_,bound,_,tail⟩ := collective_tail (b:=3) (by decide) (by decide) ha hc hp bal flat
  have num : (((range (3+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime).card=2 := by decide
  rw [num] at bound
  apply le_trans _ (show E.card≤_ from by omega)
  apply card_le_card
  intro q h
  obtain ⟨qs,ts,n5,r,rp,r7,res,dv,block,small⟩ := mem_filter.mp h
  let t:=2*q-1
  let Q : Finset ℕ := {q}
  by_contra outside
  have sub : Q⊆S\E := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨qs,outside⟩)
  have members p (h : p∈Q) : 2*p-1∈S ∧ 2*p-1∣2^a+1 := by obtain rfl := mem_singleton.mp h;exact ⟨ts,dv.trans block⟩
  have budget (A : Finset ℕ) (aq : A⊆Q) : (∏p∈A,((2:ℚ)^(Nat.clog 2 (2*p-1))/(2*p-1:ℕ)))≤32/29 := by
    have cost := tail A (fun p=>2*p-1) (aq.trans sub) (fun p h=>⟨(members p (aq h)).1,
      (members p (aq h)).2,(members p (aq h)).1,.refl⟩)
    norm_num at cost ⊢;exact cost
  have pair z (h : z∈S) : z.Prime ∧ z≠2 := ⟨(hp z h).1,by
    rintro rfl; exact (hp 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏p∈S,(p+1))=2^(a+1)*c*(∏p∈S,p) := by simpa only [Nat.add_comm 1] using flat
  have ker (z : ℕ) (pz : z.Prime) (dz : z∣c) : z∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨pz,dz,hc.pos.ne'⟩
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
  have simple (p : ℕ) (h : p∈Q) : ¬(2*p-1)*(2*p-1)∣2^a+1 :=
    sq _ (pair _ (members p h).1).1 (pair _ (members p h).1).2
      (fun rc=>(hp _ (members p h).1).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors rc) _))
  have count := two_missing_count rp r7 res block (fun p h=>(pair _ (members p h).1).1) simple budget
  let P := (4^r+1).primeFactors.erase 5
  have din : t∈P := mem_erase.mpr ⟨n5,Nat.mem_primeFactors.mpr ⟨(pair t ts).1,dv,by positivity⟩⟩
  have contain : (4^r+1).primeFactors.filter (fun w=>w≠5 ∧ ∀z∈Q,w≠2*z-1) ⊆ P.erase t := by
    intro w h
    obtain ⟨wp,w5,wo⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨wo q (mem_singleton_self _),mem_erase.mpr ⟨w5,wp⟩⟩
  have cap := count.trans (card_le_card contain)
  rw [card_erase_of_mem din] at cap
  change P.card≤2 at small
  omega

end Erdos1052.FurtherTree

namespace Erdos1052.AurifeuilleTower

/-- The smaller of the two Aurifeuillean denominators gives a quotient
strictly inside a dyadic interval. Its product with the old seed divides
the new seed. -/
theorem factor_step (m k : ℕ) (hm : Odd m) (hm7 : 7 ≤ m) (hk : Odd k) (hk3 : 3 ≤ k) :
    ∃ C t : ℕ, 2^t<C ∧ 3*C<4*2^t ∧ (4^m+1)*C ∣ 4^(m*k)+1 := by
  let z : GaussianInt := ⟨1, 1⟩

  let F (n : ℕ) : ℕ := (z ^ n - 1).norm.natAbs

  let G (n : ℕ) : ℕ := (z ^ n + 1).norm.natAbs

  have cast_F (n : ℕ) : (F n : ℤ) = (z ^ n - 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)

  have cast_G (n : ℕ) : (G n : ℤ) = (z ^ n + 1).norm :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)


  have norm_dvd {u v : GaussianInt} (h : u ∣ v) : u.norm.natAbs ∣ v.norm.natAbs := by
    obtain ⟨k, rfl⟩ := h
    exact ⟨k.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩

  have factor_dvd {n m : ℕ} (h : n ∣ m) : F n ∣ F m :=
    norm_dvd (dvd_pow_sub_one_of_dvd h)

  have other_factor_dvd (n k : ℕ) (hk : Odd k) : G n ∣ G (n * k) := by
    apply norm_dvd
    simpa [pow_mul] using hk.add_dvd_pow_add_pow (z ^ n) (1 : GaussianInt)

  have factor_pair {n : ℕ} (hn : Odd n) : F n * G n = 4 ^ n + 1 := by
    obtain ⟨k, hk⟩ := hn
    have hshape : n = 2 * k + 1 := by omega
    have h4 : z ^ 4 = ((-4 : ℤ) : GaussianInt) := by decide
    have h2 : z ^ 2 = (⟨0, 2⟩ : GaussianInt) := by decide
    have hprod : (z ^ n - 1) * (z ^ n + 1) = z ^ (4 * k) * z ^ 2 - 1 := by
      rw [← pow_add, show 4*k+2 = n*2 by omega, pow_mul]
      ring
    apply Int.ofNat_injective
    change ((F n * G n : ℕ) : ℤ) = ((4 ^ n + 1 : ℕ) : ℤ)
    push_cast
    rw [cast_F, cast_G, ← Zsqrtd.norm_mul, hprod, pow_mul, h4, ← Int.cast_pow, h2]
    rw [hshape, pow_add, pow_mul]
    simp [Zsqrtd.norm, Zsqrtd.re_mul, Zsqrtd.im_mul, sq]
    ring_nf
    rw [show (16 : ℤ) ^ k = (-4 : ℤ)^k * (-4 : ℤ)^k by rw [← mul_pow]; norm_num]
    have hreal : ((-4 : GaussianInt) ^ k).re = (-4 : ℤ)^k := by
      change (((-4 : ℤ) : GaussianInt)^k).re = _
      rw [← Int.cast_pow, Zsqrtd.re_intCast]
    have himag : ((-4 : GaussianInt) ^ k).im = 0 := by
      change (((-4 : ℤ) : GaussianInt)^k).im = _
      rw [← Int.cast_pow, Zsqrtd.im_intCast]
    rw [hreal, himag]
    ring

  have coordinates_of_odd_power (j : ℕ) :
      (((z ^ (2*j+1)).re = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).re = -(2 : ℤ)^j) ∧
      (((z ^ (2*j+1)).im = (2 : ℤ)^j) ∨ (z ^ (2*j+1)).im = -(2 : ℤ)^j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega, pow_add,
        show z^2=(⟨0,2⟩ : GaussianInt) by decide, Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ (2:ℤ)]
      simp only [mul_zero, neg_one_mul, zero_add, add_zero]
      rcases ih with ⟨hr | hr, hi | hi⟩ <;> rw [hr, hi] <;> simp


  have opposite_deviations {m j : ℕ} (e : m=2*j+1) :
      (F m + 2^(j+1) = 2^m+1 ∧ G m = 2^m+1+2^(j+1)) ∨
      (G m + 2^(j+1) = 2^m+1 ∧ F m = 2^m+1+2^(j+1)) := by
    let x := z^m
    have hn : x.norm = (2:ℤ)^m := by
      change (Zsqrtd.normMonoidHom (z^m)) = _
      rw [map_pow, show Zsqrtd.normMonoidHom z = 2 by decide]
    have hf : (F m : ℤ) = x.norm + 1 - 2*x.re := by
      rw [cast_F]; change (x-1).norm = _
      simp [Zsqrtd.norm]
      ring
    have hg : (G m : ℤ) = x.norm + 1 + 2*x.re := by
      rw [cast_G]; change (x+1).norm = _
      simp [Zsqrtd.norm]
      ring
    have signs : x.re = (2 : ℤ)^j ∨ x.re = -(2 : ℤ)^j := by
      dsimp [x]; rw [e]; exact (coordinates_of_odd_power j).1
    rw [hn] at hf hg
    rcases signs with h | h
    · left; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith
    · right; rw [h] at hf hg
      constructor <;> zify <;> rw [pow_succ] <;> linarith

  have interval_by_deviation {A T u d y : ℕ}
      (hT : 2 ≤ T) (hu : 2 ≤ u) (hA : 8*T ≤ A)
      (hd : d+T = A+1) (hlo : A*u^2+1 ≤ y+T*u)
      (hhi : y ≤ A*u^2+1+T*u) : d*u^2 < y ∧ 3*y < 4*d*u^2 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hT
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hA
    have hs := congrArg (fun a : ℕ => a*u^2) hd
    have low : u^2+T*u < T*u^2+1 := by rw [hv, ht]; ring_nf; omega
    have high : 3*(A*u^2+1+T*u)+4*T*u^2 < 4*((A+1)*u^2) := by
      rw [hb, hv, ht]; ring_nf; omega
    constructor <;> nlinarith only [hs, hlo, hhi, low, high]


  have layer_gap {m k : ℕ} (hm : Odd m) (hk : Odd k) (hm7 : 7 ≤ m) (hk3 : 3 ≤ k) :
      ∃ D : ℕ, (D = F (m*k) / F m ∨ D = G (m*k) / G m) ∧
        D ∣ (4^(m*k)+1)/(4^m+1) ∧ 2^(m*k-m) < D ∧ 3*D < 4*2^(m*k-m) := by
    obtain ⟨j, hj⟩ := hm
    have hmj : m = 2*j+1 := by omega
    have hmOdd : Odd m := ⟨j, hj⟩
    obtain ⟨b, hb⟩ := hk
    have hkb : k = 2*b+1 := by omega
    have hkOdd : Odd k := ⟨b, hb⟩
    let l := m*b
    let u := 2^l
    have hidx : m*k = m+l*2 := by rw [hkb]; dsimp [l]; ring
    have hl : 1 ≤ l := Nat.mul_pos (by omega) (by omega)
    have hu : 2 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    have hbase : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j+1)
    have h8 : 8*2^(j+1) ≤ 2^m := by
      rw [show 8*2^(j+1) = 2^(3+(j+1)) by rw [pow_add 2 3 (j+1)]; norm_num]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hscale : 2^(m*k-m) = u^2 := by
      rw [show m*k-m=l*2 by omega, pow_mul]
    have hcenter : 2^(m*k) = 2^m*u^2 := by rw [hidx, pow_add, pow_mul]
    have hdelta : 2^(j+l+1) = 2^(j+1)*u := by rw [show j+l+1=j+1+l by omega, pow_add]
    have hn := opposite_deviations (m:=m*k) (j:=j+l) (by omega)
    rw [hcenter, hdelta] at hn
    have hF : 2^m*u^2+1 ≤ F (m*k)+2^(j+1)*u ∧ F (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    have hG : 2^m*u^2+1 ≤ G (m*k)+2^(j+1)*u ∧ G (m*k) ≤ 2^m*u^2+1+2^(j+1)*u := by omega
    obtain ⟨f, hf⟩ := factor_dvd (dvd_mul_right m k)
    obtain ⟨g, hg⟩ := other_factor_dvd m k hkOdd
    have hprod : 4^(m*k)+1 = (4^m+1)*(f*g) := by
      rw [← factor_pair (hmOdd.mul hkOdd), ← factor_pair hmOdd, hf, hg]; ring
    have hquot : (4^(m*k)+1)/(4^m+1) = f*g := by
      rw [hprod, Nat.mul_div_cancel_left _ (by positivity)]
    have fpos : 0 < F m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h; exact Nat.noConfusion h
    have gpos : 0 < G m := by
      have h := factor_pair hmOdd
      by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h; exact Nat.noConfusion h
    have finish (d y x : ℕ) (he : y = d*x) (hd : d+2^(j+1)=2^m+1)
        (hy : 2^m*u^2+1 ≤ y+2^(j+1)*u ∧ y ≤ 2^m*u^2+1+2^(j+1)*u) :
        2^(m*k-m) < x ∧ 3*x < 4*2^(m*k-m) := by
      obtain ⟨low, high⟩ := interval_by_deviation hbase hu h8 hd hy.1 hy.2
      rw [he] at low high
      rw [hscale]
      exact ⟨Nat.lt_of_mul_lt_mul_left low, Nat.lt_of_mul_lt_mul_left
        (show d*(3*x)<d*(4*u^2) by simpa only [mul_assoc, mul_left_comm, mul_comm] using high)⟩
    rw [hquot]
    rcases opposite_deviations hmj with ⟨hsmall,_⟩ | ⟨hsmall,_⟩
    · exact ⟨f, Or.inl (by rw [hf, Nat.mul_div_cancel_left _ fpos]), dvd_mul_right f g,
        finish _ _ _ hf hsmall hF⟩
    · exact ⟨g, Or.inr (by rw [hg, Nat.mul_div_cancel_left _ gpos]), dvd_mul_left g f,
        finish _ _ _ hg hsmall hG⟩
  obtain ⟨D, _, hd, hlo, hhi⟩ := layer_gap hm hk hm7 hk3
  have hmdiv : 4^m+1 ∣ 4^(m*k)+1 := by
    simpa only [pow_mul, one_pow] using hk.nat_add_dvd_pow_add_pow (4^m) 1
  refine ⟨D,m*k-m,hlo,hhi,?_⟩
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,?_⟩
  calc 4^(m*k)+1 = (4^m+1)*((4^(m*k)+1)/(4^m+1)) := (Nat.mul_div_cancel' hmdiv).symm
       _ = _ := by rw [hy, Nat.mul_assoc]

end Erdos1052.AurifeuilleTower

namespace Erdos1052.FurtherTree
open Finset
open scoped Classical

/-- If a prime occurs on both sides of this multiplicative layer, it must
be the prime index multiplier. -/
theorem overlap {m r u h : ℕ} (rp : r.Prime) (ro : Odd r) (up : u.Prime) (u2 : u≠2)
    (old : u∣4^m+1) (new : u∣h) (eqn : 4^(m*r)+1=(4^m+1)*h) : u=r := by
  let : Fact u.Prime := ⟨up⟩
  by_contra ne
  have non : ¬u∣4^m := fun hd=>up.not_dvd_one ((Nat.dvd_add_right hd).mp old)
  have hL := padicValNat.pow_add_pow (up.odd_of_ne_two u2) old non ro
  rw [one_pow,←pow_mul] at hL
  have unused : padicValNat u r=0 := by
    rw [← Nat.factorization_def _ up]
    exact Nat.factorization_eq_zero_of_not_dvd (fun h=>ne ((Nat.prime_dvd_prime_iff_eq up rp).mp h))
  have pos : 0<h := Nat.pos_of_mul_pos_left (show 0<(4^m+1)*h by rw [←eqn];positivity)
  rw [unused,add_zero,eqn,padicValNat.mul (by positivity) pos.ne'] at hL
  have hh := (up.dvd_iff_one_le_factorization pos.ne').mp new
  rw [Nat.factorization_def _ up] at hh
  omega

/-- At any odd index m≥7, the layer from m to mk forces a prime absent
from every chosen direct root. -/
theorem layer_missing {m k N : ℕ} {Q : Finset ℕ} (hm : Odd m) (m7 : 7 ≤ m) (hk : Odd k) (k3 : 3≤k)
    (block : 4^(m*k)+1∣N) (pr : ∀q∈Q,(2*q-1).Prime) (sq : ∀q∈Q,¬(2*q-1)*(2*q-1)∣N)
    (joint : ∀A⊆Q,(∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    ∃u : ℕ, u.Prime ∧ 2<u ∧ u∣(4^(m*k)+1)/(4^m+1) ∧ ∀q∈Q,u≠2*q-1 := by
  obtain ⟨D,s,lo,hi,step⟩ := AurifeuilleTower.factor_step m k hm m7 hk k3
  have old : 4^m+1∣4^(m*k)+1 := by simpa [pow_mul] using hk.nat_add_dvd_pow_add_pow (4^m : ℕ) 1
  have div : D ∣ (4^(m*k)+1)/(4^m+1) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<4^m+1)
    rwa [Nat.mul_div_cancel' old]
  have ind : (4^(m*k)+1)/(4^m+1) ∣ 4^(m*k)+1 :=
    Nat.div_dvd_of_dvd old
  obtain ⟨u,up,ud,miss⟩ := missing (by omega : 0<D) lo (by omega) (div.trans (ind.trans block)) pr sq joint
  have ub := ud.trans (div.trans ind)
  have odd : u≠2 := by
    intro e
    have even : 2∣4^(m*k) := dvd_pow (by decide) (Nat.mul_ne_zero (by omega) (by omega))
    rw [e] at ub
    omega
  exact ⟨u,up,by have := up.two_le; omega,ud.trans div,miss⟩

/-- Every prime-power index r^(j+1) above the first layer forces an
omitted prime of order exactly 4*r^(j+1). -/
theorem power_missing {r j N : ℕ} {Q : Finset ℕ} (rp : r.Prime) (r7 : 7≤r) (j1 : 1≤j)
    (block : 4^(r^(j+1))+1∣N) (pr : ∀q∈Q,(2*q-1).Prime) (sq : ∀q∈Q,¬(2*q-1)*(2*q-1)∣N)
    (joint : ∀A⊆Q,(∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    ∃u : ℕ, u.Prime ∧ u∣4^(r^(j+1))+1 ∧ orderOf (2 : ZMod u)=4*r^(j+1) ∧
      4*r^(j+1)+1≤u ∧ ∀q∈Q,u≠2*q-1 := by
  let n:=r^j
  have ro := rp.odd_of_ne_two (by omega)
  have n7 : 7≤n := r7.trans (by simpa using Nat.pow_le_pow_right rp.pos j1)
  have npos : 0<n := by omega
  have bm : 4^(n*r)+1∣N := by simpa [n,pow_succ] using block
  obtain ⟨u,up,u2,uq,abs⟩ := layer_missing ro.pow n7 ro (by omega) bm pr sq joint
  have old : 4^n+1∣4^(n*r)+1 := by simpa [pow_mul] using ro.nat_add_dvd_pow_add_pow (4^n:ℕ) 1
  have prod := Nat.mul_div_cancel' old
  have ub : u∣4^(n*r)+1 := uq.trans (Nat.div_dvd_of_dvd old)
  have fresh : ¬u∣4^n+1 := by
    intro prev
    have e := overlap rp ro up (by omega) prev uq prod.symm
    subst u
    let : Fact r.Prime := ⟨rp⟩
    have fp : ∀i : ℕ,(4:ZMod r)^(r^i)=4 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr prev
    push_cast at z
    change (4:ZMod r)^(r^j)+1=0 at z
    rw [fp] at z
    have five : r∣5 := (ZMod.natCast_eq_zero_iff 5 r).mp (by push_cast; linear_combination z)
    have := Nat.le_of_dvd (by decide : 0<5) five
    omega
  obtain ⟨d,dv,ord⟩ := order_four_times_divisor up u2 ub
  change d∣r^j*r at dv
  rw [←pow_succ] at dv
  obtain ⟨i,ij,di⟩ := (Nat.dvd_prime_pow rp).mp dv
  have top : i=j+1 := by
    by_contra no
    have small : i≤j := by omega
    have d0 : 0<d := di ▸ pow_pos rp.pos _
    have prev := root_dvd_order_block d0 up ord
    have dn : d∣n := di ▸ pow_dvd_pow r small
    obtain ⟨t,ht⟩ := dn
    have hdt : Odd (d*t) := by rw [←ht];exact ro.pow
    have todd : Odd t := (Nat.odd_mul.mp hdt).2
    apply fresh
    exact prev.trans (by simpa [ht,pow_mul] using todd.nat_add_dvd_pow_add_pow (4^d:ℕ) 1)
  rw [di,top] at ord
  let : Fact u.Prime := ⟨up⟩
  have unit : (2:ZMod u)≠0 := by
    intro z
    have div := (ZMod.natCast_eq_zero_iff 2 u).mp (by simpa using z)
    exact (not_le_of_gt u2) (Nat.le_of_dvd (by decide) div)
  have order := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one unit)
  rw [ord] at order
  have high := Nat.le_of_dvd (by omega : 0<u-1) order
  exact ⟨u,up,by simpa [n,pow_succ] using ub,ord,by omega,abs⟩

private theorem count_mul (f : ℕ→Bool) {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    ((x*y).primeFactorsList.filter f).length=(x.primeFactorsList.filter f).length+
    (y.primeFactorsList.filter f).length := by
  simpa using ((Nat.perm_primeFactorsList_mul hx hy).filter f).length_eq

/-- A general nested Gaussian quotient forces at least Ω(k) omissions,
with prime factors counted with multiplicity. The result applies to every
odd divisor chain simultaneously for the same direct-root set. -/
theorem composite_layer_count {m k N : ℕ} {Q : Finset ℕ} (mo : Odd m) (m7 : 7 ≤ m) (ko : Odd k)
    (block : 4^(m*k)+1∣N) (pr : ∀q∈Q,(2*q-1).Prime) (sq : ∀q∈Q,¬(2*q-1)*(2*q-1)∣N)
    (joint : ∀A⊆Q,(∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    k.primeFactorsList.length ≤ ((((4^(m*k)+1)/(4^m+1)).primeFactorsList).filter
      (fun u=>u∉Q.image (fun q=>2*q-1))).length := by
  let f := fun u : ℕ => decide (u∉Q.image (fun q=>2*q-1))
  let W := fun u : ℕ => (u.primeFactorsList.filter f).length
  have oddList (L : List ℕ) (all : ∀t∈L,Odd t) : Odd L.prod := by
    induction L with
    | nil => decide
    | cons p L ih => exact (all p List.mem_cons_self).mul (ih (fun t h=>all t (List.mem_cons_of_mem _ h)))
  have chain (L : List ℕ) (good : ∀p∈L,Odd p ∧ 3≤p) (embed : 4^(m*L.prod)+1∣N) :
      L.length+W (4^m+1)≤W (4^(m*L.prod)+1) := by
    induction L with
    | nil => simp
    | cons p L ih =>
      obtain ⟨po,p3⟩ := good p List.mem_cons_self
      have lo : Odd L.prod := oddList L (fun v h=>(good v (List.mem_cons_of_mem _ h)).1)
      let v := m*L.prod
      have vo : Odd v := mo.mul lo
      have v7 : 7≤v := m7.trans (Nat.le_mul_of_pos_right m lo.pos)
      have ix : m*(p::L).prod=v*p := by simp [v]; ring
      rw [ix] at embed ⊢
      have old : 4^v+1∣4^(v*p)+1 := by simpa [pow_mul] using po.nat_add_dvd_pow_add_pow (4^v:ℕ) 1
      have partialBound := ih (fun q h=>good q (List.mem_cons_of_mem _ h)) (old.trans embed)
      change L.length + W (4^m+1) ≤ W (4^v+1) at partialBound
      let t:=(4^(v*p)+1)/(4^v+1)
      have mul : (4^v+1)*t=4^(v*p)+1 := Nat.mul_div_cancel' old
      have tp : 0<t := Nat.pos_of_mul_pos_left (show 0<_*_ by rw [mul];positivity)
      obtain ⟨u,up,_,ud,abs⟩ := layer_missing vo v7 po p3 embed pr sq joint
      have mem : u∈t.primeFactorsList.filter f := by
        apply List.mem_filter.mpr
        refine ⟨(Nat.mem_primeFactorsList tp.ne').mpr ⟨up,ud⟩,?_⟩
        apply decide_eq_true
        rintro h
        obtain ⟨q,hq,e⟩ := mem_image.mp h
        exact abs q hq e.symm
      have one : 0<W t := List.length_pos_of_mem mem
      have delta : W (4^(v*p)+1)=W (4^v+1)+W t := mul ▸ count_mul f (by positivity) tp.ne'
      simp only [List.length_cons]
      omega
  have good (p : ℕ) (h : p∈k.primeFactorsList) : Odd p ∧ 3≤p := by
    have odd := ko.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList h)
    have two := (Nat.prime_of_mem_primeFactorsList h).two_le
    exact ⟨odd,by have := Nat.odd_iff.mp odd;omega⟩
  have all := chain k.primeFactorsList good (by simpa [Nat.prod_primeFactorsList ko.pos.ne'] using block)
  rw [Nat.prod_primeFactorsList ko.pos.ne'] at all
  have old : 4^m+1∣4^(m*k)+1 := by simpa [pow_mul] using ko.nat_add_dvd_pow_add_pow (4^m:ℕ) 1
  have mul := Nat.mul_div_cancel' old
  have pos : 0<(4^(m*k)+1)/(4^m+1) := Nat.pos_of_mul_pos_left (show 0<_*_ by rw [mul];positivity)
  have split := count_mul f (x:=4^m+1) (by positivity) pos.ne'
  rw [mul] at split
  change W (4^(m*k)+1)=W (4^m+1)+W ((4^(m*k)+1)/(4^m+1)) at split
  change _≤W _
  omega

/-- The multiplicity of every repeated omission is paid by the fixed core.
Each remaining omission is an ordinary seed prime absent both from the
selected direct roots and from the earlier index block. -/
theorem composite_ordinary_count {a c U m k : ℕ} {S Q : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q))
    (mo : Odd m) (m7 : 7 ≤ m) (ko : Odd k) (block : 4^(m*k)+1∣2^a+1)
    (roots : ∀q∈Q,2*q-1∈S)
    (joint : ∀A⊆Q,(∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29) :
    k.primeFactorsList.length ≤ c.primeFactorsList.length +
      (S.filter (fun w=>w∣(4^(m*k)+1)/(4^m+1) ∧ ¬w∣4^m+1 ∧ w∉Q.image (fun q=>2*q-1))).card := by
  let h:=(4^(m*k)+1)/(4^m+1)
  let V:=∏w∈S,w
  let P:=fun w : ℕ=>w∣h ∧ w∉Q.image (fun q=>2*q-1)
  have vpos : V≠0 := Finset.prod_ne_zero_iff.mpr (fun q h=>(hp q h).1.ne_zero)
  have pair z (h : z∈S) : z.Prime ∧ z≠2 := ⟨(hp z h).1,by
    rintro rfl; exact (hp 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)⟩
  have form : (2^a+1)*U*(∏q∈S,(q+1))=2^(a+1)*c*(∏q∈S,q) := by simpa only [Nat.add_comm 1] using flat
  have ker (w : ℕ) (wp : w.Prime) (dv : w∣c) : w∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨wp,dv,hc.pos.ne'⟩
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
  have ordinary (p : ℕ) (ps : p∈S) : ¬p*p∣2^a+1 := sq _ (pair p ps).1 (pair p ps).2
    (fun d=>(hp p ps).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors d) _))
  have lower := composite_layer_count mo m7 ko block (fun q h=>(pair _ (roots q h)).1) (fun q h=>ordinary _ (roots q h)) joint
  have old : 4^m+1∣4^(m*k)+1 := by simpa [pow_mul] using ko.nat_add_dvd_pow_add_pow (4^m:ℕ) 1
  have mul : (4^m+1)*h=4^(m*k)+1 := Nat.mul_div_cancel' old
  have dv : h∣2^a+1 := (show h∣4^(m*k)+1 from Nat.div_dvd_of_dvd old).trans block
  have odd : Odd (2^a+1) := Nat.odd_iff.mpr (by have := dvd_pow_self 2 ha.ne';omega)
  have supply : 2^a+1∣c*V := by
    apply ((Nat.coprime_two_right.mpr odd).pow_right (a+1)).dvd_of_dvd_mul_left
    change 2^a+1∣2^(a+1)*(c*V)
    rw [←mul_assoc,←flat]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have sub := (Nat.primeFactorsList_sublist_of_dvd (dv.trans supply) (mul_ne_zero hc.pos.ne' vpos)).filter
    (p:=fun w=>decide (P w))
  have perm := Nat.primeFactorsList_unique S.prod_toList (fun q h=>(hp q (Finset.mem_toList.mp h)).1)
  have SV : (V.primeFactorsList.filter P).length=(S.filter P).card := by
    rw [← (perm.filter (p:=fun w=>decide (P w))).length_eq]
    rw [←List.toFinset_card_of_nodup (S.nodup_toList.filter _),←List.filter_toFinset]
    simp
  have len := sub.length_le.trans_eq (count_mul (fun w=>decide (P w)) hc.pos.ne' vpos)
  have subset : S.filter P⊆S.filter (fun w=>w∣h ∧ ¬w∣4^m+1 ∧ w∉Q.image (fun q=>2*q-1)) := by
    intro w wm
    obtain ⟨ws,wd,abs⟩ := mem_filter.mp wm
    refine mem_filter.mpr ⟨ws,wd,?_,abs⟩
    intro prev
    exact ordinary w ws ((mul ▸ Nat.mul_dvd_mul prev wd).trans block)
  have filters : h.primeFactorsList.filter (fun u=>u∉Q.image (fun q=>2*q-1))=h.primeFactorsList.filter P := by
    apply List.filter_congr
    intro w hw
    simp [P,Nat.dvd_of_mem_primeFactorsList hw]
  rw [filters] at lower
  rw [SV] at len
  exact lower.trans (len.trans (Nat.add_le_add (List.length_filter_le ..) (card_le_card subset)))

end Erdos1052.FurtherTree

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1

open scoped Classical BigOperators


/-- Off the binary seed, bound the remaining successors after fixed-core divisors are removed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      let P := T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
      let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (P.filter (fun q => ¬ (2*q-1) ∣ U ∧ ¬ (2*q-1) ∣ 2^a+1)).card ≤ K


/-- Bound families outside the cofactor cutoff whose every selection of descendants satisfies one joint dyadic bound. -/
def H2 : Prop :=
  ∀c : ℕ, Odd c → (∀p∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃H z K : ℕ, Odd z ∧ 3≤z ∧ ∀(a : ℕ) (S : Finset ℕ),
    let b:=2^a*c
    let u:=∏p∈ b.primeFactors, (1+p^b.factorization p)
    let T:=S.filter (fun q=>
      let r:=ordCompl[2] (1+q)
      r∈S ∧ 32∣1+q ∧ (1+q).factorization 2%4=3 ∧
      r%3=1 ∧ q%3=1 ∧ (r%5=1 ∨ r%5=3))
    let P:=T.filter (fun q=> ∃s∈S,
      1+s=2*q ∧ ordCompl[2] (1+q)%5=1 ∧ q%5=2 ∧
      s%3=1 ∧ s%5=3 ∧ s%8=5 ∧
      ∀z∈S.erase s, ¬q∣1+z)
    let D (n : ℕ):=4^n+1
    let N:=2^a+1
    let R:=Relation.ReflTransGen (fun y w : ℕ=>y∈S ∧ w∈S ∧ y∣1+w)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀p∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏p∈ S, (1+p)) = 2*b*(∏p∈ S, p) →
    1+(∏p∈ c.primeFactors, (1+p^c.factorization p)).factorization 5 ≤
      c.factorization 5 + (if 5 ∣ c then 0 else 1) →
    ∀Q : Finset ℕ, Q⊆P →
      let Z:=Q.image (fun q=>2*q-1)
      let W:=fun n : ℕ=>((c.primeFactors∪S)\Z).filter (fun w=>orderOf (2:ZMod w)=4*n)
      (∀q∈Q, a%4=2 ∧ 2*q-1∣N ∧
        ¬(∃h∈Finset.Icc 1 H,∃l : ℕ, l.Prime ∧ (l%8=5 ∨ l%8=7) ∧ q=6*h*l+1) ∧
        let t:=2*q-1
        let j:=Nat.clog 2 t
        let d:=2^j-t
        (∀x∈S, R x t → x%3=1 ∧ Odd ((1+x).factorization 2) ∧ (1+x).Coprime c ∧
          let g:=2^(Nat.clog 2 x)-x
          g^2<x → ∀i k : ℕ, 2≤k → Odd k → Odd (Nat.log 2 (k^2)) → g/2^i≠k^2) ∧
        (d^2<t → d.bitIndices.IsChain (fun i k=>Odd (k-i)) ∧ (j-Nat.log 2 d).Prime ∧
          ∀i∈d.bitIndices, 2^(j-i)-d/2^i∈S)) →
      (∀A : Finset ℕ, A⊆Q → ∀f : ℕ→ℕ, (∀q∈A, f q∈S ∧ R (f q) (2*q-1)) →
        (∏q∈A,((2:ℚ)^(Nat.clog 2 (f q))/(f q:ℚ)))≤4*(2:ℚ)^z/(4*(2:ℚ)^z-3)) →
      (∀r j : ℕ, r.Prime → 7≤r → (j≠0 ∨ r%8=3 ∨ r%8=5) →
        let n:=r^(j+1)
        D n∣N → (if j=0 then 2 else 1)≤(W n).card) →
      (∀m k : ℕ, Odd m → 7 ≤ m → Odd k → D (m*k)∣N → k.primeFactorsList.length≤
        c.primeFactorsList.length+(S.filter (fun w=>w∣D (m*k)/D m ∧ ¬w∣D m ∧ w∉Z)).card) → Q.card≤K


-- The five Aurifeuillean factor and residue lemmas and the prime divisor lemma below
-- are from @vidinsky, reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.lean.
theorem exists_prime_mod_three_two : ∀ N : ℕ, N % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    let q := N.minFac
    have hq : q.Prime := Nat.minFac_prime hN1
    have hqd : q ∣ N := Nat.minFac_dvd N
    by_cases hq3 : q % 3 = 2
    · exact ⟨q, hq, hqd, hq3⟩
    · have hq0 : q % 3 ≠ 0 := by
        intro h0
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        have h3N : 3 ∣ N := h3q.trans hqd
        omega
      have hq1 : q % 3 = 1 := by omega
      obtain ⟨M, hM⟩ := hqd
      have hMlt : M < N := by
        have hq2 := hq.two_le
        have hNpos : 0 < N := by omega
        nlinarith
      have hM3 : M % 3 = 2 := by
        have hmul : (q * M) % 3 = ((q % 3) * (M % 3)) % 3 := Nat.mul_mod q M 3
        rw [← hM, hN, hq1, one_mul] at hmul
        omega
      obtain ⟨r, hr, hrM, hr3⟩ := ih M hMlt hM3
      exact ⟨r, hr, hrM.trans ⟨q, by rw [hM, mul_comm]⟩, hr3⟩

theorem aurifeuillian_factor (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 2 ^ (k + 1) + 1) = 4 ^ (2 * k + 1) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  zify [hle]
  have h4 : (4 : ℤ) ^ (2 * k + 1) = (2 ^ (2 * k + 1)) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
  have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, pow_succ, mul_comm]
  rw [h4]
  linear_combination -h2

theorem pow_two_mod_three_four (m : ℕ) : 2 ^ (4 * m) % 3 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 3] by decide).pow m
  exact h

theorem pow_two_mod_five_four (m : ℕ) : 2 ^ (4 * m) % 5 = 1 := by
  have h : 2 ^ (4 * m) ≡ 1 [MOD 5] := by
    rw [pow_mul]
    simpa using (show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow m
  exact h

theorem aurifeuillian_five_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 5) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 5) + 2 ^ (4 * m + 3) + 1
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 2)
    have heq1 : 2 * (4 * m + 2) + 1 = 8 * m + 5 := by omega
    have heq2 : (4 * m + 2) + 1 = 4 * m + 3 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 5) + 1 - 2 ^ (4 * m + 3), hf.symm.trans (mul_comm _ F)⟩
  · have h1 : 2 ^ (8 * m + 5) % 3 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 3 = 2 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    dsimp [F]
    omega
  · have h1 : 2 ^ (8 * m + 5) % 5 = 2 := by
      rw [show 8 * m + 5 = 4 * (2 * m) + 5 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 3) % 5 = 3 := by
      rw [pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    dsimp [F]
    omega

theorem aurifeuillian_seven_mod_eight (m : ℕ) :
    ∃ F : ℕ, F ∣ 4 ^ (8 * m + 7) + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
  let F := 2 ^ (8 * m + 7) + 1 - 2 ^ (4 * m + 4)
  have hle : 2 ^ (4 * m + 4) ≤ 2 ^ (8 * m + 7) + 1 :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _)
  have hadd : F + 2 ^ (4 * m + 4) = 2 ^ (8 * m + 7) + 1 := Nat.sub_add_cancel hle
  refine ⟨F, ?_, ?_, ?_⟩
  · have hf := aurifeuillian_factor (4 * m + 3)
    have heq1 : 2 * (4 * m + 3) + 1 = 8 * m + 7 := by omega
    have heq2 : (4 * m + 3) + 1 = 4 * m + 4 := by omega
    rw [heq1, heq2] at hf
    exact ⟨2 ^ (8 * m + 7) + 2 ^ (4 * m + 4) + 1, hf.symm⟩
  · have h1 : 2 ^ (8 * m + 7) % 3 = 2 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_three_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 3 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_three_four (m + 1)
    omega
  · have h1 : 2 ^ (8 * m + 7) % 5 = 3 := by
      rw [show 8 * m + 7 = 4 * (2 * m) + 7 by ring, pow_add, Nat.mul_mod, pow_two_mod_five_four]
      decide
    have h2 : 2 ^ (4 * m + 4) % 5 = 1 := by
      rw [show 4 * m + 4 = 4 * (m + 1) by ring]
      exact pow_two_mod_five_four (m + 1)
    omega

/-- A prime divisor different from five determines the prime index via the order of four. -/
theorem witness_order {ℓ w : ℕ} (hℓ : ℓ.Prime) (hw : w.Prime) (h5 : w ≠ 5)
    (hd : w ∣ 4 ^ ℓ + 1) : orderOf (4 : ZMod w) = 2 * ℓ := by
  let : Fact w.Prime := ⟨hw⟩
  have hneg : (4 : ZMod w) ^ ℓ = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ w).mpr hd
  have h2 : w ≠ 2 := by
    rintro rfl
    have heven : 2 ∣ 4 ^ ℓ := dvd_pow (by decide : 2 ∣ 4) hℓ.ne_zero
    have := (Nat.dvd_add_right heven).mp hd
    omega
  have hnot : (-1 : ZMod w) ≠ 1 := by
    intro heq
    have he : ((2 : ℕ) : ZMod w) = 0 := by push_cast; linear_combination -heq
    exact h2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ w).mp he))
  have hsq : (4 : ZMod w) ^ 2 ≠ 1 := by
    intro he
    have hz : ((15 : ℕ) : ZMod w) = 0 := by push_cast; linear_combination he
    have hdiv : w ∣ 3 * 5 := (ZMod.natCast_eq_zero_iff 15 w).mp hz
    rcases hw.dvd_mul.mp hdiv with h3 | he5
    · have hthree : ((3 : ℕ) : ZMod w) = 0 := (ZMod.natCast_eq_zero_iff 3 w).mpr h3
      have hfour : (4 : ZMod w) = 1 := by push_cast at hthree; linear_combination hthree
      rw [hfour, one_pow] at hneg
      exact hnot hneg.symm
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hw (by decide)).mp he5)
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) hℓ.pos)
  · rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  · intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      simpa [hneg] using hnot
    · have he := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp h
      subst p
      simpa [hℓ.pos] using hsq

/-- Distinct prime indices cannot share a prime divisor different from five. -/
theorem unique_index {ℓ k w : ℕ} (hℓ : ℓ.Prime) (hk : k.Prime)
    (hw : w.Prime) (h5 : w ≠ 5) (hℓw : w ∣ 4 ^ ℓ + 1) (hkw : w ∣ 4 ^ k + 1) : ℓ = k := by
  have heq := (witness_order hℓ hw h5 hℓw).symm.trans (witness_order hk hw h5 hkw)
  omega

theorem prime_index_witness {ℓ : ℕ} (hℓ : ℓ.Prime) (hmod : ℓ % 8 = 5 ∨ ℓ % 8 = 7) :
    ∃ w : ℕ, w.Prime ∧ w ≠ 5 ∧ w % 3 = 2 ∧ w ∣ 4 ^ ℓ + 1 ∧
      orderOf (4 : ZMod w) = 2 * ℓ := by
  have hfactor : ∃ F : ℕ, F ∣ 4 ^ ℓ + 1 ∧ F % 3 = 2 ∧ ¬ 5 ∣ F := by
    rcases hmod with h | h
    · have he : 8 * (ℓ / 8) + 5 = ℓ := by omega
      simpa only [he] using aurifeuillian_five_mod_eight (ℓ / 8)
    · have he : 8 * (ℓ / 8) + 7 = ℓ := by omega
      simpa only [he] using aurifeuillian_seven_mod_eight (ℓ / 8)
  obtain ⟨F, hFd, hF3, hF5⟩ := hfactor
  obtain ⟨w, hw, hwF, hw3⟩ := exists_prime_mod_three_two F hF3
  have hw5 : w ≠ 5 := fun he => hF5 (he ▸ hwF)
  have hd := hwF.trans hFd
  exact ⟨w, hw, hw5, hw3, hd, witness_order hℓ hw hw5 hd⟩

/-- Either the odd prime parameter divides the half-exponent, or the seed
prime already divides the fixed Mersenne number determined by `h`. -/
theorem direct_param_order_split {a q t h l : ℕ} (hq : q = 6 * h * l + 1)
    (htq : t = 2 * q - 1) (ht : t.Prime) (hseed : t ∣ 2 ^ a + 1)
    (ha : a % 4 = 2) (hl : l.Prime) (hlo : Odd l) :
    l ∣ a / 2 ∨ t ∣ 2 ^ (12 * h) - 1 := by
  let _ : Fact t.Prime := ⟨ht⟩
  have ht1 : t - 1 = (12 * h) * l := by
    rw [htq, hq]
    simp only [Nat.mul_assoc]
    omega
  have hneg : (2 : ZMod t) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ t).mpr hseed
  let d := orderOf (2 : ZMod t)
  have hd2a : d ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 a, pow_mul, hneg]
    simp
  by_cases hlA : l ∣ a / 2
  · exact Or.inl hlA
  right
  have hl2 : ¬ l ∣ 2 := by
    intro div
    have heq := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp div
    subst l
    exact (by decide : ¬ Odd (2 : ℕ)) hlo
  have hlD : ¬ l ∣ d := by
    intro div
    have hla := (hl.dvd_mul.mp (div.trans hd2a)).resolve_left hl2
    rw [show a = 2 * (a / 2) by omega] at hla
    exact hlA ((hl.dvd_mul.mp hla).resolve_left hl2)
  have htc : (2 : ZMod t) ≠ 0 := by
    intro z
    have hd := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    have heq := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp hd
    omega
  have hd12 : d ∣ 12 * h := by
    apply (hl.coprime_iff_not_dvd.mpr hlD).symm.dvd_of_dvd_mul_right
    rw [← ht1]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htc)
  have hp : (2 : ZMod t) ^ (12 * h) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd12
  have hmod : Nat.ModEq t 1 (2 ^ (12 * h)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hp.symm)
  exact hmod.dvd'

/-- At `h = 1` all prime divisors of the fixed value are too small for the
high jumps under consideration. -/
theorem direct_param_one {a q t l : ℕ} (hq : q = 6 * l + 1)
    (hlarge : 1663 ≤ q) (htq : t = 2 * q - 1) (ht : t.Prime)
    (hseed : t ∣ 2 ^ a + 1) (ha : a % 4 = 2) (hl : l.Prime) (hlo : Odd l) :
    l ∣ a / 2 := by
  obtain h | h := direct_param_order_split (h := 1) (by simpa using hq) htq ht hseed ha hl hlo
  · exact h
  · change t ∣ 4095 at h
    obtain ⟨k, hk⟩ := h
    have hk1 : k = 1 := by
      by_contra hn
      have hk0 : k ≠ 0 := fun z => by simp [z] at hk
      have hbig := Nat.mul_le_mul_left t (show 2 ≤ k by omega)
      omega
    have htval : t = 4095 := by simpa [hk1] using hk.symm
    rw [htval] at ht
    have h3 : 3 ∣ 4095 := ⟨1365, rfl⟩
    have bad := (ht.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3
    omega

/-- A prime divisor of `2 ^ a + 1` that is five modulo eight forces `a` to
be twice an odd integer. -/
theorem seed_five_mod_eight {a t : ℕ} (ht : t.Prime) (h8 : t % 8 = 5)
    (hd : t ∣ 2 ^ a + 1) : a % 4 = 2 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : Fact (2 < t) := ⟨by omega⟩
  have hs : (2 : ZMod t) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ t).2 hd
  have haEven : a % 2 = 0 := by
    by_contra h
    have hsquare : IsSquare (-2 : ZMod t) := by
      refine ⟨2 ^ ((a + 1) / 2), ?_⟩
      rw [← pow_add, show (a + 1) / 2 + (a + 1) / 2 = a + 1 by omega, pow_succ, hs]
      simp
    have := (ZMod.exists_sq_eq_neg_two_iff (p := t) (by omega)).mp hsquare
    omega
  by_contra h
  have ha4 : 4 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := ha4
  have htwo : (2 : ZMod t) ≠ 0 := by
    intro hz
    have hd2 := (ZMod.natCast_eq_zero_iff 2 t).1 (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have ho : Odd ((t - 1) / 4) := Nat.odd_iff.mpr (by omega)
  have hswap : a * ((t - 1) / 4) = (t - 1) * k := by
    rw [hk, Nat.mul_right_comm, show 4 * ((t - 1) / 4) = t - 1 by omega]
  have hpow := congrArg (fun z : ZMod t => z ^ ((t - 1) / 4)) hs
  change ((2 : ZMod t) ^ a) ^ ((t - 1) / 4) = (-1) ^ ((t - 1) / 4) at hpow
  rw [← pow_mul, hswap, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow, ho.neg_one_pow] at hpow
  exact ZMod.neg_one_ne_one hpow.symm

open scoped BigOperators Classical

/-- Bad prime divisors of the half-exponent force distinct odd primes whose
successor is a multiple of three. -/
theorem bad_index_count {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : a % 4 = 2)
    (hp : ∀ s ∈ S, s.Prime)
    (balance : (∏ p ∈ (2^a * c).primeFactors, (1 + p ^ (2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = 2 * (2^a*c) * ∏ s ∈ S, s) :
    ((a/2).primeFactors.filter (fun l => l % 8 = 5 ∨ l % 8 = 7)).card ≤
      c.primeFactors.card + c.factorization 3 + 1 := by
  classical
  let L := (a/2).primeFactors.filter (fun l => l % 8 = 5 ∨ l % 8 = 7)
  let D := S.filter (fun p => 3 ∣ ordCompl[2] (1+p))
  have dpos (q : ℕ) (_ : q ∈ S) : ordCompl[2] (1+q) ≠ 0 :=
    (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'
  have demand := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.odd_demands_divide balance
  have budget := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne' hp dpos demand Nat.prime_three
  change D.card ≤ _ at budget
  have hD : D.card ≤ c.factorization 3 + 1 := by split_ifs at budget <;> omega
  have hseed : 2^a+1 ∣ 2 * (2^a*c) * ∏ s ∈ S, s := by
    rw [← balance, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.split_core (by omega) hc]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have cover : Set.SurjOn (fun w : ℕ => orderOf (4 : ZMod w) / 2)
      ((c.primeFactors ∪ D : Finset ℕ) : Set ℕ) (L : Set ℕ) := by
    intro l hl
    obtain ⟨hdiv, hmod⟩ := Finset.mem_filter.mp hl
    obtain ⟨prime, hla, _⟩ := Nat.mem_primeFactors.mp hdiv
    obtain ⟨w, hw, _, hw3, hw4, horder⟩ := prime_index_witness prime hmod
    have hodd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
    obtain ⟨j,hj⟩ := hla
    have hjodd : Odd j := by
      rw [hj, Nat.odd_mul] at hodd
      exact hodd.2
    have hpow : 4^l + 1 ∣ 2^a+1 := by
      have h := hjodd.nat_add_dvd_pow_add_pow (4^l) 1
      simp only [one_pow, ← pow_mul] at h
      convert h using 2
      rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← hj]
      congr 1; omega
    have hwseed := hw4.trans hpow
    have hw2 : w ≠ 2 := by
      intro eq
      subst w
      have he : 2 ∣ 4^l := dvd_pow (by decide) prime.ne_zero
      omega
    have hwS_or : w ∣ c ∨ w ∈ S := by
      have rhs := hwseed.trans hseed
      rcases hw.dvd_mul.mp rhs with hb | hP
      · rcases hw.dvd_mul.mp hb with h | h
        · exact False.elim (hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp h))
        · rcases hw.dvd_mul.mp h with h2 | hcore
          · exact False.elim (hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp (hw.dvd_of_dvd_pow h2)))
          · exact Or.inl hcore
      · obtain ⟨p, hpS, hwp⟩ := (hw.prime.dvd_finsetProd_iff _).mp hP
        exact Or.inr (((Nat.prime_dvd_prime_iff_eq hw (hp p hpS)).mp hwp).symm ▸ hpS)
    refine ⟨w, ?_, ?_⟩
    · rcases hwS_or with h | h
      · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hw, h, hc.pos.ne'⟩)
      · apply Finset.mem_union_right _
        exact Finset.mem_filter.mpr ⟨h, Nat.dvd_ordCompl_of_dvd_not_dvd
          (show 3 ∣ 1+w by omega) (by decide : ¬2∣3)⟩
    · change orderOf (4 : ZMod w) / 2 = l
      rw [horder]; omega
  exact (Finset.card_le_card_of_surjOn _ cover).trans
    ((Finset.card_union_le _ _).trans (by omega))

/-- For h=1, every candidate q is uniquely determined by a bad prime index.
The threshold 1663 excludes all prime divisors of 2^12-1. -/
theorem prime_parameter_count {a c : ℕ} {S Q : Finset ℕ}
    (hc : Odd c) (ha : a % 4 = 2) (hp : ∀ s ∈ S, s.Prime)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = 2*(2^a*c)*∏ s ∈ S,s)
    (hQ : ∀ q ∈ Q, 1663 ≤ q ∧ 128 ∣ 1+q ∧ q%3=1 ∧ ((q-1)/6).Prime ∧
      (2*q-1).Prime ∧ (2*q-1) ∣ 2^a+1) :
    Q.card ≤ c.primeFactors.card + c.factorization 3 + 1 := by
  classical
  let L := (a/2).primeFactors.filter (fun l => l%8=5 ∨ l%8=7)
  have hmap : Set.MapsTo (fun q : ℕ => (q-1)/6) (Q : Set ℕ) (L : Set ℕ) := by
    intro q hq
    obtain ⟨hbig, h128, hq3, hl, ht, hd⟩ := hQ q hq
    have eq : q = 6*((q-1)/6)+1 := by omega
    have mod8 : (q-1)/6%8 = 5 := by omega
    have primeDiv := direct_param_one eq hbig rfl ht hd ha hl (Nat.odd_iff.mpr (by omega))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl, primeDiv, by omega⟩, Or.inl mod8⟩
  have inj : Set.InjOn (fun q : ℕ => (q-1)/6) (Q : Set ℕ) := by
    intro p hp q hq e
    obtain ⟨_, h1, h2, _⟩ := hQ p hp
    obtain ⟨_, h3, h4, _⟩ := hQ q hq
    dsimp at e
    omega
  exact (Finset.card_le_card_of_injOn _ hmap inj).trans (bad_index_count hc ha hp balance)

/-- For a fixed bound H on the cofactor h, the count is uniform in a, even
when the qualifying prime factor l and its multiplicative order vary. -/
theorem bounded_cofactor_count (H : ℕ) {a c : ℕ} {S Q : Finset ℕ}
    (hc : Odd c) (ha : a % 4 = 2) (hp : ∀ s ∈ S, s.Prime)
    (balance : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ s ∈ S, (1+s)) = 2*(2^a*c)*∏ s ∈ S,s)
    (hQ : ∀ q ∈ Q, (2*q-1).Prime ∧ (2*q-1) ∣ 2^a+1 ∧
      ∃ h ∈ Finset.Icc 1 H, ∃ l : ℕ, l.Prime ∧ (l%8=5 ∨ l%8=7) ∧ q=6*h*l+1) :
    Q.card ≤ H * (c.primeFactors.card + c.factorization 3 + 1) +
      ((Finset.Icc 1 H).biUnion (fun h => (2^(12*h)-1).primeFactors)).card := by
  classical
  let I := Finset.Icc 1 H
  let L := (a/2).primeFactors.filter (fun l => l%8=5 ∨ l%8=7)
  let pairs := (I ×ˢ L).image (fun z : ℕ × ℕ => 6*z.1*z.2+1)
  let E := I.biUnion (fun h => (2^(12*h)-1).primeFactors)
  let extra := E.image (fun t => (t+1)/2)
  have sub : Q ⊆ pairs ∪ extra := by
    intro q hq
    obtain ⟨ht,hd,h,hh,l,hl,hm,eq⟩ := hQ q hq
    rcases direct_param_order_split eq rfl ht hd ha hl (Nat.odd_iff.mpr (by omega)) with dl | dt
    · have mem : l ∈ L := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hl,dl, by omega⟩, hm⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(h,l), Finset.mem_product.mpr ⟨hh,mem⟩,eq.symm⟩)
    · have apos : 1 ≤ h := (Finset.mem_Icc.mp hh).1
      have hpos : 1 < (2:ℕ)^(12*h) := Nat.one_lt_pow (by omega) (by decide)
      have mem : 2*q-1 ∈ E := Finset.mem_biUnion.mpr
        ⟨h,hh,Nat.mem_primeFactors.mpr ⟨ht,dt,by omega⟩⟩
      apply Finset.mem_union_right _
      exact Finset.mem_image.mpr ⟨2*q-1,mem,by omega⟩
  have hI : I.card = H := by simp [I]
  have hL := bad_index_count hc ha hp balance
  change L.card ≤ _ at hL
  have hP : pairs.card ≤ H * (c.primeFactors.card + c.factorization 3 + 1) := by
    calc pairs.card ≤ (I ×ˢ L).card := Finset.card_image_le
         _ = H * L.card := by rw [Finset.card_product, hI]
         _ ≤ _ := Nat.mul_le_mul_left H hL
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hP Finset.card_image_le))

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1 (split_core)

/-- The seed spends at least one factor of five when the exponent is two modulo four. -/
theorem binary_five_necessary {a c : ℕ} {S : Finset ℕ} (ha : a % 4 = 2) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    1 + (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)).factorization 5 ≤
      c.factorization 5 + (if 5 ∣ c then 0 else 1) := by
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hu : U ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hshift : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprod : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q h => (hp q h).1.ne_zero
  have hpow : (2 ^ a : ℕ) ≠ 0 := pow_ne_zero a (by decide)
  have hseed : (2 ^ a + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have prime5 : Nat.Prime 5 := by decide
  have hr : 2 ^ a ≡ 4 [MOD 5] := by
    rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul]
    simpa using ((show 2 ^ 4 ≡ 1 [MOD 5] by decide).pow (a / 4)).mul (show 2 ^ 2 ≡ 4 [MOD 5] by decide)
  change 2 ^ a % 5 = 4 at hr
  have hfive := (prime5.dvd_iff_one_le_factorization hseed).mp (show 5 ∣ 2 ^ a + 1 by omega)
  have hv : (∏ q ∈ S, q).factorization 5 = if 5 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun q hq => (hp q hq).1.ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).1.factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S 5 _
  rw [split_core (by omega) hc] at hbal
  change ((2 ^ a + 1) * U) * _ = _ at hbal
  have eqn := congrArg (fun n : ℕ => n.factorization 5) hbal
  have hnot : ¬ 5 ∣ 2 ^ a := fun h => (by decide : ¬ 5 ∣ 2) (prime5.dvd_of_dvd_pow h)
  simp only [Nat.factorization_mul (mul_ne_zero hseed hu) hshift, Nat.factorization_mul hseed hu,
    Nat.factorization_mul (mul_ne_zero (by decide : (2:ℕ) ≠ 0) (mul_ne_zero hpow hc.pos.ne')) hprod,
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (mul_ne_zero hpow hc.pos.ne'),
    Nat.factorization_mul hpow hc.pos.ne', Finsupp.add_apply, hv,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2),
    Nat.factorization_eq_zero_of_not_dvd hnot, zero_add] at eqn
  change 1 + U.factorization 5 ≤ _
  by_cases h5 : 5 ∣ c
  · have hn : 5 ∉ S := fun h => (hp 5 h).2 (dvd_mul_of_dvd_right h5 _)
    simp only [if_pos h5, if_neg hn] at *
    omega
  · simp only [if_neg h5]
    split_ifs at eqn <;> omega

/-- No core of the form three to an exponent two modulo four admits this seed balance. -/
theorem three_power_forbids_binary_five (k a : ℕ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 3 ^ (4*k+2))
    (hbal : let c := 3 ^ (4*k+2)
      (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    a % 4 ≠ 2 := by
  intro ha
  let e := 4*k+2
  have he : e ≠ 0 := by dsimp [e]; omega
  have v := binary_five_necessary ha ((by decide : Odd 3).pow) hp hbal
  have hnot : ¬ 5 ∣ 3 ^ e := fun h => (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  change 1 + (∏ p ∈ (3 ^ e).primeFactors, (1 + p ^ (3 ^ e).factorization p)).factorization 5 ≤
    (3 ^ e).factorization 5 + (if 5 ∣ 3 ^ e then 0 else 1) at v
  simp only [Nat.primeFactors_prime_pow he Nat.prime_three, Finset.prod_singleton,
    Nat.factorization_pow_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd hnot, if_neg hnot] at v
  have hr : 3 ^ e ≡ 4 [MOD 5] := by
    dsimp [e]
    rw [pow_add, pow_mul]
    simpa using ((show 3 ^ 4 ≡ 1 [MOD 5] by decide).pow k).mul (show 3 ^ 2 ≡ 4 [MOD 5] by decide)
  change 3 ^ e % 5 = 4 at hr
  have hdiv : 5 ∣ 1 + 3 ^ e := by omega
  have hv := ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization (show (1 + 3 ^ e : ℕ) ≠ 0 by positivity)).mp hdiv
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro nonseed seed c hc hcPow
  obtain ⟨K0, hK0⟩ := nonseed c hc hcPow
  obtain ⟨H, z, K1, hz, hz3, hK1⟩ := seed c hc hcPow
  let U := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let E := (Finset.Icc 1 H).biUnion (fun h => (2^(12*h)-1).primeFactors)
  let Ksmall := H * (c.primeFactors.card + c.factorization 3 + 1) + E.card
  let Ktree := (∑p∈c.primeFactors,c.factorization p)+1+
    (((Finset.range (z+1)).image (fun e : ℕ=>2^e-1)).filter Nat.Prime).card
  refine ⟨U.primeFactors.card + K0 + Ksmall + (Ktree+K1), ?_⟩
  intro a S b u T ha hsz hsub hPr hbal
  let P := T.filter (fun q => ∃ s ∈ S,
        1 + s = 2 * q ∧ ordCompl[2] (1 + q) % 5 = 1 ∧ q % 5 = 2 ∧
        s % 3 = 1 ∧ s % 5 = 3 ∧ s % 8 = 5 ∧
        ∀ z ∈ S.erase s, ¬ q ∣ 1 + z)
  let cheap := fun q : ℕ => ∃ h ∈ Finset.Icc 1 H, ∃ l : ℕ, l.Prime ∧ (l%8=5 ∨ l%8=7) ∧ q = 6*h*l+1
  let core := P.filter (fun q => (2*q-1) ∣ U)
  let plain := P.filter (fun q => ¬ (2*q-1) ∣ U ∧ ¬ (2*q-1) ∣ 2^a+1)
  let short := P.filter (fun q => (2*q-1) ∣ 2^a+1 ∧ cheap q)
  let tail := P.filter (fun q => a % 4 = 2 ∧ (2*q-1) ∣ 2^a+1 ∧ ¬cheap q)
  have ht (q : ℕ) (hq : q ∈ P) : (2*q-1).Prime ∧ (2*q-1)%8=5 := by
    obtain ⟨_, s, hs, eq, _, _, _, _, h8, _⟩ := Finset.mem_filter.mp hq
    have eq' : 2*q-1 = s := by omega
    exact eq' ▸ ⟨(hPr _ hs).1, h8⟩
  have Upos : 0 < U := Finset.prod_pos (fun p _ => by omega)
  have hcore : core.card ≤ U.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun q => 2*q-1)
    · intro q hq
      obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨(ht q hp).1, hd, Upos.ne'⟩
    · intro p _ q _ eq
      dsimp at eq
      omega
  have hshort : short.card ≤ Ksmall := by
    by_cases ha4 : a%4=2
    · apply bounded_cofactor_count H hc ha4 (fun s hs => (hPr s hs).1) hbal
      intro q hq
      obtain ⟨hp,hd,he⟩ := Finset.mem_filter.mp hq
      exact ⟨(ht q hp).1, hd, he⟩
    · have empty : short = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨hp,hd,_⟩ := Finset.mem_filter.mp hq
        exact ha4 (seed_five_mod_eight (ht q hp).1 (ht q hp).2 hd)
      simp [empty]
  have hplain : plain.card ≤ K0 := hK0 a S ha hsz hsub hPr hbal
  have htail : tail.card ≤ Ktree+K1 := by
    by_cases valid : 1 + U.factorization 5 ≤ c.factorization 5 + (if 5 ∣ c then 0 else 1)
    · have flat : (2^a+1)*U*(∏q∈S,(1+q))=2^(a+1)*c*(∏q∈S,q) := by
        have eq := hbal
        change (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q) at eq
        rw [split_core (by omega) hc] at eq
        change (2^a+1)*U*(∏q∈S,(1+q))=_ at eq
        rw [eq,pow_succ]
        ring
      obtain ⟨E,_,card,cl,collect⟩ := Erdos1052.FurtherTree.collective_tail hz hz3 (by omega) hc hPr hbal flat
      let Q := tail \ E
      have entries q (qt : q∈tail) : q∈S ∧ 2*q-1∈S := by
        obtain ⟨qp,_,_,_⟩ := Finset.mem_filter.mp qt
        obtain ⟨tq,s,ss,e,_,_,_,_,_,_⟩ := Finset.mem_filter.mp qp
        exact ⟨(Finset.mem_filter.mp tq).1,(show 2*q-1=s by omega) ▸ ss⟩
      have original {q : ℕ} (h : q∈Q) : q∈tail := (Finset.mem_sdiff.mp h).1
      have good {q : ℕ} (h : q∈Q) : q∈S\E :=
        Finset.mem_sdiff.mpr ⟨(entries q (original h)).1,(Finset.mem_sdiff.mp h).2⟩
      have qs : Q⊆P := fun q h=>(Finset.mem_filter.mp (original h)).1
      have roots (q : ℕ) (h : q∈Q) : 2*q-1∈S := (entries q (original h)).2
      have budget (A : Finset ℕ) (aq : A⊆Q) : (∏q∈A,((2:ℚ)^(Nat.clog 2 (2*q-1))/(2*q-1:ℕ)))≤32/29 :=
        (collect A (fun q=>2*q-1) (fun _ h=>good (aq h)) (fun q h=>⟨roots q (aq h),
          (Finset.mem_filter.mp (original (aq h))).2.2.1,roots q (aq h),.refl⟩)).trans (Erdos1052.FurtherTree.cutoff_three hz3)
      have pair (r : ℕ) (h : r∈S) : r.Prime ∧ r≠2 := ⟨(hPr r h).1,by
        rintro rfl; exact (hPr 2 h).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) _)⟩
      have form : (2^a+1)*U*(∏p∈S,(p+1))=2^(a+1)*c*(∏p∈S,p) := by simpa only [Nat.add_comm 1] using flat
      have ker (r : ℕ) (rp : r.Prime) (d : r∣c) : r∈c.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,d,hc.pos.ne'⟩
      obtain ⟨_,supply,_,_,sq,_,_,_⟩ := OMA.LayerBudget.Generic.facts pair ker form
      have simple (q : ℕ) (h : q∈Q) : ¬(2*q-1)*(2*q-1)∣2^a+1 :=
        sq _ (pair _ (roots q h)).1 (pair _ (roots q h)).2
          (fun rc=>(hPr _ (roots q h)).2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors rc) _))
      have lim : Q.card≤K1 := by
        apply hK1 a S ha hsz hsub hPr hbal valid Q qs
        · intro q h
          obtain ⟨qp,aa,dv,nc⟩ := Finset.mem_filter.mp (original h)
          have ts := (entries q (original h)).2
          have clean := cl q (good h) ts dv
          refine ⟨aa,dv,nc,?_,?_⟩
          · intro x xs px
            obtain ⟨res,odd,cop⟩ := clean x xs px
            refine ⟨res,odd,cop,?_⟩
            intro g gap i k hk ko width
            have n2 : x≠2 := by rintro rfl; exact (hPr 2 xs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a≠0)) _)
            obtain ⟨od,near⟩ := Erdos1052.EvenRay.canonical_deficit (hPr x xs).1 n2
            exact Erdos1052.FurtherTree.no_square_prefix (by omega) hc hPr flat ts dv
              (fun u us path=>⟨by have := (clean u us path).1; omega,(clean u us path).2.2⟩)
              xs px od near gap hk ko width
          · intro gap
            have nt : 2*q-1≠2 := by rintro eq; have := (ht q qp).2; omega
            obtain ⟨od,near⟩ := Erdos1052.EvenRay.canonical_deficit (ht q qp).1 nt
            obtain ⟨digits,leaf,steps⟩ := Erdos1052.EvenRay.near_dyadic_seed (by omega) hc hPr flat ts dv clean od near gap
            exact ⟨steps,leaf.2.2,fun i hi=>(digits i hi).1⟩
        · intro A aq f reach
          exact collect A f (fun _ h=>good (aq h)) (fun q h=>⟨(entries q (original (aq h))).2,
            (Finset.mem_filter.mp (original (aq h))).2.2.1,reach q h⟩)
        · intro r j rp r7 elig n block
          by_cases zero : j=0
          · subst j
            have firstBlock : 4^r+1∣2^a+1 := by simpa [n] using block
            have qual := elig.resolve_left (by simp)
            have count := Erdos1052.FurtherTree.flat_order_count (by omega) hc hPr flat roots budget
              ({r} : Finset ℕ) (fun v hv=>by obtain rfl := Finset.mem_singleton.mp hv;exact ⟨rp,r7,qual,firstBlock⟩)
            simpa [n] using count
          · obtain ⟨w,wp,wd,order,high,abs⟩ := Erdos1052.FurtherTree.power_missing rp r7
              (by omega : 1≤j) block (fun q h=>(pair _ (roots q h)).1) simple budget
            simp only [if_neg zero]
            apply Finset.card_pos.mpr
            refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,?_⟩,order⟩⟩
            · by_cases yes : w∈c.primeFactors
              · exact Finset.mem_union_left _ yes
              · exact Finset.mem_union_right _ (supply w wp (by have hpos : 0<r^(j+1) := pow_pos rp.pos _;omega) yes (wd.trans block))
            · intro mem
              obtain ⟨q,hq,e⟩ := Finset.mem_image.mp mem
              exact abs q hq e.symm
        · exact fun m k hm m7 hk emb=>Erdos1052.FurtherTree.composite_ordinary_count
            (by omega) hc hPr flat hm m7 hk emb roots budget
      have cover : tail ⊆ E∪Q := by
        intro q h
        by_cases e : q∈E
        · exact Finset.mem_union_left _ e
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,e⟩)
      exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add card lim))
    · have empty : tail = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨_, ha4, _⟩ := Finset.mem_filter.mp hq
        exact valid (binary_five_necessary ha4 hc hPr hbal)
      simp [empty]
  have sub : P ⊆ ((core ∪ plain) ∪ short) ∪ tail := by
    intro q hq
    by_cases coreq : (2*q-1) ∣ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hq,coreq⟩)))
    by_cases hd : (2*q-1) ∣ 2^a+1
    · by_cases h : cheap q
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hd, h⟩))
      · have ha4 := seed_five_mod_eight (ht q hq).1 (ht q hq).2 hd
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,ha4,hd,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hq,coreq,hd⟩)))
  have hu := Finset.card_union_le core plain
  have hv := Finset.card_union_le (core ∪ plain) short
  have hw := Finset.card_union_le ((core ∪ plain) ∪ short) tail
  have hcard := Finset.card_le_card sub
  change P.card ≤ U.primeFactors.card + K0 + Ksmall + (Ktree+K1)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1
