import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith

/-! Ten-prime odd primitive abundant numbers below 10^21 divisible by 11 are pseudoperfect. -/

namespace OddWeird10With11

open Finset ArithmeticFunction


lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ a) * (p - 1) + 1 = p ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1] at h
  exact h

theorem sigma_mul_prod_pred_lt (n : ℕ) (hn : 2 ≤ n) :
    ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) <
      n * ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := by omega
  have hσ : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  calc ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1)
      = ∏ p ∈ n.primeFactors,
          (ArithmeticFunction.sigma 1 (p ^ n.factorization p) * (p - 1)) := by
        rw [hσ, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          have h2 : 2 ≤ p ^ (n.factorization p + 1) :=
            le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
          omega
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          rw [pow_succ] at h
          omega
        · exact hne
    _ = n * ∏ p ∈ n.primeFactors, p := by
        rw [Finset.prod_mul_distrib, ← hnprod]


def LIMIT : ℕ := 10 ^ 21

def primes15 : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

def primes10_ge7 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def primes9_ge11 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41]

def isComp (k : ℕ) : Bool :=
  (decide (2 < k) && k % 2 == 0) ||
  (decide (3 < k) && k % 3 == 0) ||
  (decide (5 < k) && k % 5 == 0) ||
  (decide (7 < k) && k % 7 == 0) ||
  (decide (11 < k) && k % 11 == 0) ||
  (decide (13 < k) && k % 13 == 0) ||
  (decide (17 < k) && k % 17 == 0) ||
  (decide (19 < k) && k % 19 == 0)

lemma not_prime_of_isComp {k : ℕ} (h : isComp k = true) : ¬ k.Prime := by
  intro hp
  have hdvd_not : ∀ d, 2 ≤ d → d < k → k % d = 0 → False := by
    intro d hd2 hdk hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  simp only [isComp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((((((⟨h2, m2⟩ | ⟨h3, m3⟩) | ⟨h5, m5⟩) | ⟨h7, m7⟩) | ⟨h11, m11⟩) | ⟨h13, m13⟩) | ⟨h17, m17⟩) | ⟨h19, m19⟩)
  · exact hdvd_not 2 (by omega) h2 m2
  · exact hdvd_not 3 (by omega) h3 m3
  · exact hdvd_not 5 (by omega) h5 m5
  · exact hdvd_not 7 (by omega) h7 m7
  · exact hdvd_not 11 (by omega) h11 m11
  · exact hdvd_not 13 (by omega) h13 m13
  · exact hdvd_not 17 (by omega) h17 m17
  · exact hdvd_not 19 (by omega) h19 m19

def allCompBetween (a b : ℕ) : Bool :=
  (List.range' (a + 1) (b - a - 1)).all isComp

def chainOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && allCompBetween a b && chainOk (b :: rest)

theorem primes15_chainOk : chainOk primes15 = true := by decide
theorem primes15_ge_two : ∀ q ∈ primes15, 2 ≤ q := by decide
theorem primes10_ge7_chainOk : chainOk primes10_ge7 = true := by decide
theorem primes10_ge7_ge_two : ∀ q ∈ primes10_ge7, 2 ≤ q := by decide
theorem primes9_ge11_chainOk : chainOk primes9_ge11 = true := by decide
theorem primes9_ge11_ge_two : ∀ q ∈ primes9_ge11, 2 ≤ q := by decide

lemma allCompBetween_spec {a b p : ℕ} (h : allCompBetween a b = true)
    (hp : p.Prime) (hgt : a < p) : b ≤ p := by
  by_contra hlt
  have hlt' : p < b := Nat.lt_of_not_ge hlt
  have hmem : p ∈ List.range' (a + 1) (b - a - 1) := by
    rw [List.mem_range']
    refine ⟨p - (a + 1), by omega, by omega⟩
  have hnp := (List.all_eq_true.mp h) p hmem
  exact not_prime_of_isComp hnp hp

lemma forall2_ge_of_chainOk : ∀ {qs ps : List ℕ},
    chainOk qs = true →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    ps.length ≤ qs.length →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    List.Forall₂ (· ≤ ·) (qs.take ps.length) ps
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | q :: qs, p :: ps, hch, hpw, hpr, hlen, hhd => by
    have hqp : q ≤ p := hhd q p rfl rfl
    simp only [List.length_cons, List.take_succ_cons]
    refine List.Forall₂.cons hqp ?_
    cases ps with
    | nil => simp
    | cons p2 ps' =>
      cases qs with
      | nil => simp at hlen
      | cons q2 qs' =>
        simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
        have hlt : p < p2 := (List.pairwise_cons.mp hpw).1 p2 (by simp)
        have hq2p2 : q2 ≤ p2 := allCompBetween_spec hch.1.2 (hpr p2 (by simp)) (lt_of_le_of_lt hqp hlt)
        exact forall2_ge_of_chainOk hch.2 (List.pairwise_cons.mp hpw).2
          (fun x hx => hpr x (by simp [hx])) (by simp at hlen ⊢; omega)
          (fun a b ha hb => by simp at ha hb; subst ha; subst hb; exact hq2p2)

lemma prod_le_of_forall2 : ∀ {bs as : List ℕ},
    List.Forall₂ (· ≤ ·) bs as → bs.prod ≤ as.prod
  | [], [], _ => le_refl 1
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | b :: bs, a :: as, List.Forall₂.cons hba hrest => by
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hba (prod_le_of_forall2 hrest)


lemma prod_pred_le_of_forall2 : ∀ {as bs : List ℕ},
    List.Forall₂ (· ≤ ·) as bs →
    (∀ a ∈ as, 2 ≤ a) →
    bs.prod * (as.map (· - 1)).prod ≤ (bs.map (· - 1)).prod * as.prod
  | [], [], _, _ => by simp
  | a :: as, b :: bs, h, h2 => by
    cases h with
    | cons hab hrest =>
      have ha2 : 2 ≤ a := h2 a (by simp)
      have hb2 : 2 ≤ b := le_trans ha2 hab
      have hstep : b * (a - 1) ≤ (b - 1) * a := by
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
        nlinarith
      have ih := prod_pred_le_of_forall2 hrest (fun x hx => h2 x (by simp [hx]))
      simp only [List.prod_cons, List.map_cons]
      calc (b * bs.prod) * ((a - 1) * (as.map (· - 1)).prod)
          = (b * (a - 1)) * (bs.prod * (as.map (· - 1)).prod) := by ring
        _ ≤ ((b - 1) * a) * ((bs.map (· - 1)).prod * as.prod) :=
            Nat.mul_le_mul hstep ih
        _ = ((b - 1) * (bs.map (· - 1)).prod) * (a * as.prod) := by ring



def tailNum (qs : List ℕ) (r : ℕ) : ℕ := (qs.take r).prod
def tailDen (qs : List ℕ) (r : ℕ) : ℕ := ((qs.take r).map (· - 1)).prod

def enumPrefixes6 (rem : ℕ) (qs acc : List ℕ) (num den : ℕ) : Option (List (List ℕ)) :=
  match rem, qs with
  | 0, _ => some [acc.reverse]
  | _ + 1, [] => none
  | r + 1, q :: qs' =>
    if (q :: qs').length < r + 5 then none
    else if num * tailNum (q :: qs') (r + 5) ≤ den * tailDen (q :: qs') (r + 5) then
      some []
    else
      match enumPrefixes6 r qs' (q :: acc) (num * q) (den * (q - 1)),
            enumPrefixes6 (r + 1) qs' acc num den with
      | some l1, some l2 => some (l1 ++ l2)
      | _, _ => none

def validPrefixes6 : List (List ℕ) :=
  (enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10)).getD []

theorem enumPrefixes6_isSome :
    (enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10)).isSome = true := by decide

theorem validPrefixes6_eq :
    enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10) = some validPrefixes6 := by
  unfold validPrefixes6
  have h := enumPrefixes6_isSome
  cases hEq : enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10) with
  | none => simp [hEq] at h
  | some xs => rfl

lemma enumPrefixes6_sound : ∀ {qs : List ℕ} {rem : ℕ} {acc ps : List ℕ} {num den : ℕ}
    {res : List (List ℕ)},
    enumPrefixes6 rem qs acc num den = some res →
    chainOk qs = true →
    (∀ q ∈ qs, 2 ≤ q) →
    ps.length = rem + 4 →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    den * (ps.map (· - 1)).prod < num * ps.prod →
    ∃ P6, P6 ∈ res ∧ (acc.reverse ++ ps).take (acc.length + rem) = P6 := by
  intro qs
  induction qs with
  | nil =>
    intro rem acc ps num den res henum _ _ _ _ _ _ _
    cases rem with
    | zero =>
      simp only [enumPrefixes6, Option.some.injEq] at henum
      subst henum
      refine ⟨acc.reverse, by simp, ?_⟩
      simp [List.take_append_of_le_length]
    | succ r => simp [enumPrefixes6] at henum
  | cons q qs' ih =>
    intro rem acc ps num den res henum hch hq2 hlen hpw hpr hhd hineq
    cases rem with
    | zero =>
      simp only [enumPrefixes6, Option.some.injEq] at henum
      subst henum
      refine ⟨acc.reverse, by simp, ?_⟩
      simp [List.take_append_of_le_length]
    | succ r =>
      unfold enumPrefixes6 at henum
      by_cases hshort : (q :: qs').length < r + 5
      · simp only [List.length_cons] at hshort
        simp [show qs'.length + 1 < r + 5 by omega] at henum
      · rw [if_neg hshort] at henum
        by_cases hprune : num * tailNum (q :: qs') (r + 5) ≤ den * tailDen (q :: qs') (r + 5)
        · exfalso
          have hlen_le : ps.length ≤ (q :: qs').length := by omega
          have hf2 := forall2_ge_of_chainOk hch hpw hpr hlen_le hhd
          have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hq2 x (List.mem_of_mem_take hx))
          rw [hlen] at hpp
          have hden_pos : 0 < tailDen (q :: qs') (r + 5) := by
            unfold tailDen
            apply List.prod_pos
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have hy2 := hq2 y (List.mem_of_mem_take hy)
            omega
          have hmul2 : num * ps.prod * tailDen (q :: qs') (r + 5) ≤
              num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5) := by
            calc num * ps.prod * tailDen (q :: qs') (r + 5)
                = num * (ps.prod * tailDen (q :: qs') (r + 5)) := by ring
              _ ≤ num * ((ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5)) :=
                  Nat.mul_le_mul_left num hpp
              _ = num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5) := by ring
          have hmul3 : num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5) ≤
              den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r + 5) := by
            calc num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5)
                = (ps.map (· - 1)).prod * (num * tailNum (q :: qs') (r + 5)) := by ring
              _ ≤ (ps.map (· - 1)).prod * (den * tailDen (q :: qs') (r + 5)) :=
                  Nat.mul_le_mul_left _ hprune
              _ = den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r + 5) := by ring
          have hmul4 : den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r + 5) <
              num * ps.prod * tailDen (q :: qs') (r + 5) :=
            Nat.mul_lt_mul_of_pos_right hineq hden_pos
          omega
        · rw [if_neg hprune] at henum
          cases h1 : enumPrefixes6 r qs' (q :: acc) (num * q) (den * (q - 1)) with
          | none => simp [h1] at henum
          | some l1 =>
            cases h2 : enumPrefixes6 (r + 1) qs' acc num den with
            | none => simp [h1, h2] at henum
            | some l2 =>
              simp only [h1, h2, Option.some.injEq] at henum
              subst henum
              cases ps with
              | nil => simp at hlen
              | cons p ps' =>
                have hqp : q ≤ p := hhd q p rfl rfl
                have hq2' : ∀ x ∈ qs', 2 ≤ x := fun x hx => hq2 x (by simp [hx])
                have hch' : chainOk qs' = true := by
                  cases qs' with
                  | nil => rfl
                  | cons q2 qs'' =>
                    simp only [chainOk, Bool.and_eq_true] at hch
                    exact hch.2
                by_cases hpeq : p = q
                · subst p
                  have hhd' : ∀ a b, qs'.head? = some a → ps'.head? = some b → a ≤ b := by
                    intro a b ha hb
                    cases qs' with
                    | nil => simp at ha
                    | cons q2 qs'' =>
                      simp only [List.head?_cons, Option.some.injEq] at ha
                      subst ha
                      cases ps' with
                      | nil => simp at hb
                      | cons p2 ps'' =>
                        simp only [List.head?_cons, Option.some.injEq] at hb
                        subst hb
                        simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                        exact allCompBetween_spec hch.1.2 (hpr p2 (by simp))
                          ((List.pairwise_cons.mp hpw).1 p2 (by simp))
                  have hineq' : (den * (q - 1)) * (ps'.map (· - 1)).prod <
                      (num * q) * ps'.prod := by
                    simp only [List.map_cons, List.prod_cons] at hineq
                    linarith
                  obtain ⟨P6, hmem1, heq⟩ :=
                    ih h1 hch' hq2' (by simp at hlen; omega)
                      (List.pairwise_cons.mp hpw).2 (fun x hx => hpr x (by simp [hx])) hhd' hineq'
                  refine ⟨P6, List.mem_append_left _ hmem1, ?_⟩
                  have hlen_eq : (q :: acc).length + r = acc.length + (r + 1) := by simp; omega
                  rw [hlen_eq] at heq
                  simpa [List.reverse_cons, List.append_assoc] using heq
                · have hqlt : q < p := lt_of_le_of_ne hqp (Ne.symm hpeq)
                  have hhd' : ∀ a b, qs'.head? = some a → (p :: ps').head? = some b → a ≤ b := by
                    intro a b ha hb
                    cases qs' with
                    | nil => simp at ha
                    | cons q2 qs'' =>
                      simp only [List.head?_cons, Option.some.injEq] at ha hb
                      subst ha; subst hb
                      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                      exact allCompBetween_spec hch.1.2 (hpr p (by simp)) hqlt
                  obtain ⟨P6, hmem2, heq⟩ :=
                    ih h2 hch' hq2' hlen hpw hpr hhd' hineq
                  exact ⟨P6, List.mem_append_right _ hmem2, heq⟩


lemma sort_primeFactors_spec {n : ℕ} :
    let ps := n.primeFactors.sort (· ≤ ·)
    ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime) ∧ ps.length = n.primeFactors.card ∧
    ps.prod = ∏ p ∈ n.primeFactors, p ∧
    (ps.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
  intro ps
  have hle : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hnd : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hlt : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have hne : ps[i] ≠ ps[j] := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      simp at this
      omega
    exact lt_of_le_of_ne h1 hne
  have hpr : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hlen : ps.length = n.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hto : ps.toFinset = n.primeFactors := by
    ext p
    simp [ps]
  have hprod : ps.prod = ∏ p ∈ n.primeFactors, p := by
    rw [← hto, List.prod_toFinset _ hnd]
    simp
  have hpred : (ps.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← hto]
    have h1 : ∀ (l : List ℕ), l.Nodup → (l.map (· - 1)).prod = ∏ x ∈ l.toFinset, (x - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, List.prod_cons, List.toFinset_cons,
          Finset.prod_insert (by simpa using hna), ih hnd']
    exact h1 ps hnd
  exact ⟨hlt, hpr, hlen, hprod, hpred⟩


theorem classify_support_ten_with11 {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 10) (h11 : 11 ∣ n) :
    ∃ P6 p6 p7 p8 q, P6 ∈ validPrefixes6 ∧
      n.primeFactors.sort (· ≤ ·) = P6 ++ [p6, p7, p8, q] ∧
      (∀ p ∈ n.primeFactors.sort (· ≤ ·), p.Prime) ∧
      (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) ∧
      5 ∣ n ∧ 7 ∣ n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp [Nat.Abundant] at ha
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    simp [Nat.Abundant] at ha
  have hsig : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hlt := sigma_mul_prod_pred_lt n hn2
  have hprod_lt : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
    have h1 : 2 * n * ∏ p ∈ n.primeFactors, (p - 1) < n * ∏ p ∈ n.primeFactors, p := by
      calc 2 * n * ∏ p ∈ n.primeFactors, (p - 1)
          < sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) :=
            Nat.mul_lt_mul_of_pos_right hsig (Finset.prod_pos fun p hp => by
              have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
        _ < n * ∏ p ∈ n.primeFactors, p := hlt
    exact (Nat.mul_lt_mul_left (by omega : 0 < n)).mp (by linarith)
  obtain ⟨hpw, hpr, hlen, hprod, hpred⟩ := @sort_primeFactors_spec n
  set ps := n.primeFactors.sort (· ≤ ·)
  rw [← hprod, ← hpred] at hprod_lt
  have hlen10 : ps.length = 10 := by rw [hlen, hcard]
  have hge5 : ∀ p ∈ ps, 5 ≤ p := by
    intro p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
    have := hpp.two_le
    by_contra hlt5
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hpp (by decide)
  have h5_mem : 5 ∈ ps := by
    by_contra h5not
    have hge7 : ∀ p ∈ ps, 7 ≤ p := by
      intro p hp
      have h5p := hge5 p hp
      have hne5 : p ≠ 5 := fun h => h5not (h ▸ hp)
      have hpp := hpr p hp
      by_contra hlt7
      interval_cases p
      · exact hne5 rfl
      · exact absurd hpp (by decide)
    have hf2 := forall2_ge_of_chainOk primes10_ge7_chainOk hpw hpr (by simp [primes10_ge7, hlen10])
      (fun q p hq hp => by simp [primes10_ge7] at hq; subst hq; exact hge7 p (List.mem_of_head? hp))
    have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => primes10_ge7_ge_two x (List.mem_of_mem_take hx))
    rw [hlen10] at hpp
    have htake : primes10_ge7.take 10 = primes10_ge7 := by decide
    rw [htake] at hpp
    have hnum_lt : primes10_ge7.prod ≤ 2 * (primes10_ge7.map (· - 1)).prod := by decide
    have hden_pos : 0 < (primes10_ge7.map (· - 1)).prod := by decide
    have hmul_lt : 2 * (ps.map (· - 1)).prod * (primes10_ge7.map (· - 1)).prod <
        ps.prod * (primes10_ge7.map (· - 1)).prod :=
      Nat.mul_lt_mul_of_pos_right hprod_lt hden_pos
    have hmul_le : (ps.map (· - 1)).prod * primes10_ge7.prod ≤
        2 * (ps.map (· - 1)).prod * (primes10_ge7.map (· - 1)).prod := by
      calc (ps.map (· - 1)).prod * primes10_ge7.prod
          ≤ (ps.map (· - 1)).prod * (2 * (primes10_ge7.map (· - 1)).prod) :=
            Nat.mul_le_mul_left _ hnum_lt
        _ = 2 * (ps.map (· - 1)).prod * (primes10_ge7.map (· - 1)).prod := by ring
    omega
  have h7_mem : 7 ∈ ps := by
    by_contra h7not
    cases hps : ps with
    | nil => simp [hps] at hlen10
    | cons p0 rest =>
      have hp0_eq5 : p0 = 5 := by
        have hp0_ge5 := hge5 p0 (by simp [hps])
        have h5_in : 5 = p0 ∨ 5 ∈ rest := by simpa [hps] using h5_mem
        rcases h5_in with h | h
        · exact h.symm
        · have := (List.pairwise_cons.mp (hps ▸ hpw)).1 5 h
          omega
      subst hp0_eq5
      have hrest_ge11 : ∀ p ∈ rest, 11 ≤ p := by
        intro p hp
        have hgt5 : 5 < p := (List.pairwise_cons.mp (hps ▸ hpw)).1 p hp
        have hne7 : p ≠ 7 := fun h => h7not (by rw [hps]; simp [h ▸ hp])
        have hpp := hpr p (by rw [hps]; simp [hp])
        by_contra hlt11
        interval_cases p <;> first | exact hne7 rfl | exact absurd hpp (by decide)
      have hrest_len : rest.length = 9 := by simp [hps] at hlen10; omega
      have hf2 := forall2_ge_of_chainOk primes9_ge11_chainOk
        (List.pairwise_cons.mp (hps ▸ hpw)).2
        (fun x hx => hpr x (by rw [hps]; simp [hx]))
        (by simp [primes9_ge11, hrest_len])
        (fun q p hq hp => by simp [primes9_ge11] at hq; subst hq; exact hrest_ge11 p (List.mem_of_head? hp))
      have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => primes9_ge11_ge_two x (List.mem_of_mem_take hx))
      rw [hrest_len] at hpp
      have htake : primes9_ge11.take 9 = primes9_ge11 := by decide
      rw [htake] at hpp
      have hnum_lt : 5 * primes9_ge11.prod ≤ 2 * 4 * (primes9_ge11.map (· - 1)).prod := by decide
      have hden_pos : 0 < (primes9_ge11.map (· - 1)).prod := by decide
      rw [hps] at hprod_lt
      simp only [List.map_cons, List.prod_cons] at hprod_lt
      have hmul_lt : 2 * (4 * (rest.map (· - 1)).prod) * (primes9_ge11.map (· - 1)).prod <
          5 * rest.prod * (primes9_ge11.map (· - 1)).prod :=
        Nat.mul_lt_mul_of_pos_right hprod_lt hden_pos
      have hmul_le : 5 * rest.prod * (primes9_ge11.map (· - 1)).prod ≤
          2 * (4 * (rest.map (· - 1)).prod) * (primes9_ge11.map (· - 1)).prod := by
        calc 5 * rest.prod * (primes9_ge11.map (· - 1)).prod
            = 5 * (rest.prod * (primes9_ge11.map (· - 1)).prod) := by ring
          _ ≤ 5 * ((rest.map (· - 1)).prod * primes9_ge11.prod) := Nat.mul_le_mul_left 5 hpp
          _ = (rest.map (· - 1)).prod * (5 * primes9_ge11.prod) := by ring
          _ ≤ (rest.map (· - 1)).prod * (2 * 4 * (primes9_ge11.map (· - 1)).prod) :=
              Nat.mul_le_mul_left _ hnum_lt
          _ = 2 * (4 * (rest.map (· - 1)).prod) * (primes9_ge11.map (· - 1)).prod := by ring
      omega
  have h11_mem : 11 ∈ ps :=
    (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h11, hn0⟩)
  have h5_dvd : 5 ∣ n := Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp h5_mem)
  have h7_dvd : 7 ∣ n := Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp h7_mem)
  -- ps starts with 5 :: 7 :: 11 :: rest
  rcases ps_eq : ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [ps_eq] at hlen10
  · simp [ps_eq] at hlen10
  · simp [ps_eq] at hlen10
  · have ha : a = 5 := by
      have ha5 := hge5 a (by rw [ps_eq]; simp)
      have h5in : 5 = a ∨ 5 = b ∨ 5 = c ∨ 5 ∈ rest := by simpa [ps_eq] using h5_mem
      have hpw' := ps_eq ▸ hpw
      rcases h5in with h | h | h | h
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw').1 b (by simp); omega
      · have := (List.pairwise_cons.mp hpw').1 c (by simp); omega
      · have := (List.pairwise_cons.mp hpw').1 5 (by simp [h]); omega
    subst ha
    have hb : b = 7 := by
      have hpw' := ps_eq ▸ hpw
      have hab : 5 < b := (List.pairwise_cons.mp hpw').1 b (by simp)
      have hbp := hpr b (by rw [ps_eq]; simp)
      have hb7 : 7 ≤ b := by
        by_contra hlt7; interval_cases b; exact absurd hbp (by decide)
      have h7in : 7 = 5 ∨ 7 = b ∨ 7 = c ∨ 7 ∈ rest := by simpa [ps_eq] using h7_mem
      have hpw2 := (List.pairwise_cons.mp hpw').2
      rcases h7in with h | h | h | h
      · omega
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw2).1 c (by simp); omega
      · have := (List.pairwise_cons.mp hpw2).1 7 (by simp [h]); omega
    subst hb
    have hc : c = 11 := by
      have hpw' := ps_eq ▸ hpw
      have hpw2 := (List.pairwise_cons.mp hpw').2
      have hbc : 7 < c := (List.pairwise_cons.mp hpw2).1 c (by simp)
      have hcp := hpr c (by rw [ps_eq]; simp)
      have hc11 : 11 ≤ c := by
        by_contra hlt11; interval_cases c <;> exact absurd hcp (by decide)
      have h11in : 11 = 5 ∨ 11 = 7 ∨ 11 = c ∨ 11 ∈ rest := by simpa [ps_eq] using h11_mem
      have hpw3 := (List.pairwise_cons.mp hpw2).2
      rcases h11in with h | h | h | h
      · omega
      · omega
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw3).1 11 (by simp [h]); omega
    subst hc
    have hrest_len : rest.length = 7 := by simp [ps_eq] at hlen10; omega
    have hpw' := ps_eq ▸ hpw
    have hpw_rest : rest.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).2).2
    have hpr_rest : ∀ p ∈ rest, p.Prime := fun p hp => hpr p (by rw [ps_eq]; simp [hp])
    have hrest_ge13 : ∀ p ∈ rest, 13 ≤ p := by
      intro p hp
      have hgt11 : 11 < p := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).2).1 p hp
      have hpp := hpr_rest p hp
      by_contra hlt13
      interval_cases p
      exact absurd hpp (by decide)
    have hineq : (2 * 4 * 6 * 10) * (rest.map (· - 1)).prod < (5 * 7 * 11) * rest.prod := by
      rw [ps_eq] at hprod_lt
      simp only [List.map_cons, List.prod_cons] at hprod_lt
      linarith
    obtain ⟨P6, hP6mem, hP6eq⟩ :=
      enumPrefixes6_sound validPrefixes6_eq primes15_chainOk primes15_ge_two
        (by omega) hpw_rest hpr_rest
        (fun q p hq hp => by simp [primes15] at hq; subst hq; exact hrest_ge13 p (List.mem_of_head? hp))
        hineq
    have hps_eq_app : ([11, 7, 5] : List ℕ).reverse ++ rest = ps := by
      rw [ps_eq]; rfl
    rw [hps_eq_app] at hP6eq
    have hlen_take : ([11, 7, 5] : List ℕ).length + 3 = 6 := by rfl
    rw [hlen_take] at hP6eq
    have hdrop_len : (ps.drop 6).length = 4 := by simp [hlen10]
    rcases hd_eq : ps.drop 6 with _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨q, extra⟩⟩⟩⟩
    · simp [hd_eq] at hdrop_len
    · simp [hd_eq] at hdrop_len
    · simp [hd_eq] at hdrop_len
    · simp [hd_eq] at hdrop_len
    · have hextra : extra = [] := by
        rw [hd_eq] at hdrop_len
        simp only [List.length_cons] at hdrop_len
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hextra
      have hsplit : ps = P6 ++ [p6, p7, p8, q] := by
        rw [← List.take_append_drop 6 ps, hP6eq, hd_eq]
      exact ⟨P6, p6, p7, p8, q, hP6mem, by rwa [← ps_eq], by rwa [← ps_eq], by rwa [← ps_eq], h5_dvd, h7_dvd⟩


def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

lemma cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && tightlySorted (b :: rest)

lemma tightlySorted_pairwise : ∀ {ds : List ℕ}, tightlySorted ds = true → ds.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := tightlySorted_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

def ratioFiveOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b ≤ 5 * a) && ratioFiveOk (b :: rest)

lemma ratioFive_window_mul : ∀ {ds : List ℕ} {a last M r' : ℕ},
    ratioFiveOk ds = true →
    ds.head? = some a →
    ds.getLast? = some last →
    a * r' ≤ M → M ≤ last * r' →
    ∃ d ∈ ds, M ≤ d * r' ∧ d * r' ≤ 5 * M := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ hh; simp at hh
  | cons x xs ih =>
    intro a last M r' hr hh hl hlo hhi
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases xs with
    | nil =>
      simp at hl
      subst hl
      exact ⟨x, by simp, by omega, by omega⟩
    | cons y ys =>
      simp only [ratioFiveOk, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases hMy : M ≤ y * r'
      · refine ⟨y, by simp, hMy, ?_⟩
        calc y * r' ≤ (5 * x) * r' := Nat.mul_le_mul_right r' hr.1
          _ = 5 * (x * r') := by ring
          _ ≤ 5 * M := Nat.mul_le_mul_left 5 hlo
      · have hyM : y * r' ≤ M := by omega
        have hl' : (y :: ys).getLast? = some last := by simpa using hl
        obtain ⟨d, hd, h1, h2⟩ := ih hr.2 rfl hl' hyM hhi
        exact ⟨d, by simp [hd], h1, h2⟩

def mergeSortedAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeSortedAux fuel xs (y :: ys)
    else y :: mergeSortedAux fuel (x :: xs) ys

def mergeSorted (xs ys : List ℕ) : List ℕ :=
  mergeSortedAux (xs.length + ys.length) xs ys

def sqfDivs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := sqfDivs ps
    mergeSorted ds (ds.map (· * p))

def gap4Ok (H : List ℕ) (C : ℕ) : Bool :=
  (List.range (C + 1)).all (fun d => decide (d ≤ 4 + (H.filter (fun x => decide (x < d))).sum))

def smallCovOk (H : List ℕ) (C : ℕ) (bad : List ℕ) : Bool :=
  let bits := subsetBits H
  (List.range C).all (fun E => E % 4 != 2 || bad.contains E || bits.testBit E)

def checkCore (ps : List ℕ) (C : ℕ) (bad : List ℕ) : Bool :=
  let u := ps.prod
  let L := sqfDivs ps
  let P := L.dropLast
  let H := P.take 10
  let T := P.drop 10
  tightlySorted L &&
  decide (L.length = 2 ^ ps.length) &&
  L.all (fun d => decide (u % d = 0)) &&
  decide (L.head? = some 1) &&
  decide (L.getLast? = some u) &&
  ratioFiveOk L &&
  decide (2 * C ≤ H.sum) &&
  bitIntervalOk H C (H.sum - C) &&
  growIntervalOk C (H.sum - C) T &&
  decide (3 * u ≤ 5 * P.sum) &&
  gap4Ok H C &&
  smallCovOk H C bad

structure CoreCert (u C : ℕ) (bad : List ℕ) : Prop where
  u_ge : 1616615 ≤ u
  C_le : C ≤ 58
  s_ge : 3 * u ≤ 5 * (∑ d ∈ u.properDivisors, d)
  covered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)
  gap4_small : ∀ d ≤ C, d ≤ 4 + ∑ x ∈ u.properDivisors.filter (· < d), x
  small_cov : ∀ E < C, E % 4 = 2 → E ∉ bad → ∃ t ⊆ u.properDivisors, ∑ d ∈ t, d = E
  window : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M

lemma coprime_list_prod_right {p : ℕ} : ∀ {ps : List ℕ},
    (∀ q ∈ ps, Nat.Coprime p q) → Nat.Coprime p ps.prod
  | [], _ => Nat.coprime_one_right p
  | q :: qs, h => by
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (coprime_list_prod_right (fun r hr => h r (by simp [hr])))

lemma card_divisors_sqf : ∀ {ps : List ℕ},
    ps.Pairwise (· ≠ ·) → (∀ p ∈ ps, p.Prime) → ps.prod.divisors.card = 2 ^ ps.length
  | [], _, _ => by simp
  | p :: ps, hpw, hpr => by
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod := by
      apply coprime_list_prod_right
      intro q hq
      have hq' := hpr q (by simp [hq])
      have hne := (List.pairwise_cons.mp hpw).1 q hq
      exact (Nat.coprime_primes hp hq').mpr hne
    rw [List.prod_cons, List.length_cons, pow_succ', hcop.card_divisors_mul,
      Nat.Prime.divisors hp, Finset.card_pair hp.ne_one.symm,
      card_divisors_sqf (List.pairwise_cons.mp hpw).2 (fun q hq => hpr q (by simp [hq]))]

lemma list_sum_eq_toFinset_sum : ∀ {L : List ℕ}, L.Nodup → L.sum = ∑ d ∈ L.toFinset, d
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']

lemma coreCert_of_check {ps : List ℕ} {C : ℕ} {bad : List ℕ}
    (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ ps, p.Prime)
    (hu_ge : 1616615 ≤ ps.prod) (hC_le : C ≤ 58)
    (hchk : checkCore ps C bad = true) : CoreCert ps.prod C bad := by
  set u := ps.prod
  set L := sqfDivs ps
  set P := L.dropLast
  set H := P.take 10
  set T := P.drop 10
  simp only [checkCore, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsort, hlen⟩, hdiv⟩, hhead⟩, hlast⟩, hrat⟩, h2C⟩, hbit⟩, hgrow⟩, hsge⟩, hgap4⟩, hscov⟩
  change tightlySorted L = true at hsort
  change L.length = 2 ^ ps.length at hlen
  change L.all (fun d => decide (u % d = 0)) = true at hdiv
  change L.head? = some 1 at hhead
  change L.getLast? = some u at hlast
  change ratioFiveOk L = true at hrat
  change 2 * C ≤ H.sum at h2C
  change bitIntervalOk H C (H.sum - C) = true at hbit
  change growIntervalOk C (H.sum - C) T = true at hgrow
  change 3 * u ≤ 5 * P.sum at hsge
  change gap4Ok H C = true at hgap4
  change smallCovOk H C bad = true at hscov
  have hu_pos : 0 < u := by omega
  have hu0 : u ≠ 0 := by omega
  have hnd : L.Nodup := tightlySorted_nodup hsort
  have hLsub : L.toFinset ⊆ u.divisors := by
    intro d hd
    have hdL : d ∈ L := List.mem_toFinset.mp hd
    have hdvd : u % d = 0 := by simpa using (List.all_eq_true.mp hdiv) d hdL
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdvd, by omega⟩
  have hcard_eq : u.divisors.card = L.toFinset.card := by
    rw [card_divisors_sqf hpw hpr, List.toFinset_card_of_nodup hnd, hlen]
  have hLeq : L.toFinset = u.divisors :=
    Finset.eq_of_subset_of_card_le hLsub hcard_eq.le
  have hLne : L ≠ [] := by
    intro he
    rw [he] at hhead
    simp at hhead
  have hLsplit : L = P ++ [u] := by
    have h1 := List.dropLast_append_getLast hLne
    have h2 : L.getLast hLne = u := by
      have := List.getLast?_eq_getLast_of_ne_nil hLne
      rw [hlast] at this
      exact (Option.some.inj this).symm
    rw [← h2]
    exact h1.symm
  have hPnd : P.Nodup := by
    have hnd' := hnd
    rw [hLsplit] at hnd'
    exact (List.nodup_append.mp hnd').1
  have hu_not_P : u ∉ P := by
    have hnd' := hnd
    rw [hLsplit] at hnd'
    intro hmem
    exact (List.nodup_append.mp hnd').2.2 u hmem u (by simp) rfl
  have hPeq : P.toFinset = u.properDivisors := by
    have h1 : u.properDivisors = u.divisors.erase u := by
      ext d
      simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, hlt⟩; exact ⟨Nat.ne_of_lt hlt, hd, hu0⟩
      · rintro ⟨hne, hd, _⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hu_pos hd) hne⟩
    rw [h1, ← hLeq, hLsplit]
    ext d
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
    constructor
    · intro hd; exact ⟨fun h => hu_not_P (h ▸ hd), Or.inl hd⟩
    · rintro ⟨hne, hd | rfl⟩
      · exact hd
      · exact absurd rfl hne
  have hPsum : ∑ d ∈ u.properDivisors, d = P.sum := by
    rw [← hPeq, list_sum_eq_toFinset_sum hPnd]
  have hHT : H ++ T = P := List.take_append_drop 10 P
  have hHnd : H.Nodup := by
    rw [← hHT] at hPnd
    exact (List.nodup_append.mp hPnd).1
  have hHsub : H.toFinset ⊆ u.properDivisors := by
    rw [← hPeq, ← hHT]
    intro x hx
    simp only [List.mem_toFinset, List.mem_append] at hx ⊢
    exact Or.inl hx
  have hcovH : Covered H.toFinset C (H.sum - C) := cover_of_bitIntervalOk hHnd hbit
  have hcovP : Covered (H ++ T).toFinset C (H.sum - C + T.sum) :=
    cover_of_growIntervalOk (hHT.symm ▸ hPnd) hcovH hgrow
  have hsumHT : H.sum + T.sum = P.sum := by
    rw [← List.sum_append, hHT]
  have hcov_final : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hPsum, ← hPeq]
    rw [hHT] at hcovP
    rwa [show H.sum - C + T.sum = P.sum - C by omega] at hcovP
  refine ⟨hu_ge, hC_le, by rw [hPsum]; exact hsge, hcov_final, ?_, ?_, ?_⟩
  · intro d hdC
    have hdmem : d ∈ List.range (C + 1) := List.mem_range.mpr (by omega)
    have hdg : d ≤ 4 + (H.filter (fun x => decide (x < d))).sum := by
      simpa [gap4Ok] using (List.all_eq_true.mp hgap4) d hdmem
    have hfnd : (H.filter (fun x => decide (x < d))).Nodup := hHnd.filter _
    have hfsum : (H.filter (fun x => decide (x < d))).sum =
        ∑ x ∈ (H.filter (fun x => decide (x < d))).toFinset, x :=
      list_sum_eq_toFinset_sum hfnd
    have hfsub : (H.filter (fun x => decide (x < d))).toFinset ⊆ u.properDivisors.filter (· < d) := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      exact Finset.mem_filter.mpr ⟨hHsub (List.mem_toFinset.mpr hx.1), hx.2⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfsub
    omega
  · intro E hEC hE4 hEnbad
    have hEmem : E ∈ List.range C := List.mem_range.mpr hEC
    have hsc := (List.all_eq_true.mp hscov) E hEmem
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at hsc
    rcases hsc with (h1 | h2) | h3
    · exact absurd hE4 h1
    · exact absurd h2 hEnbad
    · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hHnd h3
      exact ⟨t, ht.trans hHsub, hsum⟩
  · intro M r' _ hM1 hMu
    obtain ⟨d, hdL, h1, h2⟩ := ratioFive_window_mul hrat hhead hlast (by simpa using hM1) hMu
    have hdvd : d ∣ u := Nat.dvd_of_mem_divisors (hLeq ▸ List.mem_toFinset.mpr hdL)
    exact ⟨d, hdvd, h1, h2⟩



def coreSpecs : List (List ℕ × ℕ × List ℕ) := [
  ([5, 7, 11, 13, 17, 19], 16, [2, 10]),
  ([5, 7, 11, 13, 17, 23], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 17, 29], 45, [2, 10]),
  ([5, 7, 11, 13, 17, 31], 28, [2, 10]),
  ([5, 7, 11, 13, 17, 37], 40, [2, 10]),
  ([5, 7, 11, 13, 17, 41], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 17, 43], 46, [2, 10]),
  ([5, 7, 11, 13, 17, 47], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 17, 53], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 19, 23], 58, [2, 10, 22]),
  ([5, 7, 11, 13, 19, 29], 58, [2, 10, 22]),
  ([5, 7, 11, 13, 19, 31], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 37], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 41], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 43], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 47], 58, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 23, 29], 39, [2, 10, 22, 38]),
  ([5, 7, 11, 13, 23, 31], 34, [2, 10, 22]),
  ([5, 7, 11, 13, 23, 37], 34, [2, 10, 22]),
  ([5, 7, 11, 13, 23, 41], 51, [2, 10, 22, 38, 50]),
  ([5, 7, 11, 13, 23, 43], 46, [2, 10, 22, 38]),
  ([5, 7, 11, 13, 29, 31], 34, [2, 10, 22]),
  ([5, 7, 11, 13, 29, 37], 40, [2, 10, 22]),
  ([5, 7, 11, 13, 29, 41], 45, [2, 10, 22, 38]),
  ([5, 7, 11, 13, 31, 37], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 17, 19, 23], 22, [2, 10, 14]),
  ([5, 7, 11, 17, 19, 29], 51, [2, 10, 14, 50]),
  ([5, 7, 11, 17, 19, 31], 46, [2, 10, 14]),
  ([5, 7, 11, 17, 19, 37], 40, [2, 10, 14]),
  ([5, 7, 11, 17, 19, 41], 51, [2, 10, 14, 50]),
  ([5, 7, 11, 17, 23, 29], 51, [2, 10, 14, 26, 38, 50]),
  ([5, 7, 11, 17, 23, 31], 28, [2, 10, 14, 26]),
  ([5, 7, 11, 17, 23, 37], 33, [2, 10, 14, 26]),
  ([5, 7, 11, 17, 29, 31], 28, [2, 10, 14, 26]),
  ([5, 7, 11, 19, 23, 29], 45, [2, 10, 14, 22]),
  ([5, 7, 11, 19, 23, 31], 46, [2, 10, 14, 22])
]

def coreSpecMetaOk (s : List ℕ × ℕ × List ℕ) : Bool :=
  decide (1616615 ≤ s.1.prod) &&
  decide (s.2.1 ≤ 58) &&
  s.1.all (fun p => decide (5 ≤ p && p ≤ 53)) &&
  s.2.2.all (fun E => [2, 10, 14, 22, 26, 34, 38, 50].contains E) &&
  checkCore s.1 s.2.1 s.2.2

theorem coreSpecs_allOk : coreSpecs.all coreSpecMetaOk = true := by decide

theorem validPrefixes6_in_coreSpecs :
    validPrefixes6.all (fun P6 => coreSpecs.any (fun s => s.1 == P6)) = true := by decide


def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma gapUpTo_four {u a C : ℕ} (hu : 1616615 ≤ u) (hC : C ≤ 58)
    (hua : u ∣ a) (ha_pos : 0 < a) (hodd : Odd a) (h3 : ¬ 3 ∣ a)
    (hgap_u : ∀ d ≤ C, d ≤ 4 + ∑ x ∈ u.properDivisors.filter (· < d), x)
    (hs : 3 * a ≤ 5 * (∑ d ∈ a.properDivisors, d))
    (hcov : Covered a.properDivisors C ((∑ d ∈ a.properDivisors, d) - C)) :
    GapUpTo a 4 := by
  intro d hd
  set s := ∑ x ∈ a.properDivisors, x
  have ha_ge : 1616615 ≤ a := le_trans hu (Nat.le_of_dvd ha_pos hua)
  have hda : d ∣ a := (Nat.mem_properDivisors.mp hd).1
  have hd_le_div5 : 5 * d ≤ a := by
    obtain ⟨k, hk⟩ := hda
    have hk_gt1 : 1 < k := by
      by_contra hk1
      have : k = 0 ∨ k = 1 := by omega
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      rcases this with rfl | rfl <;> simp at hk <;> omega
    have hk2 : ¬ 2 ∣ k := fun h2 => (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (hk ▸ dvd_mul_of_dvd_right h2 d))
    have hk3 : ¬ 3 ∣ k := fun h3k => h3 (hk ▸ dvd_mul_of_dvd_right h3k d)
    have hk5 : 5 ≤ k := by
      by_contra hlt5
      interval_cases k <;> simp_all
    calc 5 * d ≤ k * d := Nat.mul_le_mul_right d hk5
      _ = a := by rw [mul_comm, ← hk]
  by_cases hdC : C < d
  · have hlo : C ≤ d - 1 := by omega
    have hhi : d - 1 ≤ s - C := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (d - 1) hlo hhi
    have htsub : t ⊆ a.properDivisors.filter (· < d) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨ht hx, ?_⟩
      have hxle : x ≤ ∑ y ∈ t, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) htsub
    omega
  · have hu_sub : u.properDivisors ⊆ a.properDivisors := by
      intro x hx
      obtain ⟨hxu, hxlt⟩ := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨hxu.trans hua, lt_of_lt_of_le hxlt (Nat.le_of_dvd ha_pos hua)⟩
    have hsub : u.properDivisors.filter (· < d) ⊆ a.properDivisors.filter (· < d) :=
      Finset.filter_subset_filter _ hu_sub
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have hgu := hgap_u d (by omega)
    omega

lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x := by
        have := Finset.add_sum_erase E (fun x : ℕ => x) hdE
        change d + ∑ x ∈ E', x = ∑ x ∈ E, x at this
        omega
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins

lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ D, x) + 1 at hbound1
    change q * w ≤ q * G + q * ∑ x ∈ D.filter (· < w), x at hgw
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    change n + 2 * C ≤ (q + 1) * (∑ x ∈ D, x) + 1 at hbound2
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hx | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · subst x; exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with hx | hxlt
        · exact Or.inl hx
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle

theorem cover_mul_smooth {u m C : ℕ} {bad : List ℕ} (hc : CoreCert u C bad)
    (hu_odd : Odd u) (hu3 : ¬ 3 ∣ u) (hu_sqf : Squarefree u)
    (hm : 0 < m) (hprimes : ∀ q, q.Prime → q ∣ m → 5 ≤ q ∧ q ≤ 53) :
    3 * (u * m) ≤ 5 * (∑ d ∈ (u * m).properDivisors, d) ∧
    Covered (u * m).properDivisors C ((∑ d ∈ (u * m).properDivisors, d) - C) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simpa using ⟨hc.s_ge, hc.covered⟩
    · set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqm : q ∣ m := Nat.minFac_dvd m
      set k := m / q
      have hqk_eq : q * k = m := Nat.mul_div_cancel' hqm
      have hk : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hqk_eq
        exact hm.ne' hqk_eq.symm
      have hk_lt : k < m := by
        have := hq.one_lt
        rw [← hqk_eq]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right this hk
      have ⟨hq5, hq53⟩ := hprimes q hq hqm
      have hprimes_k : ∀ p, p.Prime → p ∣ k → 5 ≤ p ∧ p ≤ 53 :=
        fun p hp hpk => hprimes p hp (hqk_eq ▸ dvd_mul_of_dvd_right hpk q)
      obtain ⟨hs_a, hcov_a⟩ := ih k hk_lt hk hprimes_k
      set a := u * k
      have ha_pos : 0 < a := Nat.mul_pos (by have := hc.u_ge; omega) hk
      have ha_ge : 1616615 ≤ a := le_trans hc.u_ge (Nat.le_mul_of_pos_right u hk)
      have ha_odd : Odd a := by
        refine hu_odd.mul ?_
        rw [Nat.odd_iff]
        by_contra h2
        have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
        have := (hprimes_k 2 Nat.prime_two h2k).1
        omega
      have ha3 : ¬ 3 ∣ a := by
        intro h3a
        rcases Nat.prime_three.dvd_mul.mp h3a with h | h
        · exact hu3 h
        · have := (hprimes_k 3 Nat.prime_three h).1; omega
      have hgap : GapUpTo a 4 :=
        gapUpTo_four hc.u_ge hc.C_le (dvd_mul_right u k) ha_pos ha_odd ha3 hc.gap4_small hs_a hcov_a
      have haq_eq : u * m = a * q := by rw [← hqk_eq]; ring
      rw [haq_eq]
      have hs_aq : 3 * (a * q) ≤ 5 * ∑ d ∈ (a * q).properDivisors, d := by
        have hge := properDivisors_sum_mul_prime_ge (a := a) hq
        calc 3 * (a * q) = q * (3 * a) := by ring
          _ ≤ q * (5 * ∑ d ∈ a.properDivisors, d) := Nat.mul_le_mul_left q hs_a
          _ = 5 * (q * ∑ d ∈ a.properDivisors, d) := by ring
          _ ≤ 5 * ∑ d ∈ (a * q).properDivisors, d := Nat.mul_le_mul_left 5 hge
      refine ⟨hs_aq, ?_⟩
      by_cases hqa : q ∣ a
      · apply cover_raise_existing_prime ha_pos hq hqa hgap hcov_a
        have hu_dvd_a : u ∣ a := dvd_mul_right u k
        have hord_dvd : ordCompl[q] u ∣ ordCompl[q] a :=
          Nat.ordCompl_dvd_ordCompl_of_dvd hu_dvd_a q
        have hord_pos : 0 < ordCompl[q] a :=
          Nat.pos_of_ne_zero (Nat.ordCompl_pos q ha_pos.ne').ne'
        have hself_le : ordCompl[q] a ≤ ∑ d ∈ (ordCompl[q] a).divisors, d :=
          Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors_self _ hord_pos.ne')
        have hord_u_ge : 1616615 ≤ q * ordCompl[q] u := by
          have hval : u.factorization q ≤ 1 := by
            by_contra hgt
            have hsq : q * q ∣ u := by
              rw [← sq]
              exact (Nat.Prime.pow_dvd_iff_le_factorization hq (by have := hc.u_ge; omega)).mpr (by omega)
            exact hq.ne_one (Nat.isUnit_iff.mp (hu_sqf q hsq))
          have hproj : u = q ^ u.factorization q * ordCompl[q] u :=
            (Nat.ordProj_mul_ordCompl_eq_self u q).symm
          have hle_q : q ^ u.factorization q ≤ q := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hval with h0 | h1
            · rw [h0, pow_zero]; omega
            · rw [h1, pow_one]
          have := hc.u_ge
          calc 1616615 ≤ u := this
            _ = q ^ u.factorization q * ordCompl[q] u := hproj
            _ ≤ q * ordCompl[q] u := Nat.mul_le_mul_right _ hle_q
        have hord_le : ordCompl[q] u ≤ ordCompl[q] a := Nat.le_of_dvd hord_pos hord_dvd
        have hC := hc.C_le
        nlinarith
      · apply cover_mul_fresh_prime ha_pos hq hqa hgap hcov_a
        · have hC := hc.C_le; omega
        · have hC := hc.C_le; nlinarith



theorem cover_mul_prime_pow {u v p e C : ℕ} {bad : List ℕ}
    (hc : CoreCert u C bad) (huv : u ∣ v)
    (hv_odd : Odd v) (hv3 : ¬ 3 ∣ v)
    (hp : p.Prime) (hpv : ¬ p ∣ v) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hp_bound : 20 * p + 10 * C ≤ 3 * v)
    (hs_v : 3 * v ≤ 5 * (∑ d ∈ v.properDivisors, d))
    (hcov_v : Covered v.properDivisors C ((∑ d ∈ v.properDivisors, d) - C)) :
    3 * (v * p ^ e) ≤ 5 * (∑ d ∈ (v * p ^ e).properDivisors, d) ∧
    Covered (v * p ^ e).properDivisors C ((∑ d ∈ (v * p ^ e).properDivisors, d) - C) := by
  have hp_odd : Odd p := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have hp3 : ¬ 3 ∣ p := fun h3p => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega
  have hv_ge : 1616615 ≤ v := le_trans hc.u_ge (Nat.le_of_dvd (by omega) huv)
  have hbase : 3 * (v * p) ≤ 5 * (∑ d ∈ (v * p).properDivisors, d) ∧
      Covered (v * p).properDivisors C ((∑ d ∈ (v * p).properDivisors, d) - C) := by
    have hv_pos : 0 < v := by omega
    have hgap : GapUpTo v 4 :=
      gapUpTo_four hc.u_ge hc.C_le huv hv_pos hv_odd hv3 hc.gap4_small hs_v hcov_v
    have hs_vp : 3 * (v * p) ≤ 5 * ∑ d ∈ (v * p).properDivisors, d := by
      have hge := properDivisors_sum_mul_prime_ge (a := v) hp
      calc 3 * (v * p) = p * (3 * v) := by ring
        _ ≤ p * (5 * ∑ d ∈ v.properDivisors, d) := Nat.mul_le_mul_left p hs_v
        _ = 5 * (p * ∑ d ∈ v.properDivisors, d) := by ring
        _ ≤ 5 * ∑ d ∈ (v * p).properDivisors, d := Nat.mul_le_mul_left 5 hge
    refine ⟨hs_vp, cover_mul_fresh_prime hv_pos hp hpv hgap hcov_v ?_ ?_⟩
    · have := hc.C_le; omega
    · have := hc.C_le; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  clear he
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    obtain ⟨hs_k, hcov_k⟩ := ih
    set a := v * p ^ (k + 1)
    have ha_pos : 0 < a := Nat.mul_pos (by omega) (pow_pos hp.pos _)
    have ha_odd : Odd a := hv_odd.mul (hp_odd.pow)
    have ha3 : ¬ 3 ∣ a := by
      intro h3a
      rcases Nat.prime_three.dvd_mul.mp h3a with h | h
      · exact hv3 h
      · exact hp3 (Nat.prime_three.dvd_of_dvd_pow h)
    have hgap : GapUpTo a 4 :=
      gapUpTo_four hc.u_ge hc.C_le (huv.trans (dvd_mul_right v _)) ha_pos ha_odd ha3 hc.gap4_small hs_k hcov_k
    have hpa : p ∣ a := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) v
    have ha_next : v * p ^ (k + 1 + 1) = a * p := by
      dsimp only [a]; rw [pow_succ]; ring
    rw [ha_next]
    have hs_ap : 3 * (a * p) ≤ 5 * ∑ d ∈ (a * p).properDivisors, d := by
      have hge := properDivisors_sum_mul_prime_ge (a := a) hp
      calc 3 * (a * p) = p * (3 * a) := by ring
        _ ≤ p * (5 * ∑ d ∈ a.properDivisors, d) := Nat.mul_le_mul_left p hs_k
        _ = 5 * (p * ∑ d ∈ a.properDivisors, d) := by ring
        _ ≤ 5 * ∑ d ∈ (a * p).properDivisors, d := Nat.mul_le_mul_left 5 hge
    refine ⟨hs_ap, cover_raise_existing_prime ha_pos hp hpa hgap hcov_k ?_⟩
    have hv_dvd_ord : v ∣ ordCompl[p] a := by
      have h1 : v ∣ a := dvd_mul_right v _
      have hcop : Nat.Coprime v (p ^ a.factorization p) :=
        ((hp.coprime_iff_not_dvd.mpr hpv).symm).pow_right _
      rw [← Nat.ordProj_mul_ordCompl_eq_self a p] at h1
      exact hcop.dvd_of_dvd_mul_left h1
    have hord_pos : 0 < ordCompl[p] a :=
      Nat.pos_of_ne_zero (Nat.ordCompl_pos p ha_pos.ne').ne'
    have hself_le : ordCompl[p] a ≤ ∑ d ∈ (ordCompl[p] a).divisors, d :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self _ hord_pos.ne')
    have hv_le_ord : v ≤ ordCompl[p] a := Nat.le_of_dvd hord_pos hv_dvd_ord
    have := hc.C_le
    omega


lemma smooth_prefix_divisor {r M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (hprimes : ∀ p, p.Prime → p ∣ r → p ≤ 963020) :
    ∃ r', r' ∣ r ∧ r' ≤ M ∧ (r' = r ∨ M < 963020 * r') := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨1, dvd_refl 1, hM, Or.inl rfl⟩
    · set p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpr : p ∣ r := Nat.minFac_dvd r
      set k := r / p
      have hpk : p * k = r := Nat.mul_div_cancel' hpr
      have hk : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hpk
        exact hr.ne' hpk.symm
      have hk_lt : k < r := by
        rw [← hpk]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      have hp963020 : p ≤ 963020 := hprimes p hp hpr
      obtain ⟨r', hr'k, hr'le, hor⟩ :=
        ih k hk_lt hk (fun q hq hqk => hprimes q hq (hpk ▸ dvd_mul_of_dvd_right hqk p))
      rcases hor with rfl | hgt
      · by_cases hfit : r ≤ M
        · exact ⟨r, dvd_refl r, hfit, Or.inl rfl⟩
        · refine ⟨k, hpk ▸ dvd_mul_left k p, hr'le, Or.inr ?_⟩
          calc M < r := by omega
            _ = p * k := hpk.symm
            _ ≤ 963020 * k := Nat.mul_le_mul_right k hp963020
      · exact ⟨r', hpk ▸ dvd_mul_of_dvd_right hr'k p, hr'le, Or.inr hgt⟩

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

theorem pseudoperfect_of_excess_ge_C {n w u r q e C : ℕ}
    (hn_eq : n = w * q ^ e) (hw_eq : w = u * r)
    (hq : q.Prime) (hqw : ¬ q ∣ w) (hq37 : 37 ≤ q) (he : 1 ≤ e)
    (hu : 1616615 ≤ u) (hr : 0 < r) (hC : C ≤ 58)
    (hwin_mul : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M)
    (hprimes_r : ∀ p, p.Prime → p ∣ r → p ≤ 963020)
    (h2sig : 2 ∣ ∑ d ∈ w.divisors, d)
    (hs_ge : 3 * w ≤ 5 * (∑ d ∈ w.properDivisors, d))
    (hcov : Covered w.properDivisors C ((∑ d ∈ w.properDivisors, d) - C))
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_ge : C ≤ ∑ d ∈ n.divisors, d - 2 * n) :
    n.Pseudoperfect := by
  have hw_pos : 0 < w := by rw [hw_eq]; exact Nat.mul_pos (by omega) hr
  have hw_ge : 1616615 ≤ w := by rw [hw_eq]; exact le_trans hu (Nat.le_mul_of_pos_right u hr)
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hw_pos hqe_pos
  have hw_lt_n : w < n := by
    rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqe_gt1 hw_pos
  have hw_dvd_n : w ∣ n := hn_eq ▸ dvd_mul_right w (q ^ e)
  have hw_pdiv : w ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hw_dvd_n, hw_lt_n⟩
  have hw_sub : w.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hd1.trans hw_dvd_n, hd2.trans hw_lt_n⟩
  set s := ∑ d ∈ w.properDivisors, d
  set sw := ∑ d ∈ w.divisors, d
  have hsw_eq : sw = s + w := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hw_def : sw < 2 * w := by
    have hd := hprim w hw_pdiv
    unfold Nat.Deficient at hd
    omega
  set D := 2 * w - sw
  have hD_even : 2 ∣ D := by
    obtain ⟨k, hk⟩ := h2sig
    exact ⟨w - k, by omega⟩
  have hD_ge2 : 2 ≤ D := by
    obtain ⟨k, hk⟩ := hD_even
    omega
  set m := w * q ^ (e - 1)
  have hm_mul : m * q = n := by
    rw [hn_eq]
    have : q ^ (e - 1) * q = q ^ e := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    calc w * q ^ (e - 1) * q = w * (q ^ (e - 1) * q) := by ring
      _ = w * q ^ e := by rw [this]
  have hm_pdiv : m ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q, hm_mul.symm⟩, ?_⟩
    have hm_pos : 0 < m := Nat.mul_pos hw_pos (pow_pos hq.pos _)
    rw [← hm_mul]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm_pos
  have hcop_wq : Nat.Coprime w (q ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hcop_wqe1 : Nat.Coprime w (q ^ (e - 1)) :=
    ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right (e - 1)
  have hsig_n : ∑ d ∈ n.divisors, d = sw * sigma 1 (q ^ e) := by
    dsimp only [sw]
    rw [← sigma_one_apply, ← sigma_one_apply, hn_eq,
      isMultiplicative_sigma.map_mul_of_coprime hcop_wq]
  have hsig_m : ∑ d ∈ m.divisors, d = sw * sigma 1 (q ^ (e - 1)) := by
    dsimp only [sw]
    rw [← sigma_one_apply, ← sigma_one_apply]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_wqe1
  have hsig_q_rec : sigma 1 (q ^ e) = 1 + q * sigma 1 (q ^ (e - 1)) := by
    have he1 : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
    conv_lhs => rw [he1]
    rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
  have hsig_split : ∑ d ∈ n.divisors, d = sw + q * ∑ d ∈ m.divisors, d := by
    rw [hsig_n, hsig_m, hsig_q_rec]
    ring
  have hm_def : ∑ d ∈ m.divisors, d < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    have hmt : ∑ d ∈ m.divisors, d = ∑ d ∈ m.properDivisors, d + m :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    omega
  have hm_even : 2 ∣ ∑ d ∈ m.divisors, d := by
    rw [hsig_m]
    exact dvd_mul_of_dvd_left h2sig _
  have hm_gap : 2 ≤ 2 * m - ∑ d ∈ m.divisors, d := by
    obtain ⟨k, hk⟩ := hm_even
    omega
  set E := ∑ d ∈ n.divisors, d - 2 * n
  have hE_ub : E + 2 * q ≤ sw := by
    have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    have h2n : 2 * n = q * (2 * m) := by rw [← hm_mul]; ring
    have hq2 : 2 * q + q * ∑ d ∈ m.divisors, d ≤ q * (2 * m) := by
      have h1 : q * (2 + ∑ d ∈ m.divisors, d) ≤ q * (2 * m) := Nat.mul_le_mul_left q (by omega)
      linarith only [h1]
    dsimp only [E]
    rw [hsig_split, h2n] at hab ⊢
    omega
  have hDq : D * q < 2 * w := by
    have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_n, hn_eq] at hab
    have hqp1 := sigma_prime_pow_mul_pred_add_one hq e
    have hmul : 2 * w * q ^ e * (q - 1) < sw * (sigma 1 (q ^ e) * (q - 1)) := by
      have h1 : 2 * (w * q ^ e) * (q - 1) < sw * sigma 1 (q ^ e) * (q - 1) :=
        Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
      linarith only [h1]
    have hlt2 : 2 * w * (q - 1) * q ^ e < sw * q * q ^ e := by
      calc 2 * w * (q - 1) * q ^ e = 2 * w * q ^ e * (q - 1) := by ring
        _ < sw * (sigma 1 (q ^ e) * (q - 1)) := hmul
        _ ≤ sw * q ^ (e + 1) := Nat.mul_le_mul_left sw (by omega)
        _ = sw * q * q ^ e := by rw [pow_succ]; ring
    have hlt3 : 2 * w * (q - 1) < sw * q := (Nat.mul_lt_mul_right hqe_pos).mp hlt2
    have hq1 : 1 ≤ q := hq.one_lt.le
    dsimp only [D]
    zify [hq1, hw_def.le] at hlt3 ⊢
    nlinarith only [hlt3]
  by_cases h1 : E ≤ s - C
  · obtain ⟨t, ht, hsum⟩ := hcov E hE_ge h1
    exact pseudoperfect_of_excess_subset ha (ht.trans hw_sub) hsum
  by_cases h2 : w + C ≤ E
  · have hlo : C ≤ E - w := by omega
    have hhi : E - w ≤ s - C := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (E - w) hlo hhi
    have hw_not_t : w ∉ t := fun hm => lt_irrefl w (Nat.mem_properDivisors.mp (ht hm)).2
    refine pseudoperfect_of_excess_subset ha
      (Finset.insert_subset hw_pdiv (ht.trans hw_sub)) ?_
    rw [Finset.sum_insert hw_not_t, hsum]
    omega
  by_cases h3a : s - 2 * C + 1 < q
  · have h4q : 2 * w < 4 * q := by omega
    have hD2 : D = 2 := by
      have : D < 4 := by nlinarith only [hDq, h4q]
      obtain ⟨k, hk⟩ := hD_even
      omega
    have hE_small : E < 4 * C := by omega
    omega
  by_cases h3b : D + 2 * C ≤ q
  · have hq_not : q ∉ w.properDivisors := fun hm => hqw (Nat.mem_properDivisors.mp hm).1
    have hq_pdiv : q ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) w, ?_⟩
      have hq_le_qe : q ≤ q ^ e := by
        simpa only [pow_one] using Nat.pow_le_pow_right hq.pos he
      have hw1 : 1 < w := by omega
      calc q ≤ q ^ e := hq_le_qe
        _ = 1 * q ^ e := (one_mul _).symm
        _ < w * q ^ e := Nat.mul_lt_mul_of_pos_right hw1 hqe_pos
        _ = n := hn_eq.symm
    have hcov_q := subsetSumIntervalInsert hq_not hcov (by omega)
    obtain ⟨t, ht, hsum⟩ := hcov_q E hE_ge (by omega)
    exact pseudoperfect_of_excess_subset ha
      (ht.trans (Finset.insert_subset hq_pdiv hw_sub)) hsum
  · have h37D : 37 * D < 2 * w := by nlinarith only [hDq, hq37]
    have h2q_le_w : 2 * q ≤ w := by omega
    obtain ⟨r', hr'r, hr'le, hor⟩ := smooth_prefix_divisor hr (by omega : 1 ≤ 2 * q) hprimes_r
    have hr'pos : 0 < r' := Nat.pos_of_dvd_of_pos hr'r hr
    have h2q_le_ur' : 2 * q ≤ u * r' := by
      rcases hor with rfl | hgt
      · rwa [← hw_eq]
      · calc 2 * q ≤ 963020 * r' := by omega
          _ ≤ u * r' := Nat.mul_le_mul_right r' (by omega)
    obtain ⟨u', hu'u, hlo_d, hhi_d⟩ := hwin_mul (2 * q) r' hr'pos hr'le h2q_le_ur'
    set d' := u' * r'
    have hd'w : d' ∣ w := hw_eq ▸ mul_dvd_mul hu'u hr'r
    set v := w / d'
    have hvd' : v * d' = w := Nat.div_mul_cancel hd'w
    set x := q * v
    have hx_not : x ∉ w.properDivisors := fun hm =>
      hqw ((dvd_mul_right q v).trans (Nat.mem_properDivisors.mp hm).1)
    have hx_pdiv : x ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [hn_eq]
        have hv_dvd : v ∣ w := ⟨d', hvd'.symm⟩
        have hq_dvd : q ∣ q ^ e := dvd_pow_self q (by omega)
        dsimp only [x]
        rw [mul_comm q v]
        exact mul_dvd_mul hv_dvd hq_dvd
      · have hx_lt_w : x < w := by
          have hv_pos : 0 < v := by
            by_contra hv0
            have hvz : v = 0 := Nat.eq_zero_of_not_pos hv0
            rw [hvz, zero_mul] at hvd'
            omega
          calc x = q * v := rfl
            _ < d' * v := Nat.mul_lt_mul_of_pos_right (by omega) hv_pos
            _ = w := by rw [mul_comm, hvd']
        exact hx_lt_w.trans hw_lt_n
    have h2x_le_w : 2 * x ≤ w := by
      calc 2 * x = (2 * q) * v := by ring
        _ ≤ d' * v := Nat.mul_le_mul_right v hlo_d
        _ = w := by rw [mul_comm, hvd']
    have hw_le_10x : w ≤ 10 * x := by
      calc w = d' * v := by rw [mul_comm, hvd']
        _ ≤ (5 * (2 * q)) * v := Nat.mul_le_mul_right v hhi_d
        _ = 10 * x := by ring
    have hcov_x := subsetSumIntervalInsert hx_not hcov (by omega)
    obtain ⟨t, ht, hsum⟩ := hcov_x E hE_ge (by omega)
    exact pseudoperfect_of_excess_subset ha
      (ht.trans (Finset.insert_subset hx_pdiv hw_sub)) hsum


lemma sigma_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]; omega

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ (a + 1)) = sigma 1 (p ^ a) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  have hsum : ∑ k ∈ Finset.range (a + 1), p ^ (k + 1) = ∑ k ∈ Finset.range (a + 1), p ^ k * p :=
    Finset.sum_congr rfl fun k _ => pow_succ p k
  rw [hsum]


lemma sigma_prime_pow_even_of_odd_exp {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    2 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, pow_one, sigma_prime_pow_one hp]
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m + 1, by omega⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [h1, sigma_prime_pow_succ hp, sigma_prime_pow_succ hp]
    obtain ⟨a, ha⟩ := ih
    obtain ⟨m, rfl⟩ := hp_odd
    refine ⟨a * (2 * m + 1) * (2 * m + 1) + m + 1, ?_⟩
    rw [ha]
    ring

lemma two_dvd_sigma_of_odd_exp {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hp_odd : Odd p)
    (hodd_exp : ¬ 2 ∣ m.factorization p) : 2 ∣ ∑ d ∈ m.divisors, d := by
  have hk : m.factorization p = 2 * (m.factorization p / 2) + 1 := by omega
  have h2p : 2 ∣ sigma 1 (p ^ m.factorization p) :=
    hk ▸ sigma_prime_pow_even_of_odd_exp hp hp_odd
  have hcop : Nat.Coprime (p ^ m.factorization p) (ordCompl[p] m) :=
    (Nat.coprime_ordCompl hp hm0).pow_left _
  have hsm : sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [← sigma_one_apply, hsm]
  exact dvd_mul_of_dvd_left h2p _

lemma four_dvd_sigma_of_two_odd_exps {n p1 p2 : ℕ} (hn0 : n ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (ho1 : Odd p1) (ho2 : Odd p2)
    (he1 : ¬ 2 ∣ n.factorization p1) (he2 : ¬ 2 ∣ n.factorization p2) :
    4 ∣ ∑ d ∈ n.divisors, d := by
  set a1 := n.factorization p1
  set a2 := n.factorization p2
  have h2p1 : 2 ∣ sigma 1 (p1 ^ a1) := by
    have hk : a1 = 2 * (a1 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp1 ho1
  have h2p2 : 2 ∣ sigma 1 (p2 ^ a2) := by
    have hk : a2 = 2 * (a2 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp2 ho2
  have hcop12 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
    ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
  have hdvd12 : p1 ^ a1 * p2 ^ a2 ∣ n :=
    hcop12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p1) (Nat.ordProj_dvd n p2)
  set rem := n / (p1 ^ a1 * p2 ^ a2)
  have hmul : p1 ^ a1 * p2 ^ a2 * rem = n :=
    Nat.mul_div_cancel' hdvd12
  have hcop_rem : Nat.Coprime (p1 ^ a1 * p2 ^ a2) rem := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      apply hp1.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p1 ^ (a1 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p1 ^ a1 * p1 ∣ p1 ^ a1 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_right _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp1 hn0).mp hpow
      omega
    · apply Nat.Coprime.pow_left
      apply hp2.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p2 ^ (a2 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p2 ^ a2 * p2 ∣ p2 ^ a2 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_left _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hn0).mp hpow
      omega
  have hsn : sigma 1 n = sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 rem := by
    conv_lhs => rw [← hmul]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_rem,
      isMultiplicative_sigma.map_mul_of_coprime hcop12]
  rw [← sigma_one_apply, hsn]
  exact (mul_dvd_mul h2p1 h2p2).trans (dvd_mul_right _ _)

lemma core_squarefree {ps : List ℕ} (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ ps, p.Prime) :
    Squarefree ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod :=
      coprime_list_prod_right (fun q hq =>
        (Nat.coprime_primes hp (hpr q (by simp [hq]))).mpr ((List.pairwise_cons.mp hpw).1 q hq))
    rw [List.prod_cons]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih (List.pairwise_cons.mp hpw).2
      (fun q hq => hpr q (by simp [hq]))⟩

lemma list_prod_dvd_of_prime_dvd {w : ℕ} : ∀ {l : List ℕ},
    l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ∣ w) → l.prod ∣ w
  | [], _, _, _ => one_dvd w
  | p :: ps, hpw, hpr, hdvd => by
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod :=
      coprime_list_prod_right (fun q hq =>
        (Nat.coprime_primes hp (hpr q (by simp [hq]))).mpr ((List.pairwise_cons.mp hpw).1 q hq))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (by simp))
      (list_prod_dvd_of_prime_dvd (List.pairwise_cons.mp hpw).2
        (fun q hq => hpr q (by simp [hq])) (fun q hq => hdvd q (by simp [hq])))


-- ==============================================================================
-- Section 6: Small-excess elimination (E in {2, 10, 14, 22, 26, 34, 38, 50})
-- ==============================================================================

def smallPrimes : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
   463, 467, 479, 487, 491]

theorem smallPrimes_chainOk : chainOk smallPrimes = true := by decide
theorem smallPrimes_ge_two : ∀ q ∈ smallPrimes, 2 ≤ q := by decide

def listProdDen : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: rest =>
    let (mp, md) := listProdDen rest
    (p * mp, (p - 1) * md)

lemma listProdDen_eq (l : List ℕ) : listProdDen l = (l.prod, (l.map (· - 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [listProdDen, ih]

def count5 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % 5 == 0 then 1 + count5 fuel (x / 5) else 0

lemma count5_dvd : ∀ (fuel x : ℕ), 5 ^ count5 fuel x ∣ x
  | 0, x => by simp [count5]
  | fuel + 1, x => by
    unfold count5
    split
    · rename_i h
      have h5 : 5 ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have ih := count5_dvd fuel (x / 5)
      rw [pow_add, pow_one]
      calc 5 * 5 ^ count5 fuel (x / 5) ∣ 5 * (x / 5) := mul_dvd_mul_left 5 ih
        _ = x := Nat.mul_div_cancel' h5
    · simp

lemma not_pow5_dvd_of_count5 : ∀ (fuel x : ℕ), 0 < x → x < 5 ^ fuel → ¬ 5 ^ (count5 fuel x + 1) ∣ x
  | 0, x, hx, hlt => by simp at hlt; omega
  | fuel + 1, x, hx, hlt => by
    unfold count5
    split
    · rename_i h
      have h5 : 5 ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hdiv_pos : 0 < x / 5 := Nat.div_pos (Nat.le_of_dvd hx h5) (by omega)
      have hdiv_lt : x / 5 < 5 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using hlt
      intro hdvd
      have h1 : 5 * 5 ^ (count5 fuel (x / 5) + 1) ∣ 5 * (x / 5) := by
        rw [Nat.mul_div_cancel' h5]
        have heq : 5 * 5 ^ (count5 fuel (x / 5) + 1) = 5 ^ (1 + count5 fuel (x / 5) + 1) := by
          rw [← pow_succ', add_comm 1 (count5 fuel (x / 5))]
        rw [heq]; exact hdvd
      exact not_pow5_dvd_of_count5 fuel (x / 5) hdiv_pos hdiv_lt
        ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 5)).mp h1)
    · rename_i h
      simp only [zero_add, pow_one]
      intro h5
      have hm : x % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
      simp [hm] at h

def checkE2Exp (E w s : ℕ) (chosenP : List ℕ) (q qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * qe ≥ LIMIT then true
    else
      let okCur :=
        if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else decide (s * sp ≠ 2 * w * qe + E)
      okCur && checkE2Exp E w s chosenP q (qe * q) (sp * q + 1) fuel

def checkLeaf1 (E pmin w s : ℕ) (forb chosenP chosenS : List ℕ) : Bool :=
  if s ≥ 2 * w then true
  else if w * pmin ≥ LIMIT then true
  else if s * pmin ≤ 2 * w * (pmin - 1) then true
  else
    let D := 2 * w - s
    let ok1 :=
      if s > E && (s - E) % D == 0 then
        let q := (s - E) / D
        if q ≥ pmin && w * q < LIMIT && !forb.contains q &&
           !(E % q != 0 && chosenS.any (fun sg => sg % q == 0)) &&
           !chosenP.any (fun r => E % r != 0 && (q + 1) % r == 0)
        then false else true
      else true
    let q2 := s / D + 1
    let ok2 :=
      if q2 ≥ pmin && w * q2 * q2 < LIMIT && !forb.contains q2 &&
         !(E % q2 != 0 && chosenS.any (fun sg => sg % q2 == 0)) then
        checkE2Exp E w s chosenP q2 (q2 * q2) (q2 * q2 + q2 + 1) 12
      else true
    ok1 && ok2

def checkLeft2Exp (E maxV5 q pnext w s v5s : ℕ) (forb chosenP chosenS : List ℕ) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * qe * pnext ≥ LIMIT then true
    else
      let nv5 := v5s + count5 5 sp
      let okCur :=
        if nv5 > maxV5 then true
        else if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else if s * sp ≥ 2 * w * qe then true
        else checkLeaf1 E pnext (w * qe) (s * sp) forb (q :: chosenP) (sp :: chosenS)
      okCur && checkLeft2Exp E maxV5 q pnext w s v5s forb chosenP chosenS (qe * q) (sp * q + 1) fuel

def checkLeft2Tail (E maxV5 w s v5s : ℕ) (forb chosenP chosenS : List ℕ) (p : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * p * (p + 2) ≥ LIMIT then true
    else if s * p * (p + 2) ≤ 2 * w * (p - 1) * (p + 1) then true
    else
      let okCur :=
        if p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 ||
           forb.contains p || (E % p != 0 && chosenS.any (fun sg => sg % p == 0)) then true
        else checkLeft2Exp E maxV5 p (p + 2) w s v5s forb chosenP chosenS p (p + 1) 8
      okCur && checkLeft2Tail E maxV5 w s v5s forb chosenP chosenS (p + 2) fuel

def dfsLeft2 (E maxV5 : ℕ) (forb : List ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | [], w, s, v5s, chosenP, chosenS =>
    checkLeft2Tail E maxV5 w s v5s forb chosenP chosenS 493 1700
  | [q], w, s, v5s, chosenP, chosenS =>
    checkLeft2Tail E maxV5 w s v5s forb chosenP chosenS q 1700
  | q :: q2 :: rest, w, s, v5s, chosenP, chosenS =>
    if w * q * q2 ≥ LIMIT then true
    else if s * q * q2 ≤ 2 * w * (q - 1) * (q2 - 1) then true
    else
      let okSkip := dfsLeft2 E maxV5 forb (q2 :: rest) w s v5s chosenP chosenS
      let okTake :=
        if forb.contains q || (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) then true
        else checkLeft2Exp E maxV5 q q2 w s v5s forb chosenP chosenS q (q + 1) 12
      okSkip && okTake

def dfsSmallEExp (E maxV5 q remMin w s v5s : ℕ)
    (chosenP : List ℕ) (recurse : ℕ → ℕ → ℕ → ℕ → Bool) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | expFuel + 1 =>
    if w * qe * remMin ≥ LIMIT then true
    else
      let nv5 := v5s + count5 5 sp
      let okCur :=
        if nv5 > maxV5 then true
        else if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else if s * sp ≥ 2 * w * qe then true
        else recurse (w * qe) (s * sp) nv5 sp
      okCur && dfsSmallEExp E maxV5 q remMin w s v5s chosenP recurse (qe * q) (sp * q + 1) expFuel

def dfsSmallE (E maxV5 : ℕ) (forb : List ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, 0, _, _, _, _, _ => false
  | _, _, 1, _, _, _, _, _ => false
  | ps, _, 2, w, s, v5s, chosenP, chosenS =>
    dfsLeft2 E maxV5 forb ps w s v5s chosenP chosenS
  | [], _, _ + 3, _, _, _, _, _ => false
  | q :: rest, psLen, left + 3, w, s, v5s, chosenP, chosenS =>
    let need := left + 3
    if psLen < need then false
    else
      let (mp, md) := listProdDen ((q :: rest).take need)
      if w * mp ≥ LIMIT then true
      else if s * mp ≤ 2 * w * md then true
      else
        let okSkip := dfsSmallE E maxV5 forb rest (psLen - 1) need w s v5s chosenP chosenS
        let okTake :=
          if forb.contains q || (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) then true
          else
            let remMin := (listProdDen (rest.take (left + 2))).1
            dfsSmallEExp E maxV5 q remMin w s v5s chosenP
              (fun nw ns nv5 sp =>
                dfsSmallE E maxV5 forb rest (psLen - 1) (left + 2) nw ns nv5
                  (q :: chosenP) (sp :: chosenS))
              q (q + 1) 15
        okSkip && okTake

def min7Rest : ℕ := (listProdDen (smallPrimes.take 7)).1

def checkLoop11 (E maxV5 : ℕ) (forb : List ℕ) (p5 s5 p7 s7 nv5_7 p11 s11 : ℕ) : ℕ → Bool
  | 0 => false
  | f11 + 1 =>
    if p5 * p7 * p11 * min7Rest ≥ LIMIT then true
    else
      let nv5_11 := nv5_7 + count5 5 s11
      let ok11 :=
        if nv5_11 > maxV5 || (E % 5 != 0 && s11 % 5 == 0) ||
           (E % 7 != 0 && s11 % 7 == 0) ||
           (E % 11 != 0 && (s5 % 11 == 0 || s7 % 11 == 0)) then true
        else if s5 * s7 * s11 ≥ 2 * (p5 * p7 * p11) then true
        else dfsSmallE E maxV5 forb smallPrimes smallPrimes.length 7
               (p5 * p7 * p11) (s5 * s7 * s11) nv5_11 [5, 7, 11] [s5, s7, s11]
      ok11 && checkLoop11 E maxV5 forb p5 s5 p7 s7 nv5_7 (p11 * 11) (s11 * 11 + 1) f11

def checkOne57 (E maxV5 : ℕ) (forb : List ℕ) (p5 s5 p7 s7 : ℕ) : Bool :=
  if (E % 5 != 0 && s7 % 5 == 0) || (E % 7 != 0 && s5 % 7 == 0) then true
  else
    let nv5_7 := count5 5 s7
    if nv5_7 > maxV5 then true
    else checkLoop11 E maxV5 forb p5 s5 p7 s7 nv5_7 11 12 12

def checkRange7 (E maxV5 : ℕ) (forb : List ℕ) (p5 s5 p7 s7 : ℕ) : ℕ → Bool
  | 0 => false
  | f7 + 1 =>
    if p5 * p7 * 11 * min7Rest ≥ LIMIT then true
    else checkOne57 E maxV5 forb p5 s5 p7 s7 &&
         checkRange7 E maxV5 forb p5 s5 (p7 * 7) (s7 * 7 + 1) f7

def checkRange5 (E v5E : ℕ) (forb : List ℕ) (e5 p5 s5 : ℕ) : ℕ → Bool
  | 0 => false
  | f5 + 1 =>
    if p5 * 7 * 11 * min7Rest ≥ LIMIT then true
    else
      let maxV5 := if e5 > v5E then v5E else 99
      checkRange7 E maxV5 forb p5 s5 7 8 12 &&
      checkRange5 E v5E forb (e5 + 1) (p5 * 5) (s5 * 5 + 1) f5

def checkRange5E7Eq1 (E v5E : ℕ) (forb : List ℕ) (e5 p5 s5 : ℕ) : ℕ → Bool
  | 0 => false
  | f5 + 1 =>
    if p5 * 7 * 11 * min7Rest ≥ LIMIT then true
    else
      let maxV5 := if e5 > v5E then v5E else 99
      checkOne57 E maxV5 forb p5 s5 7 8 &&
      checkRange5E7Eq1 E v5E forb (e5 + 1) (p5 * 5) (s5 * 5 + 1) f5


-- ==============================================================================
-- Soundness proofs for Section 6 (dfsSmallE & friends)
-- ==============================================================================

lemma not_dvd_sigma_of_excess {n E r sg : ℕ}
    (hsig : sigma 1 n = 2 * n + E) (hrn : r ∣ n) (hEr : E % r ≠ 0) (hsg : sg ∣ sigma 1 n) :
    ¬ r ∣ sg := by
  intro hrsg
  have hr_sig : r ∣ 2 * n + E := hsig ▸ hrsg.trans hsg
  have hr_2n : r ∣ 2 * n := dvd_mul_of_dvd_right hrn 2
  have hr_E : r ∣ E := (Nat.dvd_add_right hr_2n).mp hr_sig
  exact hEr (Nat.mod_eq_zero_of_dvd hr_E)

lemma sigma_prime_pow_succ_eq {q : ℕ} (hq : q.Prime) (a : ℕ) :
    sigma 1 (q ^ (a + 1)) = sigma 1 (q ^ a) * q + 1 :=
  sigma_prime_pow_succ hq a

lemma sigma_prime_pow_ge_two_terms {q e : ℕ} (hq : q.Prime) (he : 2 ≤ e) :
    q ^ e + q ^ (e - 1) + 1 ≤ sigma 1 (q ^ e) := by
  rw [sigma_one_apply_prime_pow hq]
  have hsub : ({0, e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => q ^ i) hsub
  have h01 : (0 : ℕ) ≠ e - 1 := by omega
  have h02 : (0 : ℕ) ≠ e := by omega
  have h12 : e - 1 ≠ e := by omega
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, pow_zero] at hsum
  omega

lemma abundancy_prime_pow_bound {w s q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e)) :
    2 * w * (q - 1) < s * q := by
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hqp1 := sigma_prime_pow_mul_pred_add_one hq e
  have hmul : 2 * w * (q - 1) * q ^ e < s * q * q ^ e := by
    have h1 : 2 * (w * q ^ e) * (q - 1) < s * sigma 1 (q ^ e) * (q - 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
    calc 2 * w * (q - 1) * q ^ e = 2 * (w * q ^ e) * (q - 1) := by ring
      _ < s * sigma 1 (q ^ e) * (q - 1) := h1
      _ = s * (sigma 1 (q ^ e) * (q - 1)) := by ring
      _ ≤ s * q ^ (e + 1) := Nat.mul_le_mul_left s (by omega)
      _ = s * q * q ^ e := by rw [pow_succ]; ring
  exact (Nat.mul_lt_mul_right hqe_pos).mp hmul

lemma unique_q_of_exp_ge2_clean {w s q e E : ℕ} (hq : q.Prime) (he : 2 ≤ e)
    (hdef : s < 2 * w) (hEs : E < s) (hEpos : 0 < E)
    (heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E) :
    q = s / (2 * w - s) + 1 := by
  set D := 2 * w - s
  have hD_pos : 0 < D := by omega
  have hqe1_pos : 0 < q ^ (e - 1) := pow_pos hq.pos (e - 1)
  have hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e) := by
    have : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
    omega
  have hub := abundancy_prime_pow_bound hq (by omega) hab
  -- D * (q - 1) < s
  have hhi : D * (q - 1) < s := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hDs : D + s = 2 * w := by omega
    zify [hq1, hdef.le] at hub hDs ⊢
    nlinarith only [hub, hDs]
  -- s < D * q
  have hge := sigma_prime_pow_ge_two_terms hq he
  have hmul : s * (q ^ e + q ^ (e - 1) + 1) ≤ 2 * w * q ^ e + E := by
    calc s * (q ^ e + q ^ (e - 1) + 1) ≤ s * sigma 1 (q ^ e) := Nat.mul_le_mul_left s hge
      _ = 2 * w * q ^ e + E := heq
  have hpow : q ^ e = q * q ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hlo_pow : s * q ^ (e - 1) < D * q * q ^ (e - 1) := by
    have hD_add : D + s = 2 * w := by omega
    have h1 : 2 * w * q ^ e = D * q ^ e + s * q ^ e := by
      rw [← hD_add, add_mul]
    rw [h1, hpow] at hmul
    nlinarith only [hmul, hEs]
  have hlo : s < D * q := (Nat.mul_lt_mul_right hqe1_pos).mp hlo_pow
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hdiv : s / D = q - 1 := by
    have h1 : D * (q - 1) ≤ s := hhi.le
    have h2 : s < D * ((q - 1) + 1) := by rwa [Nat.sub_add_cancel hq1]
    have hge_div : q - 1 ≤ s / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact h1)
    have hlt_div : s / D < (q - 1) + 1 := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact h2)
    omega
  omega

lemma checkE2Exp_sound {E w s q e : ℕ} {chosenP : List ℕ}
    (hq : q.Prime) (he : 2 ≤ e) (hlim : w * q ^ e < LIMIT)
    (hforbP : ∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (q ^ e))
    (heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E) :
    ∀ {fuel a : ℕ}, 2 ≤ a → a ≤ e →
      checkE2Exp E w s chosenP q (q ^ a) (sigma 1 (q ^ a)) fuel = true → False
  | 0, _, _, _, h => by simp [checkE2Exp] at h
  | fuel + 1, a, ha2, hae, hchk => by
    unfold checkE2Exp at hchk
    have hwa : w * q ^ a < LIMIT := by
      calc w * q ^ a ≤ w * q ^ e := Nat.mul_le_mul_left w (Nat.pow_le_pow_right hq.pos hae)
        _ < LIMIT := hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a = e
    · subst ha_eq
      by_cases hany : chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ a) % r == 0) = true
      · rw [List.any_eq_true] at hany
        obtain ⟨r, hr, hcond⟩ := hany
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
        exact hforbP r hr hcond.1 (Nat.dvd_of_mod_eq_zero hcond.2)
      · have hanyf : chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ a) % r == 0) = false :=
          Bool.eq_false_iff.mpr hany
        simp only [hanyf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        exact hok heq
    · have ha1 : a + 1 ≤ e := by omega
      have hpow : q ^ a * q = q ^ (a + 1) := (pow_succ q a).symm
      have hsp : sigma 1 (q ^ a) * q + 1 = sigma 1 (q ^ (a + 1)) :=
        (sigma_prime_pow_succ_eq hq a).symm
      rw [hpow, hsp] at hrec
      exact checkE2Exp_sound hq he hlim hforbP heq (by omega) ha1 hrec

lemma checkLeaf1_sound {n w q e E pmin : ℕ} {forb chosenP chosenS : List ℕ}
    (hchk : checkLeaf1 E pmin w (sigma 1 w) forb chosenP chosenS = true)
    (hn_eq : n = w * q ^ e) (hlim : n < LIMIT) (hq : q.Prime) (hqw : ¬ q ∣ w) (he : 1 ≤ e)
    (hpmin : pmin ≤ q) (hpmin2 : 2 ≤ pmin)
    (hdef : sigma 1 w < 2 * w) (hEs : E < sigma 1 w) (hEpos : 0 < E)
    (hsig_eq : sigma 1 n = 2 * n + E)
    (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) : False := by
  set s := sigma 1 w
  have hcop : Nat.Coprime w (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hsn : sigma 1 n = s * sigma 1 (q ^ e) := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E := by
    rw [← hsn, hsig_eq, hn_eq]; ring
  have hw_pos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0; simp at hdef
  have hq_le_qe : q ≤ q ^ e := by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos he
  have hw_pmin : w * pmin < LIMIT := by
    calc w * pmin ≤ w * q := Nat.mul_le_mul_left w hpmin
      _ ≤ w * q ^ e := Nat.mul_le_mul_left w hq_le_qe
      _ < LIMIT := hn_eq ▸ hlim
  have hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e) := by
    have : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
    omega
  have hub_q := abundancy_prime_pow_bound hq he hab
  have hub_pmin : 2 * w * (pmin - 1) < s * pmin := by
    -- pmin / (pmin - 1) >= q / (q - 1) <=> pmin * (q - 1) >= q * (pmin - 1)
    have hmon : q * (pmin - 1) ≤ pmin * (q - 1) := by
      have hq1 : 1 ≤ q := hq.one_lt.le
      zify [hq1, show 1 ≤ pmin by omega]
      nlinarith only [hpmin]
    have h1 : 2 * w * (pmin - 1) * q < s * pmin * q := by
      calc 2 * w * (pmin - 1) * q = 2 * w * (q * (pmin - 1)) := by ring
        _ ≤ 2 * w * (pmin * (q - 1)) := Nat.mul_le_mul_left (2 * w) hmon
        _ = pmin * (2 * w * (q - 1)) := by ring
        _ < pmin * (s * q) := Nat.mul_lt_mul_of_pos_left hub_q (by omega)
        _ = s * pmin * q := by ring
    exact (Nat.mul_lt_mul_right hq.pos).mp h1
  unfold checkLeaf1 at hchk
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hok1, hok2⟩ := hchk
  have hqn : q ∣ n := hn_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) w
  have hforbS : ¬ (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq]
    rintro ⟨hEq, sg, hsg, hmod⟩
    exact not_dvd_sigma_of_excess hsig_eq hqn hEq
      ((hchS sg hsg).trans (hsn ▸ dvd_mul_right s _)) (Nat.dvd_of_mod_eq_zero hmod)
  have hforbP : ∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (q ^ e) := by
    intro r hr hEr
    exact not_dvd_sigma_of_excess hsig_eq ((hchP r hr).trans (hn_eq ▸ dvd_mul_right w _)) hEr
      (hsn ▸ dvd_mul_left _ s)
  have hq_not_forb : forb.contains q = false := by
    simp [List.contains_eq_mem, hq_forb]
  have hforbS_f : (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) = false :=
    Bool.eq_false_iff.mpr hforbS
  by_cases he1 : e = 1
  · subst he1
    have hsp1 : sigma 1 q = q + 1 := sigma_prime_pow_one hq
    rw [pow_one, hsp1] at heq hforbP
    set D := 2 * w - s
    have hD_pos : 0 < D := by omega
    have hDq : D * q = s - E := by
      have hmul_s : s * (q + 1) = s * q + s := by ring
      have hDs : D * q + s * q = 2 * w * q := by
        rw [← add_mul, show D + s = 2 * w by omega]
      omega
    have hmod0 : (s - E) % D = 0 := by rw [← hDq]; exact Nat.mul_mod_right D q
    have hdiv_eq : (s - E) / D = q := by rw [← hDq, Nat.mul_div_cancel_left q hD_pos]
    have hforbP_f : chosenP.any (fun r => E % r != 0 && (q + 1) % r == 0) = false := by
      rw [Bool.eq_false_iff]; intro hany
      rw [List.any_eq_true] at hany
      obtain ⟨r, hr, hcond⟩ := hany
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      exact hforbP r hr hcond.1 (Nat.dvd_of_mod_eq_zero hcond.2)
    have hwq : w * q < LIMIT := by simpa [hn_eq] using hlim
    have hcond1 : decide (s > E) = true ∧ ((s - E) % D == 0) = true := ⟨by simpa using hEs, by simpa using hmod0⟩
    rw [if_pos hcond1, hdiv_eq] at hok1
    have hinner : ((((decide (q ≥ pmin) = true ∧ decide (w * q < LIMIT) = true) ∧
        (!forb.contains q) = true) ∧
        (!(E % q != 0 && chosenS.any (fun sg => sg % q == 0))) = true) ∧
        (!chosenP.any (fun r => E % r != 0 && (q + 1) % r == 0)) = true) :=
      ⟨⟨⟨⟨by simpa using hpmin, by simpa using hwq⟩, by rw [hq_not_forb]; rfl⟩,
        by rw [hforbS_f]; rfl⟩, by rw [hforbP_f]; rfl⟩
    rw [if_pos hinner] at hok1
    exact Bool.false_ne_true hok1
  · have he2 : 2 ≤ e := by omega
    have hq2_eq : s / (2 * w - s) + 1 = q := (unique_q_of_exp_ge2_clean hq he2 hdef hEs hEpos heq).symm
    have hwq2 : w * q * q < LIMIT := by
      have hq2_le : q * q ≤ q ^ e := by
        rw [← sq]; exact Nat.pow_le_pow_right hq.pos he2
      calc w * q * q = w * (q * q) := by ring
        _ ≤ w * q ^ e := Nat.mul_le_mul_left w hq2_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [hq2_eq] at hok2
    have hcond2 : (((decide (q ≥ pmin) = true ∧ decide (w * q * q < LIMIT) = true) ∧
        (!forb.contains q) = true) ∧
        (!(E % q != 0 && chosenS.any (fun sg => sg % q == 0))) = true) :=
      ⟨⟨⟨by simpa using hpmin, by simpa using hwq2⟩, by rw [hq_not_forb]; rfl⟩,
        by rw [hforbS_f]; rfl⟩
    rw [if_pos hcond2] at hok2
    have hsp2 : q * q + q + 1 = sigma 1 (q ^ 2) := by
      rw [sigma_one_apply_prime_pow hq]
      simp [Finset.sum_range_succ]
      ring
    have hpow2 : q * q = q ^ 2 := by ring
    rw [hsp2, hpow2] at hok2
    exact checkE2Exp_sound hq he2 (hn_eq ▸ hlim) hforbP heq (le_refl 2) he2 hok2

lemma checkLeft2Exp_sound {n w p q ep eq E maxV5 pnext v5s : ℕ} {forb chosenP chosenS : List ℕ}
    (hn_eq : n = w * p ^ ep * q ^ eq) (hlim : n < LIMIT)
    (hp : p.Prime) (hq : q.Prime) (hpw : ¬ p ∣ w) (hqw : ¬ q ∣ w) (hpq : p < q)
    (hep : 1 ≤ ep) (heq : 1 ≤ eq) (hpnext : pnext ≤ q) (hpnext2 : 2 ≤ pnext)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {fuel a : ℕ}, 1 ≤ a → a ≤ ep →
      checkLeft2Exp E maxV5 p pnext w (sigma 1 w) v5s forb chosenP chosenS
        (p ^ a) (sigma 1 (p ^ a)) fuel = true → False
  | 0, _, _, _, h => by simp [checkLeft2Exp] at h
  | fuel + 1, a, ha1, haep, hchk => by
    unfold checkLeft2Exp at hchk
    have hlim_cur : w * p ^ a * pnext < LIMIT := by
      have hpa : p ^ a ≤ p ^ ep := Nat.pow_le_pow_right hp.pos haep
      have hqle : pnext ≤ q ^ eq := hpnext.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos heq)
      calc w * p ^ a * pnext ≤ w * p ^ ep * q ^ eq :=
            Nat.mul_le_mul (Nat.mul_le_mul_left w hpa) hqle
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a = ep
    · subst ha_eq
      set wp := w * p ^ a
      have hcop_wp : Nat.Coprime w (p ^ a) := ((hp.coprime_iff_not_dvd.mpr hpw).symm).pow_right a
      have hswp : sigma 1 wp = sigma 1 w * sigma 1 (p ^ a) :=
        isMultiplicative_sigma.map_mul_of_coprime hcop_wp
      have hcop_q : Nat.Coprime wp (q ^ eq) := by
        apply Nat.Coprime.pow_right
        apply Nat.Coprime.mul_left
        · exact (hq.coprime_iff_not_dvd.mpr hqw).symm
        · exact ((Nat.coprime_primes hp hq).mpr (by omega)).pow_left a
      have hsn : sigma 1 n = sigma 1 wp * sigma 1 (q ^ eq) := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_q]
      have hnv5_le : v5s + count5 5 (sigma 1 (p ^ a)) ≤ maxV5 := by
        apply hv5_bound
        rw [pow_add]
        have h1 : 5 ^ v5s * 5 ^ count5 5 (sigma 1 (p ^ a)) ∣ sigma 1 wp := by
          rw [hswp]; exact mul_dvd_mul hv5w (count5_dvd 5 _)
        exact h1.trans (hsn ▸ dvd_mul_right _ _)
      have hnot_any : chosenP.any (fun r => E % r != 0 && sigma 1 (p ^ a) % r == 0) = false := by
        rw [Bool.eq_false_iff]; intro hany
        rw [List.any_eq_true] at hany
        obtain ⟨r, hr, hcond⟩ := hany
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
        have hrn : r ∣ n := (hchP r hr).trans (hn_eq ▸ (dvd_mul_right w _).trans (dvd_mul_right _ _))
        have hsp_dvd : sigma 1 (p ^ a) ∣ sigma 1 n := by
          rw [hsn, hswp]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        exact not_dvd_sigma_of_excess hsig_eq hrn hcond.1 hsp_dvd (Nat.dvd_of_mod_eq_zero hcond.2)
      have hwp_def : sigma 1 wp < 2 * wp := by
        have hwp_pdiv : wp ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right wp _, ?_⟩
          have hw_pos : 0 < w := by
            by_contra h0; have hw0 : w = 0 := by omega
            subst hw0; simp at hEs
          have hwp_pos : 0 < wp := Nat.mul_pos hw_pos (pow_pos hp.pos a)
          have hqgt : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqgt hwp_pos
        have hd := hprim wp hwp_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hwp_def' : ¬ (sigma 1 w * sigma 1 (p ^ a) ≥ 2 * w * p ^ a) := by
        rw [← hswp, show 2 * w * p ^ a = 2 * wp by dsimp only [wp]; ring]
        exact not_le.mpr hwp_def
      have hnv5_ng : ¬ (v5s + count5 5 (sigma 1 (p ^ a)) > maxV5) := Nat.not_lt.mpr hnv5_le
      rw [if_neg hnv5_ng, if_neg (by rw [hnot_any]; decide), if_neg hwp_def'] at hok
      rw [← hswp] at hok
      have hq_not_wp : ¬ q ∣ wp := by
        intro hqwp
        rcases hq.dvd_mul.mp hqwp with h | h
        · exact hqw h
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
          omega
      have hEs' : E < sigma 1 wp := by
        rw [hswp]
        have h1 : 1 ≤ sigma 1 (p ^ a) := by
          rw [sigma_one_apply_prime_pow hp]
          have h0 : (1 : ℕ) = p ^ 0 := (pow_zero p).symm
          rw [h0]
          exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.zero_lt_succ a))
        calc E < sigma 1 w := hEs
          _ = sigma 1 w * 1 := (mul_one _).symm
          _ ≤ sigma 1 w * sigma 1 (p ^ a) := Nat.mul_le_mul_left _ h1
      have hchP' : ∀ r ∈ p :: chosenP, r ∣ wp := by
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact dvd_mul_of_dvd_right (dvd_pow_self r (Nat.ne_of_gt (by omega : 0 < a))) w
        · exact (hchP r hr).trans (dvd_mul_right w _)
      have hchS' : ∀ sg ∈ sigma 1 (p ^ a) :: chosenS, sg ∣ sigma 1 wp := by
        intro sg hsg
        simp only [List.mem_cons] at hsg
        rcases hsg with rfl | hsg
        · rw [hswp]; exact dvd_mul_left _ _
        · rw [hswp]; exact (hchS sg hsg).trans (dvd_mul_right _ _)
      have hlim_wp : n = wp * q ^ eq := hn_eq
      exact checkLeaf1_sound hok hlim_wp hlim hq hq_not_wp heq hpnext hpnext2 hwp_def hEs' hEpos
        hsig_eq hq_forb hchP' hchS'
    · have ha_next : a + 1 ≤ ep := by omega
      have hpow : p ^ a * p = p ^ (a + 1) := (pow_succ p a).symm
      have hsp : sigma 1 (p ^ a) * p + 1 = sigma 1 (p ^ (a + 1)) :=
        (sigma_prime_pow_succ_eq hp a).symm
      rw [hpow, hsp] at hrec
      exact checkLeft2Exp_sound hn_eq hlim hp hq hpw hqw hpq hep heq hpnext hpnext2
        hprim hEs hEpos hsig_eq hv5_bound hv5w hq_forb hchP hchS (by omega) ha_next hrec

lemma abundancy_two_primes_bound {w s p q ep eq : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hep : 1 ≤ ep) (heq : 1 ≤ eq)
    (hab : 2 * (w * p ^ ep * q ^ eq) < s * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq))) :
    2 * w * (p - 1) * (q - 1) < s * p * q := by
  have hpe_pos : 0 < p ^ ep := pow_pos hp.pos ep
  have hqe_pos : 0 < q ^ eq := pow_pos hq.pos eq
  have hp1 := sigma_prime_pow_mul_pred_add_one hp ep
  have hq1 := sigma_prime_pow_mul_pred_add_one hq eq
  have hpos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by have := hp.two_le; omega) (by have := hq.two_le; omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hab hpos
  have h1 : 2 * w * (p - 1) * (q - 1) * (p ^ ep * q ^ eq) < s * p * q * (p ^ ep * q ^ eq) := by
    calc 2 * w * (p - 1) * (q - 1) * (p ^ ep * q ^ eq)
        = 2 * (w * p ^ ep * q ^ eq) * ((p - 1) * (q - 1)) := by ring
      _ < s * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) * ((p - 1) * (q - 1)) := hmul
      _ = s * ((sigma 1 (p ^ ep) * (p - 1)) * (sigma 1 (q ^ eq) * (q - 1))) := by ring
      _ ≤ s * (p ^ (ep + 1) * q ^ (eq + 1)) :=
            Nat.mul_le_mul_left s (Nat.mul_le_mul (by omega) (by omega))
      _ = s * p * q * (p ^ ep * q ^ eq) := by rw [pow_succ, pow_succ]; ring
  exact (Nat.mul_lt_mul_right (Nat.mul_pos hpe_pos hqe_pos)).mp h1

lemma checkLeft2Tail_sound {n w p q ep eq E maxV5 v5s : ℕ} {forb chosenP chosenS : List ℕ}
    (hn_eq : n = w * p ^ ep * q ^ eq) (hlim : n < LIMIT)
    (hp : p.Prime) (hq : q.Prime) (hpw : ¬ p ∣ w) (hqw : ¬ q ∣ w)
    (hp13 : 13 ≤ p) (hpq : p < q) (hep : 1 ≤ ep) (heq : 1 ≤ eq)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hp_forb : p ∉ forb) (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {fuel cur : ℕ}, Odd cur → 13 ≤ cur → cur ≤ p →
      checkLeft2Tail E maxV5 w (sigma 1 w) v5s forb chosenP chosenS cur fuel = true → False
  | 0, _, _, _, _, h => by simp [checkLeft2Tail] at h
  | fuel + 1, cur, hcur_odd, hcur13, hcur_le, hchk => by
    unfold checkLeft2Tail at hchk
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hp2_le_q : p + 2 ≤ q := by
      obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd; omega
    have hcur2_le_q : cur + 2 ≤ q := by omega
    have hlim_cur : w * cur * (cur + 2) < LIMIT := by
      have hpe : cur ≤ p ^ ep := hcur_le.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hep)
      have hqe : cur + 2 ≤ q ^ eq := hcur2_le_q.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos heq)
      calc w * cur * (cur + 2) ≤ w * p ^ ep * q ^ eq :=
            Nat.mul_le_mul (Nat.mul_le_mul_left w hpe) hqe
        _ < LIMIT := hn_eq ▸ hlim
    have hcop_pq : Nat.Coprime (p ^ ep) (q ^ eq) := ((Nat.coprime_primes hp hq).mpr (by omega)).pow _ _
    have hcop_w : Nat.Coprime w (p ^ ep * q ^ eq) :=
      Nat.Coprime.mul_right (((hp.coprime_iff_not_dvd.mpr hpw).symm).pow_right ep)
        (((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right eq)
    have hsn : sigma 1 n = sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [hn_eq, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
        isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
    have hab : 2 * (w * p ^ ep * q ^ eq) < sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [← hsn, hsig_eq, hn_eq]; omega
    have hub_pq := abundancy_two_primes_bound hp hq hep heq hab
    have hub_cur : 2 * w * (cur - 1) * (cur + 1) < sigma 1 w * cur * (cur + 2) := by
      have hmon1 : p * (cur - 1) ≤ cur * (p - 1) := by
        zify [show 1 ≤ cur by omega, hp.one_lt.le]; nlinarith only [hcur_le]
      have hmon2 : q * (cur + 1) ≤ (cur + 2) * (q - 1) := by
        zify [hq.one_lt.le]; nlinarith only [hcur2_le_q]
      have h1 : 2 * w * (cur - 1) * (cur + 1) * (p * q) < sigma 1 w * cur * (cur + 2) * (p * q) := by
        calc 2 * w * (cur - 1) * (cur + 1) * (p * q)
            = 2 * w * ((p * (cur - 1)) * (q * (cur + 1))) := by ring
          _ ≤ 2 * w * ((cur * (p - 1)) * ((cur + 2) * (q - 1))) :=
                Nat.mul_le_mul_left (2 * w) (Nat.mul_le_mul hmon1 hmon2)
          _ = cur * (cur + 2) * (2 * w * (p - 1) * (q - 1)) := by ring
          _ < cur * (cur + 2) * (sigma 1 w * p * q) :=
                Nat.mul_lt_mul_of_pos_left hub_pq (Nat.mul_pos (by omega) (by omega))
          _ = sigma 1 w * cur * (cur + 2) * (p * q) := by ring
      exact (Nat.mul_lt_mul_right (Nat.mul_pos hp.pos hq.pos)).mp h1
    rw [if_neg (not_le.mpr hlim_cur), if_neg (not_le.mpr hub_cur)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases heq_cur : cur = p
    · subst heq_cur
      have hp3 : cur % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hp5 : cur % 5 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hp7 : cur % 7 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hp11 : cur % 11 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hpn : cur ∣ n := hn_eq ▸ (dvd_mul_of_dvd_right (dvd_pow_self cur (Nat.ne_of_gt (by omega : 0 < ep))) w).trans (dvd_mul_right _ _)
      have hforbS : (E % cur != 0 && chosenS.any (fun sg => sg % cur == 0)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨hEp, sg, hsg, hmod⟩ := h
        exact not_dvd_sigma_of_excess hsig_eq hpn hEp
          ((hchS sg hsg).trans (hsn ▸ dvd_mul_right _ _)) (Nat.dvd_of_mod_eq_zero hmod)
      have hp_nf : forb.contains cur = false := by simp [List.contains_eq_mem, hp_forb]
      have hcond_f : ((cur % 3 == 0) || (cur % 5 == 0) || (cur % 7 == 0) || (cur % 11 == 0) ||
          forb.contains cur || (E % cur != 0 && chosenS.any (fun sg => sg % cur == 0))) = false := by
        rw [hp_nf, hforbS]; simp [hp3, hp5, hp7, hp11]
      rw [if_neg (by rw [hcond_f]; decide)] at hok
      have hsp1 : sigma 1 (cur ^ 1) = cur + 1 := by rw [pow_one]; exact sigma_prime_pow_one hp
      have hpow1 : cur ^ 1 = cur := pow_one cur
      have hok' : checkLeft2Exp E maxV5 cur (cur + 2) w (sigma 1 w) v5s forb chosenP chosenS
          (cur ^ 1) (sigma 1 (cur ^ 1)) 8 = true := by rw [hsp1, hpow1]; exact hok
      exact checkLeft2Exp_sound hn_eq hlim hp hq hpw hqw hpq hep heq hp2_le_q (by omega)
        hprim hEs hEpos hsig_eq hv5_bound hv5w hq_forb hchP hchS (le_refl 1) hep hok'
    · have hcur2_le : cur + 2 ≤ p := by
        obtain ⟨a, ha⟩ := hcur_odd; obtain ⟨b, hb⟩ := hp_odd; omega
      have hcur2_odd : Odd (cur + 2) := by obtain ⟨a, ha⟩ := hcur_odd; exact ⟨a + 1, by omega⟩
      exact checkLeft2Tail_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
        hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS hcur2_odd (by omega) hcur2_le hrec

lemma dfsLeft2_sound {n w p q ep eq E maxV5 v5s : ℕ} {forb chosenP chosenS : List ℕ}
    (hn_eq : n = w * p ^ ep * q ^ eq) (hlim : n < LIMIT)
    (hp : p.Prime) (hq : q.Prime) (hpw : ¬ p ∣ w) (hqw : ¬ q ∣ w)
    (hp13 : 13 ≤ p) (hpq : p < q) (hep : 1 ≤ ep) (heq : 1 ≤ eq)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hp_forb : p ∉ forb) (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {ps : List ℕ}, chainOk ps = true → (∀ x ∈ ps, 13 ≤ x) →
      (∀ x ∈ ps, Odd x) →
      (match ps with | [] => 493 ≤ p | x :: _ => x ≤ p) →
      dfsLeft2 E maxV5 forb ps w (sigma 1 w) v5s chosenP chosenS = true → False
  | [], _, _, _, hlo, hchk => by
    unfold dfsLeft2 at hchk
    exact checkLeft2Tail_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
      hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS ⟨246, by omega⟩ (by omega) hlo hchk
  | [r], _, hr13, hrodd, hlo, hchk => by
    unfold dfsLeft2 at hchk
    exact checkLeft2Tail_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
      hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS
      (hrodd r (by simp)) (hr13 r (by simp)) hlo hchk
  | r :: r2 :: rest, hch, hr13, hrodd, hlo, hchk => by
    unfold dfsLeft2 at hchk
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
    have hr2_le_q : r2 ≤ q := allCompBetween_spec hch.1.2 hq (lt_of_le_of_lt hlo hpq)
    have hlim_cur : w * r * r2 < LIMIT := by
      have hpe : r ≤ p ^ ep := hlo.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hep)
      have hqe : r2 ≤ q ^ eq := hr2_le_q.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos heq)
      calc w * r * r2 ≤ w * p ^ ep * q ^ eq := Nat.mul_le_mul (Nat.mul_le_mul_left w hpe) hqe
        _ < LIMIT := hn_eq ▸ hlim
    have hcop_pq : Nat.Coprime (p ^ ep) (q ^ eq) := ((Nat.coprime_primes hp hq).mpr (by omega)).pow _ _
    have hcop_w : Nat.Coprime w (p ^ ep * q ^ eq) :=
      Nat.Coprime.mul_right (((hp.coprime_iff_not_dvd.mpr hpw).symm).pow_right ep)
        (((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right eq)
    have hsn : sigma 1 n = sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [hn_eq, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
        isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
    have hab : 2 * (w * p ^ ep * q ^ eq) < sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [← hsn, hsig_eq, hn_eq]; omega
    have hub_pq := abundancy_two_primes_bound hp hq hep heq hab
    have hr1 : 1 ≤ r := by have := hr13 r (by simp); omega
    have hr21 : 1 ≤ r2 := by have := hr13 r2 (by simp); omega
    have hub_rr2 : 2 * w * (r - 1) * (r2 - 1) < sigma 1 w * r * r2 := by
      have hmon1 : p * (r - 1) ≤ r * (p - 1) := by
        zify [hr1, hp.one_lt.le]; nlinarith only [hlo]
      have hmon2 : q * (r2 - 1) ≤ r2 * (q - 1) := by
        zify [hr21, hq.one_lt.le]; nlinarith only [hr2_le_q]
      have h1 : 2 * w * (r - 1) * (r2 - 1) * (p * q) < sigma 1 w * r * r2 * (p * q) := by
        calc 2 * w * (r - 1) * (r2 - 1) * (p * q)
            = 2 * w * ((p * (r - 1)) * (q * (r2 - 1))) := by ring
          _ ≤ 2 * w * ((r * (p - 1)) * (r2 * (q - 1))) :=
                Nat.mul_le_mul_left (2 * w) (Nat.mul_le_mul hmon1 hmon2)
          _ = r * r2 * (2 * w * (p - 1) * (q - 1)) := by ring
          _ < r * r2 * (sigma 1 w * p * q) :=
                Nat.mul_lt_mul_of_pos_left hub_pq (Nat.mul_pos (by omega) (by omega))
          _ = sigma 1 w * r * r2 * (p * q) := by ring
      exact (Nat.mul_lt_mul_right (Nat.mul_pos hp.pos hq.pos)).mp h1
    rw [if_neg (not_le.mpr hlim_cur), if_neg (not_le.mpr hub_rr2)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hskip, htake⟩ := hchk
    by_cases hrp : r = p
    · subst hrp
      have hpn : r ∣ n := hn_eq ▸ (dvd_mul_of_dvd_right (dvd_pow_self r (Nat.ne_of_gt (by omega : 0 < ep))) w).trans (dvd_mul_right _ _)
      have hforbS : (E % r != 0 && chosenS.any (fun sg => sg % r == 0)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨hEp, sg, hsg, hmod⟩ := h
        exact not_dvd_sigma_of_excess hsig_eq hpn hEp
          ((hchS sg hsg).trans (hsn ▸ dvd_mul_right _ _)) (Nat.dvd_of_mod_eq_zero hmod)
      have hp_nf : forb.contains r = false := by simp [List.contains_eq_mem, hp_forb]
      have hcond_f : (forb.contains r || (E % r != 0 && chosenS.any (fun sg => sg % r == 0))) = false := by
        rw [hp_nf, hforbS]; rfl
      rw [if_neg (by rw [hcond_f]; decide)] at htake
      have hsp1 : sigma 1 (r ^ 1) = r + 1 := by rw [pow_one]; exact sigma_prime_pow_one hp
      have hpow1 : r ^ 1 = r := pow_one r
      have htake' : checkLeft2Exp E maxV5 r r2 w (sigma 1 w) v5s forb chosenP chosenS
          (r ^ 1) (sigma 1 (r ^ 1)) 12 = true := by rw [hsp1, hpow1]; exact htake
      exact checkLeft2Exp_sound hn_eq hlim hp hq hpw hqw hpq hep heq hr2_le_q (by omega)
        hprim hEs hEpos hsig_eq hv5_bound hv5w hq_forb hchP hchS (le_refl 1) hep htake'
    · have hrlt : r < p := lt_of_le_of_ne hlo hrp
      have hr2_le_p : r2 ≤ p := allCompBetween_spec hch.1.2 hp hrlt
      exact dfsLeft2_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
        hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS
        hch.2 (fun x hx => hr13 x (by simp [hx])) (fun x hx => hrodd x (by simp [hx])) hr2_le_p hskip


-- ==============================================================================
-- Remaining soundness proofs: dfsSmallEExp, dfsSmallE, checkLoop11..checkRange5
-- ==============================================================================

lemma list_prod_pow_ge_prod {f : ℕ → ℕ} : ∀ {l : List ℕ},
    (∀ p ∈ l, 1 ≤ f p) → l.prod ≤ (l.map (fun p => p ^ f p)).prod
  | [], _ => le_refl 1
  | p :: ps, hf => by
    simp only [List.map_cons, List.prod_cons]
    have h1 : p ≤ p ^ f p := by
      have hp1 : 1 ≤ f p := hf p (by simp)
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · simp
      · simpa only [pow_one] using Nat.pow_le_pow_right hpos hp1
    exact Nat.mul_le_mul h1 (list_prod_pow_ge_prod (fun x hx => hf x (by simp [hx])))

lemma sigma_prod_pow_mul_pred_lt {f : ℕ → ℕ} : ∀ {l : List ℕ},
    l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, 1 ≤ f p) →
    l ≠ [] →
    sigma 1 (l.map (fun p => p ^ f p)).prod * (l.map (· - 1)).prod <
      (l.map (fun p => p ^ f p)).prod * l.prod
  | [], _, _, _, hne => absurd rfl hne
  | [p], _, hpr, hf, _ => by
    have hp := hpr p (by simp)
    have h1 := sigma_prime_pow_mul_pred_add_one hp (f p)
    rw [pow_succ] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    omega
  | p :: q :: rest, hpw, hpr, hf, _ => by
    have hp := hpr p (by simp)
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hpr' : ∀ x ∈ q :: rest, x.Prime := fun x hx => hpr x (by simp [hx])
    have hf' : ∀ x ∈ q :: rest, 1 ≤ f x := fun x hx => hf x (by simp [hx])
    have ih := sigma_prod_pow_mul_pred_lt hpw' hpr' hf' (by simp)
    have hcop : Nat.Coprime (p ^ f p) ((q :: rest).map (fun x => x ^ f x)).prod := by
      apply coprime_list_prod_right
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hne := (List.pairwise_cons.mp hpw).1 x hx
      exact ((Nat.coprime_primes hp (hpr' x hx)).mpr hne).pow _ _
    have hmul_sig : sigma 1 ((p :: q :: rest).map (fun x => x ^ f x)).prod =
        sigma 1 (p ^ f p) * sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod := by
      rw [List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop]
    rw [hmul_sig]
    conv_lhs => rw [List.map_cons, List.prod_cons]
    conv_rhs => rw [List.map_cons, List.prod_cons, List.prod_cons]
    have h1 := sigma_prime_pow_mul_pred_add_one hp (f p)
    rw [pow_succ] at h1
    have hpos1 : 0 < sigma 1 (p ^ f p) * (p - 1) := by
      have h2 : 2 ≤ p ^ f p * p := by
        have := hp.two_le
        have hpe : 1 ≤ p ^ f p := Nat.one_le_pow _ _ hp.pos
        nlinarith
      omega
    have hpos2 : 0 < ((q :: rest).map (fun x => x ^ f x)).prod * (q :: rest).prod := by
      apply Nat.mul_pos <;> apply List.prod_pos
      · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr' x hx).pos _
      · intro x hx; exact (hpr' x hx).pos
    calc sigma 1 (p ^ f p) * sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod *
            ((p - 1) * ((q :: rest).map (· - 1)).prod)
        = (sigma 1 (p ^ f p) * (p - 1)) *
            (sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod * ((q :: rest).map (· - 1)).prod) := by ring
      _ < (p ^ f p * p) *
            (sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod * ((q :: rest).map (· - 1)).prod) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by
            have h1 := sigma_prod_pow_mul_pred_lt hpw' hpr' hf' (by simp)
            apply Nat.mul_pos
            · rw [sigma_one_apply]
              have hne0 : ((q :: rest).map (fun x => x ^ f x)).prod ≠ 0 := (List.prod_pos fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr' x hx).pos _).ne'
              exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hne0⟩
            · exact List.prod_pos fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := (hpr' x hx).two_le; omega)
      _ < (p ^ f p * p) * (((q :: rest).map (fun x => x ^ f x)).prod * (q :: rest).prod) :=
          Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (pow_pos hp.pos _) hp.pos)
      _ = p ^ f p * ((q :: rest).map (fun x => x ^ f x)).prod * (p * (q :: rest).prod) := by ring

lemma abundancy_list_bound {w s : ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hpw : rem.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ rem, p.Prime) (hf : ∀ p ∈ rem, 1 ≤ f p)
    (hne : rem ≠ []) (hs : 0 < s)
    (hab : 2 * (w * (rem.map (fun p => p ^ f p)).prod) <
           s * sigma 1 (rem.map (fun p => p ^ f p)).prod) :
    2 * w * (rem.map (· - 1)).prod < s * rem.prod := by
  set M := (rem.map (fun p => p ^ f p)).prod
  have hM_pos : 0 < M := List.prod_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr x hx).pos _
  have hden_pos : 0 < (rem.map (· - 1)).prod := List.prod_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := (hpr x hx).two_le; omega
  have hlt := sigma_prod_pow_mul_pred_lt hpw hpr hf hne
  have h1 : 2 * w * (rem.map (· - 1)).prod * M < s * rem.prod * M := by
    calc 2 * w * (rem.map (· - 1)).prod * M
        = 2 * (w * M) * (rem.map (· - 1)).prod := by ring
      _ < s * sigma 1 M * (rem.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = s * (sigma 1 M * (rem.map (· - 1)).prod) := by ring
      _ < s * (M * rem.prod) := Nat.mul_lt_mul_of_pos_left hlt hs
      _ = s * rem.prod * M := by ring
  exact (Nat.mul_lt_mul_right hM_pos).mp h1

lemma dfsSmallEExp_sound {n w q E maxV5 remMin v5s : ℕ} {f : ℕ → ℕ}
    {chosenP : List ℕ} {remTail : List ℕ} {recurse : ℕ → ℕ → ℕ → ℕ → Bool}
    (hn_eq : n = w * q ^ f q * (remTail.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hq : q.Prime) (hqw : ¬ q ∣ w)
    (hfq : 1 ≤ f q) (hrem_ge : remMin ≤ (remTail.map (fun p => p ^ f p)).prod)
    (hrem_gt1 : 1 < (remTail.map (fun p => p ^ f p)).prod)
    (hcop_tail : Nat.Coprime (w * q ^ f q) (remTail.map (fun p => p ^ f p)).prod)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hrec_sound : recurse (w * q ^ f q) (sigma 1 w * sigma 1 (q ^ f q))
        (v5s + count5 5 (sigma 1 (q ^ f q))) (sigma 1 (q ^ f q)) = true → False) :
    ∀ {fuel a : ℕ}, 1 ≤ a → a ≤ f q →
      dfsSmallEExp E maxV5 q remMin w (sigma 1 w) v5s chosenP recurse
        (q ^ a) (sigma 1 (q ^ a)) fuel = true → False
  | 0, _, _, _, h => by simp [dfsSmallEExp] at h
  | fuel + 1, a, ha1, haf, hchk => by
    unfold dfsSmallEExp at hchk
    have hlim_cur : w * q ^ a * remMin < LIMIT := by
      have hqa : q ^ a ≤ q ^ f q := Nat.pow_le_pow_right hq.pos haf
      calc w * q ^ a * remMin ≤ w * q ^ f q * (remTail.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul_left w hqa) hrem_ge
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a = f q
    · subst ha_eq
      set wq := w * q ^ f q
      have hcop_wq : Nat.Coprime w (q ^ f q) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right (f q)
      have hswq : sigma 1 wq = sigma 1 w * sigma 1 (q ^ f q) :=
        isMultiplicative_sigma.map_mul_of_coprime hcop_wq
      have hsn : sigma 1 n = sigma 1 wq * sigma 1 (remTail.map (fun p => p ^ f p)).prod := by
        dsimp only [wq]
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_tail]
      have hnv5_le : v5s + count5 5 (sigma 1 (q ^ f q)) ≤ maxV5 := by
        apply hv5_bound
        rw [pow_add]
        have h1 : 5 ^ v5s * 5 ^ count5 5 (sigma 1 (q ^ f q)) ∣ sigma 1 wq := by
          rw [hswq]; exact mul_dvd_mul hv5w (count5_dvd 5 _)
        exact h1.trans (hsn ▸ dvd_mul_right _ _)
      have hnot_any : chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ f q) % r == 0) = false := by
        rw [Bool.eq_false_iff]; intro hany
        rw [List.any_eq_true] at hany
        obtain ⟨r, hr, hcond⟩ := hany
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
        have hrn : r ∣ n := (hchP r hr).trans (hn_eq ▸ (dvd_mul_right w _).trans (dvd_mul_right _ _))
        have hsp_dvd : sigma 1 (q ^ f q) ∣ sigma 1 n := by
          rw [hsn, hswq]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        exact not_dvd_sigma_of_excess hsig_eq hrn hcond.1 hsp_dvd (Nat.dvd_of_mod_eq_zero hcond.2)
      have hwq_def : sigma 1 wq < 2 * wq := by
        have hw_pos : 0 < w := by
          by_contra h0; have hw0 : w = 0 := by omega
          subst hw0; simp at hEs
        have hwq_pos : 0 < wq := Nat.mul_pos hw_pos (pow_pos hq.pos (f q))
        have hwq_pdiv : wq ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right (w * q ^ f q) _, ?_⟩
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hrem_gt1 hwq_pos
        have hd := hprim wq hwq_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hwq_def' : ¬ (sigma 1 w * sigma 1 (q ^ f q) ≥ 2 * w * q ^ f q) := by
        rw [← hswq, show 2 * w * q ^ f q = 2 * wq by dsimp only [wq]; ring]
        exact not_le.mpr hwq_def
      have hnv5_ng : ¬ (v5s + count5 5 (sigma 1 (q ^ f q)) > maxV5) := Nat.not_lt.mpr hnv5_le
      rw [if_neg hnv5_ng, if_neg (by rw [hnot_any]; decide), if_neg hwq_def'] at hok
      exact hrec_sound hok
    · have ha_next : a + 1 ≤ f q := by omega
      have hpow : q ^ a * q = q ^ (a + 1) := (pow_succ q a).symm
      have hsp : sigma 1 (q ^ a) * q + 1 = sigma 1 (q ^ (a + 1)) :=
        (sigma_prime_pow_succ_eq hq a).symm
      rw [hpow, hsp] at hrec
      exact dfsSmallEExp_sound hn_eq hlim hq hqw hfq hrem_ge hrem_gt1 hcop_tail
        hprim hEs hsig_eq hv5_bound hv5w hchP hrec_sound (by omega) ha_next hrec

lemma dfsSmallE_sound {n E maxV5 : ℕ} {forb : List ℕ} {f : ℕ → ℕ}
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5) :
    ∀ {ps : List ℕ} {left w v5s : ℕ} {chosenP chosenS rem : List ℕ},
      2 ≤ left →
      rem.length = left →
      n = w * (rem.map (fun p => p ^ f p)).prod →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime) →
      (∀ p ∈ rem, 13 ≤ p) →
      (∀ p ∈ rem, 1 ≤ f p) →
      (∀ p ∈ rem, ¬ p ∣ w) →
      (∀ p ∈ rem, p ∉ forb) →
      E < sigma 1 w →
      5 ^ v5s ∣ sigma 1 w →
      (∀ r ∈ chosenP, r ∣ w) →
      (∀ sg ∈ chosenS, sg ∣ sigma 1 w) →
      chainOk ps = true →
      (∀ x ∈ ps, 13 ≤ x) →
      (∀ x ∈ ps, Odd x) →
      (∀ x, ps.head? = some x → ∀ p, rem.head? = some p → x ≤ p) →
      (ps = [] → ∀ p, rem.head? = some p → 493 ≤ p) →
      dfsSmallE E maxV5 forb ps ps.length left w (sigma 1 w) v5s chosenP chosenS = true → False
  | ps, left, w, v5s, chosenP, chosenS, rem, hleft2, hremlen, hn_eq, hpw, hpr, hr13, hfr, hnotw, hforb,
      hEs, hv5w, hchP, hchS, hch, hps13, hpsodd, hlo, hlo_nil, hchk => by
    match left with
    | 0 => omega
    | 1 => omega
    | 2 =>
      rcases rem with _ | ⟨p, _ | ⟨q, _ | _⟩⟩ <;> try (simp at hremlen)
      unfold dfsSmallE at hchk
      have hp := hpr p (by simp)
      have hq := hpr q (by simp)
      have hpq : p < q := (List.pairwise_cons.mp hpw).1 q (by simp)
      have hn_eq' : n = w * p ^ f p * q ^ f q := by
        simpa [List.map_cons, List.prod_cons, mul_assoc] using hn_eq
      cases ps with
      | nil =>
        exact dfsLeft2_sound hn_eq' hlim hp hq (hnotw p (by simp)) (hnotw q (by simp))
          (hr13 p (by simp)) hpq (hfr p (by simp)) (hfr q (by simp)) hprim hEs hEpos hsig_eq
          hv5_bound hv5w (hforb p (by simp)) (hforb q (by simp)) hchP hchS hch hps13 hpsodd
          (hlo_nil rfl p rfl) hchk
      | cons x xs =>
        exact dfsLeft2_sound hn_eq' hlim hp hq (hnotw p (by simp)) (hnotw q (by simp))
          (hr13 p (by simp)) hpq (hfr p (by simp)) (hfr q (by simp)) hprim hEs hEpos hsig_eq
          hv5_bound hv5w (hforb p (by simp)) (hforb q (by simp)) hchP hchS hch hps13 hpsodd
          (hlo x rfl p rfl) hchk
    | left' + 3 =>
      cases ps with
      | nil => simp [dfsSmallE] at hchk
      | cons r rest =>
        unfold dfsSmallE at hchk
        by_cases hshort : (r :: rest).length < left' + 3
        · rw [if_pos hshort] at hchk; simp at hchk
        · rw [if_neg hshort] at hchk
          rw [listProdDen_eq] at hchk
          dsimp only at hchk
          have hps2 : ∀ x ∈ r :: rest, 2 ≤ x := fun x hx => by have := hps13 x hx; omega
          have hf2 := forall2_ge_of_chainOk hch hpw hpr (by omega)
            (fun a b ha hb => hlo a ha b hb)
          rw [hremlen] at hf2
          have hprod_le := prod_le_of_forall2 hf2
          have hpow_ge := list_prod_pow_ge_prod hfr
          have hlim_cur : w * ((r :: rest).take (left' + 3)).prod < LIMIT := by
            calc w * ((r :: rest).take (left' + 3)).prod
                ≤ w * rem.prod := Nat.mul_le_mul_left w hprod_le
              _ ≤ w * (rem.map (fun p => p ^ f p)).prod := Nat.mul_le_mul_left w hpow_ge
              _ < LIMIT := hn_eq ▸ hlim
          have hcop_w : Nat.Coprime w (rem.map (fun p => p ^ f p)).prod := by
            apply coprime_list_prod_right
            intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact (((hpr x hx).coprime_iff_not_dvd.mpr (hnotw x hx)).symm).pow_right _
          have hsn : sigma 1 n = sigma 1 w * sigma 1 (rem.map (fun p => p ^ f p)).prod := by
            rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w]
          have hab : 2 * (w * (rem.map (fun p => p ^ f p)).prod) <
              sigma 1 w * sigma 1 (rem.map (fun p => p ^ f p)).prod := by
            rw [← hsn, hsig_eq, hn_eq]; omega
          have hrem_ne : rem ≠ [] := by intro h; simp [h] at hremlen
          have hpw_ne : rem.Pairwise (· ≠ ·) := hpw.imp (fun h => ne_of_lt h)
          have hub_rem := abundancy_list_bound hpw_ne hpr hfr hrem_ne (by omega) hab
          have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hps2 x (List.mem_of_mem_take hx))
          have hden_pos : 0 < (((r :: rest).take (left' + 3)).map (· - 1)).prod := by
            apply List.prod_pos
            intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have := hps2 x (List.mem_of_mem_take hx); omega
          have hub_take : 2 * w * (((r :: rest).take (left' + 3)).map (· - 1)).prod <
              sigma 1 w * ((r :: rest).take (left' + 3)).prod := by
            have h1 : 2 * w * (((r :: rest).take (left' + 3)).map (· - 1)).prod * (rem.map (· - 1)).prod <
                sigma 1 w * ((r :: rest).take (left' + 3)).prod * (rem.map (· - 1)).prod := by
              calc 2 * w * (((r :: rest).take (left' + 3)).map (· - 1)).prod * (rem.map (· - 1)).prod
                  = (((r :: rest).take (left' + 3)).map (· - 1)).prod * (2 * w * (rem.map (· - 1)).prod) := by ring
                _ < (((r :: rest).take (left' + 3)).map (· - 1)).prod * (sigma 1 w * rem.prod) :=
                      Nat.mul_lt_mul_of_pos_left hub_rem hden_pos
                _ = sigma 1 w * (rem.prod * (((r :: rest).take (left' + 3)).map (· - 1)).prod) := by ring
                _ ≤ sigma 1 w * ((rem.map (· - 1)).prod * ((r :: rest).take (left' + 3)).prod) :=
                      Nat.mul_le_mul_left _ hpp
                _ = sigma 1 w * ((r :: rest).take (left' + 3)).prod * (rem.map (· - 1)).prod := by ring
            have hrem_den_pos : 0 < (rem.map (· - 1)).prod := List.prod_pos fun y hy => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := (hpr x hx).two_le; omega
            exact (Nat.mul_lt_mul_right hrem_den_pos).mp h1
          rw [if_neg (by omega), if_neg (by omega)] at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨hskip, htake⟩ := hchk
          have hch' : chainOk rest = true := by
            cases rest with
            | nil => rfl
            | cons r2 rest' =>
              simp only [chainOk, Bool.and_eq_true] at hch; exact hch.2
          have hlen_sub : (r :: rest).length - 1 = rest.length := by simp
          cases rem with
          | nil => simp at hremlen
          | cons p rem' =>
            have hrp : r ≤ p := hlo r rfl p rfl
            by_cases heqp : r = p
            · subst heqp
              have hp := hpr r (by simp)
              have hrn : r ∣ n := by
                rw [hn_eq]; simp only [List.map_cons, List.prod_cons]
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self r (by have := hfr r (by simp); omega)) _) w
              have hforbS : (E % r != 0 && chosenS.any (fun sg => sg % r == 0)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
                obtain ⟨hEr, sg, hsg, hmod⟩ := h
                exact not_dvd_sigma_of_excess hsig_eq hrn hEr
                  ((hchS sg hsg).trans (hsn ▸ dvd_mul_right _ _)) (Nat.dvd_of_mod_eq_zero hmod)
              have hr_nf : forb.contains r = false := by simp [List.contains_eq_mem, hforb r (by simp)]
              have hcond_f : (forb.contains r || (E % r != 0 && chosenS.any (fun sg => sg % r == 0))) = false := by
                rw [hr_nf, hforbS]; rfl
              rw [if_neg (by rw [hcond_f]; decide)] at htake
              rw [listProdDen_eq] at htake
              dsimp only at htake
              have hrem'_len : rem'.length = left' + 2 := by simp at hremlen; omega
              have hpw' : rem'.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
              have hpr' : ∀ x ∈ rem', x.Prime := fun x hx => hpr x (by simp [hx])
              have hlo_rest : ∀ x, rest.head? = some x → ∀ q, rem'.head? = some q → x ≤ q := by
                intro x hx q hqhead
                cases rest with
                | nil => simp at hx
                | cons r2 rest' =>
                  simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
                  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                  have hqmem : q ∈ rem' := List.mem_of_head? hqhead
                  exact allCompBetween_spec hch.1.2 (hpr' q hqmem) ((List.pairwise_cons.mp hpw).1 q hqmem)
              have hlo_nil_rest : rest = [] → ∀ q, rem'.head? = some q → 493 ≤ q := by
                intro hnil; simp [hnil] at hshort
              have hf2' := forall2_ge_of_chainOk hch' hpw' hpr' (by simp at hshort; omega)
                (fun a b ha hb => hlo_rest a ha b hb)
              rw [hrem'_len] at hf2'
              have hrem_ge : (rest.take (left' + 2)).prod ≤ (rem'.map (fun x => x ^ f x)).prod :=
                (prod_le_of_forall2 hf2').trans (list_prod_pow_ge_prod (fun x hx => hfr x (by simp [hx])))
              have hrem_gt1 : 1 < (rem'.map (fun x => x ^ f x)).prod := by
                cases rem' with
                | nil => simp at hrem'_len
                | cons p2 rem'' =>
                  simp only [List.map_cons, List.prod_cons]
                  have hp2 : 1 < p2 ^ f p2 := one_lt_pow₀ (hpr' p2 (by simp)).one_lt (by have := hfr p2 (by simp); omega)
                  have hpos : 1 ≤ (rem''.map (fun x => x ^ f x)).prod := Nat.succ_le_of_lt (List.prod_pos fun y hy => by
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr' x (by simp [hx])).pos _)
                  nlinarith
              have hn_eq' : n = w * r ^ f r * (rem'.map (fun x => x ^ f x)).prod := by
                simpa [List.map_cons, List.prod_cons, mul_assoc] using hn_eq
              have hcop_tail : Nat.Coprime (w * r ^ f r) (rem'.map (fun x => x ^ f x)).prod := by
                apply coprime_list_prod_right
                intro y hy
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                apply Nat.Coprime.mul_left
                · exact (((hpr' x hx).coprime_iff_not_dvd.mpr (hnotw x (by simp [hx]))).symm).pow_right _
                · have hne : r ≠ x := ne_of_lt ((List.pairwise_cons.mp hpw).1 x hx)
                  exact ((Nat.coprime_primes hp (hpr' x hx)).mpr hne).pow _ _
              have hsp1 : sigma 1 (r ^ 1) = r + 1 := by rw [pow_one]; exact sigma_prime_pow_one hp
              have hpow1 : r ^ 1 = r := pow_one r
              have htake' : dfsSmallEExp E maxV5 r (rest.take (left' + 2)).prod w (sigma 1 w) v5s chosenP
                  (fun nw ns nv5 sp =>
                    dfsSmallE E maxV5 forb rest ((r :: rest).length - 1) (left' + 2) nw ns nv5
                      (r :: chosenP) (sp :: chosenS))
                  (r ^ 1) (sigma 1 (r ^ 1)) 15 = true := by rw [hsp1, hpow1]; exact htake
              apply dfsSmallEExp_sound hn_eq' hlim hp (hnotw r (by simp)) (hfr r (by simp))
                hrem_ge hrem_gt1 hcop_tail hprim hEs hsig_eq hv5_bound hv5w hchP ?_ (le_refl 1)
                (hfr r (by simp)) htake'
              intro hrec_ok
              rw [hlen_sub] at hrec_ok
              set wr := w * r ^ f r
              have hcop_wr : Nat.Coprime w (r ^ f r) :=
                ((hp.coprime_iff_not_dvd.mpr (hnotw r (by simp))).symm).pow_right _
              have hswr : sigma 1 wr = sigma 1 w * sigma 1 (r ^ f r) :=
                isMultiplicative_sigma.map_mul_of_coprime hcop_wr
              rw [← hswr] at hrec_ok
              have hEs' : E < sigma 1 wr := by
                rw [hswr]
                have h1 : 1 ≤ sigma 1 (r ^ f r) := by
                  rw [sigma_one_apply_prime_pow hp]
                  have h0 : (1 : ℕ) = r ^ 0 := (pow_zero r).symm
                  rw [h0]
                  exact Finset.single_le_sum (f := fun i => r ^ i) (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.mpr (Nat.zero_lt_succ (f r)))
                calc E < sigma 1 w := hEs
                  _ = sigma 1 w * 1 := (mul_one _).symm
                  _ ≤ sigma 1 w * sigma 1 (r ^ f r) := Nat.mul_le_mul_left _ h1
              have hv5' : 5 ^ (v5s + count5 5 (sigma 1 (r ^ f r))) ∣ sigma 1 wr := by
                rw [pow_add, hswr]; exact mul_dvd_mul hv5w (count5_dvd 5 _)
              have hnotwr : ∀ x ∈ rem', ¬ x ∣ wr := by
                intro x hx hdiv
                rcases (hpr' x hx).dvd_mul.mp hdiv with h | h
                · exact hnotw x (by simp [hx]) h
                · have := (Nat.prime_dvd_prime_iff_eq (hpr' x hx) hp).mp ((hpr' x hx).dvd_of_dvd_pow h)
                  have hlt := (List.pairwise_cons.mp hpw).1 x hx
                  omega
              have hchP' : ∀ x ∈ r :: chosenP, x ∣ wr := by
                intro x hx; simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact dvd_mul_of_dvd_right (dvd_pow_self x (Nat.ne_of_gt (by have := hfr x (by simp); omega))) w
                · exact (hchP x hx).trans (dvd_mul_right w _)
              have hchS' : ∀ sg ∈ sigma 1 (r ^ f r) :: chosenS, sg ∣ sigma 1 wr := by
                intro sg hsg; simp only [List.mem_cons] at hsg
                rcases hsg with rfl | hsg
                · rw [hswr]; exact dvd_mul_left _ _
                · rw [hswr]; exact (hchS sg hsg).trans (dvd_mul_right _ _)
              exact dfsSmallE_sound hlim hprim hEpos hsig_eq hv5_bound (by omega) hrem'_len hn_eq'
                hpw' hpr' (fun x hx => hr13 x (by simp [hx])) (fun x hx => hfr x (by simp [hx]))
                hnotwr (fun x hx => hforb x (by simp [hx])) hEs' hv5' hchP' hchS' hch'
                (fun x hx => hps13 x (by simp [hx])) (fun x hx => hpsodd x (by simp [hx]))
                hlo_rest hlo_nil_rest hrec_ok
            · have hrlt : r < p := lt_of_le_of_ne hrp heqp
              have hlo_rest : ∀ x, rest.head? = some x → ∀ q, (p :: rem').head? = some q → x ≤ q := by
                intro x hx q hqhead
                cases rest with
                | nil => simp at hx
                | cons r2 rest' =>
                  simp only [List.head?_cons, Option.some.injEq] at hx hqhead
                  subst hx; subst hqhead
                  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                  exact allCompBetween_spec hch.1.2 (hpr p (by simp)) hrlt
              have hlo_nil_rest : rest = [] → ∀ q, (p :: rem').head? = some q → 493 ≤ q := by
                intro hnil; simp [hnil] at hshort
              rw [hlen_sub] at hskip
              exact dfsSmallE_sound hlim hprim hEpos hsig_eq hv5_bound hleft2 hremlen hn_eq
                hpw hpr hr13 hfr hnotw hforb hEs hv5w hchP hchS hch'
                (fun x hx => hps13 x (by simp [hx])) (fun x hx => hpsodd x (by simp [hx]))
                hlo_rest hlo_nil_rest hskip


-- ==============================================================================
-- Section 7: Outer loops (5, 7, 11) soundness, small-excess checks, and main theorem
-- ==============================================================================

theorem smallPrimes_ge13 : ∀ x ∈ smallPrimes, 13 ≤ x := by decide
theorem smallPrimes_odd : ∀ x ∈ smallPrimes, Odd x := by
  intro x hx
  have h : smallPrimes.all (fun p => p % 2 == 1) = true := by decide
  have hx1 := (List.all_eq_true.mp h) x hx
  exact Nat.odd_iff.mpr (by simpa using hx1)

lemma checkLoop11_sound {n E maxV5 e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a11 : ℕ}, 1 ≤ a11 → a11 ≤ e11 →
      checkLoop11 E maxV5 forb (5 ^ e5) (sigma 1 (5 ^ e5)) (7 ^ e7) (sigma 1 (7 ^ e7))
        (count5 5 (sigma 1 (7 ^ e7))) (11 ^ a11) (sigma 1 (11 ^ a11)) fuel = true → False
  | 0, _, _, _, h => by simp [checkLoop11] at h
  | fuel + 1, a11, ha1, hae, hchk => by
    unfold checkLoop11 at hchk
    have h11_le : 11 ^ a11 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by omega) hae
    have hlim_cur : 5 ^ e5 * 7 ^ e7 * 11 ^ a11 * min7Rest < LIMIT := by
      calc 5 ^ e5 * 7 ^ e7 * 11 ^ a11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a11 = e11
    · subst ha_eq
      set w := 5 ^ e5 * 7 ^ e7 * 11 ^ a11
      have hcop57 : Nat.Coprime (5 ^ e5) (7 ^ e7) := (by decide : Nat.Coprime 5 7).pow _ _
      have hcop57_11 : Nat.Coprime (5 ^ e5 * 7 ^ e7) (11 ^ a11) :=
        Nat.Coprime.mul_left ((by decide : Nat.Coprime 5 11).pow _ _) ((by decide : Nat.Coprime 7 11).pow _ _)
      have hsw : sigma 1 w = sigma 1 (5 ^ e5) * sigma 1 (7 ^ e7) * sigma 1 (11 ^ a11) := by
        dsimp only [w]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop57_11,
          isMultiplicative_sigma.map_mul_of_coprime hcop57]
      have hnotw : ∀ p ∈ rem, ¬ p ∣ w := by
        intro p hp hpw'
        have hpp := hpr p hp
        have hp13 := hr13 p hp
        rcases hpp.dvd_mul.mp hpw' with h57 | h11'
        · rcases hpp.dvd_mul.mp h57 with h5' | h7'
          · have := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h5'); omega
          · have := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h7'); omega
        · have := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h11'); omega
      have hcop_w : Nat.Coprime w (rem.map (fun p => p ^ f p)).prod := by
        apply coprime_list_prod_right
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (((hpr x hx).coprime_iff_not_dvd.mpr (hnotw x hx)).symm).pow_right _
      have hsn : sigma 1 n = sigma 1 w * sigma 1 (rem.map (fun p => p ^ f p)).prod := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w]
      have h5n : 5 ∣ n := hn_eq ▸ ((dvd_pow_self 5 (by omega)).trans (dvd_mul_right _ _)).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      have h7n : 7 ∣ n := hn_eq ▸ ((dvd_pow_self 7 (by omega)).trans (dvd_mul_left _ _)).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      have h11n : 11 ∣ n := hn_eq ▸ ((dvd_pow_self 11 (by omega)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _)
      have hs5_dvd : sigma 1 (5 ^ e5) ∣ sigma 1 n := by
        rw [hsn, hsw]; exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
      have hs7_dvd : sigma 1 (7 ^ e7) ∣ sigma 1 n := by
        rw [hsn, hsw]; exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
      have hs11_dvd : sigma 1 (11 ^ a11) ∣ sigma 1 n := by
        rw [hsn, hsw]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
      have hv5_w : 5 ^ (count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11))) ∣ sigma 1 w := by
        rw [pow_add, hsw]
        exact (mul_dvd_mul (count5_dvd 5 _) (count5_dvd 5 _)).trans
          (by rw [mul_assoc]; exact dvd_mul_left _ _)
      have hnv5_le : count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11)) ≤ maxV5 :=
        hv5_bound _ (hv5_w.trans (hsn ▸ dvd_mul_right _ _))
      have hbad1 : (E % 5 != 0 && sigma 1 (11 ^ a11) % 5 == 0) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
        exact not_dvd_sigma_of_excess hsig_eq h5n h.1 hs11_dvd (Nat.dvd_of_mod_eq_zero h.2)
      have hbad2 : (E % 7 != 0 && sigma 1 (11 ^ a11) % 7 == 0) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
        exact not_dvd_sigma_of_excess hsig_eq h7n h.1 hs11_dvd (Nat.dvd_of_mod_eq_zero h.2)
      have hbad3 : (E % 11 != 0 && (sigma 1 (5 ^ e5) % 11 == 0 || sigma 1 (7 ^ e7) % 11 == 0)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
        rcases h.2 with hm | hm
        · exact not_dvd_sigma_of_excess hsig_eq h11n h.1 hs5_dvd (Nat.dvd_of_mod_eq_zero hm)
        · exact not_dvd_sigma_of_excess hsig_eq h11n h.1 hs7_dvd (Nat.dvd_of_mod_eq_zero hm)
      have hcond_f : (decide (count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11)) > maxV5) ||
          (E % 5 != 0 && sigma 1 (11 ^ a11) % 5 == 0) ||
          (E % 7 != 0 && sigma 1 (11 ^ a11) % 7 == 0) ||
          (E % 11 != 0 && (sigma 1 (5 ^ e5) % 11 == 0 || sigma 1 (7 ^ e7) % 11 == 0))) = false := by
        simp [show ¬ (count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11)) > maxV5) by omega,
          hbad1, hbad2, hbad3]
      have hw_def : sigma 1 w < 2 * w := by
        have hw_pos : 0 < w := by positivity
        have hrem_gt1 : 1 < (rem.map (fun p => p ^ f p)).prod := by
          have : 1 < min7Rest := by decide
          omega
        have hw_pdiv : w ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right w _, ?_⟩
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hrem_gt1 hw_pos
        have hd := hprim w hw_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hw_def' : ¬ (sigma 1 (5 ^ e5) * sigma 1 (7 ^ e7) * sigma 1 (11 ^ a11) ≥ 2 * (5 ^ e5 * 7 ^ e7 * 11 ^ a11)) := by
        rw [← hsw]; exact not_le.mpr hw_def
      rw [if_neg (by rw [hcond_f]; decide), if_neg hw_def'] at hok
      rw [← hsw] at hok
      have hEs : E < sigma 1 w := by
        have hw_ge : 385 ≤ w := by
          have h5 : 5 ≤ 5 ^ e5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 5) he5
          have h7 : 7 ≤ 7 ^ e7 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 7) he7
          have h11 : 11 ≤ 11 ^ a11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) ha1
          have h57 : 5 * 7 ≤ 5 ^ e5 * 7 ^ e7 := Nat.mul_le_mul h5 h7
          have h5711 : 5 * 7 * 11 ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ a11 := Nat.mul_le_mul h57 h11
          dsimp only [w]; omega
        have hsw_ge : w ≤ sigma 1 w := by
          rw [sigma_one_apply]
          exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors_self w (by omega))
        omega
      have hchP : ∀ r ∈ [5, 7, 11], r ∣ w := by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ((dvd_pow_self 5 (by omega)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
        · exact ((dvd_pow_self 7 (by omega)).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
        · exact (dvd_pow_self 11 (by omega)).trans (dvd_mul_left _ _)
      have hchS : ∀ sg ∈ [sigma 1 (5 ^ e5), sigma 1 (7 ^ e7), sigma 1 (11 ^ a11)], sg ∣ sigma 1 w := by
        intro sg hsg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsg
        rw [hsw]
        rcases hsg with rfl | rfl | rfl
        · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
        · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        · exact dvd_mul_left _ _
      exact dfsSmallE_sound hlim hprim hEpos hsig_eq hv5_bound (by omega) hrem_len hn_eq
        hpw hpr hr13 hfr hnotw hforb hEs hv5_w hchP hchS smallPrimes_chainOk
        smallPrimes_ge13 smallPrimes_odd
        (fun x hx p hp => by simp [smallPrimes] at hx; subst hx; exact hr13 p (List.mem_of_head? hp))
        (fun hnil => by simp [smallPrimes] at hnil) hok
    · have ha_next : a11 + 1 ≤ e11 := by omega
      have hpow : 11 ^ a11 * 11 = 11 ^ (a11 + 1) := (pow_succ 11 a11).symm
      have hsp : sigma 1 (11 ^ a11) * 11 + 1 = sigma 1 (11 ^ (a11 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a11).symm
      rw [hpow, hsp] at hrec
      exact checkLoop11_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_bound hmin7_le (by omega) ha_next hrec

lemma checkOne57_sound {n E maxV5 e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod)
    (hchk : checkOne57 E maxV5 forb (5 ^ e5) (sigma 1 (5 ^ e5)) (7 ^ e7) (sigma 1 (7 ^ e7)) = true) : False := by
  unfold checkOne57 at hchk
  have h5n : 5 ∣ n := hn_eq ▸ ((dvd_pow_self 5 (by omega)).trans (dvd_mul_right _ _)).trans
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have h7n : 7 ∣ n := hn_eq ▸ ((dvd_pow_self 7 (by omega)).trans (dvd_mul_left _ _)).trans
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hcop57 : Nat.Coprime (5 ^ e5) (7 ^ e7) := (by decide : Nat.Coprime 5 7).pow _ _
  have hcop57_11 : Nat.Coprime (5 ^ e5 * 7 ^ e7) (11 ^ e11) :=
    Nat.Coprime.mul_left ((by decide : Nat.Coprime 5 11).pow _ _) ((by decide : Nat.Coprime 7 11).pow _ _)
  have hcop_w : Nat.Coprime (5 ^ e5 * 7 ^ e7 * 11 ^ e11) (rem.map (fun p => p ^ f p)).prod := by
    apply coprime_list_prod_right
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hpp := hpr x hx; have hx13 := hr13 x hx
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes (by decide) hpp).mpr (by omega)).pow_left _
      · exact ((Nat.coprime_primes (by decide) hpp).mpr (by omega)).pow_left _
    · exact ((Nat.coprime_primes (by decide) hpp).mpr (by omega)).pow_left _
  have hsn : sigma 1 n = sigma 1 (5 ^ e5) * sigma 1 (7 ^ e7) * sigma 1 (11 ^ e11) *
      sigma 1 (rem.map (fun p => p ^ f p)).prod := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
      isMultiplicative_sigma.map_mul_of_coprime hcop57_11,
      isMultiplicative_sigma.map_mul_of_coprime hcop57]
  have hs5_dvd : sigma 1 (5 ^ e5) ∣ sigma 1 n := by
    rw [hsn]; exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hs7_dvd : sigma 1 (7 ^ e7) ∣ sigma 1 n := by
    rw [hsn]; exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hbad57 : ((E % 5 != 0 && sigma 1 (7 ^ e7) % 5 == 0) ||
      (E % 7 != 0 && sigma 1 (5 ^ e5) % 7 == 0)) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨hE5, hm⟩ | ⟨hE7, hm⟩
    · exact not_dvd_sigma_of_excess hsig_eq h5n hE5 hs7_dvd (Nat.dvd_of_mod_eq_zero hm)
    · exact not_dvd_sigma_of_excess hsig_eq h7n hE7 hs5_dvd (Nat.dvd_of_mod_eq_zero hm)
  have hv5_7 : count5 5 (sigma 1 (7 ^ e7)) ≤ maxV5 :=
    hv5_bound _ ((count5_dvd 5 _).trans hs7_dvd)
  rw [if_neg (by rw [hbad57]; decide), if_neg (by omega)] at hchk
  have h11_1 : (11 : ℕ) = 11 ^ 1 := rfl
  have hs11_1 : (12 : ℕ) = sigma 1 (11 ^ 1) := by decide
  rw [h11_1, hs11_1] at hchk
  exact checkLoop11_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
    hpw hpr hr13 hfr hforb hv5_bound hmin7_le (le_refl 1) he11 hchk

lemma checkRange7_sound {n E maxV5 e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a7 : ℕ}, 1 ≤ a7 → a7 ≤ e7 →
      checkRange7 E maxV5 forb (5 ^ e5) (sigma 1 (5 ^ e5)) (7 ^ a7) (sigma 1 (7 ^ a7)) fuel = true → False
  | 0, _, _, _, h => by simp [checkRange7] at h
  | fuel + 1, a7, ha1, hae, hchk => by
    unfold checkRange7 at hchk
    have h7_le : 7 ^ a7 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) hae
    have h11_le : 11 ≤ 11 ^ e11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) he11
    have hlim_cur : 5 ^ e5 * 7 ^ a7 * 11 * min7Rest < LIMIT := by
      calc 5 ^ e5 * 7 ^ a7 * 11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7_le) h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a7 = e7
    · subst ha_eq
      exact checkOne57_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_bound hmin7_le hok
    · have ha_next : a7 + 1 ≤ e7 := by omega
      have hpow : 7 ^ a7 * 7 = 7 ^ (a7 + 1) := (pow_succ 7 a7).symm
      have hsp : sigma 1 (7 ^ a7) * 7 + 1 = sigma 1 (7 ^ (a7 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a7).symm
      rw [hpow, hsp] at hrec
      exact checkRange7_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_bound hmin7_le (by omega) ha_next hrec

lemma v5_bound_of_exp {n E e5 : ℕ} (hEpos : 0 < E) (hE58 : E ≤ 58)
    (hsig_eq : sigma 1 n = 2 * n + E) (h5pow : 5 ^ e5 ∣ n)
    (he5_gt : count5 5 E < e5) : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ count5 5 E := by
  intro k hk
  by_contra hgt
  have h1 : 5 ^ (count5 5 E + 1) ∣ sigma 1 n := (pow_dvd_pow 5 (by omega)).trans hk
  have h2 : 5 ^ (count5 5 E + 1) ∣ 2 * n :=
    ((pow_dvd_pow 5 (by omega)).trans h5pow).trans (dvd_mul_left n 2)
  have h3 : 5 ^ (count5 5 E + 1) ∣ E := (Nat.dvd_add_right h2).mp (hsig_eq ▸ h1)
  exact not_pow5_dvd_of_count5 5 E hEpos (by omega) h3

lemma v5_bound_99 {n : ℕ} (hn0 : n ≠ 0) (hlim : n < LIMIT) : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ 99 := by
  intro k hk
  by_contra hgt
  have h100 : 5 ^ 100 ∣ sigma 1 n := (pow_dvd_pow 5 (by omega)).trans hk
  have hsig_pos : 0 < sigma 1 n := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  have hle := Nat.le_of_dvd hsig_pos h100
  have hsig_lt : sigma 1 n < n * n + 1 := by
    rw [sigma_one_apply]
    have hcard : n.divisors.card ≤ n := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsum : ∑ d ∈ n.divisors, d ≤ ∑ _ ∈ n.divisors, n :=
      Finset.sum_le_sum fun d hd => Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    have : n.divisors.card * n ≤ n * n := Nat.mul_le_mul_right n hcard
    omega
  have hbig : LIMIT * LIMIT + 1 ≤ 5 ^ 100 := by decide
  have hnn : n * n < LIMIT * LIMIT := Nat.mul_lt_mul_of_lt_of_lt hlim hlim
  omega

lemma checkRange5_sound {n E e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a5 : ℕ}, 1 ≤ a5 → a5 ≤ e5 →
      checkRange5 E (count5 5 E) forb a5 (5 ^ a5) (sigma 1 (5 ^ a5)) fuel = true → False
  | 0, _, _, _, h => by simp [checkRange5] at h
  | fuel + 1, a5, ha1, hae, hchk => by
    unfold checkRange5 at hchk
    have h5_le : 5 ^ a5 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by omega) hae
    have h7_le : 7 ≤ 7 ^ e7 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 7) he7
    have h11_le : 11 ≤ 11 ^ e11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) he11
    have hlim_cur : 5 ^ a5 * 7 * 11 * min7Rest < LIMIT := by
      calc 5 ^ a5 * 7 * 11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5_le h7_le) h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a5 = e5
    · subst ha_eq
      have hv5_b : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ (if a5 > count5 5 E then count5 5 E else 99) := by
        split_ifs with hgt
        · exact v5_bound_of_exp hEpos hE58 hsig_eq
            (hn_eq ▸ ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)) hgt
        · exact v5_bound_99 (by
            have : 0 < min7Rest := by decide
            have hrem_pos : 0 < (rem.map (fun p => p ^ f p)).prod := by omega
            have : 0 < 5 ^ a5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod := by positivity
            omega) hlim
      have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
      have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
      rw [h7_1, hs7_1] at hok
      exact checkRange7_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_b hmin7_le (le_refl 1) he7 hok
    · have ha_next : a5 + 1 ≤ e5 := by omega
      have hpow : 5 ^ a5 * 5 = 5 ^ (a5 + 1) := (pow_succ 5 a5).symm
      have hsp : sigma 1 (5 ^ a5) * 5 + 1 = sigma 1 (5 ^ (a5 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a5).symm
      rw [hpow, hsp] at hrec
      exact checkRange5_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hmin7_le (by omega) ha_next hrec

lemma checkRange5E7Eq1_sound {n E e5 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ 1 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a5 : ℕ}, 1 ≤ a5 → a5 ≤ e5 →
      checkRange5E7Eq1 E (count5 5 E) forb a5 (5 ^ a5) (sigma 1 (5 ^ a5)) fuel = true → False
  | 0, _, _, _, h => by simp [checkRange5E7Eq1] at h
  | fuel + 1, a5, ha1, hae, hchk => by
    unfold checkRange5E7Eq1 at hchk
    have h5_le : 5 ^ a5 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by omega) hae
    have h11_le : 11 ≤ 11 ^ e11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) he11
    have hlim_cur : 5 ^ a5 * 7 * 11 * min7Rest < LIMIT := by
      calc 5 ^ a5 * 7 * 11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ 1 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod := by
            rw [pow_one]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h5_le) h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a5 = e5
    · subst ha_eq
      have hv5_b : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ (if a5 > count5 5 E then count5 5 E else 99) := by
        split_ifs with hgt
        · exact v5_bound_of_exp hEpos hE58 hsig_eq
            (hn_eq ▸ ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)) hgt
        · exact v5_bound_99 (by
            have : 0 < min7Rest := by decide
            have hrem_pos : 0 < (rem.map (fun p => p ^ f p)).prod := by omega
            have : 0 < 5 ^ a5 * 7 ^ 1 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod := by positivity
            omega) hlim
      have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
      have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
      rw [h7_1, hs7_1] at hok
      exact checkOne57_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 (le_refl 1) he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_b hmin7_le hok
    · have ha_next : a5 + 1 ≤ e5 := by omega
      have hpow : 5 ^ a5 * 5 = 5 ^ (a5 + 1) := (pow_succ 5 a5).symm
      have hsp : sigma 1 (5 ^ a5) * 5 + 1 = sigma 1 (5 ^ (a5 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a5).symm
      rw [hpow, hsp] at hrec
      exact checkRange5E7Eq1_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he11 hrem_len
        hpw hpr hr13 hfr hforb hmin7_le (by omega) ha_next hrec


-- ==============================================================================
-- Section 8: Computational small-excess certificates & main theorem
-- ==============================================================================

set_option maxRecDepth 20000 in
theorem chk_E14 : checkRange5 14 0 [13] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E22 : checkRange5 22 0 [17] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E26 : checkRange7 26 0 [19] 5 6 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E34 : checkRange5 34 0 [17, 23, 29] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E38 : checkRange7 38 0 [31, 37] 5 6 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E50_13 : checkRange5E7Eq1 50 2 [31, 37, 43, 13] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E50_17 : checkRange5E7Eq1 50 2 [31, 37, 43, 17] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E50_19 : checkRange5E7Eq1 50 2 [31, 37, 43, 19] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E2_e1 : checkRange7 2 0 [] 5 6 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E2_e2 : checkRange7 2 0 [] 25 31 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E2_ge3 : checkRange5 2 0 [] 3 125 156 12 = true := by decide

theorem chk_E2 : checkRange5 2 0 [] 1 5 6 14 = true := by
  have h1 : 5 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 25 * 7 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E2_e1, ?_⟩
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E2_e2, chk_E2_ge3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_1 : checkOne57 10 99 [] 5 6 7 8 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_2 : checkOne57 10 99 [] 5 6 49 57 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_3 : checkOne57 10 99 [] 5 6 343 400 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_ge4 : checkRange7 10 99 [] 5 6 2401 2801 9 = true := by decide

theorem chk_E10_e1 : checkRange7 10 99 [] 5 6 7 8 12 = true := by
  have h1 : 5 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 5 * 49 * 11 * min7Rest < LIMIT := by decide
  have h3 : 5 * 343 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1_7_1, ?_⟩
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1_7_2, ?_⟩
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1_7_3, chk_E10_e1_7_ge4⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem chk_E10_e2_7_1 : checkOne57 10 1 [] 25 31 7 8 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e2_7_2 : checkOne57 10 1 [] 25 31 49 57 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e2_7_ge3 : checkRange7 10 1 [] 25 31 343 400 10 = true := by decide

theorem chk_E10_e2 : checkRange7 10 1 [] 25 31 7 8 12 = true := by
  have h1 : 25 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 25 * 49 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e2_7_1, ?_⟩
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e2_7_2, chk_E10_e2_7_ge3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_ge3 : checkRange5 10 1 [] 3 125 156 12 = true := by decide

theorem chk_E10 : checkRange5 10 1 [] 1 5 6 14 = true := by
  have h1 : 5 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 25 * 7 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1, ?_⟩
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e2, chk_E10_ge3⟩

lemma pseudoperfect_of_list_subset {n : ℕ} (ha : n.Abundant) {ds : List ℕ}
    (hnd : ds.Nodup) (hsub : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ds.sum = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (t := ds.toFinset) ha ?_ ?_
  · intro d hd
    obtain ⟨h1, h2⟩ := hsub d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨h1, h2⟩
  · rw [← list_sum_eq_toFinset_sum hnd, hsum]

lemma prod_factorization_eq_split {n : ℕ} (hn0 : n ≠ 0) {l : List ℕ}
    (hnd : l.Nodup) (heq : l.toFinset = n.primeFactors) :
    n = (l.map (fun p => p ^ n.factorization p)).prod := by
  have h1 : ∀ (L : List ℕ), L.Nodup →
      (L.map (fun p => p ^ n.factorization p)).prod = ∏ p ∈ L.toFinset, p ^ n.factorization p := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hL
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simpa using hna), ih hnd']
  rw [h1 l hnd, heq]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]

set_option maxHeartbeats 600000 in
lemma handle_bad_small_E {n E : ℕ} {rem : List ℕ}
    (hn_lim : n < LIMIT) (hn0 : n ≠ 0) (hn_big : 1000 < n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n)
    (hsort : n.primeFactors.sort (· ≤ ·) = 5 :: 7 :: 11 :: rem)
    (hpw_all : (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·))
    (hpr_all : ∀ p ∈ n.primeFactors.sort (· ≤ ·), p.Prime)
    (hrem_len : rem.length = 7)
    (hE_def : E = ∑ d ∈ n.divisors, d - 2 * n)
    (hE_in : E ∈ [2, 10, 14, 22, 26, 34, 38, 50]) : n.Pseudoperfect := by
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hsig_eq : sigma 1 n = 2 * n + E := by rw [sigma_one_apply, hE_def]; omega
  set f := fun p => n.factorization p
  have hnd_all : (5 :: 7 :: 11 :: rem).Nodup := hsort ▸ Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hto_all : (5 :: 7 :: 11 :: rem).toFinset = n.primeFactors := by
    rw [← hsort]; ext p; simp
  have hn_eq_raw := prod_factorization_eq_split hn0 hnd_all hto_all
  have hn_eq : n = 5 ^ f 5 * 7 ^ f 7 * 11 ^ f 11 * (rem.map (fun p => p ^ f p)).prod := by
    simpa [List.map_cons, List.prod_cons, mul_assoc] using hn_eq_raw
  have he5 : 1 ≤ f 5 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp h5
  have he7 : 1 ≤ f 7 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp h7
  have he11 : 1 ≤ f 11 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp h11
  have hpw_all' := hsort ▸ hpw_all
  have hpw_rem : rem.Pairwise (· < ·) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_all').2).2).2
  have hpr_rem : ∀ p ∈ rem, p.Prime := fun p hp => hpr_all p (by rw [hsort]; simp [hp])
  have hr13 : ∀ p ∈ rem, 13 ≤ p := by
    intro p hp
    have hgt11 : 11 < p :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_all').2).2).1 p hp
    have hpp := hpr_rem p hp
    by_contra hlt13; interval_cases p; exact absurd hpp (by decide)
  have hfr : ∀ p ∈ rem, 1 ≤ f p := fun p hp => by
    have hmem : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp [hp])
    exact (Nat.Prime.dvd_iff_one_le_factorization (hpr_rem p hp) hn0).mp (Nat.dvd_of_mem_primeFactors hmem)
  have hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod := by
    have hf2 := forall2_ge_of_chainOk smallPrimes_chainOk hpw_rem hpr_rem (by simp [smallPrimes, hrem_len])
      (fun a b ha hb => by simp [smallPrimes] at ha; subst ha; exact hr13 b (List.mem_of_head? hb))
    rw [hrem_len] at hf2
    have h1 : (smallPrimes.take 7).prod ≤ rem.prod := prod_le_of_forall2 hf2
    have h2 : min7Rest = (smallPrimes.take 7).prod := by unfold min7Rest; rw [listProdDen_eq]
    rw [h2]
    exact h1.trans (list_prod_pow_ge_prod hfr)
  have hnot_mem_of_not_dvd : ∀ p, ¬ p ∣ n → p ∉ rem := by
    intro p hndvd hmem
    have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp [hmem])
    exact hndvd (Nat.dvd_of_mem_primeFactors hpm)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE_in
  rcases hE_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- E = 2
    exfalso
    exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
      hrem_len hpw_rem hpr_rem hr13 hfr (fun p _ => by simp) hmin7_le (le_refl 1) he5 chk_E2
  · -- E = 10
    exfalso
    exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
      hrem_len hpw_rem hpr_rem hr13 hfr (fun p _ => by simp) hmin7_le (le_refl 1) he5 chk_E10
  · -- E = 14
    by_cases h13 : 13 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [1, 13]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · exfalso
      have hforb : ∀ p ∈ rem, p ∉ [13] := fun p hp h => by rw [List.mem_singleton] at h; subst h; exact hnot_mem_of_not_dvd 13 h13 hp
      exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
        hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E14
  · -- E = 22
    by_cases h17 : 17 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [5, 17]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · exfalso
      have hforb : ∀ p ∈ rem, p ∉ [17] := fun p hp h => by rw [List.mem_singleton] at h; subst h; exact hnot_mem_of_not_dvd 17 h17 hp
      exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
        hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E22
  · -- E = 26
    by_cases h19 : 19 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [7, 19]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h25 : 25 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [1, 25]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · exfalso
        have hf5_eq1 : f 5 = 1 := by
          by_contra hne1
          have h2 : 2 ≤ f 5 := by omega
          have h52 : 5 ^ 2 ∣ n := ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mpr h2)
          exact h25 (by simpa using h52)
        have hforb : ∀ p ∈ rem, p ∉ [19] := fun p hp h => by rw [List.mem_singleton] at h; subst h; exact hnot_mem_of_not_dvd 19 h19 hp
        have hv5_b := v5_bound_of_exp (E := 26) (e5 := 1) (by omega) (by omega) hsig_eq (by simpa using h5) (by decide)
        rw [hf5_eq1] at hn_eq he5
        have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
        have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
        have h5_1 : (5 : ℕ) = 5 ^ 1 := rfl
        have hs5_1 : (6 : ℕ) = sigma 1 (5 ^ 1) := by decide
        have hchk := chk_E26
        rw [h5_1, hs5_1, h7_1, hs7_1] at hchk
        exact checkRange7_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq (le_refl 1) he7 he11
          hrem_len hpw_rem hpr_rem hr13 hfr hforb hv5_b hmin7_le (le_refl 1) he7 hchk
  · -- E = 34
    by_cases h17 : 17 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [1, 5, 11, 17]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h23 : 23 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [11, 23]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · by_cases h29 : 29 ∣ n
        · exact pseudoperfect_of_list_subset ha (ds := [5, 29]) (by decide)
            (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
        · exfalso
          have hforb : ∀ p ∈ rem, p ∉ [17, 23, 29] := by
            intro p hp hmem; simp at hmem
            rcases hmem with rfl | rfl | rfl
            · exact hnot_mem_of_not_dvd 17 h17 hp
            · exact hnot_mem_of_not_dvd 23 h23 hp
            · exact hnot_mem_of_not_dvd 29 h29 hp
          exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
            hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E34
  · -- E = 38
    by_cases h31 : 31 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [7, 31]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h37 : 37 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [1, 37]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · by_cases h25 : 25 ∣ n
        · exact pseudoperfect_of_list_subset ha (ds := [1, 5, 7, 25]) (by decide)
            (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
        · exfalso
          have hf5_eq1 : f 5 = 1 := by
            by_contra hne1
            have h2 : 2 ≤ f 5 := by omega
            have h52 : 5 ^ 2 ∣ n := ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mpr h2)
            exact h25 (by simpa using h52)
          have hforb : ∀ p ∈ rem, p ∉ [31, 37] := by
            intro p hp hmem; simp at hmem
            rcases hmem with rfl | rfl
            · exact hnot_mem_of_not_dvd 31 h31 hp
            · exact hnot_mem_of_not_dvd 37 h37 hp
          have hv5_b := v5_bound_of_exp (E := 38) (e5 := 1) (by omega) (by omega) hsig_eq (by simpa using h5) (by decide)
          rw [hf5_eq1] at hn_eq he5
          have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
          have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
          have h5_1 : (5 : ℕ) = 5 ^ 1 := rfl
          have hs5_1 : (6 : ℕ) = sigma 1 (5 ^ 1) := by decide
          have hchk := chk_E38
          rw [h5_1, hs5_1, h7_1, hs7_1] at hchk
          exact checkRange7_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq (le_refl 1) he7 he11
            hrem_len hpw_rem hpr_rem hr13 hfr hforb hv5_b hmin7_le (le_refl 1) he7 hchk
  · -- E = 50
    by_cases h31 : 31 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [1, 7, 11, 31]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h37 : 37 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [1, 5, 7, 37]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · by_cases h43 : 43 ∣ n
        · exact pseudoperfect_of_list_subset ha (ds := [7, 43]) (by decide)
            (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
        · by_cases h49 : 49 ∣ n
          · exact pseudoperfect_of_list_subset ha (ds := [1, 49]) (by decide)
              (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
          · have hf7_eq1 : f 7 = 1 := by
              by_contra hne1
              have h2 : 2 ≤ f 7 := by omega
              have h72 : 7 ^ 2 ∣ n := ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mpr h2)
              exact h49 (by simpa using h72)
            rw [hf7_eq1] at hn_eq
            by_cases h13 : 13 ∣ n
            · by_cases h17 : 17 ∣ n
              · by_cases h19 : 19 ∣ n
                · exact pseudoperfect_of_list_subset ha (ds := [1, 13, 17, 19]) (by decide)
                    (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
                · exfalso
                  have hforb : ∀ p ∈ rem, p ∉ [31, 37, 43, 19] := by
                    intro p hp hmem; simp at hmem
                    rcases hmem with rfl | rfl | rfl | rfl
                    · exact hnot_mem_of_not_dvd 31 h31 hp
                    · exact hnot_mem_of_not_dvd 37 h37 hp
                    · exact hnot_mem_of_not_dvd 43 h43 hp
                    · exact hnot_mem_of_not_dvd 19 h19 hp
                  exact checkRange5E7Eq1_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he11
                    hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E50_19
              · exfalso
                have hforb : ∀ p ∈ rem, p ∉ [31, 37, 43, 17] := by
                  intro p hp hmem; simp at hmem
                  rcases hmem with rfl | rfl | rfl | rfl
                  · exact hnot_mem_of_not_dvd 31 h31 hp
                  · exact hnot_mem_of_not_dvd 37 h37 hp
                  · exact hnot_mem_of_not_dvd 43 h43 hp
                  · exact hnot_mem_of_not_dvd 17 h17 hp
                exact checkRange5E7Eq1_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he11
                  hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E50_17
            · exfalso
              have hforb : ∀ p ∈ rem, p ∉ [31, 37, 43, 13] := by
                intro p hp hmem; simp at hmem
                rcases hmem with rfl | rfl | rfl | rfl
                · exact hnot_mem_of_not_dvd 31 h31 hp
                · exact hnot_mem_of_not_dvd 37 h37 hp
                · exact hnot_mem_of_not_dvd 43 h43 hp
                · exact hnot_mem_of_not_dvd 13 h13 hp
              exact checkRange5E7Eq1_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he11
                hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E50_13

lemma forall2_take {α β : Type*} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β} (k : ℕ),
    List.Forall₂ R l1 l2 → List.Forall₂ R (l1.take k) (l2.take k)
  | _, _, 0, _ => by simp
  | [], [], _ + 1, _ => by simp
  | a :: as, b :: bs, k + 1, List.Forall₂.cons h hr => List.Forall₂.cons h (forall2_take k hr)

lemma forall2_drop {α β : Type*} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β} (k : ℕ),
    List.Forall₂ R l1 l2 → List.Forall₂ R (l1.drop k) (l2.drop k)
  | _, _, 0, h => h
  | [], [], _ + 1, _ => by simp
  | _ :: _, _ :: _, k + 1, List.Forall₂.cons _ hr => forall2_drop k hr

lemma list_prod_sq : ∀ (l : List ℕ), l.prod ^ 2 = (l.map (fun p => p ^ 2)).prod
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, ← list_prod_sq as]
    ring

lemma mem_erase_ne_of_nodup {a x : ℕ} : ∀ {l : List ℕ}, l.Nodup → x ∈ l.erase a → x ≠ a
  | [], _, hx => by simp at hx
  | b :: bs, hnd, hx => by
    obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head] at hx
      intro hxa; subst hxa; exact hnb hx
    · rw [List.erase_cons_tail (by simp [hba])] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hba
      · exact mem_erase_ne_of_nodup hnd' hx'

lemma mod4_of_four_dvd_and_odd {n S : ℕ} (h4 : 4 ∣ S) (ho : Odd n) (hab : 2 * n < S) :
    (S - 2 * n) % 4 = 2 := by
  obtain ⟨k, rfl⟩ := h4
  obtain ⟨m, rfl⟩ := ho
  omega

set_option maxHeartbeats 800000 in
theorem odd_weird_ten_with11 :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 10 → 11 ∣ n → n.Pseudoperfect := by
  intro n hn ho ha hprim h3 hcard h11
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  obtain ⟨P6, p6, p7, p8, q, hP6mem, hsort, hpr, hpw, h5, h7⟩ :=
    classify_support_ten_with11 ho ha h3 hcard h11
  set ps := n.primeFactors.sort (· ≤ ·)
  -- Find coreSpec matching P6
  have hany := (List.all_eq_true.mp validPrefixes6_in_coreSpecs) P6 hP6mem
  rw [List.any_eq_true] at hany
  obtain ⟨⟨csP, C, bad⟩, hcs_mem, hcs_eq⟩ := hany
  simp only [beq_iff_eq] at hcs_eq
  subst csP
  have hmeta := (List.all_eq_true.mp coreSpecs_allOk) (P6, C, bad) hcs_mem
  simp only [coreSpecMetaOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at hmeta
  obtain ⟨⟨⟨⟨hu_ge, hC_le⟩, hP6_bounds⟩, hbad_sub⟩, hchk_core⟩ := hmeta
  have hP6_pr : ∀ p ∈ P6, p.Prime := fun p hp => hpr p (by rw [hsort]; simp [hp])
  have hP6_pw_lt : P6.Pairwise (· < ·) := (List.pairwise_append.mp (hsort ▸ hpw)).1
  have hP6_pw_ne : P6.Pairwise (· ≠ ·) := hP6_pw_lt.imp (fun h => ne_of_lt h)
  have hc : CoreCert P6.prod C bad :=
    coreCert_of_check hP6_pw_ne hP6_pr hu_ge hC_le hchk_core
  -- Extract properties of p6, p7, p8, q and P9 = P6 ++ [p6, p7, p8]
  set P9 := P6 ++ [p6, p7, p8]
  have hsort9 : ps = P9 ++ [q] := by rw [hsort]; simp [P9]
  have htail_pw : ([p6, p7, p8, q] : List ℕ).Pairwise (· < ·) :=
    (List.pairwise_append.mp (hsort ▸ hpw)).2.1
  have hcross_pw : ∀ a ∈ P6, ∀ b ∈ ([p6, p7, p8, q] : List ℕ), a < b :=
    (List.pairwise_append.mp (hsort ▸ hpw)).2.2
  have hp6_pr : p6.Prime := hpr p6 (by rw [hsort]; simp)
  have hp7_pr : p7.Prime := hpr p7 (by rw [hsort]; simp)
  have hp8_pr : p8.Prime := hpr p8 (by rw [hsort]; simp)
  have hq_pr : q.Prime := hpr q (by rw [hsort]; simp)
  have hp67 : p6 < p7 := (List.pairwise_cons.mp htail_pw).1 p7 (by simp)
  have hp78 : p7 < p8 := (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw).2).1 p8 (by simp)
  have hp8q : p8 < q := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw).2).2).1 q (by simp)
  -- Split n = w * q ^ e
  set e := n.factorization q
  have hq_mem_pf : q ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (show q ∈ ps by rw [hsort]; simp)
  have hq_dvd_n : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem_pf
  have he : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hq_pr hn0).mp hq_dvd_n
  set w := ordCompl[q] n
  have hn_eq : n = w * q ^ e := by
    rw [mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hqw : ¬ q ∣ w := Nat.not_dvd_ordCompl hq_pr hn0
  have hw_pos : 0 < w := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn0).ne'
  have hw_dvd_n : w ∣ n := hn_eq ▸ dvd_mul_right w _
  have hw_odd : Odd w := by
    rw [Nat.odd_iff]; by_contra h2
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((Nat.dvd_of_mod_eq_zero (by omega)).trans hw_dvd_n))
  have hw3 : ¬ 3 ∣ w := fun h => h3 (h.trans hw_dvd_n)
  -- Lower bounds on P6, p6, p7, p8, q from ps >= [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  have hps_ge10 : List.Forall₂ (· ≤ ·) [5, 7, 11, 13, 17, 19, 23, 29, 31, 37] ps := by
    have hch10 : chainOk [5, 7, 11, 13, 17, 19, 23, 29, 31, 37] = true := by decide
    have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
    have hge5 : ∀ p ∈ ps, 5 ≤ p := by
      intro p hp
      have hpm := (Finset.mem_sort (· ≤ ·)).mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpd := Nat.dvd_of_mem_primeFactors hpm
      have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
      have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
      have := hpp.two_le
      by_contra hlt5; interval_cases p <;> first | exact hp2 rfl | exact hp3 rfl | exact absurd hpp (by decide)
    have hf := forall2_ge_of_chainOk hch10 hpw hpr (by simp [hlen10])
      (fun a b ha hb => by simp at ha; subst ha; exact hge5 b (List.mem_of_head? hb))
    simpa [hlen10] using hf
  have hP9_prod_ge : 33426748355 ≤ P9.prod := by
    have hf9 : List.Forall₂ (· ≤ ·) [5, 7, 11, 13, 17, 19, 23, 29, 31] P9 := by
      have h := forall2_take 9 hps_ge10
      have hP9_len : P9.length = 9 := by
        have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
        rw [hsort9] at hlen10; simp at hlen10; omega
      have htk : ps.take 9 = P9 := by rw [hsort9, List.take_left' hP9_len]
      rw [htk] at h; simpa using h
    have hp := prod_le_of_forall2 hf9
    have hval : ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).prod = 33426748355 := by decide
    omega
  have hq37 : 37 ≤ q := by
    have h := forall2_drop 9 hps_ge10
    have hP9_len : P9.length = 9 := by
      have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
      rw [hsort9] at hlen10; simp at hlen10; omega
    have hdp : ps.drop 9 = [q] := by rw [hsort9, List.drop_left' hP9_len]
    rw [hdp] at h; simpa using h
  have hp6_ge23 : 23 ≤ p6 := by
    have h := forall2_drop 6 hps_ge10
    have hP6_len : P6.length = 6 := by
      have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
      rw [hsort] at hlen10; simp at hlen10; omega
    have hdp : ps.drop 6 = [p6, p7, p8, q] := by rw [hsort, List.drop_left' hP6_len]
    rw [hdp] at h
    cases h with | cons h1 _ => exact h1
  have hp7_ge29 : 29 ≤ p7 := by
    have h := forall2_drop 7 hps_ge10
    have hP6_len : P6.length = 6 := by
      have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
      rw [hsort] at hlen10; simp at hlen10; omega
    have hdp : ps.drop 7 = [p7, p8, q] := by
      have : ps = (P6 ++ [p6]) ++ [p7, p8, q] := by rw [hsort]; simp
      rw [this, List.drop_left' (by simp [hP6_len])]
    rw [hdp] at h
    cases h with | cons h1 _ => exact h1
  -- Split w = w6 * p6^e6 * p7^e7 * p8^e8
  have hnd_all : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hto_all : ps.toFinset = n.primeFactors := by ext p; simp [ps]
  have hn_prod := prod_factorization_eq_split hn0 hnd_all hto_all
  rw [hsort] at hn_prod
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at hn_prod
  set w6 := (P6.map (fun p => p ^ n.factorization p)).prod
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  have he6 : 1 ≤ e6 := (Nat.Prime.dvd_iff_one_le_factorization hp6_pr hn0).mp
    (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p6 ∈ ps by rw [hsort]; simp)))
  have he7 : 1 ≤ e7 := (Nat.Prime.dvd_iff_one_le_factorization hp7_pr hn0).mp
    (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p7 ∈ ps by rw [hsort]; simp)))
  have he8 : 1 ≤ e8 := (Nat.Prime.dvd_iff_one_le_factorization hp8_pr hn0).mp
    (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p8 ∈ ps by rw [hsort]; simp)))
  have hw_split : w = w6 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
    have hqe_pos : 0 < q ^ e := pow_pos hq_pr.pos e
    have hmul : w * q ^ e = (w6 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * q ^ e := by
      rw [← hn_eq]; convert hn_prod using 1; ring
    exact mul_right_cancel₀ hqe_pos.ne' hmul
  -- Divisibility & bounds on u = P6.prod, w6, w7, w8, w
  set u := P6.prod
  have hu_dvd_w6 : u ∣ w6 := by
    apply list_prod_dvd_of_prime_dvd hP6_pw_ne hP6_pr
    intro p hp
    have hfp : 1 ≤ n.factorization p := (Nat.Prime.dvd_iff_one_le_factorization (hP6_pr p hp) hn0).mp
      (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p ∈ ps by rw [hsort]; simp [hp])))
    have hmem : p ^ n.factorization p ∈ P6.map (fun x => x ^ n.factorization x) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact (dvd_pow_self p (by omega)).trans (List.dvd_prod hmem)
  have hu_odd : Odd u := by
    have hu_dvd_n : u ∣ n := hu_dvd_w6.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (hw_split ▸ hw_dvd_n))))
    rw [Nat.odd_iff]; by_contra h2
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((Nat.dvd_of_mod_eq_zero (by omega)).trans hu_dvd_n))
  have hu3 : ¬ 3 ∣ u := fun h => h3 (h.trans (hu_dvd_w6.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (hw_split ▸ hw_dvd_n))))))
  have hu_sqf : Squarefree u := core_squarefree hP6_pw_ne hP6_pr
  have hw6_pos : 0 < w6 := List.prod_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hP6_pr x hx).pos _
  have hw6_ge : 1616615 ≤ w6 := le_trans hu_ge (Nat.le_of_dvd hw6_pos hu_dvd_w6)
  have hprime_dvd_w6_mem : ∀ p, p.Prime → p ∣ w6 → p ∈ P6 := by
    intro p hp hdvd
    have hnd6 : P6.Nodup := (List.nodup_append.mp (hsort ▸ hnd_all)).1
    have hprod_fin : ∀ (L : List ℕ), L.Nodup →
        (L.map (fun x => x ^ n.factorization x)).prod = ∏ x ∈ L.toFinset, x ^ n.factorization x := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hL
        rw [List.map_cons, List.prod_cons, List.toFinset_cons,
          Finset.prod_insert (by simpa using hna), ih hnd']
    have h2 : w6 = ∏ x ∈ P6.toFinset, x ^ n.factorization x := hprod_fin P6 hnd6
    rw [h2] at hdvd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finset_prod_iff hp.prime (fun x => x ^ n.factorization x)).mp hdvd
    have hxP6 : x ∈ P6 := List.mem_toFinset.mp hx
    have hpeq : p = x := (Nat.prime_dvd_prime_iff_eq hp (hP6_pr x hxP6)).mp (hp.dvd_of_dvd_pow hpx)
    exact hpeq ▸ hxP6
  have hw6_primes : ∀ p, p.Prime → p ∣ w6 → 5 ≤ p ∧ p ≤ 53 := by
    intro p hp hdvd
    have hb := hP6_bounds p (hprime_dvd_w6_mem p hp hdvd)
    exact hb
  -- Lift coverage: u -> w6 -> w7 -> w8 -> w
  set r6 := w6 / u
  have hw6_eq : w6 = u * r6 := (Nat.mul_div_cancel' hu_dvd_w6).symm
  have hr6_pos : 0 < r6 :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hw6_eq; exact hw6_pos.ne' hw6_eq
  have hr6_primes : ∀ p, p.Prime → p ∣ r6 → 5 ≤ p ∧ p ≤ 53 :=
    fun p hp hpr' => hw6_primes p hp (hw6_eq ▸ dvd_mul_of_dvd_right hpr' u)
  obtain ⟨hs_w6, hcov_w6⟩ := cover_mul_smooth hc hu_odd hu3 hu_sqf hr6_pos hr6_primes
  rw [← hw6_eq] at hs_w6 hcov_w6
  have hw6_odd : Odd w6 := by
    have h : w6 ∣ w := hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    rw [Nat.odd_iff]; by_contra h2
    exact (Nat.not_even_iff_odd.mpr hw_odd) (even_iff_two_dvd.mpr ((Nat.dvd_of_mod_eq_zero (by omega)).trans h))
  have hw6_3 : ¬ 3 ∣ w6 := fun h => hw3 (h.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))))
  have hp6_not_w6 : ¬ p6 ∣ w6 := fun h => lt_irrefl p6 (hcross_pw p6 (hprime_dvd_w6_mem p6 hp6_pr h) p6 (by simp))
  have hp7_not_w6 : ¬ p7 ∣ w6 := fun h => lt_irrefl p7 (hcross_pw p7 (hprime_dvd_w6_mem p7 hp7_pr h) p7 (by simp))
  have hp8_not_w6 : ¬ p8 ∣ w6 := fun h => lt_irrefl p8 (hcross_pw p8 (hprime_dvd_w6_mem p8 hp8_pr h) p8 (by simp))
  -- Bounds on p6, p7, p8 from n < 10^21
  have hp6_le : p6 ≤ 4989 := by
    by_contra hgt
    have hp6_ge : 4990 ≤ p6 := by omega
    have h1 : 1616615 * 4990 * 4990 * 4990 * 4990 ≤ w6 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * q ^ e := by
      have h6 : 4990 ≤ p6 ^ e6 := hp6_ge.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp6_pr.pos he6)
      have h7' : 4990 ≤ p7 ^ e7 := (by omega : 4990 ≤ p7).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp7_pr.pos he7)
      have h8' : 4990 ≤ p8 ^ e8 := (by omega : 4990 ≤ p8).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp8_pr.pos he8)
      have hq' : 4990 ≤ q ^ e := (by omega : 4990 ≤ q).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos he)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h6) h7') h8') hq'
    have hbig : 10 ^ 21 ≤ 1616615 * 4990 * 4990 * 4990 * 4990 := by decide
    rw [← hw_split, ← hn_eq] at h1
    omega
  set w7 := w6 * p6 ^ e6
  have hw7_ge : 37182145 ≤ w7 := by
    have h6 : 23 ≤ p6 ^ e6 := hp6_ge23.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp6_pr.pos he6)
    have : 1616615 * 23 ≤ w6 * p6 ^ e6 := Nat.mul_le_mul hw6_ge h6
    omega
  have hp7_le : p7 ≤ 29960 := by
    by_contra hgt
    have hp7_ge : 29961 ≤ p7 := by omega
    have h1 : 37182145 * 29961 * 29961 * 29961 ≤ w7 * p7 ^ e7 * p8 ^ e8 * q ^ e := by
      have h7' : 29961 ≤ p7 ^ e7 := hp7_ge.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp7_pr.pos he7)
      have h8' : 29961 ≤ p8 ^ e8 := (by omega : 29961 ≤ p8).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp8_pr.pos he8)
      have hq' : 29961 ≤ q ^ e := (by omega : 29961 ≤ q).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos he)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw7_ge h7') h8') hq'
    have hbig : 10 ^ 21 ≤ 37182145 * 29961 * 29961 * 29961 := by decide
    have heq_n : w7 * p7 ^ e7 * p8 ^ e8 * q ^ e = n := by rw [hn_eq, hw_split]
    omega
  set w8 := w7 * p7 ^ e7
  have hw8_ge : 1078282205 ≤ w8 := by
    have h7' : 29 ≤ p7 ^ e7 := hp7_ge29.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp7_pr.pos he7)
    have : 37182145 * 29 ≤ w7 * p7 ^ e7 := Nat.mul_le_mul hw7_ge h7'
    omega
  have hp8_le : p8 ≤ 963020 := by
    by_contra hgt
    have hp8_ge : 963021 ≤ p8 := by omega
    have h1 : 1078282205 * 963021 * 963021 ≤ w8 * p8 ^ e8 * q ^ e := by
      have h8' : 963021 ≤ p8 ^ e8 := hp8_ge.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp8_pr.pos he8)
      have hq' : 963021 ≤ q ^ e := (by omega : 963021 ≤ q).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos he)
      exact Nat.mul_le_mul (Nat.mul_le_mul hw8_ge h8') hq'
    have hbig : 10 ^ 21 ≤ 1078282205 * 963021 * 963021 := by decide
    have heq_n : w8 * p8 ^ e8 * q ^ e = n := by rw [hn_eq, hw_split]
    omega
  -- Lift w6 -> w7 -> w8 -> w
  obtain ⟨hs_w7, hcov_w7⟩ := cover_mul_prime_pow hc hu_dvd_w6 hw6_odd hw6_3 hp6_pr hp6_not_w6
    (by omega) he6 (by omega) hs_w6 hcov_w6
  have hw7_odd : Odd w7 := hw6_odd.mul (hp6_pr.odd_of_ne_two (by omega)).pow
  have hw7_3 : ¬ 3 ∣ w7 := fun h => hw3 (h.trans (hw_split ▸ (dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hp7_not_w7 : ¬ p7 ∣ w7 := fun h => by
    rcases hp7_pr.dvd_mul.mp h with h1 | h2
    · exact hp7_not_w6 h1
    · have := (Nat.prime_dvd_prime_iff_eq hp7_pr hp6_pr).mp (hp7_pr.dvd_of_dvd_pow h2); omega
  obtain ⟨hs_w8, hcov_w8⟩ := cover_mul_prime_pow hc (hu_dvd_w6.trans (dvd_mul_right w6 _))
    hw7_odd hw7_3 hp7_pr hp7_not_w7 (by omega) he7 (by omega) hs_w7 hcov_w7
  have hw8_odd : Odd w8 := hw7_odd.mul (hp7_pr.odd_of_ne_two (by omega)).pow
  have hw8_3 : ¬ 3 ∣ w8 := fun h => hw3 (h.trans (hw_split ▸ dvd_mul_right _ _))
  have hp8_not_w8 : ¬ p8 ∣ w8 := fun h => by
    rcases hp8_pr.dvd_mul.mp h with h1 | h2
    · rcases hp8_pr.dvd_mul.mp h1 with h1a | h1b
      · exact hp8_not_w6 h1a
      · have := (Nat.prime_dvd_prime_iff_eq hp8_pr hp6_pr).mp (hp8_pr.dvd_of_dvd_pow h1b); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp8_pr hp7_pr).mp (hp8_pr.dvd_of_dvd_pow h2); omega
  obtain ⟨hs_w, hcov_w⟩ := cover_mul_prime_pow hc
    ((hu_dvd_w6.trans (dvd_mul_right w6 _)).trans (dvd_mul_right w7 _))
    hw8_odd hw8_3 hp8_pr hp8_not_w8 (by omega) he8 (by omega) hs_w8 hcov_w8
  rw [← hw_split] at hs_w hcov_w
  -- Parity: P9.prod^2 > 10^21 => at least one prime in P9 has odd exponent (2 | sigma(w)),
  -- and at least two primes in ps have odd exponent (4 | sigma(n) => E % 4 = 2)
  have hP9_pr : ∀ p ∈ P9, p.Prime := fun p hp => hpr p (by rw [hsort9]; simp [hp])
  have hP9_pw_lt : P9.Pairwise (· < ·) := (List.pairwise_append.mp (hsort9 ▸ hpw)).1
  have hP9_pw_ne : P9.Pairwise (· ≠ ·) := hP9_pw_lt.imp (fun h => ne_of_lt h)
  have hP9_dvd_w : ∀ p ∈ P9, p ∣ w := by
    intro p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (show p ∈ ps by rw [hsort9]; simp [hp])
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
    have hne : p ≠ q := ne_of_lt ((List.pairwise_append.mp (hsort9 ▸ hpw)).2.2 p hp q (by simp))
    have hcop : Nat.Coprime p (q ^ e) := ((Nat.coprime_primes (hP9_pr p hp) hq_pr).mpr hne).pow_right e
    exact hcop.dvd_of_dvd_mul_right (hn_eq ▸ hpd)
  have hP9_odd_ex : ∃ p ∈ P9, ¬ 2 ∣ w.factorization p := by
    by_contra hall
    push_neg at hall
    have hsq_dvd : P9.prod ^ 2 ∣ w := by
      rw [list_prod_sq]
      have h1 : ∀ p ∈ P9, p ^ 2 ∣ w := fun p hp => by
        have hpp := hP9_pr p hp
        have h1le : 1 ≤ w.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hpp hw_pos.ne').mp (hP9_dvd_w p hp)
        have h2d := hall p hp
        have h2le : 2 ≤ w.factorization p := by obtain ⟨k, hk⟩ := h2d; omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization hpp hw_pos.ne').mpr h2le
      clear hall
      have hcop_sq : ∀ {l : List ℕ}, l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ^ 2 ∣ w) →
          (l.map (fun p => p ^ 2)).prod ∣ w := by
        intro l
        induction l with
        | nil => intros; simp
        | cons a as ih =>
          intro hpwl hprl hdl
          simp only [List.map_cons, List.prod_cons]
          have hcop : Nat.Coprime (a ^ 2) (as.map (fun p => p ^ 2)).prod := by
            apply coprime_list_prod_right
            intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact ((Nat.coprime_primes (hprl a (by simp)) (hprl x (by simp [hx]))).mpr
              ((List.pairwise_cons.mp hpwl).1 x hx)).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (hdl a (by simp))
            (ih (List.pairwise_cons.mp hpwl).2 (fun x hx => hprl x (by simp [hx])) (fun x hx => hdl x (by simp [hx])))
      exact hcop_sq hP9_pw_ne hP9_pr h1
    have hle := Nat.le_of_dvd hw_pos hsq_dvd
    have hw_lt_n : w < n := by
      have hqgt : 1 < q ^ e := one_lt_pow₀ hq_pr.one_lt (by omega)
      rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqgt hw_pos
    have hbig : 10 ^ 21 < 33426748355 ^ 2 := by decide
    have hsq_ge : 33426748355 ^ 2 ≤ P9.prod ^ 2 := Nat.pow_le_pow_left hP9_prod_ge 2
    omega
  obtain ⟨p_odd, hp_odd_mem, hp_odd_exp⟩ := hP9_odd_ex
  have hp_odd_pr : p_odd.Prime := hP9_pr p_odd hp_odd_mem
  have hp_odd_o : Odd p_odd := by
    have hge5 : 5 ≤ p_odd := by
      have hpd := (hP9_dvd_w p_odd hp_odd_mem).trans hw_dvd_n
      have hp2 : p_odd ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
      have hp3 : p_odd ≠ 3 := by rintro rfl; exact h3 hpd
      have := hp_odd_pr.two_le
      by_contra hlt; interval_cases p_odd <;> first | exact hp2 rfl | exact hp3 rfl | exact absurd hp_odd_pr (by decide)
    exact hp_odd_pr.odd_of_ne_two (by omega)
  have h2sig_w : 2 ∣ ∑ d ∈ w.divisors, d := two_dvd_sigma_of_odd_exp hw_pos.ne' hp_odd_pr hp_odd_o hp_odd_exp
  -- Also at least 2 primes in ps have odd exponent => 4 | sigma(n) => E % 4 = 2
  have h4sig_n : 4 ∣ ∑ d ∈ n.divisors, d := by
    by_cases hqe_odd : ¬ 2 ∣ e
    · have hne : p_odd ≠ q := ne_of_lt ((List.pairwise_append.mp (hsort9 ▸ hpw)).2.2 p_odd hp_odd_mem q (by simp))
      have hfac_eq : n.factorization p_odd = w.factorization p_odd := by
        have hcop : Nat.Coprime w (q ^ e) := ((hq_pr.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
        rw [hn_eq, Nat.factorization_mul hw_pos.ne' (pow_pos hq_pr.pos e).ne', Finsupp.add_apply]
        have hq0 : (q ^ e).factorization p_odd = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hq_pr.factorization, Finsupp.single_eq_of_ne hne, mul_zero]
        omega
      exact four_dvd_sigma_of_two_odd_exps hn0 hp_odd_pr hq_pr hne hp_odd_o
        (hq_pr.odd_of_ne_two (by omega)) (hfac_eq ▸ hp_odd_exp) hqe_odd
    · push_neg at hqe_odd
      have h2_ex : ∃ p2 ∈ P9, p2 ≠ p_odd ∧ ¬ 2 ∣ n.factorization p2 := by
        by_contra hall
        push_neg at hall
        -- Every prime in ps except p_odd has even exponent >= 2!
        set ps_even := ps.erase p_odd
        have hmem_podd : p_odd ∈ ps := by rw [hsort9]; simp [hp_odd_mem]
        have hlen_ev : ps_even.length = 9 := by
          have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
          rw [List.length_erase_of_mem hmem_podd, hlen10]
        have hpw_ev : ps_even.Pairwise (· < ·) := hpw.sublist List.erase_sublist
        have hpr_ev : ∀ p ∈ ps_even, p.Prime := fun p hp => hpr p (List.mem_of_mem_erase hp)
        have hge5_ev : ∀ p ∈ ps_even, 5 ≤ p := fun p hp => by
          have hpm := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_erase hp)
          have hpp := Nat.prime_of_mem_primeFactors hpm
          have hpd := Nat.dvd_of_mem_primeFactors hpm
          have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
          have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
          have := hpp.two_le
          by_contra hlt; interval_cases p <;> first | exact hp2 rfl | exact hp3 rfl | exact absurd hpp (by decide)
        have hf9 := forall2_ge_of_chainOk (by decide : chainOk [5, 7, 11, 13, 17, 19, 23, 29, 31] = true)
          hpw_ev hpr_ev (by simp [hlen_ev])
          (fun a b ha hb => by simp at ha; subst ha; exact hge5_ev b (List.mem_of_head? hb))
        have hprod_ev_ge : 33426748355 ≤ ps_even.prod := by
          have h := prod_le_of_forall2 hf9
          rw [hlen_ev] at h
          have hval : ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).take 9 = [5, 7, 11, 13, 17, 19, 23, 29, 31] := by decide
          rw [hval] at h
          have hval2 : ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).prod = 33426748355 := by decide
          omega
        have hsq_dvd : ps_even.prod ^ 2 ∣ n := by
          rw [list_prod_sq]
          have hdl : ∀ p ∈ ps_even, p ^ 2 ∣ n := fun p hp => by
            have hpp := hpr_ev p hp
            have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_erase hp)
            have h1le : 1 ≤ n.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).mp (Nat.dvd_of_mem_primeFactors hpm)
            have hne : p ≠ p_odd :=
              mem_erase_ne_of_nodup (Finset.sort_nodup n.primeFactors (· ≤ ·)) hp
            have h2d : 2 ∣ n.factorization p := by
              have hmem_ps : p ∈ ps := List.mem_of_mem_erase hp
              rw [hsort9, List.mem_append, List.mem_singleton] at hmem_ps
              rcases hmem_ps with hP9m | rfl
              · exact hall p hP9m hne
              · exact hqe_odd
            have h2le : 2 ≤ n.factorization p := by obtain ⟨k, hk⟩ := h2d; omega
            exact (Nat.Prime.pow_dvd_iff_le_factorization hpp hn0).mpr h2le
          have hcop_sq : ∀ {l : List ℕ}, l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ^ 2 ∣ n) →
              (l.map (fun p => p ^ 2)).prod ∣ n := by
            intro l
            induction l with
            | nil => intros; simp
            | cons a as ih =>
              intro hpwl hprl hdl'
              simp only [List.map_cons, List.prod_cons]
              have hcop : Nat.Coprime (a ^ 2) (as.map (fun p => p ^ 2)).prod := by
                apply coprime_list_prod_right
                intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                exact ((Nat.coprime_primes (hprl a (by simp)) (hprl x (by simp [hx]))).mpr
                  ((List.pairwise_cons.mp hpwl).1 x hx)).pow _ _
              exact hcop.mul_dvd_of_dvd_of_dvd (hdl' a (by simp))
                (ih (List.pairwise_cons.mp hpwl).2 (fun x hx => hprl x (by simp [hx])) (fun x hx => hdl' x (by simp [hx])))
          exact hcop_sq (hpw_ev.imp (fun h => ne_of_lt h)) hpr_ev hdl
        have hle := Nat.le_of_dvd (by omega) hsq_dvd
        have hbig : 10 ^ 21 < 33426748355 ^ 2 := by decide
        have hsq_ge : 33426748355 ^ 2 ≤ ps_even.prod ^ 2 := Nat.pow_le_pow_left hprod_ev_ge 2
        omega
      obtain ⟨p2, hp2_mem, hp2_ne, hp2_exp⟩ := h2_ex
      have hp2_pr := hP9_pr p2 hp2_mem
      have hp2_o : Odd p2 := by
        have hpd := (hP9_dvd_w p2 hp2_mem).trans hw_dvd_n
        have hp2_2 : p2 ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
        exact hp2_pr.odd_of_ne_two hp2_2
      have hfac_eq : n.factorization p_odd = w.factorization p_odd := by
        have hne : p_odd ≠ q := ne_of_lt ((List.pairwise_append.mp (hsort9 ▸ hpw)).2.2 p_odd hp_odd_mem q (by simp))
        have hcop : Nat.Coprime w (q ^ e) := ((hq_pr.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
        rw [hn_eq, Nat.factorization_mul hw_pos.ne' (pow_pos hq_pr.pos e).ne', Finsupp.add_apply]
        have hq0 : (q ^ e).factorization p_odd = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hq_pr.factorization, Finsupp.single_eq_of_ne hne, mul_zero]
        omega
      exact four_dvd_sigma_of_two_odd_exps hn0 hp_odd_pr hp2_pr hp2_ne.symm hp_odd_o hp2_o
        (hfac_eq ▸ hp_odd_exp) hp2_exp
  set E := ∑ d ∈ n.divisors, d - 2 * n
  have hE_mod4 : E % 4 = 2 :=
    mod4_of_four_dvd_and_odd h4sig_n ho (Nat.abundant_iff_sum_divisors.mp ha)
  -- Split E >= C vs E < C
  by_cases hEC : C ≤ E
  · set r := w / u
    have hu_dvd_w : u ∣ w := hu_dvd_w6.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    have hw_eq : w = u * r := (Nat.mul_div_cancel' hu_dvd_w).symm
    have hr_pos : 0 < r :=
      Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hw_eq; exact hw_pos.ne' hw_eq
    have hprimes_r : ∀ p, p.Prime → p ∣ r → p ≤ 963020 := by
      intro p hp hpr'
      have hpw' : p ∣ w := hw_eq ▸ dvd_mul_of_dvd_right hpr' u
      rw [hw_split] at hpw'
      rcases hp.dvd_mul.mp hpw' with h1 | h8
      · rcases hp.dvd_mul.mp h1 with h2 | h7'
        · rcases hp.dvd_mul.mp h2 with h6' | h6p
          · have := (hw6_primes p hp h6').2; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp hp6_pr).mp (hp.dvd_of_dvd_pow h6p); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp hp7_pr).mp (hp.dvd_of_dvd_pow h7'); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp hp8_pr).mp (hp.dvd_of_dvd_pow h8); omega
    exact pseudoperfect_of_excess_ge_C hn_eq hw_eq hq_pr hqw hq37 he hc.u_ge hr_pos hc.C_le
      hc.window hprimes_r h2sig_w hs_w hcov_w ha hprim hEC
  · by_cases hEbad : E ∈ bad
    · have hE_in8 : E ∈ [2, 10, 14, 22, 26, 34, 38, 50] := hbad_sub E hEbad
      have hps_5711 : ∃ rem, ps = 5 :: 7 :: 11 :: rem ∧ rem.length = 7 := by
        have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
        have hP6_5711 : P6.take 3 = [5, 7, 11] := by
          have hall : coreSpecs.all (fun s => s.1.take 3 == [5, 7, 11]) = true := by decide
          simpa using (List.all_eq_true.mp hall) (P6, C, bad) hcs_mem
        have hP6_len : P6.length = 6 := by
          have hall : coreSpecs.all (fun s => s.1.length == 6) = true := by decide
          simpa using (List.all_eq_true.mp hall) (P6, C, bad) hcs_mem
        have hps_take3 : ps.take 3 = [5, 7, 11] := by
          rw [hsort, List.take_append_of_le_length (by omega), hP6_5711]
        refine ⟨ps.drop 3, ?_, by simp [hlen10]⟩
        rw [← List.take_append_drop 3 ps, hps_take3]; rfl
      obtain ⟨rem, hrem_eq, hrem_len⟩ := hps_5711
      have hn_big : 1000 < n := by
        have hw_lt : w < n := by
          have hqgt : 1 < q ^ e := one_lt_pow₀ hq_pr.one_lt (by omega)
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqgt hw_pos
        have hw_ge : 1616615 ≤ w := le_trans hu_ge (Nat.le_of_dvd hw_pos (hu_dvd_w6.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))))
        omega
      exact handle_bad_small_E hn hn0 hn_big ha hprim h5 h7 h11 hrem_eq hpw hpr hrem_len rfl hE_in8
    · obtain ⟨t, ht, hsum⟩ := hc.small_cov E (by omega) hE_mod4 hEbad
      have hu_dvd_w : u ∣ w := hu_dvd_w6.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
      have hu_lt_n : u < n := by
        have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq_pr.one_lt (by omega)
        have hw_lt_n : w < n := by
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqe_gt1 hw_pos
        exact lt_of_le_of_lt (Nat.le_of_dvd hw_pos hu_dvd_w) hw_lt_n
      have hu_dvd_n : u ∣ n := hu_dvd_w.trans hw_dvd_n
      have hu_sub_n : u.properDivisors ⊆ n.properDivisors := fun d hd => by
        obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hd1.trans hu_dvd_n, hd2.trans hu_lt_n⟩
      exact pseudoperfect_of_excess_subset ha (ht.trans hu_sub_n) hsum

end OddWeird10With11

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OddWeird10With11.odd_weird_ten_with11


