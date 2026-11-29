import OMAStatements.S_oeis_a358277
import Mathlib

/-! Proof of the A358277 permutation conjecture. If x never occurs, then from some step on every
window contains a term sharing a factor with x; a prime term p > x would be its own window,
so no more primes occur. At a later record value R the next term is at most any prime q < R
that is not an earlier term and divides no window entry; the earlier prime terms are
boundedly many and the window has at most log2(R)^2 prime factors, while Chebyshev s bound
2^n <= (n+1)^(pi(n)+1) gives more primes below R. -/

namespace OMA.S_oeis_a358277

open ArithmeticFunction

private noncomputable abbrev head (k : ℕ) := (terms k).getD 0 0

private abbrev win (L : List ℕ) : List ℕ := L.take (cardFactors (L.getD 0 0))

private theorem list_bound (L : List ℕ) : ∃ B, ∀ x ∈ L, x ≤ B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons y L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max y B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left ..
    · exact (hB x hx).trans (le_max_right ..)

private theorem next_spec {L : List ℕ} (hpos : ∀ y ∈ L, 0 < y) :
    0 < next L ∧ next L ∉ L ∧ ∀ y ∈ win L, Nat.Coprime (next L) y := by
  obtain ⟨B, hB⟩ := list_bound L
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (B + 1)
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ L ∧
    ∀ y ∈ L.take (cardFactors (L.getD 0 0)), Nat.Coprime m y})
  refine ⟨q, hq.pos, fun h => by have := hB q h; omega, fun y hy => ?_⟩
  have hyL := List.mem_of_mem_take hy
  exact Nat.coprime_of_lt_prime (hpos y hyL).ne' (by have := hB y hyL; omega) hq

private theorem next_le {L : List ℕ} {x : ℕ} (hx : 0 < x) (hn : x ∉ L)
    (hg : ∀ y ∈ win L, Nat.Coprime x y) : next L ≤ x :=
  Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m ∉ L ∧
    ∀ y ∈ L.take (cardFactors (L.getD 0 0)), Nat.Coprime m y}) ⟨hx, hn, hg⟩

private theorem head_succ (k : ℕ) : head (k + 1) = next (terms k) := by
  simp [terms]

private theorem terms_spec (k : ℕ) :
    1 ∈ terms k ∧ (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => norm_num [terms]
  | succ k ih =>
    obtain ⟨ho, hd, hp⟩ := ih
    obtain ⟨hn, hf, _⟩ := next_spec hp
    rw [terms]
    refine ⟨List.mem_cons_of_mem _ ho, List.nodup_cons.mpr ⟨hf, hd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn
    · exact hp x hx

private theorem steps (k : ℕ) :
    0 < head (k + 1) ∧ head (k + 1) ∉ terms k ∧
      ∀ y ∈ win (terms k), Nat.Coprime (head (k + 1)) y := by
  rw [head_succ]
  exact next_spec (terms_spec k).2.2

private theorem terms_mono {k l : ℕ} (h : k ≤ l) : terms k ⊆ terms l := by
  induction l, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ l _ ih => exact fun _ h => List.mem_cons_of_mem _ (ih h)

private theorem stable (B : ℕ) :
    ∃ k, ∀ l ≥ k, ∀ x ≤ B, x ∈ terms l → x ∈ terms k := by
  induction B with
  | zero => exact ⟨0, fun l _ x hx hm => by have := (terms_spec l).2.2 x hm; omega⟩
  | succ B ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases h : ∃ j, B + 1 ∈ terms j
    · obtain ⟨j, hj⟩ := h
      refine ⟨max k j, fun l hl x hx hm => ?_⟩
      by_cases he : x = B + 1
      · exact he ▸ terms_mono (le_max_right ..) hj
      · exact terms_mono (le_max_left ..) (hk l ((le_max_left ..).trans hl) x (by omega) hm)
    · exact ⟨k, fun l hl x hx hm => hk l hl x (by
        by_contra! hn
        exact h ⟨l, (show x = B + 1 by omega) ▸ hm⟩) hm⟩

private theorem eventually_large (B : ℕ) : ∃ k, ∀ l ≥ k, B < head (l + 1) := by
  obtain ⟨k, hk⟩ := stable B
  refine ⟨k, fun l hl => lt_of_not_ge fun hb => (steps l).2.1 ?_⟩
  exact terms_mono hl (hk (l + 1) (by omega) _ hb (by simp [terms]))

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem head_mem (k : ℕ) : head k ∈ terms k := by
  have h : 0 < (terms k).length := by rw [terms_length]; omega
  rw [head, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-! Counting lemmas. -/

private theorem two_pow_length_le (l : List ℕ) (h : ∀ p ∈ l, 2 ≤ p) : 2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, List.prod_cons, pow_succ, mul_comm]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private theorem two_pow_cardFactors_le {y : ℕ} (hy : 0 < y) : 2 ^ cardFactors y ≤ y := by
  rw [cardFactors_apply]
  calc 2 ^ y.primeFactorsList.length ≤ y.primeFactorsList.prod :=
        two_pow_length_le _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
    _ = y := Nat.prod_primeFactorsList hy.ne'

private theorem card_primeFactors_le (y : ℕ) : y.primeFactors.card ≤ cardFactors y := by
  rw [cardFactors_apply, Nat.primeFactors]
  exact List.toFinset_card_le _

private theorem cardFactors_le_log {y D : ℕ} (hy : 0 < y) (hD : y < 2 ^ (D + 1)) :
    cardFactors y ≤ D := by
  have h := (two_pow_cardFactors_le hy).trans_lt hD
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h
  omega

private theorem cheb (n : ℕ) : 2 ^ n ≤ (n + 1) ^ (Nat.primeCounting n + 1) := by
  have h1 := Chebyshev.two_pow_le_mul_lcmUpto n
  have h2 : Nat.lcmUpto n ≤ (n + 1) ^ Nat.primeCounting n := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting]
    apply Finset.prod_le_pow_card
    intro p _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · exact (Nat.pow_log_le_self p hn.ne').trans (by omega)
  calc 2 ^ n ≤ (n + 1) * Nat.lcmUpto n := h1
    _ ≤ (n + 1) * (n + 1) ^ Nat.primeCounting n := Nat.mul_le_mul_left _ h2
    _ = (n + 1) ^ (Nat.primeCounting n + 1) := by ring

private theorem pow_four_lt (n : ℕ) (hn : 17 ≤ n) : n ^ 4 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : 17 * n ^ 3 ≤ n ^ 4 := by
      calc 17 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
        _ = n ^ 4 := by ring
    have h2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
    have h0 : 1 ≤ n := by omega
    have he : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    have h5 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by rw [he]; linarith
    calc (n + 1) ^ 4 ≤ 2 * n ^ 4 := h5
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

private theorem many_primes (C R : ℕ) (hR : 2 ^ (C + 17) ≤ R) :
    C + Nat.log 2 R * Nat.log 2 R < Nat.primeCounting (R - 1) := by
  by_contra! h
  set D := Nat.log 2 R with hDdef
  have hD : C + 17 ≤ D := Nat.le_log_of_pow_le (by norm_num) hR
  have hR0 : R ≠ 0 := by have := Nat.one_le_two_pow (n := C + 17); omega
  have h1 : 2 ^ D ≤ R := Nat.pow_log_le_self 2 hR0
  have h2 : R < 2 ^ (D + 1) := Nat.lt_pow_succ_log_self (by norm_num) R
  have hc := cheb (R - 1)
  rw [show R - 1 + 1 = R by omega] at hc
  have h3 : R ^ (Nat.primeCounting (R - 1) + 1) ≤ R ^ (C + D * D + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : R ^ (C + D * D + 1) < (2 ^ (D + 1)) ^ (C + D * D + 1) :=
    Nat.pow_lt_pow_left h2 (by omega)
  rw [← pow_mul] at h4
  have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hc.trans_lt (h3.trans_lt h4))
  have h6 := pow_four_lt D (by omega)
  have h7 : (D + 1) * (C + D * D + 1) ≤ D ^ 4 := by
    have : C ≤ D := by omega
    have hD3 : 3 ≤ D := by omega
    nlinarith
  omega

/-! The main argument. -/

private theorem all_positive {x : ℕ} (hx : 0 < x) : ∃ k, x ∈ terms k := by
  by_cases h₁ : x = 1
  · exact ⟨0, h₁ ▸ (terms_spec 0).1⟩
  by_contra! hm
  obtain ⟨k, hk⟩ := eventually_large x
  have hblock : ∀ l ≥ k, ∃ y ∈ win (terms l), ¬ Nat.Coprime x y := by
    intro l hl
    by_contra! h
    exact (not_le_of_gt (hk l hl)) (by rw [head_succ]; exact next_le hx (hm l) h)
  -- After step `k + 1` no prime occurs: a prime `p > x` alone in the window leaves `x` free.
  have hnp : ∀ l ≥ k, ¬ (head (l + 1)).Prime := by
    intro l hl hp
    obtain ⟨y, hy, hc⟩ := hblock (l + 1) (by omega)
    have hw : win (terms (l + 1)) = [head (l + 1)] := by
      change (terms (l + 1)).take (cardFactors (head (l + 1))) = _
      rw [cardFactors_eq_one_iff_prime.mpr hp]
      simp [terms]
    rw [hw, List.mem_singleton] at hy
    subst hy
    have hd : head (l + 1) ∣ x := by
      by_contra hn
      exact hc ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn).symm
    have := Nat.le_of_dvd hx hd
    have := hk l hl
    omega
  let K := k + 1
  have hprimes : ∀ d, ∀ q ∈ terms (K + d), q.Prime → q ∈ terms K := by
    intro d
    induction d with
    | zero => exact fun q hq _ => hq
    | succ d ih =>
      intro q hq hqp
      rw [show K + (d + 1) = (K + d) + 1 by omega, terms, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact absurd hqp (by have := hnp (K + d) (by omega); rwa [head_succ] at this)
      · exact ih q hq hqp
  let C := K + 2
  obtain ⟨B1, hB1⟩ := list_bound (terms K)
  let B := max (2 ^ (C + 17)) B1
  obtain ⟨j, hj⟩ := eventually_large B
  have hex : ∃ l, K ≤ l ∧ B < head (l + 1) := ⟨max j K, le_max_right .., hj _ (le_max_left ..)⟩
  let l := Nat.find hex
  have hlK : K ≤ l := (Nat.find_spec hex).1
  have hR : B < head (l + 1) := (Nat.find_spec hex).2
  have hmin : ∀ i < l, K ≤ i → head (i + 1) ≤ B := by
    intro i hi hKi
    by_contra! h
    exact Nat.find_min hex hi ⟨hKi, h⟩
  have hsmall : ∀ d, K + d ≤ l → ∀ y ∈ terms (K + d), y ≤ B := by
    intro d
    induction d with
    | zero => exact fun _ y hy => (hB1 y hy).trans (le_max_right ..)
    | succ d ih =>
      intro hd y hy
      rw [show K + (d + 1) = (K + d) + 1 by omega, terms, List.mem_cons] at hy
      rcases hy with rfl | hy
      · rw [← head_succ]; exact hmin (K + d) (by omega) (by omega)
      · exact ih (by omega) y hy
  have hall : ∀ y ∈ terms l, y < head (l + 1) := by
    intro y hy
    have := hsmall (l - K) (by omega) y (by rwa [show K + (l - K) = l by omega])
    omega
  set R := head (l + 1) with hRdef
  set D := Nat.log 2 R
  have hR2 : R < 2 ^ (D + 1) := Nat.lt_pow_succ_log_self (by norm_num) R
  have hΩ : ∀ y ∈ terms l, cardFactors y ≤ D := fun y hy =>
    cardFactors_le_log ((terms_spec l).2.2 y hy) ((hall y hy).trans hR2)
  -- The forbidden primes: earlier prime terms and prime factors of the window.
  let S := (terms K).toFinset ∪ (win (terms l)).toFinset.biUnion Nat.primeFactors
  have hS : S.card ≤ C + D * D := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (List.toFinset_card_le _).trans (by rw [terms_length])
    · refine Finset.card_biUnion_le.trans ?_
      have hw : (win (terms l)).toFinset.card ≤ D :=
        (List.toFinset_card_le _).trans ((List.length_take_le _ _).trans
          (hΩ _ (head_mem l)))
      refine (Finset.sum_le_card_nsmul _ _ D fun y hy => ?_).trans ?_
      · exact (card_primeFactors_le y).trans
          (hΩ y (List.mem_of_mem_take (List.mem_toFinset.mp hy)))
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hw
  have hP : S.card < (Nat.primesBelow R).card := by
    rw [Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_sub_one]
    exact hS.trans_lt (many_primes C R ((le_max_left ..).trans hR.le))
  obtain ⟨q, hq, hqS⟩ := Finset.exists_mem_notMem_of_card_lt_card hP
  have hqp := Nat.prime_of_mem_primesBelow hq
  have hqR := Nat.lt_of_mem_primesBelow hq
  have hqn : q ∉ terms l := fun h => hqS (Finset.mem_union_left _ (List.mem_toFinset.mpr
    (hprimes (l - K) q (by rwa [show K + (l - K) = l by omega]) hqp)))
  have hqc : ∀ y ∈ win (terms l), Nat.Coprime q y := by
    intro y hy
    refine (Nat.Prime.coprime_iff_not_dvd hqp).mpr fun hd => hqS (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨y, List.mem_toFinset.mpr hy, Nat.mem_primeFactors.mpr
      ⟨hqp, hd, ?_⟩⟩
    exact ((terms_spec l).2.2 y (List.mem_of_mem_take hy)).ne'
  have := next_le hqp.pos hqn hqc
  rw [← head_succ] at this
  omega

private theorem read_mono {k l i : ℕ} (hkl : k ≤ l) (hi : i < (terms k).length) :
    (terms l).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [terms, List.reverse_cons, List.getD_append]
    · exact ih
    · simp only [List.length_reverse, terms_length] at *
      omega

private theorem read_a {n k : ℕ} (hn : n - 1 < (terms k).length) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  unfold a
  have hi : n - 1 < (terms n).length := by rw [terms_length]; omega
  rcases le_total n k with h | h
  · exact (read_mono h hi).symm
  · exact read_mono h hn

end OMA.S_oeis_a358277

open OMA.S_oeis_a358277 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358277.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    have hi : n - 1 < (terms n).reverse.length := by
      simp [terms_length]; omega
    change 1 ≤ a n
    rw [a, List.getD_eq_getElem _ _ hi]
    exact (terms_spec n).2.2 _ (List.mem_reverse.mp (List.getElem_mem hi))
  · intro n hn m hm he
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    let k := max n m
    have hi : n - 1 < (terms k).length := by
      rw [terms_length]; dsimp [k]; omega
    have hj : m - 1 < (terms k).length := by
      rw [terms_length]; dsimp [k]; omega
    rw [read_a hi, read_a hj, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hj)] at he
    have hd : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_spec k).2.1
    have he' := hd.getElem_inj_iff.mp he
    omega
  · intro x hx
    obtain ⟨k, hk⟩ := all_positive (show 0 < x from hx)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hk)
    refine ⟨i + 1, by simp, ?_⟩
    have hi' : (i + 1) - 1 < (terms k).length := by simpa using hi
    rw [read_a hi', List.getD_eq_getElem _ _ (by simpa using hi')]
    simpa using he
