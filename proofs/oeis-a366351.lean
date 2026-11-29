import OMAStatements.S_oeis_a366351

namespace BinaryWalk

open OMA.S_oeis_a366351

abbrev Inside (p x : ℕ) := Nat.digits 2 p <:+: Nat.digits 2 x

lemma extend {p : ℕ} (hp : 0 < p) (B : ℕ) :
    ∃ x, B < x ∧ 2 ∣ x ∧ p ∣ x ∧ Inside p x := by
  refine ⟨2 ^ (B + 1) * p, ?_, ?_, dvd_mul_left _ _, ?_⟩
  · have h := (B + 1).lt_two_pow_self
    exact lt_of_lt_of_le (by omega : B < 2 ^ (B + 1)) (Nat.le_mul_of_pos_right _ hp)
  · rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · refine ⟨List.replicate (B + 1) 0, [], ?_⟩
    simp [Nat.digits_base_pow_mul (by decide : 1 < 2) hp]

lemma twice_inside {p : ℕ} (hp : 0 < p) : Inside p (2 * p) := by
  refine ⟨[0], [], ?_⟩
  simp [Nat.digits_base_mul (by decide : 1 < 2) hp]

-- Extra low digits shift the entire block. A nonzero high part adds at least a full block width.
lemma inside_gap {p x : ℕ} (h : Inside p x) : x = p ∨ 2 * p ≤ x := by
  obtain ⟨l, r, hr⟩ := h
  have e := congrArg (Nat.ofDigits 2) hr
  rw [List.append_assoc, Nat.ofDigits_append, Nat.ofDigits_append,
    Nat.ofDigits_digits, Nat.ofDigits_digits] at e
  have hp := Nat.lt_base_pow_length_digits (m := p) (by decide : 1 < 2)
  cases l with
  | nil =>
    simp at e
    by_cases z : Nat.ofDigits 2 r = 0
    · simp_all
    · right
      have := Nat.le_mul_of_pos_right (2 ^ (Nat.digits 2 p).length) (by omega : 0 < Nat.ofDigits 2 r)
      omega
  | cons a l =>
    right
    rw [List.length_cons, pow_succ] at e
    have hpos : 0 < 2 ^ l.length := by positivity
    nlinarith only [e, Nat.le_mul_of_pos_left p hpos,
      Nat.zero_le (Nat.ofDigits 2 (a :: l)),
      Nat.zero_le (2 ^ l.length * (2 ^ (Nat.digits 2 p).length * Nat.ofDigits 2 r))]

abbrev latest (l : List ℕ) := l.getD 0 0

lemma one_mem (i : ℕ) : 1 ∈ terms i := by
  induction i with
  | zero => decide
  | succ i ih => exact List.mem_cons_of_mem _ ih

lemma latest_mem (i : ℕ) : latest (terms i) ∈ terms i := by
  cases i with
  | zero => decide
  | succ i => exact List.mem_cons_self

lemma mem_later {i j x : ℕ} (hij : i ≤ j) (hx : x ∈ terms i) : x ∈ terms j := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

lemma mem_cases {i x : ℕ} (hx : x ∈ terms i) : x = 1 ∨ ∃ j ≤ i, latest (terms j) = x := by
  induction i with
  | zero =>
    simp [terms] at hx
    rcases hx with rfl | rfl
    · exact Or.inr ⟨0, by decide, rfl⟩
    · exact Or.inl rfl
  | succ i ih =>
    rcases List.mem_cons.mp hx with hx | hx
    · exact Or.inr ⟨_, le_rfl, hx.symm⟩
    · rcases ih hx with h | ⟨j, hj, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, e⟩

abbrev Candidate (i x : ℕ) := 0 < x ∧ x ∉ terms i ∧
  ∃ p ∈ (latest (terms i)).primeFactors, Inside p x

lemma min_factor {x : ℕ} (hx : 2 ≤ x) : x.minFac ∈ x.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩

lemma exists_candidate {i : ℕ} (hi : 2 ≤ latest (terms i)) : ∃ x, Candidate i x := by
  have hp := min_factor hi
  obtain ⟨x, hx, _, _, h⟩ := extend (Nat.mem_primeFactors.mp hp).1.pos (terms i).sum
  exact ⟨x, by omega, fun hmem => (hx.not_ge (List.le_sum_of_mem hmem)), _, hp, h⟩

lemma chosen_of {i : ℕ} (hi : 2 ≤ latest (terms i)) : Candidate i (latest (terms (i + 1))) :=
  Nat.sInf_mem (s := {x | Candidate i x}) (exists_candidate hi)

lemma latest_ge (i : ℕ) : 2 ≤ latest (terms i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨hp, hf, _⟩ := chosen_of ih
    have hn : latest (terms (i + 1)) ≠ 1 := fun e => hf (by rw [e]; exact one_mem i)
    omega

lemma chosen (i : ℕ) : Candidate i (latest (terms (i + 1))) := chosen_of (latest_ge i)

lemma least {i x : ℕ} (hx : Candidate i x) : latest (terms (i + 1)) ≤ x :=
  Nat.sInf_le (s := {x | Candidate i x}) hx

lemma distinct_lt {i j : ℕ} (h : i < j) : latest (terms i) ≠ latest (terms j) := by
  cases j with
  | zero => omega
  | succ j =>
    intro e
    exact (chosen j).2.1 (e ▸ mem_later (by omega : i ≤ j) (latest_mem i))

lemma uniform_bound (P : ℕ → ℕ → Prop) (h : ∀ x, ∃ N, ∀ i ≥ N, P x i) (B : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ x ≤ B, P x i := by
  induction B with
  | zero =>
    obtain ⟨N, hN⟩ := h 0
    exact ⟨N, fun i hi x hx => by simpa [show x = 0 by omega] using hN i hi⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h (B + 1)
    refine ⟨max N M, fun i hi x hx => ?_⟩
    rcases Nat.eq_or_lt_of_le hx with rfl | hx
    · exact hM i (by omega)
    · exact hN i (by omega) x (by omega)

lemma escape (B : ℕ) : ∃ N, ∀ i ≥ N, B < latest (terms i) := by
  have h (x : ℕ) : ∃ N, ∀ i ≥ N, latest (terms i) ≠ x := by
    by_cases hx : ∃ j, latest (terms j) = x
    · obtain ⟨j, rfl⟩ := hx
      exact ⟨j + 1, fun i hi => (distinct_lt (by omega : j < i)).symm⟩
    · exact ⟨0, fun i _ e => hx ⟨i, e⟩⟩
  obtain ⟨N, hN⟩ := uniform_bound _ h B
  exact ⟨N, fun i hi => lt_of_not_ge fun he => hN i hi _ he rfl⟩

abbrev Occurs (x : ℕ) := ∃ i, x ∈ terms i

abbrev Recurrent (p : ℕ) := ∀ N, ∃ i ≥ N, p ∈ (latest (terms i)).primeFactors

-- A permanently unused candidate would bound the successor at every occurrence of its factor.
lemma occurs_of_recurrent {p x : ℕ} (hp : Recurrent p) (hx : 0 < x) (h : Inside p x) :
    Occurs x := by
  by_contra hn
  obtain ⟨N, hN⟩ := escape x
  obtain ⟨i, hi, hf⟩ := hp N
  have hle := least (i := i) (x := x) ⟨hx, fun hm => hn ⟨i, hm⟩, p, hf, h⟩
  exact (hN (i + 1) (by omega)).not_ge hle

lemma recurrent_of_large {p : ℕ} (hp : p.Prime)
    (h : ∀ B, ∃ x, B < x ∧ p ∣ x ∧ Occurs x) : Recurrent p := by
  intro N
  obtain ⟨x, hx, hd, i, hi⟩ := h ((terms N).sum + 1)
  rcases mem_cases hi with rfl | ⟨j, _, rfl⟩
  · omega
  · refine ⟨j, ?_, hp.mem_primeFactors hd (by omega)⟩
    by_contra! hsmall
    have hm := mem_later hsmall.le (latest_mem j)
    have := List.le_sum_of_mem hm
    omega

-- If all occurring even numbers are bounded by B, the double of a larger least factor
-- is always available. Every strictly smaller admissible choice equals a prime factor.
lemma prime_step {B i : ℕ} (hb : ∀ x, B < x → 2 ∣ x → ¬ Occurs x)
    (hi : B < (latest (terms i)).minFac) :
    latest (terms (i + 1)) ∈ (latest (terms i)).primeFactors := by
  let p := (latest (terms i)).minFac
  have hp : p ∈ (latest (terms i)).primeFactors := min_factor (latest_ge i)
  have hp0 := (Nat.mem_primeFactors.mp hp).1.pos
  have habs := hb (2 * p) (by dsimp [p] at *; omega) (dvd_mul_right _ _)
  have hle := least (i := i) (x := 2 * p)
    ⟨by omega, fun hm => habs ⟨i, hm⟩, p, hp, twice_inside hp0⟩
  have hne : latest (terms (i + 1)) ≠ 2 * p := by
    intro e
    exact habs ⟨i + 1, e ▸ latest_mem (i + 1)⟩
  obtain ⟨q, hq, hinside⟩ := (chosen i).2.2
  have hf := Nat.mem_primeFactors.mp hq
  have hmin : p ≤ q := Nat.minFac_le_of_dvd hf.1.two_le hf.2.1
  rcases inside_gap hinside with heq | hbig
  · rwa [heq]
  · omega

lemma recurrent_two : Recurrent 2 := by
  by_contra hn
  have hbound : ¬ ∀ B : ℕ, ∃ x, B < x ∧ 2 ∣ x ∧ Occurs x :=
    fun h => hn (recurrent_of_large Nat.prime_two h)
  push Not at hbound
  obtain ⟨B, hB⟩ := hbound
  have hb (x : ℕ) (hx : B < x) (hd : 2 ∣ x) : ¬ Occurs x :=
    fun ⟨i, hi⟩ => hB x hx hd i hi
  have hf (p : ℕ) : ¬ Recurrent p := by
    intro h
    obtain ⟨_, _, hm⟩ := h 0
    obtain ⟨x, hx, hd, _, hs⟩ := extend (Nat.mem_primeFactors.mp hm).1.pos B
    exact hb x hx hd (occurs_of_recurrent h (by omega) hs)
  have hrare (p : ℕ) : ∃ N, ∀ i ≥ N, p ∉ (latest (terms i)).primeFactors := by
    have := hf p
    simpa [Recurrent] using this
  obtain ⟨N, hN⟩ := uniform_bound _ hrare B
  have hmin (i : ℕ) (hi : N ≤ i) : B < (latest (terms i)).minFac :=
    lt_of_not_ge fun he => hN i hi _ he (min_factor (latest_ge i))
  -- Two successive prime-factor choices would repeat the prime chosen at the first step.
  have hprime := Nat.prime_of_mem_primeFactors (prime_step hb (hmin N le_rfl))
  have hm := prime_step hb (hmin (N + 1) (by omega))
  rw [hprime.primeFactors, Finset.mem_singleton] at hm
  exact distinct_lt (by omega : N + 1 < N + 1 + 1) hm.symm

-- Shifts of the binary digits of six give arbitrarily large occurring multiples of three.
lemma recurrent_three : Recurrent 3 := by
  apply recurrent_of_large (by decide)
  intro B
  obtain ⟨x, hx, _, hd, hs⟩ := extend (by decide : 0 < 6) B
  have h26 : Inside 2 6 := by decide
  exact ⟨x, hx, dvd_trans (by decide : 3 ∣ 6) hd,
    occurs_of_recurrent recurrent_two (by omega) (h26.trans hs)⟩

lemma two_or_three (x : ℕ) (hx : 2 ≤ x) : Inside 2 x ∨ Inside 3 x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x < 4
    · have : x = 2 ∨ x = 3 := by omega
      rcases this with rfl | rfl
      · exact Or.inl ⟨[], [], by simp⟩
      · exact Or.inr ⟨[], [], by simp⟩
    · have hs : Inside (x / 2) x := by
        refine ⟨[x % 2], [], ?_⟩
        simpa using (Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega : x ≠ 0)).symm
      rcases ih (x / 2) (by omega) (by omega) with h | h
      · exact Or.inl (h.trans hs)
      · exact Or.inr (h.trans hs)

lemma terms_length (i : ℕ) : (terms i).length = i + 2 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [terms, ih]

lemma a_latest (i : ℕ) : a (i + 2) = latest (terms i) := by
  rw [a, if_neg (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_reverse' (j := 2) (by rw [terms_length]; omega)]
  rfl

lemma finish (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_cases h1 : m = 1
  · exact ⟨1, by decide, h1.symm⟩
  have hocc : Occurs m := by
    rcases two_or_three m (by omega) with h | h
    · exact occurs_of_recurrent recurrent_two hm h
    · exact occurs_of_recurrent recurrent_three hm h
  obtain ⟨i, hi⟩ := hocc
  rcases mem_cases hi with he | ⟨j, _, hj⟩
  · contradiction
  · exact ⟨j + 2, by omega, (a_latest j).trans hj⟩

end BinaryWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a366351.main := by
  exact BinaryWalk.finish
