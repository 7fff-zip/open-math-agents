import OMAStatements.S_oeis_a356867

namespace OMA.S_oeis_a356867

abbrev remIndex (n : ℕ) := n - 3 ^ Nat.log 3 n

lemma rem_lt {n : ℕ} (hn : 0 < n) : remIndex n < n := by
  exact Nat.sub_lt hn (pow_pos (by decide) _)

lemma eq_power {n : ℕ} (hn : 0 < n) (h : remIndex n = 0) : n = 3 ^ Nat.log 3 n := by
  have := Nat.pow_log_le_self 3 hn.ne'
  unfold remIndex at h
  omega

abbrev choices (f : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {x | (∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ x = p * f (remIndex n)) ∧
    ∀ i : ℕ, 1 ≤ i → i < n → f i ≠ x}

abbrev stepRule (f : ℕ → ℕ) (n x : ℕ) : Prop :=
  (remIndex n = 0 → x = n) ∧
    (0 < remIndex n → IsLeast (choices f n) x)

lemma choices_congr {f g : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (h : ∀ i, i < n → f i = g i) : choices f n = choices g n := by
  ext x
  simp only [choices, Set.mem_ofPred_eq, h _ (rem_lt hn)]
  constructor
  · rintro ⟨hp, hf⟩
    exact ⟨hp, fun i hi hin => h i hin ▸ hf i hi hin⟩
  · rintro ⟨hp, hg⟩
    exact ⟨hp, fun i hi hin => (h i hin).symm ▸ hg i hi hin⟩

lemma next_exists (g : ℕ → ℕ) (hg : ∀ i, 0 < g i) (n : ℕ) :
    ∃ x : {v : ℕ // 0 < v}, 0 < n → stepRule g n x.val := by
  classical
  by_cases hn : n = 0
  · exact ⟨⟨1, by decide⟩, by omega⟩
  by_cases hr : remIndex n = 0
  · refine ⟨⟨n, by omega⟩, fun _ => ⟨fun _ => rfl, fun h => ?_⟩⟩
    omega
  obtain ⟨p, hbig, hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sup g + 4)
  have hmul : p ≤ p * g (remIndex n) := Nat.le_mul_of_pos_right _ (hg _)
  have hex : ∃ x, x ∈ choices g n := by
    refine ⟨p * g (remIndex n), ⟨p, hp, by omega, rfl⟩, ?_⟩
    intro i _ hin
    have : g i ≤ (Finset.range n).sup g := Finset.le_sup (Finset.mem_range.mpr hin)
    omega
  have hm := Nat.find_spec hex
  obtain ⟨q, hq, _, heq⟩ := hm.1
  have hpos : 0 < Nat.find hex := heq ▸ Nat.mul_pos hq.pos (hg _)
  exact ⟨⟨Nat.find hex, hpos⟩, fun _ => ⟨fun h => (hr h).elim,
    fun _ => ⟨hm, fun _ hx => Nat.find_min' hex hx⟩⟩⟩

lemma rule_exists : ∃ f : ℕ → ℕ, Rule f := by
  classical
  let V := {v : ℕ // 0 < v}
  let prev (n : ℕ) (g : (i : ℕ) → i < n → V) (i : ℕ) : ℕ :=
    if h : i < n then (g i h).val else 1
  have pos (n : ℕ) (g : (i : ℕ) → i < n → V) (i : ℕ) : 0 < prev n g i := by
    dsimp [prev]
    split
    · exact Subtype.property _
    · decide
  let step (n : ℕ) (g : (i : ℕ) → i < n → V) : V :=
    (next_exists (prev n g) (pos n g) n).choose
  let u (n : ℕ) : V := Nat.strongRecOn n step
  let f (n : ℕ) := (u n).val
  refine ⟨f, ?_⟩
  intro n hn
  let g (i : ℕ) (_ : i < n) := u i
  have heq : u n = step n g := Nat.strongRecOn_eq step n
  have hs := (next_exists (prev n g) (pos n g) n).choose_spec hn
  change stepRule (prev n g) n (step n g).val at hs
  rw [← heq] at hs
  have hc : choices (prev n g) n = choices f n :=
    choices_congr hn (fun i hi => by simp [prev, hi, g, f])
  refine ⟨hs.1, fun hr => ?_⟩
  change IsLeast (choices f n) (u n).val
  rw [← hc]
  exact hs.2 hr

variable {f : ℕ → ℕ}

lemma power_value (hf : Rule f) (t : ℕ) : f (3 ^ t) = 3 ^ t := by
  apply (hf (3 ^ t) (pow_pos (by decide : 0 < (3 : ℕ)) t)).1
  simp [Nat.log_pow (by decide : 1 < 3)]

lemma one_value (hf : Rule f) : f 1 = 1 := by
  simpa using power_value hf 0

lemma values_pos (hf : Rule f) (n : ℕ) : 0 < n → 0 < f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hr : remIndex n = 0
    · rwa [(hf n hn).1 hr]
    have hrem : 0 < remIndex n := Nat.pos_of_ne_zero hr
    obtain ⟨p, hp, _, he⟩ := ((hf n hn).2 hrem).1.1
    rw [he]
    exact Nat.mul_pos hp.pos (ih _ (rem_lt hn) hrem)

lemma index_of_power (hf : Rule f) {i t : ℕ} (hi : 0 < i) (h : f i = 3 ^ t) :
    f i = i := by
  by_cases hr : remIndex i = 0
  · exact (hf i hi).1 hr
  obtain ⟨p, hp, hne, he⟩ := ((hf i hi).2 (Nat.pos_of_ne_zero hr)).1.1
  have hd : p ∣ 3 ^ t := ⟨_, h.symm.trans he⟩
  exact (hne (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_three hd)).elim

lemma distinct_values (hf : Rule f) {i j : ℕ} (hi : 0 < i) (hij : i < j) : f i ≠ f j := by
  have hj := hi.trans hij
  by_cases hr : remIndex j = 0
  · intro he
    have hfix := (hf j hj).1 hr
    have hpow := eq_power hj hr
    have := index_of_power hf hi (he.trans (hfix.trans hpow))
    omega
  exact ((hf j hj).2 (Nat.pos_of_ne_zero hr)).1.2 i hi hij

lemma injective_pos (hf : Rule f) : Set.InjOn f {n | 1 ≤ n} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct_values hf hi h he).elim
  · exact h
  · exact (distinct_values hf hj h he.symm).elim

abbrev occurs (f : ℕ → ℕ) (x : ℕ) := ∃ i, 0 < i ∧ f i = x

lemma prime_multiple_occurs (hf : Rule f) {k p : ℕ} (hk : 0 < k)
    (hp : p.Prime) (hp3 : p ≠ 3) : occurs f (p * f k) := by
  by_contra hmiss
  -- These indices all have remainder k, so an omitted multiple bounds every choice.
  let idx (t : ℕ) := 3 ^ (k + t) + k
  have hidx (t) : 0 < idx t := Nat.add_pos_right _ hk
  have hlog (t : ℕ) : Nat.log 3 (idx t) = k + t := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · dsimp [idx]; omega
    · have h : k + t < 3 ^ (k + t) := Nat.lt_pow_self (by decide : 1 < 3)
      dsimp [idx]
      rw [pow_succ]
      omega
  have hr (t) : remIndex (idx t) = k := by simp [remIndex, hlog, idx]
  have hb (t : ℕ) : f (idx t) ≤ p * f k := by
    have hleast := (hf _ (hidx t)).2 (show 0 < remIndex (idx t) by rwa [hr])
    apply hleast.2
    refine ⟨⟨p, hp, hp3, by change p * f k = p * f (remIndex (idx t)); rw [hr]⟩, ?_⟩
    exact fun i hi _ he => hmiss ⟨i, hi, he⟩
  have hm (t : ℕ) : f (idx t) ∈ Set.Iic (p * f k) := hb t
  obtain ⟨a, b, hab, heq⟩ := (Set.finite_Iic (p * f k)).exists_lt_map_eq_of_forall_mem hm
  apply distinct_values hf (hidx a) (j := idx b) _ heq
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1 < 3)
    (Nat.add_lt_add_left hab k)) k

-- Keeping the power of three arbitrary lets the induction absorb a prime factor of three.
lemma onto_aux (hf : Rule f) (n : ℕ) : 0 < n → ∀ t : ℕ, occurs f (3 ^ t * n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn t
    by_cases h1 : n = 1
    · simp only [h1, Nat.mul_one]
      exact ⟨_, pow_pos (by decide) _, power_value hf t⟩
    obtain ⟨p, hp, b, he⟩ := Nat.exists_prime_and_dvd h1
    have hb : 0 < b := by
      by_contra! hz
      have : b = 0 := by omega
      simp [this] at he
      omega
    have hbn : b < n := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    by_cases h3 : p = 3
    · simpa [he, h3, pow_succ, Nat.mul_assoc] using ih b hbn hb (t + 1)
    · obtain ⟨k, hk, hv⟩ := ih b hbn hb t
      simpa [hv, he, Nat.mul_left_comm] using prime_multiple_occurs hf hk hp h3

lemma two_value (hf : Rule f) : f 2 = 2 := by
  have h1 := one_value hf
  have hrem : remIndex 2 = 1 := by decide
  have hleast : IsLeast (choices f 2) (f 2) := (hf 2 (by decide)).2 (by decide)
  have hc : 2 ∈ choices f 2 := by
    refine ⟨⟨2, Nat.prime_two, by decide, ?_⟩, ?_⟩
    · simp [hrem, h1]
    · intro i hi hlt
      have : i = 1 := by omega
      simp [this, h1]
  obtain ⟨p, hp, _, he⟩ := hleast.1.1
  have hle := hleast.2 hc
  change f 2 = p * f (remIndex 2) at he
  simp only [hrem, h1, Nat.mul_one] at he
  have := hp.two_le
  omega

lemma ordered_primes (hf : Rule f) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hpi : (f i).Prime) (hpj : (f j).Prime) (hval : f i < f j) : i < j := by
  have h1 := one_value hf
  have h2 := two_value hf
  have h3 : f 3 = 3 := by simpa using power_value hf 1
  have inj := injective_pos hf
  by_contra! hji
  have hfij : i ≠ j := by rintro rfl; omega
  have hjlt : j < i := by omega
  have hlarge : 3 < j := by
    by_contra! hsmall
    have ht := hpi.two_le
    interval_cases j
    · omega
    · omega
    · have he : f i = f 2 := by omega
      have : i = 2 := inj hi (by decide : 1 ≤ 2) he
      omega
  have hni : f i ≠ 3 := by
    intro h
    have : i = 3 := inj hi (by decide : 1 ≤ 3) (h.trans h3.symm)
    omega
  have hnj : f j ≠ 3 := by
    intro h
    have : j = 3 := inj hj (by decide : 1 ≤ 3) (h.trans h3.symm)
    omega
  have hrem : 0 < remIndex j := by
    by_contra! hz
    have hr : remIndex j = 0 := by omega
    have he := ((hf j hj).1 hr).trans (eq_power hj hr)
    exact hnj (Nat.prime_eq_prime_of_dvd_pow hpj Nat.prime_three (dvd_of_eq he))
  have hl : IsLeast (choices f j) (f j) := (hf j hj).2 hrem
  obtain ⟨p, hp, _, he⟩ := hl.1.1
  have hpeq : p = f j := (Nat.prime_dvd_prime_iff_eq hp hpj).mp ⟨_, he⟩
  have hone : f (remIndex j) = 1 := by
    change f j = p * f (remIndex j) at he
    exact Nat.eq_of_mul_eq_mul_left hp.pos (show p * f (remIndex j) = p * 1 by
      rw [← he, Nat.mul_one, hpeq])
  have hc : f i ∈ choices f j := by
    refine ⟨⟨f i, hpi, hni, ?_⟩, ?_⟩
    · rw [hone, Nat.mul_one]
    · intro m hm hmj
      exact distinct_values hf hm (hmj.trans hjlt)
  exact (Nat.not_le_of_gt hval) (hl.2 hc)

end OMA.S_oeis_a356867

open OMA.S_oeis_a356867

theorem OMA.solution : type_of% @OMA.S_oeis_a356867.main := by
  refine ⟨rule_exists, fun f hf => ⟨⟨?_, injective_pos hf, ?_⟩, ?_⟩⟩
  · intro n hn
    exact values_pos hf n hn
  · intro n hn
    change occurs f n
    simpa only [pow_zero, Nat.one_mul] using onto_aux hf n hn 0
  · intro i j hi hj
    exact ordered_primes hf hi hj
