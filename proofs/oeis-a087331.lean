import OMAStatements.S_oeis_a087331

/-!
# A087331: the conjecture a(n) ≡ 0 (mod 3) for n > 2 fails at n = 12

The repdigit `2 * R 32` (thirty-two digits 2, where `R k = (10 ^ k - 1) / 9`) equals
`2 * 11 * 17 * 73 * 101 * 137 * 353 * 449 * 641 * 1409 * 69857 * 5882353`, so it has exactly
12 distinct prime factors, and it is `≡ 1 (mod 3)`.
Every smaller repdigit `d * R k` has a different number of distinct prime factors:
for `k ≤ 31`, `k ∉ {24, 30}` we bound `ω (R k) ≤ 9` (an explicit list of primes times a
cofactor coprime to `1000!`, whose prime factors therefore all exceed `1000`), and `ω d ≤ 2`;
`d * R 24` has at most 11 prime factors, `d * R 30` at least 13, and `R 32` exactly 11.
Hence `a 12 = 2 * R 32` and `a 12 % 3 = 1`.
-/

namespace OMA.P_oeis_a087331

lemma pf_sub (l : List ℕ) (h : ∀ x ∈ l, x.Prime) : l.prod.primeFactors ⊆ l.toFinset := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro p hp
    obtain ⟨hpp, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
    rw [List.prod_cons] at hdvd hne
    rw [List.toFinset_cons, Finset.mem_insert]
    rcases hpp.dvd_mul.mp hdvd with h1 | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpp (h x (by simp))).mp h1)
    · exact Or.inr (ih (fun y hy => h y (by simp [hy]))
        (Nat.mem_primeFactors.mpr ⟨hpp, h1, right_ne_zero_of_mul hne⟩))

lemma prod_ne_zero' (l : List ℕ) (h : ∀ x ∈ l, x.Prime) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (h x (by simp)).ne_zero (ih (fun y hy => h y (by simp [hy])))

lemma pf_eq (l : List ℕ) (h : ∀ x ∈ l, x.Prime) : l.prod.primeFactors = l.toFinset := by
  refine Finset.Subset.antisymm (pf_sub l h) ?_
  intro p hp
  rw [List.mem_toFinset] at hp
  exact Nat.mem_primeFactors.mpr ⟨h p hp, List.dvd_prod hp, prod_ne_zero' l h⟩

lemma key (n : ℕ) (l : List ℕ) (c B j : ℕ) (hl : ∀ x ∈ l, x.Prime) (hn : n = l.prod * c)
    (hc : Nat.Coprime c B.factorial) (hcj : c < (B + 1) ^ (j + 1)) :
    n.primeFactors.card ≤ l.toFinset.card + j := by
  by_cases hc0 : c = 0
  · subst hc0; simp [hn]
  rw [hn, Nat.primeFactors_mul (prod_ne_zero' l hl) hc0]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card (pf_sub l hl)) ?_)
  have hge : ∀ p ∈ c.primeFactors, B + 1 ≤ p := by
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    by_contra hlt
    have h1 := (Nat.Coprime.coprime_dvd_left hpd hc).eq_one_of_dvd
      (Nat.dvd_factorial hpp.pos (by omega))
    exact hpp.one_lt.ne' h1
  have h1 : (B + 1) ^ c.primeFactors.card ≤ c :=
    (Finset.pow_card_le_prod _ _ _ hge).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) (Nat.prod_primeFactors_dvd c))
  have hB : 1 < B + 1 := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp at hcj
      omega
    · omega
  have h2 := (Nat.pow_lt_pow_iff_right hB).mp (lt_of_le_of_lt h1 hcj)
  omega

lemma hdig (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) : d.primeFactors.card ≤ 2 := by
  interval_cases d
  · exact (key _ [] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (key _ [2] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (key _ [3] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (key _ [2, 2] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (key _ [5] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (key _ [2, 3] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (key _ [7] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)
  · exact (key _ [2, 2, 2] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans
      (by decide)
  · exact (key _ [3, 3] 1 1 0 (by norm_num) (by decide) (by decide) (by decide)).trans (by decide)

lemma hgen (n : ℕ) (hn : n.primeFactors.card ≤ 9) (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) :
    (d * n).primeFactors.card ≤ 11 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  have := Finset.card_union_le d.primeFactors n.primeFactors
  have := hdig d h1 h9
  omega

lemma hall (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 31) (h3 : k ≠ 24) (h4 : k ≠ 30) :
    ((10 ^ k - 1) / 9).primeFactors.card ≤ 9 := by
  interval_cases k
  · exact (key _ [] 1 1000 0 (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide)
  · exact (key _ [11] 1 1000 0 (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 37] 1 1000 0 (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 101] 1 1000 0 (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide)
  · exact (key _ [41, 271] 1 1000 0 (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 7, 11, 13, 37] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [239, 4649] 1 1000 0 (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 73, 101, 137] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 3, 37, 333667] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 41, 271, 9091] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [21649, 513239] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 7, 11, 13, 37, 101, 9901] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [53, 79] 265371653 1000 2 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 239, 4649, 909091] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 31, 37, 41, 271, 2906161] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 17, 73, 101, 137, 5882353] 1 1000 0 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [2071723] 5363222357 1000 3 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 3, 7, 11, 13, 19, 37, 52579, 333667] 1 1000 0 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [] 1111111111111111111 1000 6 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 41, 101, 271, 3541, 9091, 27961] 1 1000 0 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 37, 43, 239, 1933, 4649, 10838689] 1 1000 0 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 11, 23, 4093, 8779, 21649, 513239] 1 1000 0 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [] 11111111111111111111111 1000 7 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact absurd rfl h3
  · exact (key _ [41, 271, 21401, 25601] 182521213001 1000 3 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 53, 79, 859] 280846283204599997 1000 5 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [3, 3, 3, 37, 757, 333667] 440334654777631 1000 4 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [11, 29, 101, 239, 281, 4649, 909091] 121499449 1000 2 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact (key _ [3191, 16763, 43037, 62003] 77843839397 1000 3 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (by decide)
  · exact absurd rfl h4
  · exact (key _ [2791, 6943319] 57336415063790604359 1000 6 (by norm_num) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans (by decide)

lemma L24p : ∀ x ∈ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001], Nat.Prime x := by
  norm_num

lemma r24 (d : ℕ) (h1 : 1 ≤ d) (h9 : d ≤ 9) : (d * ((10 ^ 24 - 1) / 9)).primeFactors.card ≤ 11 := by
  interval_cases d
  · exact (key _ ([] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([2] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([3] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([2, 2] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([5] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([2, 3] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([7] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([2, 2, 2] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)
  · exact (key _ ([3, 3] ++ [3, 7, 11, 13, 37, 73, 101, 137, 9901, 99990001]) 1 1 0
      (List.forall_mem_append.mpr ⟨by norm_num, L24p⟩) (by decide +kernel) (by decide)
      (by decide)).trans (by decide)

lemma r30 (d : ℕ) (h1 : 1 ≤ d) : 13 ≤ (d * ((10 ^ 30 - 1) / 9)).primeFactors.card := by
  have hR : (10 ^ 30 - 1) / 9 = [3, 7, 11, 13, 31, 37, 41, 211, 241, 271, 2161, 9091, 2906161].prod :=
    by decide +kernel
  have hc : ((10 ^ 30 - 1) / 9).primeFactors.card = 13 := by
    rw [hR, pf_eq _ (by norm_num)]; decide
  have hsub : ((10 ^ 30 - 1) / 9).primeFactors ⊆ (d * ((10 ^ 30 - 1) / 9)).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero (by omega) (by norm_num))
  have := Finset.card_le_card hsub
  omega

lemma r32 : ((10 ^ 32 - 1) / 9).primeFactors.card = 11 := by
  rw [show (10 ^ 32 - 1) / 9 = [11, 17, 73, 101, 137, 353, 449, 641, 1409, 69857, 5882353].prod
    by decide +kernel, pf_eq _ (by norm_num)]
  decide

lemma r32two : (2 * ((10 ^ 32 - 1) / 9)).primeFactors.card = 12 := by
  rw [show 2 * ((10 ^ 32 - 1) / 9) =
    [2, 11, 17, 73, 101, 137, 353, 449, 641, 1409, 69857, 5882353].prod by decide +kernel,
    pf_eq _ (by norm_num)]
  decide

end OMA.P_oeis_a087331

open OMA.P_oeis_a087331 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087331.main := by
  intro h
  have h12 := h 12 (by norm_num)
  unfold OMA.S_oeis_a087331.a at h12
  set S := {m : ℕ | OMA.S_oeis_a087331.IsRepdigit m ∧ m.primeFactors.card = 12} with hS
  have hmem : 2 * ((10 ^ 32 - 1) / 9) ∈ S :=
    ⟨⟨2, 32, by norm_num, by norm_num, by norm_num, rfl⟩, r32two⟩
  have hin : sInf S ∈ S := Nat.sInf_mem ⟨_, hmem⟩
  have hle : sInf S ≤ 2 * ((10 ^ 32 - 1) / 9) := Nat.sInf_le hmem
  obtain ⟨⟨d, k, hd1, hd9, hk, heq⟩, hω⟩ := hin
  rw [heq] at hω hle h12
  have hk32 : k ≤ 32 := by
    by_contra hc
    replace hc : 33 ≤ k := by omega
    have e1 : (10 ^ 33 - 1) / 9 ≤ (10 ^ k - 1) / 9 :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hc) 1)
    have e2 : (10 ^ k - 1) / 9 ≤ d * ((10 ^ k - 1) / 9) := Nat.le_mul_of_pos_left _ hd1
    have e3 : ¬ ((10 ^ 33 - 1) / 9 ≤ 2 * ((10 ^ 32 - 1) / 9)) := by decide +kernel
    exact e3 (e1.trans (e2.trans hle))
  rcases (show k = 24 ∨ k = 30 ∨ k = 32 ∨ (k ≤ 31 ∧ k ≠ 24 ∧ k ≠ 30) by omega) with
    rfl | rfl | rfl | ⟨h31, h24, h30⟩
  · have := r24 d hd1 hd9
    omega
  · have := r30 d hd1
    omega
  · have hd2 : d ≤ 2 := Nat.le_of_mul_le_mul_right hle (by norm_num)
    interval_cases d
    · rw [one_mul, r32] at hω
      omega
    · revert h12
      decide +kernel
  · have := hgen _ (hall k hk h31 h24 h30) d hd1 hd9
    omega
