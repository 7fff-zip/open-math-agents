import OMAStatements.S_oeis_a382237
import Mathlib

open OMA.S_oeis_a382237 Filter

private theorem z_mem_sums (l : List ℕ) : 0 ∈ sums l := by
  induction l with
  | nil => simp [sums]
  | cons e es ih => simp only [sums, Finset.mem_union]; exact Or.inl ih

private theorem d_mem_sums (l : List ℕ) (d : ℕ) (h : d ∈ l) : d ∈ sums l := by
  induction l with
  | nil => simp at h
  | cons e es ih =>
    simp only [sums, Finset.mem_union]
    rcases List.mem_cons.1 h with h | h
    · exact Or.inr (Finset.mem_image.2 ⟨0, z_mem_sums es, h.symm⟩)
    · exact Or.inl (ih h)

private theorem fam (k : ℕ) : admissible (2*10^(k+1)+3) := by
  have hz : ∀ j, sums (List.replicate j 0 ++ [2]) = {0, 2} := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => simp [List.replicate_succ, sums, ih]
  have hd : Nat.digits 10 (2*10^(k+1)+3) = 3 :: (List.replicate k 0 ++ [2]) := by
    have e : 2*10^(k+1)+3 = 3 + 10*(10^k*2) := by ring
    rw [e, Nat.digits_add 10 (by norm_num) 3 _ (by norm_num) (Or.inl (by norm_num)),
      Nat.digits_base_pow_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by positivity, fun s hs h0 => ?_⟩
  rw [hd, sums, hz] at hs
  have h4 : s = 0 ∨ s = 2 ∨ s = 3 ∨ s = 5 := by
    simp [Finset.image_insert] at hs
    omega
  have h3 : 10^(k+1) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h5 : 10^(k+1) = 10 * 10^k := pow_succ' 10 k
  rcases h4 with rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  all_goals omega

private theorem cnt (k : ℕ) :
    ((Finset.range (10^k)).filter (fun n => 1 ∉ Nat.digits 10 n)).card ≤ 9^k := by
  induction k with
  | zero => exact (Finset.card_filter_le _ _).trans (by simp)
  | succ k ih =>
    have hsub : (Finset.range (10^(k+1))).filter (fun n => 1 ∉ Nat.digits 10 n) ⊆
        (((Finset.range (10^k)).filter (fun n => 1 ∉ Nat.digits 10 n)) ×ˢ
          (Finset.range 10).erase 1).image (fun x => 10 * x.1 + x.2) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range, pow_succ] at hn
      have key : 1 ∉ Nat.digits 10 (n/10) ∧ n % 10 ≠ 1 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp
        · rw [Nat.digits_def' (by norm_num) h, List.mem_cons, not_or] at hn
          exact ⟨hn.2.2, Ne.symm hn.2.1⟩
      rw [Finset.mem_image]
      refine ⟨(n/10, n%10), ?_, Nat.div_add_mod n 10⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
        Finset.mem_range]
      exact ⟨⟨by omega, key.1⟩, key.2, by omega⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul ih (by decide)

private theorem low (h : (Set.ofPred admissible).Infinite) (k n : ℕ) (hn : 9^k ≤ n) :
    10^k ≤ Nat.nth admissible n := by
  classical
  by_contra hc
  have h1 := Nat.count_strict_mono (p := admissible) (Nat.nth_mem_of_infinite h n) (not_le.1 hc)
  rw [Nat.count_nth_of_infinite h] at h1
  have h2 : Nat.count admissible (10^k) ≤ 9^k := by
    rw [Nat.count_eq_card_filter_range]
    refine le_trans (Finset.card_le_card ?_) (cnt k)
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, fun h1 => hm.2.2 1 (d_mem_sums _ _ h1) one_ne_zero (one_dvd _)⟩
  omega

private theorem up (n k : ℕ) (hn : n < 9^(k+1)) :
    Nat.nth Nat.Prime n ≤ 2*(9^(k+1)*(8*(k+1))) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 9^(k+1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = N*(8*(k+1)) := ⟨_, rfl⟩
  rw [← hN] at hn ⊢
  rw [← hm]
  suffices n < Nat.count Nat.Prime (2*m+1) by
    have := Nat.nth_lt_of_lt_count this
    omega
  by_contra hc
  have hN1 : 1 ≤ N := by omega
  have h4 : 4 ≤ m := by
    have : 1*8 ≤ N*(8*(k+1)) := Nat.mul_le_mul hN1 (by omega)
    omega
  have h2m : 2*m ≤ 2^(8*(k+1)) := by
    have h1 : k+1 ≤ 16^k := Nat.lt_pow_self (by norm_num)
    have h2 : N ≤ 16^(k+1) := by rw [hN]; exact Nat.pow_le_pow_left (by norm_num) _
    have h3 : 16*(k+1) ≤ 16^(k+1) := by rw [pow_succ']; omega
    calc 2*m = N*(16*(k+1)) := by rw [hm]; ring
      _ ≤ 16^(k+1)*16^(k+1) := Nat.mul_le_mul h2 h3
      _ = 2^(8*(k+1)) := by rw [← mul_pow, pow_mul]; norm_num
  have hm0 : 0 < 2*m := by omega
  have hcb : Nat.centralBinom m ≤ (2*m)^N := by
    calc Nat.centralBinom m = ∏ p ∈ (Finset.range (2*m+1)).filter Nat.Prime,
          p ^ m.centralBinom.factorization p := by
          refine ((Finset.prod_filter_of_ne ?_).trans
            (Nat.prod_pow_factorization_centralBinom m)).symm
          intro p _ hp
          by_contra h
          exact hp (by simp [Nat.factorization_eq_zero_of_not_prime, h])
      _ ≤ (2*m)^((Finset.range (2*m+1)).filter Nat.Prime).card :=
          Finset.prod_le_pow_card _ _ _ (fun p _ => by
            rw [Nat.centralBinom_eq_two_mul_choose]
            exact Nat.pow_factorization_choose_le hm0)
      _ ≤ (2*m)^N := by
          apply Nat.pow_le_pow_right hm0
          rw [← Nat.count_eq_card_filter_range]
          omega
  have : 4^m < 4^m := calc
    4^m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m h4
    _ ≤ (2*m) * (2*m)^N := Nat.mul_le_mul (by omega) hcb
    _ = (2*m)^(N+1) := (pow_succ' _ _).symm
    _ ≤ (2*m)^(2*N) := Nat.pow_le_pow_right hm0 (by omega)
    _ = ((2*m)^2)^N := pow_mul _ _ _
    _ ≤ ((2^(8*(k+1)))^2)^N := Nat.pow_le_pow_left (Nat.pow_le_pow_left h2m 2) N
    _ = 4^m := by
      have e : (4:ℕ) = 2^2 := by norm_num
      rw [hm, e, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
  exact lt_irrefl _ this

theorem OMA.solution : type_of% @OMA.S_oeis_a382237.main := by
  have hinf : (Set.ofPred admissible).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2*10^(k+1)+3) ?_
      (fun k => fam k)
    intro a b h
    change 2*10^(a+1)+3 = 2*10^(b+1)+3 at h
    have h' : 10^(a+1) = 10^(b+1) := by omega
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 10) h'
    omega
  refine ⟨hinf, Filter.tendsto_atTop_atTop.2 fun B =>
    ⟨9^(2*Nat.ceil (B*23328)), fun n hn => ?_⟩⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 9 n := ⟨_, rfl⟩
  have hn9 : 9^k ≤ n := by
    rw [hk]
    refine Nat.pow_log_le_self 9 ?_
    have := Nat.one_le_pow (2*Nat.ceil (B*23328)) 9 (by norm_num)
    omega
  have hlt : n < 9^(k+1) := by rw [hk]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨j, hjk⟩ : ∃ j, j = k/2 := ⟨_, rfl⟩
  have hj : Nat.ceil (B*23328) ≤ j := by
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 9) hn
    omega
  have hB : B ≤ ((j:ℝ)+1)/23328 := by
    have h1 : (Nat.ceil (B*23328) : ℝ) ≤ j := by exact_mod_cast hj
    have h2 := Nat.le_ceil (B*23328)
    linarith
  have ha : (10:ℝ)^k ≤ (Nat.nth admissible n : ℝ) := by exact_mod_cast low hinf k n hn9
  have hp : (Nat.nth Nat.Prime n : ℝ) ≤ 2*(9^(k+1)*(8*((k:ℝ)+1))) := by
    exact_mod_cast up n k hlt
  have hp0 : (0:ℝ) < (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n).pos
  have h1 : ((j:ℝ)+1)^2/81 ≤ (10/9)^k := by
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/9 by norm_num) j
    have h2j : 2*j ≤ k := by omega
    calc ((j:ℝ)+1)^2/81 = (((j:ℝ)+1)/9)^2 := by ring
      _ ≤ ((10/9:ℝ)^j)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        have e : (1 + 1/9 : ℝ) = 10/9 := by norm_num
        rw [e] at hb
        linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      _ = (10/9)^(2*j) := by rw [← pow_mul, mul_comm]
      _ ≤ (10/9)^k := pow_le_pow_right₀ (by norm_num) h2j
  have h3 : (k:ℝ)+1 ≤ 2*((j:ℝ)+1) := by
    have : k+1 ≤ 2*(j+1) := by omega
    exact_mod_cast this
  rw [le_div_iff₀ hp0]
  calc B * (Nat.nth Nat.Prime n : ℝ)
      ≤ (((j:ℝ)+1)/23328) * (2*(9^(k+1)*(8*((k:ℝ)+1)))) :=
        mul_le_mul hB hp hp0.le (by positivity)
    _ = ((j:ℝ)+1) * ((k:ℝ)+1) * 9^k / 162 := by rw [pow_succ]; ring
    _ ≤ ((j:ℝ)+1) * (2*((j:ℝ)+1)) * 9^k / 162 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity))
          (by positivity)
    _ = ((j:ℝ)+1)^2/81 * 9^k := by ring
    _ ≤ (10/9)^k * 9^k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 10^k := by rw [← mul_pow]; norm_num
    _ ≤ (Nat.nth admissible n : ℝ) := ha
