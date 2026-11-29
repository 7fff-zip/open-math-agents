import OMAStatements.S_oeis_a156703

/-
For k = 2^i * 5^j and d = max i j we have 10^d = k * q with q = 2^(d-i) * 5^(d-j), so the term
10^d * (k-1) / k equals q * (k-1) = 10^d - q. For d = 0 this is 0 (no digits). For d ≥ 1 we have
k ≥ 2, hence 10^(d-1) ≤ 10^d - q < 10^d and the term has exactly d digits. So the terms with
L ≥ 1 digits correspond (through the injective enumeration Nat.nth) to the pairs (i, j) with
max i j = L, and there are (L + 1) + L of them.
-/

namespace A156703Aux

open OMA.S_oeis_a156703

theorem fact2 (i j : ℕ) : (2 ^ i * 5 ^ j).factorization 2 = i := by
  have h2 : (2 ^ i : ℕ) ≠ 0 := by positivity
  have h5 : (5 ^ j : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul h2 h5, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_five]
  simp

theorem fact5 (i j : ℕ) : (2 ^ i * 5 ^ j).factorization 5 = j := by
  have h2 : (2 ^ i : ℕ) ≠ 0 := by positivity
  have h5 : (5 ^ j : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul h2 h5, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_five]
  simp

theorem pow_inj {u v w z : ℕ} (h : 2 ^ u * 5 ^ v = 2 ^ w * 5 ^ z) : u = w ∧ v = z := by
  constructor
  · have t := fact2 u v
    rw [h, fact2] at t
    exact t.symm
  · have t := fact5 u v
    rw [h, fact5] at t
    exact t.symm

theorem max_iff (i j L : ℕ) : max i j = L ↔ (i = L ∧ j ≤ L) ∨ (j = L ∧ i ≤ L) := by
  rcases le_total i j with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

theorem lenDigits (v e : ℕ) (h1 : 10 ^ e ≤ v) (h2 : v < 10 ^ (e + 1)) :
    (Nat.digits 10 v).length = e + 1 := by
  have hpos : 0 < 10 ^ e := by positivity
  have hv : v ≠ 0 := by omega
  rw [Nat.digits_len 10 v (by norm_num) hv]
  have hlog : Nat.log 10 v = e := by
    first
      | exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2
      | exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hv⟩)).mpr ⟨h1, h2⟩
  rw [hlog]

theorem valLemma (i j d : ℕ) (hd : d = max i j) :
    (Nat.digits 10 (10 ^ d * (2 ^ i * 5 ^ j - 1) / (2 ^ i * 5 ^ j))).length = d := by
  have hi : i ≤ d := by
    rw [hd]
    exact le_max_left i j
  have hj : j ≤ d := by
    rw [hd]
    exact le_max_right i j
  have hmax : d = i ∨ d = j := by
    rcases le_total i j with h | h
    · right
      rw [hd, max_eq_right h]
    · left
      rw [hd, max_eq_left h]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 ^ i * 5 ^ j := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 ^ (d - i) * 5 ^ (d - j) := ⟨_, rfl⟩
  have hkpos : 0 < k := by
    rw [hk]
    positivity
  have hqpos : 0 < q := by
    rw [hq]
    positivity
  have si : i + (d - i) = d := by omega
  have sj : j + (d - j) = d := by omega
  have e2 : (2 : ℕ) ^ d = 2 ^ i * 2 ^ (d - i) := by
    rw [← pow_add, si]
  have e5 : (5 : ℕ) ^ d = 5 ^ j * 5 ^ (d - j) := by
    rw [← pow_add, sj]
  have e10 : (10 : ℕ) ^ d = 2 ^ d * 5 ^ d := by
    first
      | exact Nat.mul_pow 2 5 d
      | rw [← mul_pow]
      | (rw [← mul_pow]; norm_num)
  have h10 : 10 ^ d = k * q := by
    rw [e10, e2, e5, hk, hq]
    ring
  rw [← hk]
  have hval : 10 ^ d * (k - 1) / k = q * (k - 1) := by
    rw [h10, mul_assoc]
    exact Nat.mul_div_cancel_left _ hkpos
  rw [hval]
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have hk1 : k = 1 := by
      rw [hk, hi0, hj0]
      norm_num
    rw [hk1, h0]
    simp
  · obtain ⟨e, he⟩ : ∃ e : ℕ, d = e + 1 := ⟨d - 1, by omega⟩
    have hk2 : 2 ≤ k := by
      rw [hk]
      rcases hmax with h | h
      · have h2 : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h5 : 1 ≤ 5 ^ j := by
          have : 0 < 5 ^ j := by positivity
          omega
        exact le_trans (by norm_num : 2 ≤ 2 ^ 1 * 1) (Nat.mul_le_mul h2 h5)
      · have h5 : 5 ^ 1 ≤ 5 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 1 ≤ 2 ^ i := by
          have : 0 < 2 ^ i := by positivity
          omega
        exact le_trans (by norm_num : 2 ≤ 1 * 5 ^ 1) (Nat.mul_le_mul h2 h5)
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = k' + 2 := ⟨k - 2, by omega⟩
    have hp : 10 ^ (e + 1) = 10 ^ e * 10 := pow_succ 10 e
    have s1 : k' + 2 - 1 = k' + 1 := by omega
    have e1 : q * (k - 1) = k' * q + q := by
      rw [hk', s1]
      ring
    have e3 : k * q = k' * q + 2 * q := by
      rw [hk']
      ring
    rw [he, hp, e3] at h10
    rw [e1, he]
    apply lenDigits
    · generalize k' * q = t at h10 ⊢
      generalize 10 ^ e = P at h10 ⊢
      omega
    · rw [hp]
      generalize k' * q = t at h10 ⊢
      generalize 10 ^ e = P at h10 ⊢
      omega

theorem infReg : (setOf IsReg).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => 2 ^ i)
    (Nat.pow_right_injective (le_refl 2))
  intro i
  show ∃ x y : ℕ, 2 ^ i = 2 ^ x * 5 ^ y
  exact ⟨i, 0, by simp⟩

theorem nth0 : Nat.nth IsReg 0 = 1 := by
  rw [Nat.nth_zero]
  apply IsLeast.csInf_eq
  constructor
  · show ∃ x y : ℕ, 1 = 2 ^ x * 5 ^ y
    exact ⟨0, 0, by norm_num⟩
  · intro m hm
    obtain ⟨i, j, hij⟩ : ∃ x y : ℕ, m = 2 ^ x * 5 ^ y := hm
    have : 0 < 2 ^ i * 5 ^ j := by positivity
    omega

theorem a_len (n : ℕ) : ∃ i j : ℕ, Nat.nth IsReg n = 2 ^ i * 5 ^ j ∧
    (Nat.digits 10 (a n)).length = max i j := by
  obtain ⟨i, j, hij⟩ : ∃ x y : ℕ, Nat.nth IsReg n = 2 ^ x * 5 ^ y :=
    Nat.nth_mem_of_infinite infReg n
  refine ⟨i, j, hij, ?_⟩
  have h0 : a n = 10 ^ (max ((Nat.nth IsReg n).factorization 2)
      ((Nat.nth IsReg n).factorization 5)) * (Nat.nth IsReg n - 1) / Nat.nth IsReg n := rfl
  rw [h0, hij, fact2, fact5]
  exact valLemma i j _ rfl

/-- The numbers 2^i * 5^j with max i j = L. -/
def tgt (L : ℕ) : Finset ℕ :=
  (Finset.range (L + 1)).image (fun j => 2 ^ L * 5 ^ j) ∪
    (Finset.range L).image (fun i => 2 ^ i * 5 ^ L)

theorem mem_tgt (L i j : ℕ) : 2 ^ i * 5 ^ j ∈ tgt L ↔ max i j = L := by
  rw [max_iff]
  unfold tgt
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨j', hj', h⟩ | ⟨i', hi', h⟩)
    · obtain ⟨h1, h2⟩ := pow_inj h
      left
      omega
    · obtain ⟨h1, h2⟩ := pow_inj h
      right
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      exact ⟨j, by omega, by rw [h1]⟩
    · rcases Nat.lt_or_ge i L with hlt | hge
      · right
        exact ⟨i, hlt, by rw [h1]⟩
      · have hiL : i = L := by omega
        left
        exact ⟨j, by omega, by rw [hiL]⟩

theorem tgt_reg (L m : ℕ) (hm : m ∈ tgt L) : IsReg m := by
  unfold tgt at hm
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hm
  rcases hm with ⟨j, _, h⟩ | ⟨i, _, h⟩
  · show ∃ x y : ℕ, m = 2 ^ x * 5 ^ y
    exact ⟨L, j, h.symm⟩
  · show ∃ x y : ℕ, m = 2 ^ x * 5 ^ y
    exact ⟨i, L, h.symm⟩

theorem card_tgt (L : ℕ) : (tgt L).card = 2 * L + 1 := by
  have inj1 : Function.Injective (fun j : ℕ => 2 ^ L * 5 ^ j) := by
    intro x y h
    have h' : 2 ^ L * 5 ^ x = 2 ^ L * 5 ^ y := h
    exact (pow_inj h').2
  have inj2 : Function.Injective (fun i : ℕ => 2 ^ i * 5 ^ L) := by
    intro x y h
    have h' : 2 ^ x * 5 ^ L = 2 ^ y * 5 ^ L := h
    exact (pow_inj h').1
  have hdisj : Disjoint ((Finset.range (L + 1)).image (fun j => 2 ^ L * 5 ^ j))
      ((Finset.range L).image (fun i => 2 ^ i * 5 ^ L)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨j, hj, hjm⟩ := h1
    obtain ⟨i, hi, him⟩ := h2
    have h := (pow_inj (him.trans hjm.symm)).1
    omega
  unfold tgt
  have hu : ((Finset.range (L + 1)).image (fun j => 2 ^ L * 5 ^ j) ∪
      (Finset.range L).image (fun i => 2 ^ i * 5 ^ L)).card =
      ((Finset.range (L + 1)).image (fun j => 2 ^ L * 5 ^ j)).card +
      ((Finset.range L).image (fun i => 2 ^ i * 5 ^ L)).card := by
    first
      | exact Finset.card_union_of_disjoint hdisj
      | exact Finset.card_union_eq_card_add_card.mpr hdisj
      | exact Finset.card_disjoint_union hdisj
  rw [hu, Finset.card_image_of_injective _ inj1, Finset.card_image_of_injective _ inj2,
    Finset.card_range, Finset.card_range]
  omega

theorem ncard_tgt (L : ℕ) : ((tgt L : Finset ℕ) : Set ℕ).ncard = 2 * L + 1 := by
  rw [← card_tgt L]
  first
    | exact Set.ncard_coe_finset (tgt L)
    | exact Set.ncard_coe_Finset (tgt L)
    | simp

end A156703Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a156703.main := by
  intro L hL
  have hS : {n : ℕ | 1 ≤ n ∧ (Nat.digits 10 (OMA.S_oeis_a156703.a n)).length = L} =
      Nat.nth OMA.S_oeis_a156703.IsReg ⁻¹' ((A156703Aux.tgt L : Finset ℕ) : Set ℕ) := by
    ext n
    obtain ⟨i, j, hij, hlen⟩ := A156703Aux.a_len n
    show (1 ≤ n ∧ (Nat.digits 10 (OMA.S_oeis_a156703.a n)).length = L) ↔
      Nat.nth OMA.S_oeis_a156703.IsReg n ∈ A156703Aux.tgt L
    rw [hlen, hij, A156703Aux.mem_tgt]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exfalso
        rw [h0, A156703Aux.nth0] at hij
        have h' : 2 ^ 0 * 5 ^ 0 = 2 ^ i * 5 ^ j := by
          rw [← hij]
          norm_num
        obtain ⟨z1, z2⟩ := A156703Aux.pow_inj h'
        rw [A156703Aux.max_iff] at h
        omega
      · exact h0
  have hsub : ((A156703Aux.tgt L : Finset ℕ) : Set ℕ) ⊆
      Set.range (Nat.nth OMA.S_oeis_a156703.IsReg) := by
    rw [Nat.range_nth_of_infinite A156703Aux.infReg]
    intro m hm
    exact A156703Aux.tgt_reg L m (Finset.mem_coe.mp hm)
  have h1 : (Nat.nth OMA.S_oeis_a156703.IsReg ''
      (Nat.nth OMA.S_oeis_a156703.IsReg ⁻¹' ((A156703Aux.tgt L : Finset ℕ) : Set ℕ))).ncard =
      (Nat.nth OMA.S_oeis_a156703.IsReg ⁻¹' ((A156703Aux.tgt L : Finset ℕ) : Set ℕ)).ncard :=
    Set.ncard_image_of_injective _ (Nat.nth_injective A156703Aux.infReg)
  have h2 : Nat.nth OMA.S_oeis_a156703.IsReg ''
      (Nat.nth OMA.S_oeis_a156703.IsReg ⁻¹' ((A156703Aux.tgt L : Finset ℕ) : Set ℕ)) =
      ((A156703Aux.tgt L : Finset ℕ) : Set ℕ) :=
    Set.image_preimage_eq_of_subset hsub
  rw [hS, ← h1, h2]
  exact A156703Aux.ncard_tgt L

-- Re-sent after the statement was merged on main.
