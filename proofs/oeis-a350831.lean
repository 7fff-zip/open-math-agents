import OMAStatements.S_oeis_a350831
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole

-- Problem: A350831: a(n) is the least positive integer not listed earlier such that its first digit together with a(n-1)'s last digit can form a prime
-- Credit: @Luckylamb666

open OMA.S_oeis_a350831

namespace OMA_A350831_Proof

lemma paired_symm {d f : ℕ} (h : paired d f) : paired f d := by
  unfold paired at h ⊢
  exact h.symm

lemma exists_paired_digit {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    ∃ f : ℕ, 1 ≤ f ∧ f ≤ 9 ∧ paired d f := by
  have checked : ∀ i : Fin 9, ∃ j : Fin 9, paired (i.val + 1) (j.val + 1) := by
    unfold paired
    decide +kernel
  obtain ⟨j, hj⟩ := checked ⟨d - 1, by omega⟩
  rw [show d - 1 + 1 = d by omega] at hj
  refine ⟨j.val + 1, by omega, ?_, hj⟩
  have := j.isLt
  omega

lemma digits_getLastD_bounds {n : ℕ} (hn : 0 < n) :
    1 ≤ (Nat.digits 10 n).getLastD 0 ∧ (Nat.digits 10 n).getLastD 0 ≤ 9 := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  have h0 := Nat.getLast_digit_ne_zero 10 hn.ne'
  have h9 := Nat.digits_lt_base (by decide : 1 < 10) (List.getLast_mem hne)
  simp only [Option.getD_some]
  omega

lemma digits_getLastD_mul_pow_add {f e k : ℕ} (hf1 : 1 ≤ f) (hf9 : f ≤ 9)
    (he1 : 1 ≤ e) (he9 : e ≤ 9) (hk : 1 ≤ k) :
    (Nat.digits 10 (f * 10 ^ k + e)).getLastD 0 = f := by
  have h := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := k - 1) (m := f) (n := e) (by decide) (by omega)
  rw [Nat.digits_of_lt 10 e (by omega) (by omega),
    Nat.digits_of_lt 10 f (by omega) (by omega)] at h
  simp only [List.length_singleton, show 1 + (k - 1) = k by omega] at h
  rw [show f * 10 ^ k + e = e + 10 ^ k * f by ring, ← h,
    List.getLastD_eq_getLast?, List.getLast?_append]
  rfl

lemma cand_nonempty (used : List ℕ) (hmod : used.headD 1 % 10 ≠ 0) :
    {y : ℕ | y ∉ used ∧ 0 < y ∧ allowed (used.headD 1) y}.Nonempty := by
  have hd1 : 1 ≤ used.headD 1 % 10 := by omega
  have hd9 : used.headD 1 % 10 ≤ 9 := by omega
  obtain ⟨f, hf1, hf9, hpf⟩ := exists_paired_digit hd1 hd9
  let k := used.sum + 1
  let y := f * 10 ^ k + 1
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hle : y ≤ used.sum := List.le_sum_of_mem hmem
    have hpow : k < 10 ^ k := Nat.lt_pow_self (by decide : 1 < 10)
    have hy : k < y := by
      have : 10 ^ k ≤ f * 10 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  · omega
  · dsimp [y, k]
    rw [pow_succ (10 : ℕ) used.sum, ← mul_assoc, Nat.mul_add_mod_self_right]
    decide
  · rw [digits_getLastD_mul_pow_add hf1 hf9 (by decide) (by decide) (by omega)]
    exact hpf

lemma history_headD_mod (n : ℕ) :
    (history n).headD 1 % 10 ≠ 0 ∧ 0 < (history n).headD 1 := by
  induction n with
  | zero =>
    simp [history]
  | succ n ih =>
    have hne := cand_nonempty (history n) ih.1
    have hmem : next (history n) ∈ {y : ℕ | y ∉ history n ∧ 0 < y ∧ allowed ((history n).headD 1) y} :=
      Nat.sInf_mem hne
    have hhead : (history (n + 1)).headD 1 = next (history n) := rfl
    rw [hhead]
    exact ⟨hmem.2.2.1, hmem.2.1⟩

lemma term_pos (n : ℕ) : 0 < term n := (history_headD_mod n).2

lemma term_mod_ne_zero (n : ℕ) : term n % 10 ≠ 0 := (history_headD_mod n).1

lemma term_succ_mem_cand (n : ℕ) :
    term (n + 1) ∉ history n ∧ 0 < term (n + 1) ∧ allowed (term n) (term (n + 1)) := by
  have hne := cand_nonempty (history n) (history_headD_mod n).1
  have hmem := Nat.sInf_mem hne
  exact hmem

lemma term_mem_history : ∀ {i n : ℕ}, i ≤ n → term i ∈ history n := by
  intro i n hin
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp [term, history]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hin with rfl | hlt
    · simp [term, history]
    · have : term i ∈ history n := ih (by omega)
      simp [history, this]

lemma mem_history_iff (n x : ℕ) : x ∈ history n ↔ ∃ i ≤ n, term i = x := by
  induction n with
  | zero =>
    constructor
    · intro h
      simp only [history, List.mem_singleton] at h
      exact ⟨0, le_rfl, by simp [term, history, h]⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 := by omega
      subst this
      simp [term, history]
  | succ n ih =>
    constructor
    · intro h
      simp only [history, List.mem_cons] at h
      rcases h with rfl | ht
      · exact ⟨n + 1, le_rfl, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih.mp ht
        exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact term_mem_history hi

lemma term_injective : Function.Injective term := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : term i ∈ history (j - 1) := term_mem_history (by omega)
    rw [hij] at hmem
    have hnot : term j ∉ history (j - 1) := by
      have hj : j = (j - 1) + 1 := by omega
      rw [hj]
      exact (term_succ_mem_cand (j - 1)).1
    exact hnot hmem
  · have hmem : term j ∈ history (i - 1) := term_mem_history (by omega)
    rw [← hij] at hmem
    have hnot : term i ∉ history (i - 1) := by
      have hi : i = (i - 1) + 1 := by omega
      rw [hi]
      exact (term_succ_mem_cand (i - 1)).1
    exact hnot hmem

lemma term_succ_le_of_cand {n y : ℕ} (hnot : y ∉ history n) (hpos : 0 < y)
    (hallow : allowed (term n) y) : term (n + 1) ≤ y := by
  exact Nat.sInf_le ⟨hnot, hpos, hallow⟩

lemma mem_range_of_infinite_lastDigit {d f m : ℕ}
    (hinf : {n : ℕ | term n % 10 = d}.Infinite)
    (hpf : paired d f)
    (hm_pos : 0 < m)
    (hm_mod : m % 10 ≠ 0)
    (hm_first : (Nat.digits 10 m).getLastD 0 = f) :
    ∃ n : ℕ, term n = m := by
  by_contra hnot
  push Not at hnot
  have hle : ∀ n ∈ {n : ℕ | term n % 10 = d}, term (n + 1) ≤ m := by
    intro n hn
    have hmem_not : m ∉ history n := by
      intro hmem
      obtain ⟨i, _, hi⟩ := (mem_history_iff n m).mp hmem
      exact hnot i hi
    have hallow : allowed (term n) m := by
      refine ⟨hm_mod, ?_⟩
      rw [hn, hm_first]
      exact hpf
    exact term_succ_le_of_cand hmem_not hm_pos hallow
  have hinj : Function.Injective (fun n : ℕ => term (n + 1)) :=
    term_injective.comp (fun _ _ h => by omega)
  have himg_inf : ((fun n : ℕ => term (n + 1)) '' {n : ℕ | term n % 10 = d}).Infinite :=
    hinf.image (hinj.injOn)
  have himg_sub : ((fun n : ℕ => term (n + 1)) '' {n : ℕ | term n % 10 = d}) ⊆
      (Finset.range (m + 1) : Set ℕ) := by
    rintro y ⟨n, hn, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    have := hle n hn
    omega
  exact himg_inf ((Finset.finite_toSet _).subset himg_sub)

lemma exists_infinite_lastDigit :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 9 ∧ {n : ℕ | term n % 10 = d}.Infinite := by
  let digit (n : ℕ) : Fin 10 := ⟨term n % 10, Nat.mod_lt _ (by decide)⟩
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber digit
  have inf : {n : ℕ | term n % 10 = d.val}.Infinite :=
    (Set.infinite_coe_iff.mp hd).mono fun n hn =>
      congrArg Fin.val (show digit n = d from hn)
  obtain ⟨n, hn⟩ := inf.nonempty
  have hpos := term_mod_ne_zero n
  have hlt := d.isLt
  change term n % 10 = d.val at hn
  exact ⟨d.val, by omega, by omega, inf⟩

lemma all_lastDigits_infinite {e : ℕ} (he1 : 1 ≤ e) (he9 : e ≤ 9) :
    {n : ℕ | term n % 10 = e}.Infinite := by
  obtain ⟨d0, hd1, hd9, hd_inf⟩ := exists_infinite_lastDigit
  obtain ⟨f0, hf1, hf9, hpf0⟩ := exists_paired_digit hd1 hd9
  have hex : ∀ k : ℕ, ∃ n : ℕ, term n = f0 * 10 ^ (k + 1) + e := by
    intro k
    have hpos : 0 < f0 * 10 ^ (k + 1) + e := by omega
    have hmod : (f0 * 10 ^ (k + 1) + e) % 10 = e := by
      rw [pow_succ, ← mul_assoc, Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hmod_ne : (f0 * 10 ^ (k + 1) + e) % 10 ≠ 0 := by omega
    have hfirst : (Nat.digits 10 (f0 * 10 ^ (k + 1) + e)).getLastD 0 = f0 :=
      digits_getLastD_mul_pow_add hf1 hf9 he1 he9 (by omega)
    exact mem_range_of_infinite_lastDigit hd_inf hpf0 hpos hmod_ne hfirst
  choose g hg using hex
  have hg_inj : Function.Injective g := by
    intro k1 k2 h
    have hval : f0 * 10 ^ (k1 + 1) + e = f0 * 10 ^ (k2 + 1) + e := by
      rw [← hg k1, ← hg k2, h]
    have hpow : 10 ^ (k1 + 1) = 10 ^ (k2 + 1) := by
      have : f0 * 10 ^ (k1 + 1) = f0 * 10 ^ (k2 + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hk : k1 + 1 = k2 + 1 := Nat.pow_right_injective (by decide : 2 ≤ 10) hpow
    omega
  have hg_mem : ∀ k : ℕ, g k ∈ {n : ℕ | term n % 10 = e} := by
    intro k
    simp only [Set.mem_ofPred_eq, hg k]
    rw [pow_succ, ← mul_assoc, Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  exact (Set.infinite_range_of_injective hg_inj).mono (by
    rintro n ⟨k, rfl⟩
    exact hg_mem k)

end OMA_A350831_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a350831.main := by
  intro m hm_pos hm_mod
  let f := (Nat.digits 10 m).getLastD 0
  have ⟨hf1, hf9⟩ := OMA_A350831_Proof.digits_getLastD_bounds hm_pos
  obtain ⟨d, hd1, hd9, hpd⟩ := OMA_A350831_Proof.exists_paired_digit hf1 hf9
  have hd_inf := OMA_A350831_Proof.all_lastDigits_infinite hd1 hd9
  exact OMA_A350831_Proof.mem_range_of_infinite_lastDigit hd_inf
    (OMA_A350831_Proof.paired_symm hpd) hm_pos hm_mod rfl
