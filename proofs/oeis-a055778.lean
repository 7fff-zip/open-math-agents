import OMAStatements.S_oeis_a055778

-- Problem: A055778: Number of 1s in the base-phi representation of n.
-- Upstream: formal-conjectures statements/oeis-a055778.lean (declaration OMA.S_oeis_a055778.main)
-- Credit: @tjbanks
--
-- Proof outline.
-- 1. Uniqueness: two finite nonadjacent sets of integer exponents with the same sum of powers of phi
--    are equal (a nonadjacent set with all exponents below M has sum below phi ^ M).
-- 2. An explicit representation repAt m n (valid for n < L_(2m+2), L = Lucas numbers), built by
--    recursion on the level m from the Lucas intervals: for L_(2m) <= n <= L_(2m+1) it is
--    {2m, -2m} plus the representation of n - L_(2m); for L_(2m+1) < n < L_(2m+2) it is
--    {2m+1, -(2m+2)} plus the representation of (n - L_(2m+1)) - phi^(-2m), obtained by expanding
--    the lowest digit. repAt_spec proves it is nonadjacent, sums to n, and tracks digit bounds.
-- 3. Zeckendorf: zeckLen (n + fib i) <= zeckLen n + 1 (zeckLen_add_fib), and a sharper bound
--    zeckLen_Z3 for adding L_(2m+1) to a number in (L_(2m-1), L_(2m)); these give
--    zeckLen n <= length (repAt m n) by induction on the level (zeckLen_le_repAt).
-- 4. The 2583 equality cases are checked by the kernel (decide +kernel) on a computable greedy
--    Zeckendorf list zl (certified through Nat.zeckendorf_sum_fib) against repAt 9 n.

open Real goldenRatio

namespace OMA.A55778

open OMA.S_oeis_a055778 (zeckLen eqList)


-- phi ^ (k+1) = phi ^ k + phi ^ (k-1) for integer exponents
lemma gr_zpow_succ (k : ℤ) : φ ^ (k + 1) = φ ^ k + φ ^ (k - 1) := by
  have hne : φ ≠ 0 := goldenRatio_ne_zero
  have h2 : φ ^ (2 : ℤ) = φ + 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact goldenRatio_sq
  have : k + 1 = (k - 1) + 2 := by ring
  rw [this, zpow_add₀ hne, h2, mul_add, mul_one, ← zpow_add_one₀ hne, sub_add_cancel]

lemma gr_zpow_pos (k : ℤ) : 0 < φ ^ k := zpow_pos goldenRatio_pos k

lemma gr_zpow_mono {a b : ℤ} (h : a ≤ b) : φ ^ a ≤ φ ^ b :=
  zpow_le_zpow_right₀ one_lt_goldenRatio.le h

-- a nonadjacent finite set of exponents all below M has sum below phi ^ M
lemma sum_lt_of_nonadj (S : Finset ℤ) :
    ∀ M : ℤ, (∀ k ∈ S, k + 1 ∉ S) → (∀ k ∈ S, k < M) → ∑ k ∈ S, φ ^ k < φ ^ M := by
  induction S using Finset.induction_on_max with
  | empty => intro M _ _; simp [gr_zpow_pos]
  | insert a s hlt ih =>
    intro M hS hM
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ k ∈ s, k + 1 ∉ s := fun k hk h1 =>
      hS k (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem h1)
    have hs' : ∀ k ∈ s, k < a - 1 := by
      intro k hk
      have h1 : k + 1 ≠ a := fun h => hS k (Finset.mem_insert_of_mem hk) (h ▸ Finset.mem_insert_self a s)
      have := hlt k hk
      omega
    have ih' := ih (a - 1) hs hs'
    rw [Finset.sum_insert ha]
    have haM : a + 1 ≤ M := hM a (Finset.mem_insert_self a s)
    calc φ ^ a + ∑ k ∈ s, φ ^ k < φ ^ a + φ ^ (a - 1) := by linarith
      _ = φ ^ (a + 1) := (gr_zpow_succ a).symm
      _ ≤ φ ^ M := gr_zpow_mono haM

lemma sum_lt_of_max {S T : Finset ℤ} (hT : ∀ k ∈ T, k + 1 ∉ T) (M : ℤ)
    (hMS : M ∈ S) (hMT : M ∉ T) (hmax : ∀ x ∈ T, x ∉ S → x < M) :
    ∑ k ∈ T, φ ^ k < ∑ k ∈ S, φ ^ k := by
  have h1 : ∑ k ∈ S \ (S ∩ T), φ ^ k + ∑ k ∈ S ∩ T, φ ^ k = ∑ k ∈ S, φ ^ k :=
    Finset.sum_sdiff Finset.inter_subset_left
  have h2 : ∑ k ∈ T \ (S ∩ T), φ ^ k + ∑ k ∈ S ∩ T, φ ^ k = ∑ k ∈ T, φ ^ k :=
    Finset.sum_sdiff Finset.inter_subset_right
  have h3 : ∑ k ∈ T \ (S ∩ T), φ ^ k < φ ^ M := by
    apply sum_lt_of_nonadj
    · intro k hk hk1
      rw [Finset.mem_sdiff] at hk hk1
      exact hT k hk.1 hk1.1
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_inter] at hx
      exact hmax x hx.1 (fun h => hx.2 ⟨h, hx.1⟩)
  have h4 : φ ^ M ≤ ∑ k ∈ S \ (S ∩ T), φ ^ k := by
    apply Finset.single_le_sum (f := fun k => φ ^ k) (fun i _ => (gr_zpow_pos i).le)
    rw [Finset.mem_sdiff, Finset.mem_inter]
    exact ⟨hMS, fun h => hMT h.2⟩
  linarith

-- uniqueness of nonadjacent representations
lemma nonadj_sum_inj {S T : Finset ℤ} (hS : ∀ k ∈ S, k + 1 ∉ S) (hT : ∀ k ∈ T, k + 1 ∉ T)
    (h : ∑ k ∈ S, φ ^ k = ∑ k ∈ T, φ ^ k) : S = T := by
  by_contra hne
  set D := (S \ T) ∪ (T \ S) with hD
  have hDne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext x
    constructor
    · intro hx
      by_contra hx'
      have : x ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)
      rw [hemp] at this
      exact Finset.notMem_empty x this
    · intro hx
      by_contra hx'
      have : x ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)
      rw [hemp] at this
      exact Finset.notMem_empty x this
  set M := D.max' hDne with hM
  have hMD : M ∈ D := Finset.max'_mem D hDne
  have hle : ∀ x ∈ D, x ≤ M := fun x hx => Finset.le_max' D x hx
  rw [hD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hMD
  rcases hMD with ⟨hMS, hMT⟩ | ⟨hMT, hMS⟩
  · have := sum_lt_of_max hT M hMS hMT (fun x hx hx' => by
      have hxD : x ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)
      have := hle x hxD
      have : x ≠ M := fun hxM => hMT (hxM ▸ hx)
      omega)
    linarith
  · have := sum_lt_of_max hS M hMT hMS (fun x hx hx' => by
      have hxD : x ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hx'⟩)
      have := hle x hxD
      have : x ≠ M := fun hxM => hMS (hxM ▸ hx)
      omega)
    linarith




lemma zeckLen_zero : zeckLen 0 = 0 := by simp [zeckLen]

-- ZG: greedy step
lemma zeckLen_fib_add (g t : ℕ) (ht : t < Nat.fib (g + 1)) :
    zeckLen (Nat.fib (g + 2) + t) = zeckLen t + 1 := by
  have hpos : 0 < Nat.fib (g + 2) + t := by
    have := Nat.fib_pos.2 (show 0 < g + 2 by omega)
    omega
  have hgf : Nat.greatestFib (Nat.fib (g + 2) + t) = g + 2 := by
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.greatestFib_lt]
      show Nat.fib (g + 2) + t < Nat.fib (g + 3)
      have h3 : Nat.fib (g + 3) = Nat.fib (g + 1) + Nat.fib (g + 2) := Nat.fib_add_two
      omega
    · exact Nat.le_greatestFib.2 (Nat.le_add_right _ _)
  unfold zeckLen
  rw [Nat.zeckendorf_of_pos hpos, hgf, List.length_cons, Nat.add_sub_cancel_left]

lemma fib_eq_or (i : ℕ) : Nat.fib i = 0 ∨ ∃ j, Nat.fib i = Nat.fib (j + 2) := by
  rcases i with _ | _ | j
  · left; rfl
  · right; exact ⟨0, rfl⟩
  · right; exact ⟨j, rfl⟩

-- Z1: adding a Fibonacci number increases the Zeckendorf length by at most one
lemma zeckLen_add_fib : ∀ n i : ℕ, zeckLen (n + Nat.fib i) ≤ zeckLen n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i
  rcases fib_eq_or i with h0 | ⟨j, hj⟩
  · rw [h0]; simp
  rw [hj]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [zero_add, show Nat.fib (j + 2) = Nat.fib (j + 2) + 0 by rfl, zeckLen_fib_add j 0 (Nat.fib_pos.2 (by omega))]
  -- n > 0 : write n = Nat.fib (g+2) + r with r < Nat.fib (g+1)
  have hg2 : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.2 (by rw [Nat.fib_two]; exact hn)
  obtain ⟨g, hg⟩ : ∃ g, Nat.greatestFib n = g + 2 := ⟨Nat.greatestFib n - 2, by omega⟩
  have hfle : Nat.fib (g + 2) ≤ n := by rw [← hg]; exact Nat.fib_greatestFib_le n
  have hflt : n < Nat.fib (g + 3) := by
    have := Nat.lt_fib_greatestFib_add_one n
    rw [hg] at this
    exact this
  set r := n - Nat.fib (g + 2) with hr
  have hnr : n = Nat.fib (g + 2) + r := by omega
  have hf3 : Nat.fib (g + 3) = Nat.fib (g + 1) + Nat.fib (g + 2) := Nat.fib_add_two
  have hf2 : Nat.fib (g + 2) = Nat.fib g + Nat.fib (g + 1) := Nat.fib_add_two
  have hf4 : Nat.fib (g + 4) = Nat.fib (g + 2) + Nat.fib (g + 3) := Nat.fib_add_two
  have hrlt : r < Nat.fib (g + 1) := by omega
  have hzn : zeckLen n = zeckLen r + 1 := by rw [hnr]; exact zeckLen_fib_add g r hrlt
  have hrn : r < n := by
    have := Nat.fib_pos.2 (show 0 < g + 2 by omega)
    omega
  obtain hc | hc | hc | hc | hc :
      j + 2 ≤ g ∨ j + 2 = g + 1 ∨ j + 2 = g + 2 ∨ j + 2 = g + 3 ∨ g + 4 ≤ j + 2 := by omega
  · -- small index
    have hfj : Nat.fib (j + 2) ≤ Nat.fib g := Nat.fib_mono hc
    rcases Nat.lt_or_ge (r + Nat.fib (j + 2)) (Nat.fib (g + 1)) with hlt | hge
    · have e : n + Nat.fib (j + 2) = Nat.fib (g + 2) + (r + Nat.fib (j + 2)) := by omega
      rw [e, zeckLen_fib_add g _ hlt, hzn]
      have := ih r hrn (j + 2)
      omega
    · obtain ⟨g', hg'⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      subst hg'
      have hnr' : n = Nat.fib (g' + 3) + r := hnr
      have hrlt' : r < Nat.fib (g' + 2) := hrlt
      have hfj' : Nat.fib (j + 2) ≤ Nat.fib (g' + 1) := hfj
      have hge' : Nat.fib (g' + 2) ≤ r + Nat.fib (j + 2) := hge
      have hf2' : Nat.fib (g' + 2) = Nat.fib g' + Nat.fib (g' + 1) := Nat.fib_add_two
      have hf3' : Nat.fib (g' + 3) = Nat.fib (g' + 1) + Nat.fib (g' + 2) := Nat.fib_add_two
      have hf4' : Nat.fib (g' + 4) = Nat.fib (g' + 2) + Nat.fib (g' + 3) := Nat.fib_add_two
      set u := r + Nat.fib (j + 2) - Nat.fib (g' + 2) with hu
      have hu1 : r + Nat.fib (j + 2) = Nat.fib (g' + 2) + u := by omega
      have hu2 : u < Nat.fib (g' + 1) := by omega
      have hz1 : zeckLen (r + Nat.fib (j + 2)) = zeckLen u + 1 := by
        rw [hu1]; exact zeckLen_fib_add g' u hu2
      have hz2 : zeckLen (n + Nat.fib (j + 2)) = zeckLen u + 1 := by
        have e : n + Nat.fib (j + 2) = Nat.fib (g' + 4) + u := by omega
        rw [e]
        apply zeckLen_fib_add (g' + 2) u
        show u < Nat.fib (g' + 3)
        have : Nat.fib (g' + 1) ≤ Nat.fib (g' + 3) := Nat.fib_mono (by omega)
        omega
      have := ih r hrn (j + 2)
      omega
  · -- index g+1
    rw [hc]
    have e : n + Nat.fib (g + 1) = Nat.fib (g + 3) + r := by omega
    rw [e, zeckLen_fib_add (g + 1) r (by
      show r < Nat.fib (g + 2)
      have : Nat.fib (g + 1) ≤ Nat.fib (g + 2) := Nat.fib_mono (by omega)
      omega), hzn]
    omega
  · -- index g+2
    rw [hc]
    have e : n + Nat.fib (g + 2) = Nat.fib (g + 3) + (r + Nat.fib g) := by omega
    rw [e, zeckLen_fib_add (g + 1) (r + Nat.fib g) (by show r + Nat.fib g < Nat.fib (g + 2); omega), hzn]
    have := ih r hrn g
    omega
  · -- index g+3
    rw [hc]
    have e : n + Nat.fib (g + 3) = Nat.fib (g + 4) + r := by omega
    rw [e, zeckLen_fib_add (g + 2) r (by
      show r < Nat.fib (g + 3)
      have : Nat.fib (g + 1) ≤ Nat.fib (g + 3) := Nat.fib_mono (by omega)
      omega), hzn]
    omega
  · -- large index
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    subst hj'
    rw [add_comm, zeckLen_fib_add (j' + 2) n (by
      show n < Nat.fib (j' + 3)
      have : Nat.fib (g + 3) ≤ Nat.fib (j' + 3) := Nat.fib_mono (by omega)
      omega)]

-- Z3: adding L_{2m+1} = Nat.fib (p+4) + Nat.fib (p+2) to k in (L_{2m-1}, L_{2m}) adds at most one
lemma zeckLen_Z3 (p k : ℕ) (h1 : Nat.fib (p + 2) + Nat.fib p < k) (h2 : k < Nat.fib (p + 3) + Nat.fib (p + 1)) :
    zeckLen (Nat.fib (p + 4) + Nat.fib (p + 2) + k) ≤ zeckLen k + 1 := by
  have hf2 : Nat.fib (p + 2) = Nat.fib p + Nat.fib (p + 1) := Nat.fib_add_two
  have hf3 : Nat.fib (p + 3) = Nat.fib (p + 1) + Nat.fib (p + 2) := Nat.fib_add_two
  have hf4 : Nat.fib (p + 4) = Nat.fib (p + 2) + Nat.fib (p + 3) := Nat.fib_add_two
  have hf5 : Nat.fib (p + 5) = Nat.fib (p + 3) + Nat.fib (p + 4) := Nat.fib_add_two
  rcases Nat.lt_or_ge k (Nat.fib (p + 3)) with hk | hk
  · set r := k - Nat.fib (p + 2) with hr
    have hk' : k = Nat.fib (p + 2) + r := by omega
    have hr1 : r < Nat.fib (p + 1) := by omega
    have hzk : zeckLen k = zeckLen r + 1 := by rw [hk']; exact zeckLen_fib_add p r hr1
    have e : Nat.fib (p + 4) + Nat.fib (p + 2) + k = Nat.fib (p + 5) + (r + Nat.fib p) := by omega
    rw [e, zeckLen_fib_add (p + 3) (r + Nat.fib p) (by show r + Nat.fib p < Nat.fib (p + 4); omega), hzk]
    have := zeckLen_add_fib r p
    omega
  · set r := k - Nat.fib (p + 3) with hr
    have hk' : k = Nat.fib (p + 3) + r := by omega
    have hr1 : r < Nat.fib (p + 1) := by omega
    have hzk : zeckLen k = zeckLen r + 1 := by
      rw [hk']; exact zeckLen_fib_add (p + 1) r (by
        show r < Nat.fib (p + 2)
        omega)
    have e : Nat.fib (p + 4) + Nat.fib (p + 2) + k = Nat.fib (p + 5) + (r + Nat.fib (p + 2)) := by omega
    rw [e, zeckLen_fib_add (p + 3) (r + Nat.fib (p + 2)) (by show r + Nat.fib (p + 2) < Nat.fib (p + 4); omega), hzk]
    have := zeckLen_add_fib r (p + 2)
    omega



def lucPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => ((lucPair n).2, (lucPair n).1 + (lucPair n).2)

def luc (n : ℕ) : ℕ := (lucPair n).1

lemma luc_zero : luc 0 = 2 := rfl
lemma luc_one : luc 1 = 1 := rfl
lemma luc_add_two (n : ℕ) : luc (n + 2) = luc n + luc (n + 1) := rfl

lemma luc_pos : ∀ n, 0 < luc n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by rw [luc_add_two]; have := luc_pos n; omega

lemma luc_real : ∀ n : ℕ, (luc n : ℝ) = φ ^ n + ψ ^ n
  | 0 => by rw [luc_zero]; norm_num
  | 1 => by rw [luc_one]; simp [goldenRatio_add_goldenConj]
  | n + 2 => by
      rw [luc_add_two, Nat.cast_add, luc_real n, luc_real (n + 1)]
      have h1 := goldenRatio_sq
      have h2 := goldenConj_sq
      calc φ ^ n + ψ ^ n + (φ ^ (n + 1) + ψ ^ (n + 1))
          = φ ^ n * (φ + 1) + ψ ^ n * (ψ + 1) := by ring
        _ = φ ^ n * φ ^ 2 + ψ ^ n * ψ ^ 2 := by rw [h1, h2]
        _ = φ ^ (n + 2) + ψ ^ (n + 2) := by ring

lemma goldenConj_pow (n : ℕ) : ψ ^ n = (-1) ^ n * φ ^ (-(n : ℤ)) := by
  have h : ψ = -φ⁻¹ := by rw [inv_goldenRatio, neg_neg]
  rw [h, neg_eq_neg_one_mul, mul_pow, zpow_neg, zpow_natCast, inv_pow]

lemma luc_even' (m : ℕ) : (luc (2 * m + 2) : ℝ) = φ ^ (2 * (m : ℤ) + 2) + φ ^ (-(2 * (m : ℤ) + 2)) := by
  rw [luc_real, goldenConj_pow]
  have h1 : ((-1 : ℝ)) ^ (2 * m + 2) = 1 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num
  rw [h1, one_mul, ← zpow_natCast]
  push_cast
  ring_nf

lemma luc_odd' (m : ℕ) : (luc (2 * m + 3) : ℝ) = φ ^ (2 * (m : ℤ) + 3) - φ ^ (-(2 * (m : ℤ) + 3)) := by
  rw [luc_real, goldenConj_pow]
  have h1 : ((-1 : ℝ)) ^ (2 * m + 3) = -1 := by
    rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
  rw [h1, neg_one_mul, ← zpow_natCast]
  push_cast
  ring_nf

-- descending run s-1, s-3, ..., s-2t+1
def drun (s : ℤ) : ℕ → List ℤ
  | 0 => []
  | t + 1 => (s - 1) :: drun (s - 2) t

lemma drun_length (s : ℤ) (t : ℕ) : (drun s t).length = t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp [drun, ih]

lemma drun_sum (s : ℤ) (t : ℕ) :
    ((drun s t).map (fun k : ℤ => φ ^ k)).sum = φ ^ s - φ ^ (s - 2 * (t : ℤ)) := by
  induction t generalizing s with
  | zero => simp [drun]
  | succ t ih =>
    simp only [drun, List.map_cons, List.sum_cons, ih]
    have h := gr_zpow_succ (s - 1)
    rw [sub_add_cancel, show s - 1 - 1 = s - 2 by ring] at h
    have e : s - 2 - 2 * (t : ℤ) = s - 2 * ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at *
    linarith

lemma drun_mem (s : ℤ) (t : ℕ) : ∀ x ∈ drun s t, s - 2 * (t : ℤ) + 1 ≤ x ∧ x ≤ s - 1 := by
  induction t generalizing s with
  | zero => simp [drun]
  | succ t ih =>
    intro x hx
    simp only [drun, List.mem_cons] at hx
    rcases hx with rfl | hx
    · push_cast; constructor <;> omega
    · have := ih (s - 2) x hx
      push_cast
      constructor <;> omega

lemma drun_pairwise (s : ℤ) (t : ℕ) : (drun s t).Pairwise (fun a b => b + 2 ≤ a) := by
  induction t generalizing s with
  | zero => simp [drun]
  | succ t ih =>
    simp only [drun, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih (s - 2)⟩
    have := drun_mem (s - 2) t b hb
    omega

def repAt : ℕ → ℕ → List ℤ
  | 0, n => if n = 0 then [] else if n = 1 then [0] else [1, -2]
  | m + 1, n =>
    if n < luc (2 * m + 2) then repAt m n
    else if n ≤ luc (2 * m + 3) then
      (2 * (m : ℤ) + 2) :: (repAt m (n - luc (2 * m + 2)) ++ [-(2 * (m : ℤ) + 2)])
    else
      (2 * (m : ℤ) + 3) :: ((repAt m (n - luc (2 * m + 3))).dropLast ++
        drun ((repAt m (n - luc (2 * m + 3))).getLastD 0)
          (((repAt m (n - luc (2 * m + 3))).getLastD 0 + (2 * (m : ℤ) + 2)) / 2).toNat ++
        [-(2 * (m : ℤ) + 4)])

lemma getLastD_cons_append (a b : ℤ) (L : List ℤ) : (a :: (L ++ [b])).getLastD 0 = b := by
  rw [List.getLastD_cons, List.getLastD_concat]

lemma dropLast_append_getLastD (L : List ℤ) (h : L ≠ []) : L.dropLast ++ [L.getLastD 0] = L := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.dropLast_append_getLast h

lemma sum_eq_dropLast (L : List ℤ) (h : L ≠ []) :
    ((L.map (fun k : ℤ => φ ^ k)).sum) =
      ((L.dropLast.map (fun k : ℤ => φ ^ k)).sum) + φ ^ (L.getLastD 0) := by
  conv_lhs => rw [← dropLast_append_getLastD L h]
  simp

lemma repAt_spec (m : ℕ) : ∀ n, n < luc (2 * m + 2) →
    (repAt m n).Pairwise (fun a b => b + 2 ≤ a) ∧
    ((repAt m n).map (fun k : ℤ => φ ^ k)).sum = n ∧
    (∀ x ∈ repAt m n, -(2 * (m : ℤ) + 2) ≤ x ∧ x ≤ 2 * (m : ℤ) + 1) ∧
    (n ≤ luc (2 * m + 1) → ∀ x ∈ repAt m n, -(2 * (m : ℤ)) ≤ x ∧ x ≤ 2 * (m : ℤ)) ∧
    (1 ≤ n → repAt m n ≠ [] ∧ Even ((repAt m n).getLastD 0)) := by
  induction m with
  | zero =>
    intro n hn
    have h3 : luc 2 = 3 := rfl
    rw [h3] at hn
    have h1 : luc 1 = 1 := rfl
    have hphi0 : φ ^ (0 : ℤ) = 1 := zpow_zero φ
    have ha := gr_zpow_succ 0
    have hb := gr_zpow_succ (-1)
    rw [zero_add, hphi0, zero_sub] at ha
    rw [neg_add_cancel, hphi0, show (-1 : ℤ) - 1 = -2 by norm_num] at hb
    interval_cases n
    · simp [repAt]
    · have hr : repAt 0 1 = [0] := rfl
      rw [hr]
      refine ⟨List.pairwise_singleton _ _, by simp, ?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_singleton] at hx; subst hx; norm_num
      · intro _ x hx; simp only [List.mem_singleton] at hx; subst hx; norm_num
      · intro _; exact ⟨by simp, ⟨0, rfl⟩⟩
    · have hr : repAt 0 2 = [1, -2] := rfl
      rw [hr]
      refine ⟨by decide, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat,
          zpow_one]
        rw [zpow_one] at ha
        linarith
      · intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx <;> subst hx <;> norm_num
      · intro h; rw [h1] at h; omega
      · intro _; exact ⟨by simp, ⟨-1, by norm_num⟩⟩
  | succ m ih =>
    intro n hn
    have e4 : 2 * (m + 1) + 2 = 2 * m + 4 := by ring
    have e3 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    rw [e4] at hn
    rw [e3]
    have hL4 : luc (2 * m + 4) = luc (2 * m + 2) + luc (2 * m + 3) := luc_add_two _
    have hL3 : luc (2 * m + 3) = luc (2 * m + 1) + luc (2 * m + 2) := luc_add_two _
    have hL2 : luc (2 * m + 2) = luc (2 * m) + luc (2 * m + 1) := luc_add_two _
    have hp1 := luc_pos (2 * m)
    have hp2 := luc_pos (2 * m + 1)
    rcases Nat.lt_or_ge n (luc (2 * m + 2)) with h1 | h1
    · -- case 1: lower level
      rw [repAt, if_pos h1]
      obtain ⟨hP, hS, hB, hB', hE⟩ := ih n h1
      refine ⟨hP, hS, ?_, ?_, hE⟩
      · intro x hx; have := hB x hx; push_cast; constructor <;> omega
      · intro _ x hx; have := hB x hx; push_cast; constructor <;> omega
    rcases Nat.lt_or_ge (luc (2 * m + 3)) n with h2 | h2
    · -- case 3: n > L_{2m+3}
      rw [repAt, if_neg (not_lt.2 h1), if_neg (not_le.2 h2)]
      set k := n - luc (2 * m + 3) with hk
      have hk1 : 1 ≤ k := by omega
      have hk2 : k < luc (2 * m + 2) := by omega
      obtain ⟨hP, hS, hB, _, hE⟩ := ih k hk2
      obtain ⟨hne, hev⟩ := hE hk1
      set I := repAt m k with hI
      set s := I.getLastD 0 with hs
      obtain ⟨v, hv⟩ := hev
      have hsI : s ∈ I := by
        have h := dropLast_append_getLastD I hne
        rw [← h]
        exact List.mem_append_right _ (by rw [hs]; exact List.mem_singleton_self _)
      have hsB : -(2 * (m : ℤ) + 2) ≤ s ∧ s ≤ 2 * (m : ℤ) + 1 := hB s hsI
      have hdiv : (s + (2 * (m : ℤ) + 2)) / 2 = v + m + 1 := by rw [hv]; omega
      set t := ((s + (2 * (m : ℤ) + 2)) / 2).toNat with ht
      have htZ : (t : ℤ) = v + m + 1 := by
        rw [ht, hdiv, Int.toNat_of_nonneg (by omega)]
      have hID : I = I.dropLast ++ [s] := (dropLast_append_getLastD I hne).symm
      have hDmem : ∀ x ∈ I.dropLast, s + 2 ≤ x := by
        have hP' := hP
        rw [hID, List.pairwise_append] at hP'
        intro x hx
        exact hP'.2.2 x hx s (List.mem_singleton_self s)
      have hDsub : ∀ x ∈ I.dropLast, x ∈ I := fun x hx => List.mem_of_mem_dropLast hx
      have hDP : I.dropLast.Pairwise (fun a b => b + 2 ≤ a) := hP.sublist (List.dropLast_sublist I)
      have hrun := drun_mem s t
      have hrunP := drun_pairwise s t
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- pairwise
        rw [List.pairwise_cons, List.pairwise_append, List.pairwise_append]
        refine ⟨?_, ⟨⟨hDP, hrunP, ?_⟩, List.pairwise_singleton _ _, ?_⟩⟩
        · intro y hy
          simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (hy | hy) | hy
          · have := hB y (hDsub y hy); omega
          · have := hrun y hy; omega
          · omega
        · intro x hx y hy
          have := hDmem x hx
          have := hrun y hy
          omega
        · intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst hy
          simp only [List.mem_append] at hx
          rcases hx with hx | hx
          · have := hDmem x hx; omega
          · have := hrun x hx; omega
      · -- sum
        have hn' : (n : ℝ) = (luc (2 * m + 3) : ℝ) + (k : ℝ) := by
          rw [← Nat.cast_add]; congr 1; omega
        have hSD := sum_eq_dropLast I hne
        rw [hS] at hSD
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_nil,
          List.sum_nil, List.sum_singleton, List.map_singleton, drun_sum]
        rw [hn', luc_odd']
        have hst : s - 2 * (t : ℤ) = -(2 * (m : ℤ) + 2) := by rw [htZ, hv]; ring
        rw [hst]
        have hg := gr_zpow_succ (-(2 * (m : ℤ) + 3))
        rw [show -(2 * (m : ℤ) + 3) + 1 = -(2 * (m : ℤ) + 2) by ring,
          show -(2 * (m : ℤ) + 3) - 1 = -(2 * (m : ℤ) + 4) by ring] at hg
        rw [← hs] at hSD
        linarith
      · -- weak bounds
        intro x hx
        simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with hx | (hx | hx) | hx
        · subst hx; push_cast; constructor <;> omega
        · have := hB x (hDsub x hx); push_cast; constructor <;> omega
        · have := hrun x hx; push_cast; constructor <;> omega
        · subst hx; push_cast; constructor <;> omega
      · -- strong bounds: vacuous
        intro hle; exfalso; omega
      · -- nonempty and even last
        intro _
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [show ((2 * (m : ℤ) + 3) :: (I.dropLast ++ drun s t ++ [-(2 * (m : ℤ) + 4)])) =
            (2 * (m : ℤ) + 3) :: ((I.dropLast ++ drun s t) ++ [-(2 * (m : ℤ) + 4)]) from rfl,
          getLastD_cons_append]
        exact ⟨-((m : ℤ) + 2), by ring⟩
    · -- case 2: L_{2m+2} <= n <= L_{2m+3}
      rw [repAt, if_neg (not_lt.2 h1), if_pos h2]
      set k := n - luc (2 * m + 2) with hk
      have hk1 : k ≤ luc (2 * m + 1) := by omega
      have hk2 : k < luc (2 * m + 2) := by omega
      obtain ⟨hP, hS, _, hB', _⟩ := ih k hk2
      have hB := hB' hk1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons, List.pairwise_append]
        refine ⟨?_, hP, List.pairwise_singleton _ _, ?_⟩
        · intro y hy
          simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with hy | hy
          · have := hB y hy; omega
          · omega
        · intro x hx y hy
          simp only [List.mem_singleton] at hy
          have := hB x hx
          omega
      · have hn' : (n : ℝ) = (luc (2 * m + 2) : ℝ) + (k : ℝ) := by
          rw [← Nat.cast_add]; congr 1; omega
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
          List.map_nil, List.sum_nil, add_zero, hS]
        rw [hn', luc_even']
        ring
      · intro x hx
        simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx | hx
        · subst hx; push_cast; constructor <;> omega
        · have := hB x hx; push_cast; constructor <;> omega
        · subst hx; push_cast; constructor <;> omega
      · intro _ x hx
        simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx | hx
        · subst hx; push_cast; constructor <;> omega
        · have := hB x hx; push_cast; constructor <;> omega
        · subst hx; push_cast; constructor <;> omega
      · intro _
        refine ⟨List.cons_ne_nil _ _, ?_⟩
        rw [getLastD_cons_append]
        exact ⟨-((m : ℤ) + 1), by ring⟩


-- Lucas numbers via Fibonacci
lemma luc_fib : ∀ n, luc (n + 1) = Nat.fib n + Nat.fib (n + 2)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      show luc (n + 1 + 2) = Nat.fib (n + 2) + Nat.fib (n + 4)
      rw [luc_add_two, luc_fib n, luc_fib (n + 1)]
      have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have h2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      have e : Nat.fib (n + 1 + 2) = Nat.fib (n + 3) := rfl
      omega

lemma luc_ge : ∀ n, n ≤ luc n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      rw [luc_add_two]
      have := luc_ge n; have := luc_ge (n + 1); have := luc_pos n; have := luc_pos (n + 1); omega

lemma luc_le_add_two (n : ℕ) : luc n ≤ luc (n + 2) := by rw [luc_add_two]; omega

lemma luc_le_even (m j : ℕ) : luc (2 * m + 2) ≤ luc (2 * (m + j) + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2 * (m + (j + 1)) + 2 = 2 * (m + j) + 2 + 2 := by ring
    rw [e]
    exact le_trans ih (luc_le_add_two _)

lemma repAt_stable (m n : ℕ) (hn : n < luc (2 * m + 2)) : ∀ j, repAt (m + j) n = repAt m n := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hn' : n < luc (2 * (m + j) + 2) := lt_of_lt_of_le hn (luc_le_even m j)
    rw [show m + (j + 1) = (m + j) + 1 from rfl, repAt, if_pos hn', ih]

lemma zeckLen_one : zeckLen 1 = 1 := by
  have := zeckLen_fib_add 0 0 (by decide)
  simpa [zeckLen_zero] using this

lemma zeckLen_two : zeckLen 2 = 1 := by
  have := zeckLen_fib_add 1 0 (by decide)
  rw [zeckLen_zero] at this
  have e : Nat.fib (1 + 2) + 0 = 2 := rfl
  rw [e] at this
  exact this

-- the inequality
lemma zeckLen_le_repAt (m : ℕ) : ∀ n, n < luc (2 * m + 2) → zeckLen n ≤ (repAt m n).length := by
  induction m with
  | zero =>
    intro n hn
    have h3 : luc 2 = 3 := rfl
    rw [h3] at hn
    interval_cases n
    · simp [repAt, zeckLen_zero]
    · have hr : repAt 0 1 = [0] := rfl
      rw [hr, zeckLen_one]; simp
    · have hr : repAt 0 2 = [1, -2] := rfl
      rw [hr, zeckLen_two]; simp
  | succ m ih =>
    intro n hn
    have e4 : 2 * (m + 1) + 2 = 2 * m + 4 := by ring
    rw [e4] at hn
    have hL4 : luc (2 * m + 4) = luc (2 * m + 2) + luc (2 * m + 3) := luc_add_two _
    have hL3 : luc (2 * m + 3) = luc (2 * m + 1) + luc (2 * m + 2) := luc_add_two _
    have hL2 : luc (2 * m + 2) = luc (2 * m) + luc (2 * m + 1) := luc_add_two _
    have hp1 := luc_pos (2 * m)
    have hp2 := luc_pos (2 * m + 1)
    have hF1 : luc (2 * m + 1) = Nat.fib (2 * m) + Nat.fib (2 * m + 2) := luc_fib (2 * m)
    have hF2 : luc (2 * m + 2) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 3) := luc_fib (2 * m + 1)
    have hF3 : luc (2 * m + 3) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 4) := luc_fib (2 * m + 2)
    rcases Nat.lt_or_ge n (luc (2 * m + 2)) with h1 | h1
    · rw [repAt, if_pos h1]; exact ih n h1
    rcases Nat.lt_or_ge (luc (2 * m + 3)) n with h2 | h2
    · -- case 3
      rw [repAt, if_neg (not_lt.2 h1), if_neg (not_le.2 h2)]
      set k := n - luc (2 * m + 3) with hk
      have hk1 : 1 ≤ k := by omega
      have hk2 : k < luc (2 * m + 2) := by omega
      have hih := ih k hk2
      obtain ⟨hP, _, hB, hB', hE⟩ := repAt_spec m k hk2
      obtain ⟨hne, hev⟩ := hE hk1
      set I := repAt m k with hI
      set s := I.getLastD 0 with hs
      obtain ⟨v, hv⟩ := hev
      have hsI : s ∈ I := by
        have h := dropLast_append_getLastD I hne
        rw [← h]
        exact List.mem_append_right _ (by rw [hs]; exact List.mem_singleton_self _)
      have hsB : -(2 * (m : ℤ) + 2) ≤ s ∧ s ≤ 2 * (m : ℤ) + 1 := hB s hsI
      have hdiv : (s + (2 * (m : ℤ) + 2)) / 2 = v + m + 1 := by rw [hv]; omega
      set t := ((s + (2 * (m : ℤ) + 2)) / 2).toNat with ht
      have htZ : (t : ℤ) = v + m + 1 := by
        rw [ht, hdiv, Int.toNat_of_nonneg (by omega)]
      have hlen : ((2 * (m : ℤ) + 3) :: (I.dropLast ++ drun s t ++ [-(2 * (m : ℤ) + 4)])).length
          = I.length - 1 + t + 2 := by
        simp only [List.length_cons, List.length_append, List.length_dropLast, drun_length,
          List.length_singleton, List.length_nil]
      have hIpos : 0 < I.length := List.length_pos_of_ne_nil hne
      rw [hlen]
      rcases Nat.lt_or_ge (luc (2 * m + 1)) k with hk3 | hk3
      · -- Z3
        have hz := zeckLen_Z3 (2 * m) k (by omega) (by omega)
        have e : n = Nat.fib (2 * m + 4) + Nat.fib (2 * m + 2) + k := by omega
        have h1 : zeckLen n ≤ zeckLen k + 1 := by rw [e]; exact hz
        omega
      · -- t >= 1 and Z1 twice
        have hsB' := hB' hk3 s hsI
        have ht1 : 1 ≤ t := by omega
        have e : n = (k + Nat.fib (2 * m + 4)) + Nat.fib (2 * m + 2) := by omega
        have z1 := zeckLen_add_fib (k + Nat.fib (2 * m + 4)) (2 * m + 2)
        have z2 := zeckLen_add_fib k (2 * m + 4)
        have h1 : zeckLen n ≤ zeckLen k + 2 := by rw [e]; omega
        omega
    · -- case 2
      rw [repAt, if_neg (not_lt.2 h1), if_pos h2]
      set k := n - luc (2 * m + 2) with hk
      have hk2 : k < luc (2 * m + 2) := by omega
      have hih := ih k hk2
      have e : n = (k + Nat.fib (2 * m + 3)) + Nat.fib (2 * m + 1) := by omega
      have z1 := zeckLen_add_fib (k + Nat.fib (2 * m + 3)) (2 * m + 1)
      have z2 := zeckLen_add_fib k (2 * m + 3)
      rw [e]
      simp only [List.length_cons, List.length_append, List.length_singleton]
      omega

-- kernel-computable greedy Zeckendorf
def gfibAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, i, a, _ => (i, a)
  | f + 1, n, i, a, b => if n < b then (i, a) else gfibAux f n (i + 1) b (a + b)

def zl : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else
      (gfibAux n n 2 1 2).1 :: zl f (n - (gfibAux n n 2 1 2).2)

def chainB : List ℕ → Bool
  | a :: b :: l => (b + 2 ≤ a) && chainB (b :: l)
  | _ => true

lemma chainB_sound : ∀ l : List ℕ, chainB l = true → l.IsChain (fun a b => b + 2 ≤ a)
  | [], _ => List.IsChain.nil
  | [a], _ => List.isChain_singleton a
  | a :: b :: l, h => by
      simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.isChain_cons_cons.2 ⟨h.1, chainB_sound (b :: l) h.2⟩

lemma isZeckendorfRep_of_chainB (l : List ℕ) (h : chainB (l ++ [0]) = true) : l.IsZeckendorfRep :=
  chainB_sound _ h

def chk (n : ℕ) : Bool :=
  chainB (zl n n ++ [0]) && (((zl n n).map Nat.fib).sum == n) &&
    ((n == 0) || (((zl n n).length == (repAt 9 n).length) == decide (n ∈ eqList)))

lemma chk_all : ∀ n < 2584, chk n = true := by decide +kernel

lemma finite_part (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2583) :
    (zeckLen n = (repAt 9 n).length ↔ n ∈ eqList) := by
  have hc : chk n = true := chk_all n (by omega)
  unfold chk at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hchain, hsum⟩, hc⟩ := hc
  have hz : Nat.zeckendorf n = zl n n := by
    have := Nat.zeckendorf_sum_fib (isZeckendorfRep_of_chainB _ hchain)
    rwa [hsum] at this
  rcases hc with hc | hc
  · omega
  · unfold zeckLen
    rw [hz, ← decide_eq_true_iff (p := n ∈ eqList), ← hc, beq_iff_eq]

lemma luc_twenty : luc 20 = 15127 := rfl

lemma gap_not_adj : ∀ (L : List ℤ), L.Pairwise (fun a b => b + 2 ≤ a) → ∀ k ∈ L, k + 1 ∉ L
  | [], _, k, hk, _ => by simp at hk
  | a :: L, hP, k, hk, hk1 => by
      rw [List.pairwise_cons] at hP
      simp only [List.mem_cons] at hk hk1
      rcases hk with rfl | hk
      · rcases hk1 with h | h
        · omega
        · have := hP.1 _ h; omega
      · rcases hk1 with h | h
        · have := hP.1 _ hk; omega
        · exact gap_not_adj L hP.2 k hk h

theorem solution_aux : ∀ n : ℕ, ∀ S : Finset ℤ, OMA.S_oeis_a055778.IsPhiRep n S →
    zeckLen n ≤ S.card ∧ (1 ≤ n → n ≤ 2583 → (zeckLen n = S.card ↔ n ∈ eqList)) := by
  intro n S hS
  obtain ⟨hadj, hsum⟩ := hS
  have hn : n < luc (2 * n + 2) := by have := luc_ge (2 * n + 2); omega
  obtain ⟨hP, hS', _, _, _⟩ := repAt_spec n n hn
  set L := repAt n n with hL
  have hnd : L.Nodup := hP.imp (fun {a b} h => by omega)
  have hTadj : ∀ k ∈ L.toFinset, k + 1 ∉ L.toFinset := by
    intro k hk hk1
    rw [List.mem_toFinset] at hk hk1
    exact gap_not_adj L hP k hk hk1
  have hTsum : ∑ k ∈ L.toFinset, φ ^ k = (n : ℝ) := by
    rw [List.sum_toFinset _ hnd]; exact hS'
  have hST : S = L.toFinset := nonadj_sum_inj hadj hTadj (hsum.trans hTsum.symm)
  have hcard : S.card = L.length := by rw [hST, List.toFinset_card_of_nodup hnd]
  refine ⟨?_, ?_⟩
  · rw [hcard]; exact zeckLen_le_repAt n n hn
  · intro h1 h2
    rw [hcard]
    have hL9 : (repAt 9 n).length = L.length := by
      rcases Nat.lt_or_ge 9 n with h | h
      · have := repAt_stable 9 n (by rw [luc_twenty]; omega) (n - 9)
        rw [show 9 + (n - 9) = n by omega] at this
        rw [← this]
      · have := repAt_stable n n hn (9 - n)
        rw [show n + (9 - n) = 9 by omega] at this
        rw [this]
    rw [← hL9]
    exact finite_part n h1 h2

end OMA.A55778

theorem OMA.solution : type_of% @OMA.S_oeis_a055778.main := by
  exact OMA.A55778.solution_aux
