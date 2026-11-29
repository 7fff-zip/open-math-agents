import OMAStatements.S_oeis_a288475
import Mathlib

/-!
Proof for A288475. With sigma : 1 -> 33, 2 -> 32, 3 -> 122 and the blocks delta(1) = 00,
delta(2) = 1, delta(3) = 01, one pass of the string replacement maps delta(w) to delta(sigma(w)),
so iterate k is delta(sigma^k(1)). The matrix of sigma has characteristic polynomial
P(u) = u^3 - u^2 - 4u + 2 with roots rho in (2.34, 2.35), a in (0.4, 0.5), b in (-1.9, -1.8).
For t = a, b the letter weight phi_t = (2(t - 1), t, t(t - 1)) satisfies phi_t(sigma w) = t phi_t(w),
and the weight rho * (number of 0s) - (number of letters) of delta(w) is a combination of phi_a
and phi_b. A prefix of sigma(l) is sigma of a prefix at most half as long plus at most 3 letters,
so this weight is O(1.9^(log2 p)) = o(p) on prefixes of length p. Hence the zeros have density
1 / rho, the ones density 1 - 1 / rho, and a(n)/n tends to m = rho / (rho - 1). Finally
n <= a(n) <= 2n: every prefix has at most one 0 more than it has letters 1.
-/

namespace OMA.P_oeis_a288475

open OMA.S_oeis_a288475 Filter Topology

/-! ## The sequence, defined as in our own formalization (letters as natural numbers) -/

/-- One pass of StringReplace with the rules 00 -> 0101 and 1 -> 011 over a finite word, read
from the left: where 00 starts it is replaced by 0101, a letter 1 is replaced by 011, and any
other letter is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 1 :: 0 :: 1 :: step l
  | 1 :: l => 0 :: 1 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A288473 (0-indexed): the 1-limiting word, the limit of the odd-numbered iterates.
Letter i is the same in every iterate 2k + 1 with k >= i + 1, and it is read off iterate
2(i + 1) + 1. -/
def W (i : ℕ) : ℕ := (iter (2 * (i + 1) + 1)).getD i 0

/-- A288475(n): the position, counted from 1 as in the entry, of the n-th 1 of A288473. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1


/-- The morphism 1 -> 33, 2 -> 32, 3 -> 122 (every letter other than 1, 2 acts as 3). -/
def σ : ℕ → List ℕ
  | 1 => [3, 3]
  | 2 => [3, 2]
  | _ => [1, 2, 2]

/-- The decoration 1 -> 00, 2 -> 1, 3 -> 01. -/
def δ : ℕ → List ℕ
  | 1 => [0, 0]
  | 2 => [1]
  | _ => [0, 1]

/-- sigma applied to a word. -/
def s (l : List ℕ) : List ℕ := l.flatMap σ

/-- Iterates of sigma on the word 1. -/
def h : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => s (h k)

theorem step_δ (x : ℕ) (l : List ℕ) : step (δ x ++ l) = (σ x).flatMap δ ++ step l := by
  rcases x with _ | _ | _ | x <;> rfl

theorem step_flat (l : List ℕ) : step (l.flatMap δ) = (s l).flatMap δ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, step_δ, ih]
    simp [s, List.flatMap_cons, List.flatMap_append]

theorem iter_eq (k : ℕ) : iter k = (h k).flatMap δ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, ih, step_flat]; rfl

theorem len_s (l : List ℕ) : l.length ≤ (s l).length := by
  induction l with
  | nil => simp [s]
  | cons x l ih =>
    have : 1 ≤ (σ x).length := by rcases x with _ | _ | _ | x <;> simp [σ]
    simp only [s] at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem len_h (k : ℕ) : 1 ≤ (h k).length := by
  induction k with
  | zero => simp [h]
  | succ k ih => exact ih.trans (len_s _)

theorem len_sδ (l : List ℕ) : (l.flatMap δ).length + l.length ≤ ((s l).flatMap δ).length := by
  induction l with
  | nil => simp [s]
  | cons x l ih =>
    have : (δ x).length + 1 ≤ ((σ x).flatMap δ).length := by
      rcases x with _ | _ | _ | x <;> simp [σ, δ]
    simp only [s] at ih ⊢
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons]
    omega

theorem len_iter (k : ℕ) : k + 2 ≤ (iter k).length := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have h1 := len_sδ (h k)
    have h2 := len_h k
    rw [iter_eq] at ih ⊢
    show k + 1 + 2 ≤ ((s (h k)).flatMap δ).length
    omega

theorem flatMap_prefix {g : ℕ → List ℕ} {l1 l2 : List ℕ} (hp : l1 <+: l2) :
    l1.flatMap g <+: l2.flatMap g := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem h_step (k : ℕ) : h (2 * k + 1) <+: h (2 * (k + 1) + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
      show 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 1 + 1 + 1 by ring]
    exact flatMap_prefix (flatMap_prefix ih)

theorem iter_step (k : ℕ) : iter (2 * k + 1) <+: iter (2 * (k + 1) + 1) := by
  rw [iter_eq, iter_eq]
  exact flatMap_prefix (h_step k)

theorem iter_chain (k d : ℕ) : iter (2 * k + 1) <+: iter (2 * (k + d) + 1) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (iter_step (k + d))

theorem W_eq (i K : ℕ) (hK : i + 1 ≤ K) : W i = (iter (2 * K + 1)).getD i 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = i + 1 + d := ⟨K - (i + 1), by omega⟩
  obtain ⟨t, ht⟩ := iter_chain (i + 1) d
  unfold W
  rw [← ht]
  exact (List.getD_append _ _ _ _ (by have := len_iter (2 * (i + 1) + 1); omega)).symm

/-! ## Image blocks -/

/-- The image blocks delta(sigma(x)): 0101, 011, 0011. -/
def Δ (x : ℕ) : List ℕ := (σ x).flatMap δ

theorem iter_succ (k : ℕ) : iter (k + 1) = (h k).flatMap Δ := by
  rw [iter_eq]
  show (s (h k)).flatMap δ = _
  generalize h k = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [s, List.flatMap_cons, List.flatMap_append] at ih ⊢
    rw [ih]; rfl

/-! ## The roots of u^3 - u^2 - 4u + 2 -/

/-- The characteristic polynomial of sigma. -/
def P (u : ℝ) : ℝ := u ^ 3 - u ^ 2 - 4 * u + 2

theorem P_cont : Continuous P := by unfold P; fun_prop

theorem ex_root (lo hi : ℝ) (hlh : lo ≤ hi) (hs : (P lo < 0 ∧ 0 < P hi) ∨ (P hi < 0 ∧ 0 < P lo)) :
    ∃ r, lo < r ∧ r < hi ∧ P r = 0 := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, ⟨r1, r2⟩, hr⟩ := intermediate_value_Ioo hlh P_cont.continuousOn ⟨h1, h2⟩
    exact ⟨r, r1, r2, hr⟩
  · obtain ⟨r, ⟨r1, r2⟩, hr⟩ := intermediate_value_Ioo' hlh P_cont.continuousOn ⟨h1, h2⟩
    exact ⟨r, r1, r2, hr⟩

theorem ex_ρ : ∃ r, (2.34 : ℝ) < r ∧ r < 2.35 ∧ P r = 0 :=
  ex_root _ _ (by norm_num) (Or.inl ⟨by unfold P; norm_num, by unfold P; norm_num⟩)
theorem ex_a : ∃ r, (0.4 : ℝ) < r ∧ r < 0.5 ∧ P r = 0 :=
  ex_root _ _ (by norm_num) (Or.inr ⟨by unfold P; norm_num, by unfold P; norm_num⟩)
theorem ex_b : ∃ r, (-1.9 : ℝ) < r ∧ r < -1.8 ∧ P r = 0 :=
  ex_root _ _ (by norm_num) (Or.inl ⟨by unfold P; norm_num, by unfold P; norm_num⟩)

/-- The Perron root. -/
noncomputable def ρ : ℝ := Classical.choose ex_ρ
/-- The small positive root. -/
noncomputable def ra : ℝ := Classical.choose ex_a
/-- The negative root. -/
noncomputable def rb : ℝ := Classical.choose ex_b

theorem ρ_lo : 2.34 < ρ := (Classical.choose_spec ex_ρ).1
theorem ρ_hi : ρ < 2.35 := (Classical.choose_spec ex_ρ).2.1
theorem ρ_P : P ρ = 0 := (Classical.choose_spec ex_ρ).2.2
theorem a_lo : 0.4 < ra := (Classical.choose_spec ex_a).1
theorem a_hi : ra < 0.5 := (Classical.choose_spec ex_a).2.1
theorem a_P : P ra = 0 := (Classical.choose_spec ex_a).2.2
theorem b_lo : -1.9 < rb := (Classical.choose_spec ex_b).1
theorem b_hi : rb < -1.8 := (Classical.choose_spec ex_b).2.1
theorem b_P : P rb = 0 := (Classical.choose_spec ex_b).2.2

theorem vieta1 : ra + rb + ρ = 1 := by
  have q1 : (ρ - ra) * (ρ ^ 2 + ρ * ra + ra ^ 2 - ρ - ra - 4) = 0 := by
    have h1 := ρ_P; have h2 := a_P; unfold P at h1 h2; linear_combination h1 - h2
  have q2 : (ρ - rb) * (ρ ^ 2 + ρ * rb + rb ^ 2 - ρ - rb - 4) = 0 := by
    have h1 := ρ_P; have h2 := b_P; unfold P at h1 h2; linear_combination h1 - h2
  have n1 : ρ - ra ≠ 0 := by have := ρ_lo; have := a_hi; intro h; linarith
  have n2 : ρ - rb ≠ 0 := by have := ρ_lo; have := b_hi; intro h; linarith
  have n3 : ra - rb ≠ 0 := by have := a_lo; have := b_hi; intro h; linarith
  have e1 := (mul_eq_zero.mp q1).resolve_left n1
  have e2 := (mul_eq_zero.mp q2).resolve_left n2
  have : (ra - rb) * (ρ + ra + rb - 1) = 0 := by linear_combination e1 - e2
  have := (mul_eq_zero.mp this).resolve_left n3
  linarith

theorem vieta3 : ρ * ra * rb = -2 := by
  have q2 : (ρ - rb) * (ρ ^ 2 + ρ * rb + rb ^ 2 - ρ - rb - 4) = 0 := by
    have h1 := ρ_P; have h2 := b_P; unfold P at h1 h2; linear_combination h1 - h2
  have n2 : ρ - rb ≠ 0 := by have := ρ_lo; have := b_hi; intro h; linarith
  have e2 := (mul_eq_zero.mp q2).resolve_left n2
  have s1 := vieta1
  have hb : ρ * rb = ra ^ 2 - ra - 4 := by
    have : ρ = 1 - ra - rb := by linarith
    rw [this] at e2 ⊢
    linear_combination -e2
  have := a_P
  unfold P at this
  linear_combination ra * hb + this

/-! ## Eigen-weights -/

/-- The left eigenvector (2(t - 1), t, t(t - 1)) of sigma for a root t. -/
noncomputable def φ (t : ℝ) : ℕ → ℝ
  | 1 => 2 * (t - 1)
  | 2 => t
  | _ => t * (t - 1)

theorem φ_σ (t : ℝ) (ht : P t = 0) (x : ℕ) : ((σ x).map (φ t)).sum = t * φ t x := by
  unfold P at ht
  rcases x with _ | _ | _ | x
  · simp [σ, φ]; linear_combination (-1) * ht
  · simp [σ, φ]; ring
  · simp [σ, φ]; ring
  · simp [σ, φ]; linear_combination (-1) * ht

theorem sum_flat (φ' : ℕ → ℝ) (t : ℝ) (hφ : ∀ x, ((σ x).map φ').sum = t * φ' x) (l : List ℕ) :
    ((l.flatMap σ).map φ').sum = t * (l.map φ').sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, hφ, ih]; ring

theorem sum_abs (φ' : ℕ → ℝ) (C : ℝ) (hC : ∀ x, |φ' x| ≤ C) (l : List ℕ) :
    |(l.map φ').sum| ≤ C * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := abs_add_le (φ' x) (l.map φ').sum
    have := hC x
    push_cast; linarith

theorem decomp (f : ℕ → List ℕ) (d E : ℕ) (hd : ∀ x, d ≤ (f x).length)
    (hE : ∀ x, (f x).length ≤ E) (l : List ℕ) (n : ℕ) :
    ∃ m r, d * m ≤ n ∧ r.length ≤ E ∧ (l.flatMap f).take n = (l.take m).flatMap f ++ r := by
  induction l generalizing n with
  | nil => exact ⟨0, [], by omega, by simp, by simp⟩
  | cons x l ih =>
    rw [List.flatMap_cons, List.take_append]
    by_cases hn : n ≤ (f x).length
    · refine ⟨0, (f x).take n, by omega, ?_, ?_⟩
      · rw [List.length_take]; have := hE x; omega
      · rw [show n - (f x).length = 0 by omega]; simp
    · obtain ⟨m, r, hm, hr, he⟩ := ih (n - (f x).length)
      refine ⟨m + 1, r, ?_, hr, ?_⟩
      · have := hd x; rw [Nat.mul_succ]; omega
      · rw [List.take_of_length_le (by omega), he, List.take_succ_cons, List.flatMap_cons,
          List.append_assoc]

/-- Prefixes of sigma^k(1): an eigen-weight with eigenvalue at most mu in size grows at most
like mu^J on prefixes of length below 2^J. -/
theorem pbound (φ' : ℕ → ℝ) (t μ C K : ℝ) (hφ : ∀ x, ((σ x).map φ').sum = t * φ' x)
    (hC : ∀ x, |φ' x| ≤ C) (ht : |t| ≤ μ) (hμ : 1 < μ) (hK : 3 * C ≤ K * (μ - 1)) :
    ∀ k J n, n < 2 ^ J → |(((h k).take n).map φ').sum| ≤ K * (μ ^ J - 1) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hK0 : 0 ≤ K := by
    by_contra hk; rw [not_le] at hk; nlinarith
  intro k
  induction k with
  | zero =>
    intro J n hn
    rcases n with _ | n
    · simp; exact mul_nonneg hK0 (by linarith [one_le_pow₀ (n := J) hμ.le])
    · rcases J with _ | J
      · simp at hn
      · have e : ((h 0).take (n + 1)).map φ' = [φ' 1] := by simp [h]
        rw [e, List.sum_singleton]
        have h1 : μ ≤ μ ^ (J + 1) := le_self_pow₀ hμ.le (by omega)
        have := hC 1
        nlinarith
  | succ k ih =>
    intro J n hn
    obtain ⟨m, r, hm, hr, he⟩ := decomp σ 2 3
      (fun x => by rcases x with _ | _ | _ | x <;> simp [σ])
      (fun x => by rcases x with _ | _ | _ | x <;> simp [σ]) (h k) n
    rcases J with _ | J
    · rw [show n = 0 by simpa using hn]; simp
    have hm' : m < 2 ^ J := by rw [pow_succ] at hn; omega
    show |(((s (h k)).take n).map φ').sum| ≤ _
    rw [s, he, List.map_append, List.sum_append, sum_flat φ' t hφ]
    have h1 := ih J m hm'
    have h2 := sum_abs φ' C hC r
    have h3 : (r.length : ℝ) ≤ 3 := by exact_mod_cast hr
    have h4 := abs_add_le (t * ((List.take m (h k)).map φ').sum) (r.map φ').sum
    rw [abs_mul] at h4
    have h5 : |t| * |((List.take m (h k)).map φ').sum| ≤ μ * (K * (μ ^ J - 1)) :=
      mul_le_mul ht h1 (abs_nonneg _) (by linarith)
    rw [pow_succ]
    nlinarith

/-! ## Weights of 0/1 words -/

/-- Weight of a letter of the 0/1 word. -/
noncomputable def ω (x : ℕ) : ℝ := (if x = 0 then ρ else 0) - 1

/-- Weight of a 0/1 word. -/
noncomputable def ψ (w : List ℕ) : ℝ := (w.map ω).sum

theorem ψ_append (l1 l2 : List ℕ) : ψ (l1 ++ l2) = ψ l1 + ψ l2 := by simp [ψ]

theorem ω_abs (x : ℕ) : |ω x| ≤ 2 := by
  have := ρ_lo; have := ρ_hi
  unfold ω
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- The weight of delta(x). -/
noncomputable def D (x : ℕ) : ℝ := ψ (δ x)

theorem ψ_flat (l : List ℕ) : ψ (l.flatMap δ) = (l.map D).sum := by
  induction l with
  | nil => simp [ψ]
  | cons x l ih => rw [List.flatMap_cons, ψ_append, ih]; simp [D]

theorem D_comb (x : ℕ) : (ra - rb) * D x = (ρ * rb - 1) * φ ra x + (1 - ρ * ra) * φ rb x := by
  have s1 := vieta1
  have e3 := vieta3
  rcases x with _ | _ | _ | x
  · simp [D, ψ, δ, ω, φ]; linear_combination (ra - rb) * s1 - (ra - rb) * e3
  · simp [D, ψ, δ, ω, φ]; ring
  · simp [D, ψ, δ, ω, φ]; ring
  · simp [D, ψ, δ, ω, φ]; linear_combination (ra - rb) * s1 - (ra - rb) * e3

theorem D_sum (l : List ℕ) : (ra - rb) * (l.map D).sum =
    (ρ * rb - 1) * (l.map (φ ra)).sum + (1 - ρ * ra) * (l.map (φ rb)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; rw [mul_add, D_comb, ih]; ring

theorem φa_abs (x : ℕ) : |φ ra x| ≤ 6 := by
  have := a_lo; have := a_hi
  rcases x with _ | _ | _ | x <;> simp only [φ] <;> rw [abs_le] <;> constructor <;> nlinarith

theorem φb_abs (x : ℕ) : |φ rb x| ≤ 6 := by
  have := b_lo; have := b_hi
  rcases x with _ | _ | _ | x <;> simp only [φ] <;> rw [abs_le] <;> constructor <;> nlinarith

theorem hbound (k J n : ℕ) (hn : n < 2 ^ J) :
    |(((h k).take n).map D).sum| ≤ 100 * (1.9 : ℝ) ^ J := by
  have ha := pbound (φ ra) ra 1.9 6 20 (φ_σ ra a_P) φa_abs
    (by have := a_lo; have := a_hi; rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num) k J n hn
  have hb := pbound (φ rb) rb 1.9 6 20 (φ_σ rb b_P) φb_abs
    (by have := b_lo; have := b_hi; rw [abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num) k J n hn
  have e := D_sum ((h k).take n)
  set X := (((h k).take n).map D).sum
  set A := (((h k).take n).map (φ ra)).sum
  set B := (((h k).take n).map (φ rb)).sum
  have hab : 2.2 ≤ ra - rb := by have := a_lo; have := b_hi; linarith
  have c1 : |ρ * rb - 1| ≤ 6 := by
    have := ρ_lo; have := ρ_hi; have := b_lo; have := b_hi
    rw [abs_le]; constructor <;> nlinarith
  have c2 : |1 - ρ * ra| ≤ 3 := by
    have := ρ_lo; have := ρ_hi; have := a_lo; have := a_hi
    rw [abs_le]; constructor <;> nlinarith
  have hp : (0 : ℝ) ≤ 1.9 ^ J := by positivity
  have hA : |A| ≤ 20 * 1.9 ^ J := by linarith
  have hB : |B| ≤ 20 * 1.9 ^ J := by linarith
  have h1 : |(ra - rb) * X| ≤ 180 * 1.9 ^ J := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul c1 hA (abs_nonneg _) (by norm_num)
    have := mul_le_mul c2 hB (abs_nonneg _) (by norm_num)
    linarith
  rw [abs_mul, abs_of_pos (by linarith)] at h1
  have : 2.2 * |X| ≤ (ra - rb) * |X| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  nlinarith

/-! ## Counting zeros -/

/-- Number of zeros among W 0, ..., W (p - 1). -/
def N0 (p : ℕ) : ℕ := Nat.count (fun i => W i = 0) p

theorem cnt (L : List ℕ) (p : ℕ) (hlen : p ≤ L.length) (hw : ∀ i, i < p → W i = L.getD i 0) :
    ψ (L.take p) = ρ * N0 p - p := by
  induction p with
  | zero => simp [ψ, N0]
  | succ p ih =>
    have ih' := ih (by omega) (fun i hi => hw i (by omega))
    have hx : L[p]? = some (L.getD p 0) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    have hc := hw p (by omega)
    have hN : N0 (p + 1) = N0 p + if W p = 0 then 1 else 0 := by
      unfold N0; rw [Nat.count_succ]
    rw [List.take_add_one, ψ_append, ih', hx, hN, hc]
    simp only [Option.toList_some]
    generalize L.getD p 0 = x
    by_cases h0 : x = 0
    · simp [ψ, ω, h0]; ring
    · simp [ψ, ω, h0]; ring

theorem disc (p : ℕ) (hp : 1 ≤ p) :
    |ρ * N0 p - p| ≤ 190 * (1.9 : ℝ) ^ Nat.log 2 p + 4 := by
  set K := p + 1
  have hl := len_iter (2 * K + 1)
  rw [← cnt (iter (2 * K + 1)) p (by omega) (fun i hi => W_eq i K (by omega)), iter_eq]
  obtain ⟨m, r, hm, hr, he⟩ := decomp δ 1 2
    (fun x => by rcases x with _ | _ | _ | x <;> simp [δ])
    (fun x => by rcases x with _ | _ | _ | x <;> simp [δ]) (h (2 * K + 1)) p
  rw [he, ψ_append, ψ_flat]
  set L := Nat.log 2 p
  have hpL : p < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hb := hbound (2 * K + 1) (L + 1) m (by omega)
  have hr' : |ψ r| ≤ 4 := by
    have := sum_abs ω 2 ω_abs r
    have : (r.length : ℝ) ≤ 2 := by exact_mod_cast hr
    unfold ψ; linarith
  rw [pow_succ] at hb
  have := abs_add_le ((List.take m (h (2 * K + 1))).map D).sum (ψ r)
  have : (0 : ℝ) ≤ 1.9 ^ L := by positivity
  linarith

theorem log_tend : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩

theorem ρ_pos : 0 < ρ := by linarith [ρ_lo]

theorem N0_lim : Tendsto (fun p : ℕ => (N0 p : ℝ) / p) atTop (𝓝 (1 / ρ)) := by
  have hL := ρ_pos
  have hg : Tendsto (fun p : ℕ => 190 * (0.95 : ℝ) ^ Nat.log 2 p + 4 / (p : ℝ)) atTop (𝓝 0) := by
    have t1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 0.95)
      (by norm_num)).comp log_tend).const_mul 190
    have t3 := tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)
    simpa using t1.add t3
  have hD : Tendsto (fun p : ℕ => (ρ * N0 p - p) / p) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have h4 : (2 : ℝ) ^ Nat.log 2 p ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp', div_le_iff₀ hp']
    have e1 : (0.95 : ℝ) ^ Nat.log 2 p * 2 ^ Nat.log 2 p = (1.9 : ℝ) ^ Nat.log 2 p := by
      rw [← mul_pow]; norm_num
    have h6 : (0 : ℝ) ≤ (0.95 : ℝ) ^ Nat.log 2 p := by positivity
    have e3 : 4 / (p : ℝ) * p = 4 := by field_simp
    calc |ρ * N0 p - p| ≤ 190 * (1.9 : ℝ) ^ Nat.log 2 p + 4 := disc p hp
      _ = 190 * ((0.95 : ℝ) ^ Nat.log 2 p * 2 ^ Nat.log 2 p) + 4 / (p : ℝ) * p := by
          rw [e1, e3]
      _ ≤ 190 * ((0.95 : ℝ) ^ Nat.log 2 p * p) + 4 / (p : ℝ) * p := by gcongr
      _ = _ := by ring
  have := (hD.add_const 1).div_const ρ
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ## Letters are 0 or 1 -/

theorem δ_le (l : List ℕ) : ∀ x ∈ l.flatMap δ, x ≤ 1 := by
  intro x hx
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp hx
  rcases y with _ | _ | _ | y <;> simp [δ] at hy <;> omega

theorem getD_le (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 1) (i : ℕ) : w.getD i 0 ≤ 1 := by
  induction w generalizing i with
  | nil => simp
  | cons y w ih =>
    rcases i with _ | i
    · simpa using hw y (by simp)
    · simpa using ih (fun x hx => hw x (by simp [hx])) i

theorem W_le (i : ℕ) : W i ≤ 1 := by
  rw [W_eq i (i + 1) le_rfl, iter_eq]; exact getD_le _ (δ_le _) i

/-- Number of letters 1 among W 0, ..., W (p - 1). -/
def N1 (p : ℕ) : ℕ := Nat.count (fun i => W i = 1) p

theorem N01 (p : ℕ) : N0 p + N1 p = p := by
  induction p with
  | zero => simp [N0, N1]
  | succ p ih =>
    unfold N0 N1 at *
    rw [Nat.count_succ, Nat.count_succ]
    have := W_le p
    rcases (by omega : W p = 0 ∨ W p = 1) with h0 | h0 <;> simp [h0] <;> omega

/-! ## Excess of zeros -/

/-- +1 for a letter 0, -1 for any other letter. -/
noncomputable def ε (x : ℕ) : ℝ := if x = 0 then 1 else -1

theorem cnt2 (L : List ℕ) (p : ℕ) (hlen : p ≤ L.length) (hw : ∀ i, i < p → W i = L.getD i 0) :
    ((L.take p).map ε).sum = (N0 p : ℝ) - N1 p := by
  induction p with
  | zero => simp [N0, N1]
  | succ p ih =>
    have ih' := ih (by omega) (fun i hi => hw i (by omega))
    have hx : L[p]? = some (L.getD p 0) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    have hc := hw p (by omega)
    have h01 := W_le p
    have hN : N0 (p + 1) = N0 p + if W p = 0 then 1 else 0 := by
      unfold N0; rw [Nat.count_succ]
    have hN1 : N1 (p + 1) = N1 p + if W p = 1 then 1 else 0 := by
      unfold N1; rw [Nat.count_succ]
    rw [List.take_add_one, List.map_append, List.sum_append, ih', hx, hN, hN1, ← hc]
    simp only [Option.toList_some]
    rcases (by omega : W p = 0 ∨ W p = 1) with h0 | h0
    · simp [h0, ε]; ring
    · simp [h0, ε]; ring

theorem Δ_pre (x q : ℕ) : (((Δ x).take q).map ε).sum ≤ 2 := by
  rcases x with _ | _ | _ | x <;> rcases q with _ | _ | _ | _ | q <;> simp [Δ, σ, δ, ε] <;> norm_num

theorem Δ_full (x : ℕ) : ((Δ x).map ε).sum ≤ 0 := by
  rcases x with _ | _ | _ | x <;> simp [Δ, σ, δ, ε] <;> norm_num

theorem E_flat (t : List ℕ) (p : ℕ) : (((t.flatMap Δ).take p).map ε).sum ≤ 2 := by
  induction t generalizing p with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.take_append, List.map_append, List.sum_append]
    by_cases hp : p ≤ (Δ x).length
    · rw [show p - (Δ x).length = 0 by omega, List.take_zero, List.map_nil, List.sum_nil,
        add_zero]
      exact Δ_pre x p
    · rw [List.take_of_length_le (by omega)]
      have := Δ_full x; have := ih (p - (Δ x).length); linarith

theorem he_step (k : ℕ) : h (2 * k) <+: h (2 * (k + 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 by ring]
    exact flatMap_prefix (flatMap_prefix ih)

theorem he_chain (k d : ℕ) : h (2 * k) <+: h (2 * (k + d)) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih => exact ih.trans (he_step (k + d))

theorem h_start (k : ℕ) : ∃ t, h (2 * (k + 1)) = 1 :: 2 :: t := by
  obtain ⟨t, ht⟩ := he_chain 1 k
  refine ⟨[2, 1, 2, 2] ++ t, ?_⟩
  rw [show 2 * (k + 1) = 2 * (1 + k) by ring, ← ht]
  rfl

theorem E_word (K p : ℕ) : (((iter (2 * (K + 1) + 1)).take p).map ε).sum ≤ 1 := by
  obtain ⟨t, ht⟩ := h_start K
  rw [iter_succ, ht]
  have e : (1 :: 2 :: t).flatMap Δ = [0, 1, 0, 1, 0, 1, 1] ++ t.flatMap Δ := by
    simp [List.flatMap_cons, Δ, σ, δ]
  rw [e, List.take_append, List.map_append, List.sum_append]
  by_cases hp : p ≤ 7
  · rw [show p - [0, 1, 0, 1, 0, 1, 1].length = 0 by simp; omega]
    interval_cases p <;> simp [ε] <;> norm_num
  · rw [List.take_of_length_le (by simp; omega)]
    have := E_flat t (p - [0, 1, 0, 1, 0, 1, 1].length)
    simp [ε] at this ⊢
    norm_num at this ⊢
    linarith

theorem excess (p : ℕ) : N0 p ≤ N1 p + 1 := by
  have hl := len_iter (2 * (p + 1) + 1)
  have h1 := cnt2 (iter (2 * (p + 1) + 1)) p (by omega) (fun i hi => W_eq i (p + 1) (by omega))
  have h2 := E_word p p
  have : (N0 p : ℝ) ≤ N1 p + 1 := by linarith
  exact_mod_cast this

theorem N1_lim : Tendsto (fun p : ℕ => (N1 p : ℝ) / p) atTop (𝓝 (1 - 1 / ρ)) := by
  refine (tendsto_const_nhds.sub N0_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have e : (N1 p : ℝ) = p - N0 p := by
    have := N01 p
    have : ((N0 p + N1 p : ℕ) : ℝ) = p := by exact_mod_cast this
    push_cast at this; linarith
  rw [e]; field_simp

theorem f1_pos : 0 < 1 - 1 / ρ := by
  have := ρ_lo
  have : 1 / ρ < 1 := by rw [div_lt_one ρ_pos]; linarith
  linarith

abbrev P1 (i : ℕ) : Prop := W i = 1

theorem p_inf : (Set.ofPred P1).Infinite := by
  intro hfin
  have hf := f1_pos
  have hC : ∀ n, N1 n ≤ hfin.toFinset.card := fun n => Nat.count_le_card hfin _
  have h0 : Tendsto (fun n : ℕ => (hfin.toFinset.card : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hle : 1 - 1 / ρ ≤ 0 := by
    refine le_of_tendsto_of_tendsto' N1_lim h0 fun n => ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hC n) (by positivity)
  linarith

theorem count_two (n : ℕ) : n ≤ N1 (2 * n) := by
  have := N01 (2 * n); have := excess (2 * n); omega

theorem final0 : ∃ m : ℝ, (1.74 ≤ m ∧ m < 1.75) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  have hL := ρ_pos
  have hl1 := ρ_lo
  have hl2 := ρ_hi
  have hρ1 : 0 < ρ - 1 := by linarith
  have hN : ∀ n, 1 ≤ n → N1 (a n) = n := by
    intro n hn
    unfold N1 a
    rw [Nat.count_succ, Nat.count_nth_of_infinite p_inf,
      if_pos (Nat.nth_mem_of_infinite p_inf _)]
    omega
  have hlo : ∀ n, 1 ≤ n → n ≤ a n := by
    intro n hn
    have : n - 1 ≤ Nat.nth (fun i => W i = 1) (n - 1) := Nat.le_nth fun hf => absurd hf p_inf
    unfold a; omega
  have hhi : ∀ n, 1 ≤ n → a n ≤ 2 * n := by
    intro n hn
    have := Nat.nth_lt_of_lt_count (p := fun i => W i = 1) (k := n - 1) (n := 2 * n)
      (by have := count_two n; unfold N1 at this; omega)
    unfold a; omega
  have hat : Tendsto a atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => ?_⟩
    have := hlo n (by omega); omega
  have hm : (1 - 1 / ρ)⁻¹ = ρ / (ρ - 1) := by
    have : ρ ≠ 0 := ne_of_gt hL
    have : ρ - 1 ≠ 0 := ne_of_gt hρ1
    field_simp
  have hm1 : 1.74 ≤ ρ / (ρ - 1) := by rw [le_div_iff₀ hρ1]; linarith
  have hm2 : ρ / (ρ - 1) < 1.75 := by rw [div_lt_iff₀ hρ1]; linarith
  refine ⟨ρ / (ρ - 1), ⟨hm1, hm2⟩, ?_, ?_⟩
  · have hlim := (N1_lim.comp hat).inv₀ (ne_of_gt f1_pos)
    rw [hm] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp, hN n hn, inv_div]
  · intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ) ≤ a n := by exact_mod_cast hlo n hn
    have h2 : (a n : ℝ) ≤ 2 * n := by exact_mod_cast hhi n hn
    have h3 : 1 ≤ (a n : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
    have h4 : (a n : ℝ) / n ≤ 2 := by rw [div_le_iff₀ hn']; linarith
    constructor <;> linarith

/-! ## Bridge to the encoding of the statement (Bool letters, `stage`, `Occurs`) -/

/-- The letter false is 0, true is 1. -/
def enc (b : Bool) : ℕ := if b then 1 else 0

theorem replace_enc : ∀ N (l : List Bool), l.length ≤ N → (replace l).map enc = step (l.map enc)
  | 0, [], _ => rfl
  | 0, _ :: _, hl => by simp at hl
  | N + 1, [], _ => rfl
  | N + 1, [false], _ => rfl
  | N + 1, false :: false :: l, hl => by
      have ih := replace_enc N l (by simp at hl; omega)
      simp only [replace, List.cons_append, List.nil_append, List.map_cons, ih]; rfl
  | N + 1, false :: true :: l, hl => by
      have ih := replace_enc N (true :: l) (by simp at hl ⊢; omega)
      show enc false :: (replace (true :: l)).map enc = _
      rw [ih]; rfl
  | N + 1, true :: l, hl => by
      have ih := replace_enc N l (by simp at hl; omega)
      simp only [replace, List.cons_append, List.nil_append, List.map_cons, ih]; rfl

theorem it_enc (m : ℕ) : (replace^[m] [false, false]).map enc = iter m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', replace_enc _ _ le_rfl, ih]; rfl

theorem stage_enc (k : ℕ) : (stage true k).map enc = iter (2 * k + 1) := by
  show (replace^[2 * k + 1] [false, false]).map enc = _
  exact it_enc _

theorem getD_enc (l : List Bool) (j : ℕ) : (l.map enc).getD j 0 = enc (l.getD j false) := by
  induction l generalizing j with
  | nil => simp [enc]
  | cons b l ih =>
    rcases j with _ | j
    · simp
    · simp only [List.map_cons, List.getD_cons_succ]; exact ih j

theorem W_get (k i : ℕ) (hi : i < (iter (2 * k + 1)).length) : W i = (iter (2 * k + 1)).getD i 0 := by
  rw [W_eq i (k + (i + 1)) (by omega)]
  obtain ⟨t, ht⟩ := iter_chain k (i + 1)
  rw [← ht]
  exact List.getD_append _ _ _ _ hi

theorem cnt_list (c : Bool) (u : List Bool) : ∀ f : ℕ → ℕ,
    (∀ j < u.length, f j = enc (u.getD j false)) →
    Nat.count (fun j => f j = enc c) u.length = u.count c := by
  induction u with
  | nil => simp
  | cons b u ih =>
    intro f hf
    rw [List.length_cons, Nat.count_succ', ih (fun j => f (j + 1))
      (fun j hj => by simpa using hf (j + 1) (by simp; omega))]
    have h0 := hf 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    rw [h0]
    cases b <;> cases c <;> simp [enc, List.count_cons]

theorem occ_iff (n p : ℕ) (hn : 1 ≤ n) : Occurs true true n p ↔ p = a n := by
  constructor
  · rintro ⟨k, u, v, hs, hn', hp⟩
    have hL : iter (2 * k + 1) = u.map enc ++ enc true :: v.map enc := by
      rw [← stage_enc, hs, List.map_append, List.map_cons]
    have hq : W u.length = 1 := by
      rw [W_get k _ (by rw [hL]; simp), hL, List.getD_append_right _ _ _ _ (by simp)]
      simp [enc]
    have hc := cnt_list true u W (fun j hj => by
      rw [W_get k j (by rw [hL]; simp; omega), hL, List.getD_append _ _ _ _ (by simp; omega),
        getD_enc])
    have hc' : Nat.count (fun j => W j = 1) u.length = u.count true := by simpa [enc] using hc
    unfold a
    rw [hp, show n - 1 = u.count true by omega, ← hc', Nat.nth_count (p := fun i => W i = 1) hq]
  · intro hp
    subst hp
    set q := Nat.nth (fun i => W i = 1) (n - 1)
    set k := q + 1
    obtain ⟨st, hst⟩ : ∃ st, st = stage true k := ⟨_, rfl⟩
    have hse : st.map enc = iter (2 * k + 1) := by rw [hst]; exact stage_enc k
    have hlen : q < st.length := by
      have h1 := congrArg List.length hse
      rw [List.length_map] at h1
      have := len_iter (2 * k + 1)
      omega
    have hlen' : q < (iter (2 * k + 1)).length := by
      rw [← hse, List.length_map]; exact hlen
    have hx : st[q] = true := by
      have h1 : W q = enc (st.getD q false) := by rw [W_get k q hlen', ← hse, getD_enc]
      have h2 : W q = 1 := Nat.nth_mem_of_infinite p_inf _
      rw [List.getD_eq_getElem _ _ hlen] at h1
      revert h1; cases st[q] <;> simp [enc, h2]
    refine ⟨k, st.take q, st.drop (q + 1), ?_, ?_, ?_⟩
    · rw [← hst]
      conv_lhs => rw [← List.take_append_drop q st]
      rw [List.drop_eq_getElem_cons hlen, hx]
    · have hc := cnt_list true (st.take q) W (fun j hj => by
        have hj' : j < q := by rw [List.length_take] at hj; omega
        rw [W_get k j (by omega), ← hse, getD_enc]
        congr 1
        conv_lhs => rw [← List.take_append_drop q st]
        exact List.getD_append _ _ _ _ hj)
      rw [List.length_take, min_eq_left hlen.le] at hc
      have hc' : Nat.count (fun j => W j = 1) q = (st.take q).count true := by
        simpa [enc] using hc
      rw [← hc', Nat.count_nth_of_infinite p_inf]
      omega
    · rw [List.length_take, min_eq_left hlen.le]; rfl

theorem position_eq (n : ℕ) (hn : 1 ≤ n) : position true true n = a n := by
  unfold position
  rw [show {p | Occurs true true n p} = {a n} from Set.ext fun p => occ_iff n p hn]
  exact csInf_singleton _

theorem ratio_eq (n : ℕ) (hn : 1 ≤ n) : ratio true true n = (a n : ℝ) / n := by
  unfold ratio; rw [position_eq n hn]

theorem final : type_of% @OMA.S_oeis_a288475.main := by
  obtain ⟨m, hm, hT, hB⟩ := final0
  refine ⟨m, hm, hT.congr' ?_, fun n hn => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ratio_eq n hn]
  · rw [ratio_eq n hn]; exact hB n hn

end OMA.P_oeis_a288475

theorem OMA.solution : type_of% @OMA.S_oeis_a288475.main := OMA.P_oeis_a288475.final
