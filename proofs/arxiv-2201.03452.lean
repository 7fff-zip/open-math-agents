import OMAStatements.S_arxiv_2201_03452

/-!
Proof that every `n × n` Lights Out grid of nullity 2 has `n ≡ 5 (mod 6)`.

Write `M = 1 + R + C`, where `R` and `C` sum over the neighbours in the first and in the second
coordinate; `R` commutes with `M`, so it acts on the kernel `K` of `M`. Let `x ≠ 0` be in `K`.
Since `dim K = 2`, the vectors `x, R x, R² x` are dependent over `GF(2)`, which gives seven cases.

* In six of them `K` contains a nonzero eigenvector `z` of `R`, `R z = λ z`. Then `C z = (λ + 1) z`,
  so a nonzero column of `z` is a `λ`-eigenvector of the path matrix `A` and a nonzero row is a
  `(λ + 1)`-eigenvector. The recurrence `u (k+1) = λ u k + u (k-1)` with zero boundary values shows
  that `A` has eigenvalue `0` only for odd `n` and eigenvalue `1` only for `n ≡ 2 (mod 3)`.
* In the last case `(R² + R + 1) x = 0`. A nonzero column `u` of `x` satisfies
  `(A² + A + 1) u = 0`, and the coupled recurrence for `(u, A u)` has period 5, so `n ≡ 4 (mod 5)`.
  For such `n` the `4 × 4` kernel pattern `Zt`, reflected with period 10, is a vector `y` of `K`
  with `(R² + R + 1) y ≠ 0`. But `x, R x` span `K` and both are killed by `R² + R + 1`:
  contradiction.
-/

namespace OMA.X_arxiv_2201_03452

open OMA.S_arxiv_2201_03452

/-- `w a b = 1` exactly when `a` and `b` are consecutive indices. -/
def w {n : ℕ} (a b : Fin n) : ZMod 2 := if a.val + 1 = b.val ∨ b.val + 1 = a.val then 1 else 0

/-- Sum over the neighbours in the first coordinate. -/
def Rop {n : ℕ} (x : Fin n × Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun c => ∑ a : Fin n, w c.1 a * x (a, c.2)

/-- Sum over the neighbours in the second coordinate. -/
def Cop {n : ℕ} (x : Fin n × Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun c => ∑ b : Fin n, w c.2 b * x (c.1, b)

lemma M_entry {n : ℕ} (i j a b : Fin n) :
    M n (i, j) (a, b) = (if i = a ∧ j = b then 1 else 0) + (if i = a then w j b else 0)
      + (if j = b then w i a else 0) := by
  unfold M w
  simp only [Prod.mk.injEq]
  by_cases h1 : i = a
  · subst h1
    have hii : ¬ (i.val + 1 = i.val ∨ i.val + 1 = i.val) := by omega
    by_cases h2 : j = b
    · subst h2
      have hjj : ¬ (j.val + 1 = j.val ∨ j.val + 1 = j.val) := by omega
      simp
    · simp [h2]
  · by_cases h2 : j = b
    · subst h2
      have hjj : ¬ (j.val + 1 = j.val ∨ j.val + 1 = j.val) := by omega
      simp [h1]
    · simp [h1, h2]

lemma mulVec_eq {n : ℕ} (x : Fin n × Fin n → ZMod 2) :
    (M n).mulVec x = x + Rop x + Cop x := by
  funext c
  obtain ⟨i, j⟩ := c
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, M_entry, Pi.add_apply, Rop, Cop,
    add_mul, Finset.sum_add_distrib]
  have e1 : ∀ a, (∑ b, (if i = a ∧ j = b then (1 : ZMod 2) else 0) * x (a, b))
      = if i = a then x (a, j) else 0 := by
    intro a; by_cases h : i = a <;> simp [h]
  have e2 : ∀ a, (∑ b, (if i = a then w j b else 0) * x (a, b))
      = if i = a then ∑ b, w j b * x (a, b) else 0 := by
    intro a; by_cases h : i = a <;> simp [h]
  have e3 : ∀ a, (∑ b, (if j = b then w i a else 0) * x (a, b)) = w i a * x (a, j) := by
    intro a; simp [ite_mul]
  simp only [e1, e2, e3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma Rop_add {n : ℕ} (x y : Fin n × Fin n → ZMod 2) : Rop (x + y) = Rop x + Rop y := by
  funext c; simp [Rop, mul_add, Finset.sum_add_distrib]

lemma Rop_zero {n : ℕ} : Rop (0 : Fin n × Fin n → ZMod 2) = 0 := by
  funext c; simp [Rop]

lemma Rop_Cop {n : ℕ} (x : Fin n × Fin n → ZMod 2) : Rop (Cop x) = Cop (Rop x) := by
  funext c
  simp only [Rop, Cop, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

lemma add_self_fun {ι : Type} (x : ι → ZMod 2) : x + x = 0 := by
  funext c; exact CharTwo.add_self_eq_zero (x c)

lemma eq_of_add_eq_zero {ι : Type} {x y : ι → ZMod 2} (h : x + y = 0) : y = x := by
  funext c
  have h1 := congrFun h c
  have key : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
  exact key _ _ h1

/-- `Rop` maps the kernel of `M n` into itself. -/
lemma ker_Rop {n : ℕ} {x : Fin n × Fin n → ZMod 2} (hx : (M n).mulVec x = 0) :
    (M n).mulVec (Rop x) = 0 := by
  rw [mulVec_eq] at hx ⊢
  rw [← Rop_Cop, ← Rop_add, ← Rop_add, hx, Rop_zero]

/-- A vector on `Fin n`, shifted by one and extended by zero to all of `ℕ`. -/
def ext {n : ℕ} (u : Fin n → ZMod 2) (k : ℕ) : ZMod 2 :=
  if h : 0 < k ∧ k ≤ n then u ⟨k - 1, by omega⟩ else 0

lemma ext_succ {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n) : ext u (i.val + 1) = u i := by
  unfold ext
  rw [dif_pos ⟨by omega, by omega⟩]
  exact congrArg u (Fin.ext (by simp))

lemma path_sum {n : ℕ} (u : Fin n → ZMod 2) (i : Fin n) :
    ∑ a : Fin n, w i a * u a = ext u i.val + ext u (i.val + 2) := by
  have split : ∀ a : Fin n, w i a * u a
      = (if a.val + 1 = i.val then u a else 0) + (if i.val + 1 = a.val then u a else 0) := by
    intro a
    unfold w
    by_cases h1 : a.val + 1 = i.val
    · have h2 : ¬ (i.val + 1 = a.val) := by omega
      simp [h1, h2]
    · by_cases h2 : i.val + 1 = a.val <;> simp [h1, h2]
  simp only [split, Finset.sum_add_distrib]
  congr 1
  · unfold ext
    by_cases h : 0 < i.val
    · rw [dif_pos ⟨h, by omega⟩, Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
      · rw [if_pos (by simp; omega)]
      · intro b _ hb
        rw [if_neg]
        intro e
        exact hb (Fin.ext (by simp; omega))
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [dif_neg (by omega)]
      exact Finset.sum_eq_zero fun a _ => if_neg (by omega)
  · unfold ext
    by_cases h : i.val + 2 ≤ n
    · rw [dif_pos ⟨by omega, h⟩, Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin n)]
      · rw [if_pos (by simp)]
        exact congrArg u (Fin.ext (by simp))
      · intro b _ hb
        rw [if_neg]
        intro e
        exact hb (Fin.ext (by simp; omega))
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [dif_neg (by omega)]
      exact Finset.sum_eq_zero fun a _ => if_neg (by have := a.isLt; omega)

lemma iter_eq {S : Type} (Φ : S → S) (s : ℕ → S) (n : ℕ) (h : ∀ k < n, s (k + 1) = Φ (s k)) :
    ∀ k ≤ n, s k = Φ^[k] (s 0) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [h k (by omega), ih (by omega), Function.iterate_succ_apply']

/-- One step of the recurrence `e (k+2) = lam * e (k+1) + e k` on pairs `(e k, e (k+1))`. -/
def Φ2 (lam : ZMod 2) (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (p.2, lam * p.2 + p.1)

lemma Φ2_facts : ∀ lam α : ZMod 2, ∀ r : Fin 6, ((Φ2 lam)^[r.val] (0, α)).2 = 0 →
    α = 0 ∨ ((lam = 0 → r.val % 2 = 1) ∧ (lam = 1 → r.val % 3 = 2)) := by decide

lemma Φ2_period : ∀ lam α : ZMod 2, (Φ2 lam)^[6] (0, α) = (0, α) := by decide

/-- A nonzero eigenvector of the path matrix for the eigenvalue `0` forces `n` odd, for the
eigenvalue `1` it forces `n ≡ 2 (mod 3)`. -/
lemma path_eigen {n : ℕ} (u : Fin n → ZMod 2) (hu : u ≠ 0) (lam : ZMod 2)
    (hE : ∀ i, ∑ a, w i a * u a = lam * u i) :
    (lam = 0 → n % 2 = 1) ∧ (lam = 1 → n % 3 = 2) := by
  have he0 : ext u 0 = 0 := by simp [ext]
  have hen : ext u (n + 1) = 0 := by simp [ext]
  have hrec : ∀ k < n, ext u (k + 2) = lam * ext u (k + 1) + ext u k := by
    intro k hk
    have h1 := hE ⟨k, hk⟩
    rw [path_sum] at h1
    rw [← ext_succ u ⟨k, hk⟩] at h1
    have key : ∀ a b c : ZMod 2, a + b = c → b = c + a := by decide
    exact key _ _ _ h1
  have hstep : ∀ k < n, (fun k => (ext u k, ext u (k + 1))) (k + 1)
      = Φ2 lam ((fun k => (ext u k, ext u (k + 1))) k) := by
    intro k hk
    simp only [Φ2]
    rw [hrec k hk]
  have hs := iter_eq (Φ2 lam) (fun k => (ext u k, ext u (k + 1))) n hstep
  have hsn := hs n le_rfl
  simp only [he0] at hsn
  have hper : (Φ2 lam)^[n % 6] (0, ext u 1) = (Φ2 lam)^[n] (0, ext u 1) :=
    Function.IsPeriodicPt.iterate_mod_apply (Φ2_period lam (ext u 1)) n
  have h2 : ((Φ2 lam)^[n % 6] (0, ext u 1)).2 = 0 := by
    rw [hper, ← hsn]; exact hen
  rcases Φ2_facts lam (ext u 1) ⟨n % 6, Nat.mod_lt _ (by norm_num)⟩ h2 with h | h
  · exfalso
    apply hu
    funext i
    have h3 := hs i.val (le_of_lt i.isLt)
    simp only [he0, h] at h3
    have h4 : (Φ2 lam)^[i.val] (0, 0) = (0, 0) :=
      Function.iterate_fixed (by simp [Φ2]) i.val
    rw [h4] at h3
    rw [← ext_succ u i]
    exact (Prod.ext_iff.mp h3).2
  · constructor
    · intro hl
      have := h.1 hl
      simp only at this
      omega
    · intro hl
      have := h.2 hl
      simp only at this
      omega

/-- One step of the coupled recurrence on `(e k, e (k+1), f k, f (k+1))`. -/
def Φ4 (p : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (p.2.1, p.2.2.2 + p.1, p.2.2.2, p.2.2.1 + p.2.2.2 + p.2.1)

lemma Φ4_period : ∀ α β : ZMod 2, Φ4^[5] (0, α, 0, β) = (0, α, 0, β) := by decide

lemma Φ4_facts : ∀ α β : ZMod 2, ∀ r : Fin 5, (Φ4^[r.val] (0, α, 0, β)).2.1 = 0 →
    (Φ4^[r.val] (0, α, 0, β)).2.2.2 = 0 → (α = 0 ∧ β = 0) ∨ r.val = 4 := by decide

/-- The path matrix applied to a vector. -/
def Aop {n : ℕ} (u : Fin n → ZMod 2) : Fin n → ZMod 2 := fun a => ∑ a', w a a' * u a'

/-- A nonzero vector killed by `A ^ 2 + A + 1` (`A` the path matrix) forces `n ≡ 4 (mod 5)`. -/
lemma path_quad {n : ℕ} (u : Fin n → ZMod 2) (hu : u ≠ 0)
    (hQ : ∀ i, Aop (Aop u) i + Aop u i + u i = 0) : n % 5 = 4 := by
  have he0 : ext u 0 = 0 := by simp [ext]
  have hf0 : ext (Aop u) 0 = 0 := by simp [ext]
  have hen : ext u (n + 1) = 0 := by simp [ext]
  have hfn : ext (Aop u) (n + 1) = 0 := by simp [ext]
  have hrec1 : ∀ k < n, ext u (k + 2) = ext (Aop u) (k + 1) + ext u k := by
    intro k hk
    have h1 : Aop u ⟨k, hk⟩ = ext u k + ext u (k + 2) := path_sum u ⟨k, hk⟩
    rw [← ext_succ (Aop u) ⟨k, hk⟩] at h1
    have key : ∀ a b c : ZMod 2, c = a + b → b = c + a := by decide
    exact key _ _ _ h1
  have hrec2 : ∀ k < n, ext (Aop u) (k + 2)
      = ext (Aop u) k + ext (Aop u) (k + 1) + ext u (k + 1) := by
    intro k hk
    have h1 := hQ ⟨k, hk⟩
    have h2 : Aop (Aop u) ⟨k, hk⟩ = ext (Aop u) k + ext (Aop u) (k + 2) :=
      path_sum (Aop u) ⟨k, hk⟩
    rw [h2, ← ext_succ (Aop u) ⟨k, hk⟩, ← ext_succ u ⟨k, hk⟩] at h1
    have key : ∀ a b c d : ZMod 2, a + b + c + d = 0 → b = a + c + d := by decide
    exact key _ _ _ _ h1
  have hstep : ∀ k < n,
      (fun k => (ext u k, ext u (k + 1), ext (Aop u) k, ext (Aop u) (k + 1))) (k + 1)
      = Φ4 ((fun k => (ext u k, ext u (k + 1), ext (Aop u) k, ext (Aop u) (k + 1))) k) := by
    intro k hk
    simp only [Φ4]
    rw [hrec1 k hk, hrec2 k hk]
  have hs := iter_eq Φ4
    (fun k => (ext u k, ext u (k + 1), ext (Aop u) k, ext (Aop u) (k + 1))) n hstep
  have hsn := hs n le_rfl
  simp only [he0, hf0] at hsn
  have hper : Φ4^[n % 5] (0, ext u 1, 0, ext (Aop u) 1) = Φ4^[n] (0, ext u 1, 0, ext (Aop u) 1) :=
    Function.IsPeriodicPt.iterate_mod_apply (Φ4_period (ext u 1) (ext (Aop u) 1)) n
  have h2 : (Φ4^[n % 5] (0, ext u 1, 0, ext (Aop u) 1)).2.1 = 0 := by
    rw [hper, ← hsn]; exact hen
  have h3 : (Φ4^[n % 5] (0, ext u 1, 0, ext (Aop u) 1)).2.2.2 = 0 := by
    rw [hper, ← hsn]; exact hfn
  rcases Φ4_facts (ext u 1) (ext (Aop u) 1) ⟨n % 5, Nat.mod_lt _ (by norm_num)⟩ h2 h3 with h | h
  · exfalso
    apply hu
    funext i
    have h4 := hs i.val (le_of_lt i.isLt)
    simp only [he0, hf0, h.1, h.2] at h4
    have h5 : Φ4^[i.val] (0, 0, 0, 0) = (0, 0, 0, 0) :=
      Function.iterate_fixed (by simp [Φ4]) i.val
    rw [h5] at h4
    rw [← ext_succ u i]
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp h4).2).1
  · exact h

/-- A kernel pattern of the `4 × 4` grid, reflected with period 10 (zero rows and columns at
residues 4 and 9). -/
def Zt : List (List (ZMod 2)) :=
  [[0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 1, 0, 1, 1, 0, 0, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 0],
    [1, 1, 1, 0, 0, 0, 1, 1, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 0, 0, 0, 1, 1, 1, 0],
    [0, 1, 0, 1, 0, 1, 0, 1, 0, 0],
    [0, 0, 1, 1, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def g0 (a b : ℕ) : ZMod 2 := (Zt.getD a []).getD b 0

def SR (g : ℕ → ℕ → ZMod 2) : ℕ → ℕ → ZMod 2 :=
  fun a b => g ((a + 9) % 10) b + g ((a + 1) % 10) b

def SC (g : ℕ → ℕ → ZMod 2) : ℕ → ℕ → ZMod 2 :=
  fun a b => g a ((b + 9) % 10) + g a ((b + 1) % 10)

def tabN {n : ℕ} (g : ℕ → ℕ → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun c => g (c.1.val % 10) (c.2.val % 10)

lemma g0_ker : ∀ a < 10, ∀ b < 10, g0 a b + SR g0 a b + SC g0 a b = 0 := by decide

lemma g0_rows : ∀ b < 10, g0 4 b = 0 ∧ g0 9 b = 0 := by decide

lemma g0_cols : ∀ a < 10, g0 a 4 = 0 ∧ g0 a 9 = 0 := by decide

lemma SRg0_rows : ∀ b < 10, SR g0 4 b = 0 ∧ SR g0 9 b = 0 := by decide

lemma g0_q : g0 0 1 + SR g0 0 1 + SR (SR g0) 0 1 = 1 := by decide

lemma Rop_tab {n : ℕ} (hn : n % 5 = 4) (g : ℕ → ℕ → ZMod 2)
    (hg : ∀ b < 10, g 4 b = 0 ∧ g 9 b = 0) :
    Rop (tabN g : Fin n × Fin n → ZMod 2) = tabN (SR g) := by
  funext c
  obtain ⟨i, j⟩ := c
  have hj : j.val % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hx : ∀ k ≤ n + 1,
      ext (fun a : Fin n => tabN g (a, j)) k = g ((k + 9) % 10) (j.val % 10) := by
    intro k hk
    unfold ext
    by_cases h : 0 < k ∧ k ≤ n
    · rw [dif_pos h]
      simp only [tabN]
      rw [show (k - 1) % 10 = (k + 9) % 10 by omega]
    · rw [dif_neg h]
      have h' : (k + 9) % 10 = 4 ∨ (k + 9) % 10 = 9 := by omega
      rcases h' with h' | h' <;> rw [h']
      · exact ((hg _ hj).1).symm
      · exact ((hg _ hj).2).symm
  show ∑ a, w i a * tabN g (a, j) = _
  rw [path_sum (fun a => tabN g (a, j)) i, hx i.val (by omega), hx (i.val + 2) (by omega)]
  simp only [tabN, SR]
  rw [show (i.val % 10 + 9) % 10 = (i.val + 9) % 10 by omega,
    show (i.val % 10 + 1) % 10 = (i.val + 2 + 9) % 10 by omega]

lemma Cop_tab {n : ℕ} (hn : n % 5 = 4) (g : ℕ → ℕ → ZMod 2)
    (hg : ∀ a < 10, g a 4 = 0 ∧ g a 9 = 0) :
    Cop (tabN g : Fin n × Fin n → ZMod 2) = tabN (SC g) := by
  funext c
  obtain ⟨i, j⟩ := c
  have hi : i.val % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hx : ∀ k ≤ n + 1,
      ext (fun b : Fin n => tabN g (i, b)) k = g (i.val % 10) ((k + 9) % 10) := by
    intro k hk
    unfold ext
    by_cases h : 0 < k ∧ k ≤ n
    · rw [dif_pos h]
      simp only [tabN]
      rw [show (k - 1) % 10 = (k + 9) % 10 by omega]
    · rw [dif_neg h]
      have h' : (k + 9) % 10 = 4 ∨ (k + 9) % 10 = 9 := by omega
      rcases h' with h' | h' <;> rw [h']
      · exact ((hg _ hi).1).symm
      · exact ((hg _ hi).2).symm
  show ∑ b, w j b * tabN g (i, b) = _
  rw [path_sum (fun b => tabN g (i, b)) j, hx j.val (by omega), hx (j.val + 2) (by omega)]
  simp only [tabN, SC]
  rw [show (j.val % 10 + 9) % 10 = (j.val + 9) % 10 by omega,
    show (j.val % 10 + 1) % 10 = (j.val + 2 + 9) % 10 by omega]

lemma tab_ker {n : ℕ} (hn : n % 5 = 4) :
    (M n).mulVec (tabN g0 : Fin n × Fin n → ZMod 2) = 0 := by
  rw [mulVec_eq, Rop_tab hn g0 g0_rows, Cop_tab hn g0 g0_cols]
  funext c
  simp only [Pi.add_apply, tabN, Pi.zero_apply]
  exact g0_ker _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

lemma tab_q {n : ℕ} (hn : n % 5 = 4) :
    (tabN g0 : Fin n × Fin n → ZMod 2) + Rop (tabN g0) + Rop (Rop (tabN g0)) ≠ 0 := by
  rw [Rop_tab hn g0 g0_rows, Rop_tab hn (SR g0) SRg0_rows]
  intro h
  have hn2 : 1 < n := by omega
  have h1 := congrFun h (⟨0, by omega⟩, ⟨1, hn2⟩)
  simp only [Pi.add_apply, tabN, Pi.zero_apply] at h1
  have key : g0 0 1 + SR g0 0 1 + SR (SR g0) 0 1 = 0 := h1
  rw [g0_q] at key
  exact one_ne_zero key

lemma finrank_ker {n : ℕ} (h : n ^ 2 - (M n).rank = 2) :
    Module.finrank (ZMod 2) (LinearMap.ker (M n).mulVecLin) = 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (M n).mulVecLin
  have h2 : Module.finrank (ZMod 2) (Fin n × Fin n → ZMod 2) = n ^ 2 := by
    simp [sq]
  rw [h2] at h1
  have h3 : (M n).rank = Module.finrank (ZMod 2) (LinearMap.range (M n).mulVecLin) := rfl
  omega

/-- Three vectors of a two-dimensional kernel are linearly dependent. -/
lemma dep3 {n : ℕ} (hK : Module.finrank (ZMod 2) (LinearMap.ker (M n).mulVecLin) = 2)
    (a b c : Fin n × Fin n → ZMod 2) (ha : (M n).mulVec a = 0) (hb : (M n).mulVec b = 0)
    (hc : (M n).mulVec c = 0) :
    ∃ α β γ : ZMod 2, ¬ (α = 0 ∧ β = 0 ∧ γ = 0) ∧ α • a + β • b + γ • c = 0 := by
  have mem : ∀ z : Fin n × Fin n → ZMod 2, (M n).mulVec z = 0 →
      z ∈ LinearMap.ker (M n).mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hz
  let v : Fin 3 → LinearMap.ker (M n).mulVecLin :=
    ![⟨a, mem a ha⟩, ⟨b, mem b hb⟩, ⟨c, mem c hc⟩]
  have hnot : ¬ LinearIndependent (ZMod 2) v := by
    intro hli
    have h3 := hli.fintype_card_le_finrank
    rw [hK] at h3
    simp at h3
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg, i, hi⟩ := hnot
  refine ⟨g 0, g 1, g 2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
  · have h4 := congrArg Subtype.val hg
    simpa [Fin.sum_univ_three, v] using h4

/-- A nonzero kernel vector that is an eigenvector of `Rop` forces `n ≡ 5 (mod 6)`. -/
lemma eig {n : ℕ} (z : Fin n × Fin n → ZMod 2) (hz : z ≠ 0) (hM : (M n).mulVec z = 0)
    (lam : ZMod 2) (hR : Rop z = lam • z) : n % 6 = 5 := by
  rw [mulVec_eq] at hM
  obtain ⟨c0, hc0⟩ : ∃ c, z c ≠ 0 := by
    by_contra hcon
    exact hz (funext fun c => by_contra fun hc => hcon ⟨c, hc⟩)
  obtain ⟨i0, j0⟩ := c0
  have h1 := path_eigen (fun a => z (a, j0)) (fun h => hc0 (congrFun h i0)) lam (fun i => by
    have h3 := congrFun hR (i, j0)
    simpa [Rop] using h3)
  have h2 := path_eigen (fun b => z (i0, b)) (fun h => hc0 (congrFun h j0)) (lam + 1) (fun j => by
    have hR' := congrFun hR (i0, j)
    have hM' := congrFun hM (i0, j)
    simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hR' hM'
    rw [hR'] at hM'
    have key : ∀ a l c : ZMod 2, a + l * a + c = 0 → c = (l + 1) * a := by decide
    exact key _ _ _ hM')
  have hl : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  rcases hl lam with rfl | rfl
  · have ha := h1.1 rfl
    have hb := h2.2 (by decide)
    omega
  · have ha := h1.2 rfl
    have hb := h2.1 (by decide)
    omega

/-- If `Rop ^ 2 + Rop + 1` kills a nonzero vector of a two-dimensional kernel, we reach a
contradiction: then `n ≡ 4 (mod 5)`, and the periodic pattern `tabN g0` is a kernel vector that
`Rop ^ 2 + Rop + 1` does not kill. -/
lemma case2 {n : ℕ} (hK : Module.finrank (ZMod 2) (LinearMap.ker (M n).mulVecLin) = 2)
    (x : Fin n × Fin n → ZMod 2) (hx0 : x ≠ 0) (hxM : (M n).mulVec x = 0)
    (hq : x + Rop x + Rop (Rop x) = 0) : False := by
  obtain ⟨c0, hc0⟩ : ∃ c, x c ≠ 0 := by
    by_contra hcon
    exact hx0 (funext fun c => by_contra fun hc => hcon ⟨c, hc⟩)
  obtain ⟨i0, j0⟩ := c0
  have hn : n % 5 = 4 := by
    apply path_quad (fun a => x (a, j0)) (fun h => hc0 (congrFun h i0))
    intro i
    have h1 := congrFun hq (i, j0)
    simp only [Pi.add_apply, Pi.zero_apply] at h1
    have key : ∀ a b c : ZMod 2, a + b + c = 0 → c + b + a = 0 := by decide
    exact key _ _ _ h1
  have hyM : (M n).mulVec (tabN g0 : Fin n × Fin n → ZMod 2) = 0 := tab_ker hn
  have hyq := tab_q (n := n) hn
  have hy1 := ker_Rop hxM
  obtain ⟨α, β, γ, hne, hdep⟩ := dep3 hK x (Rop x) (tabN g0) hxM hy1 hyM
  have hcase : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have qy1 : Rop x + Rop (Rop x) + Rop (Rop (Rop x)) = 0 := by
    rw [← Rop_add, ← Rop_add, hq, Rop_zero]
  rcases hcase γ with rfl | rfl
  · rcases hcase α with rfl | rfl <;> rcases hcase β with rfl | rfl <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at hdep
    · exact hne ⟨rfl, rfl, rfl⟩
    · apply hx0
      rw [hdep, Rop_zero, add_zero, add_zero] at hq
      exact hq
    · exact hx0 hdep
    · have e := eq_of_add_eq_zero hdep
      apply hx0
      rw [e, e, add_self_fun, zero_add] at hq
      exact hq
  · apply hyq
    rcases hcase α with rfl | rfl <;> rcases hcase β with rfl | rfl <;>
      simp only [zero_smul, one_smul, zero_add, add_zero] at hdep
    · rw [hdep, Rop_zero, Rop_zero]
      simp
    · rw [eq_of_add_eq_zero hdep]
      exact qy1
    · rw [eq_of_add_eq_zero hdep]
      exact hq
    · rw [eq_of_add_eq_zero hdep, Rop_add, Rop_add]
      have e : x + Rop x + (Rop x + Rop (Rop x)) + (Rop (Rop x) + Rop (Rop (Rop x)))
          = (x + Rop x + Rop (Rop x)) + (Rop x + Rop (Rop x) + Rop (Rop (Rop x))) := by abel
      rw [e, hq, qy1, add_zero]

end OMA.X_arxiv_2201_03452

open OMA.X_arxiv_2201_03452 OMA.S_arxiv_2201_03452 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_03452.main := by
  intro n h
  have hK := finrank_ker h
  obtain ⟨x, hxM, hx0⟩ : ∃ x : Fin n × Fin n → ZMod 2, (M n).mulVec x = 0 ∧ x ≠ 0 := by
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (M n).mulVecLin) := by omega
    obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    refine ⟨y.1, ?_, fun h0 => hy (Subtype.ext h0)⟩
    have h1 := y.2
    rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1
  have hy1 := ker_Rop hxM
  have hy2 := ker_Rop hy1
  obtain ⟨α, β, γ, hne, hdep⟩ := dep3 hK x (Rop x) (Rop (Rop x)) hxM hy1 hy2
  have hcase : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases hcase α with rfl | rfl <;> rcases hcase β with rfl | rfl <;>
    rcases hcase γ with rfl | rfl <;>
    simp only [zero_smul, one_smul, zero_add, add_zero] at hdep
  · exact absurd ⟨rfl, rfl, rfl⟩ hne
  · by_cases h1 : Rop x = 0
    · exact eig x hx0 hxM 0 (by rw [h1, zero_smul])
    · exact eig (Rop x) h1 hy1 0 (by rw [hdep, zero_smul])
  · exact eig x hx0 hxM 0 (by rw [hdep, zero_smul])
  · have e := eq_of_add_eq_zero hdep
    by_cases h1 : Rop x = 0
    · exact eig x hx0 hxM 0 (by rw [h1, zero_smul])
    · exact eig (Rop x) h1 hy1 1 (by rw [e, one_smul])
  · exact absurd hdep hx0
  · have e := eq_of_add_eq_zero hdep
    by_cases h1 : x + Rop x = 0
    · exact eig x hx0 hxM 1 (by rw [eq_of_add_eq_zero h1, one_smul])
    · refine eig (x + Rop x) h1 ?_ 1 ?_
      · rw [Matrix.mulVec_add, hxM, hy1, add_zero]
      · rw [Rop_add, e, one_smul, add_comm]
  · exact eig x hx0 hxM 1 (by rw [eq_of_add_eq_zero hdep, one_smul])
  · exact (case2 hK x hx0 hxM hdep).elim
