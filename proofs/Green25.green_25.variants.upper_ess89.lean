import FormalConjectures.GreensOpenProblems.«25»
import Mathlib

/-!
# Green 25: upper bound k = Theta(N / log N)

Reuses the Lean development of K. Kitamura, repository KitaKen1/green-25-upper-bound,
commit 3a54a688dfc4d7b9c8990bbaeb1a124c075454e4, licence Apache-2.0 (the lemma
ca holds for every K between 2^gb and N, so it
also covers K = ceil (N / log N)). The final step below is new.
-/






/- ## Part: `fractional_block` -/

section

/-
The analytic block estimate for Green 25, valid for any block length.
`il n q a b` sums the q-th power of the terminal mass over all n-bit words,
using the carry transitions T₀(a,b)=(a,a+b), T₁(a,b)=(a+b,b).
The correspondence with integer sums and the final FC theorem are separate work.
-/

namespace Green25Fractional

/-- Sum of terminal mass to the power q over the full binary transition tree. -/
noncomputable def il : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, q, a, b => (a + b) ^ q
  | n + 1, q, a, b => il n q a (a + b) + il n q (a + b) b

/-- This is B_L(q) in the paper, with normalized initial state (1/2,1/2). -/
noncomputable def hg (L : ℕ) (q : ℝ) : ℝ :=
  il L q (1 / 2) (1 / 2)

theorem gi (n : ℕ) (q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ il n q a b := by
  induction n generalizing a b with
  | zero => exact Real.rpow_nonneg (add_nonneg ha hb) q
  | succ n ih =>
    exact add_nonneg (ih _ _ ha (add_nonneg ha hb)) (ih _ _ (add_nonneg ha hb) hb)

theorem gy (n : ℕ) (q a b : ℝ) : il n q a b = il n q b a := by
  induction n generalizing a b with
  | zero => simp [il, add_comm]
  | succ n ih =>
    simp only [il]
    rw [ih a (a + b), ih (a + b) b]
    simp [add_comm]

theorem gr (n : ℕ) (q c a b : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    il n q (c * a) (c * b) = c ^ q * il n q a b := by
  induction n generalizing a b with
  | zero =>
    simp only [il, ← mul_add]
    exact Real.mul_rpow hc (add_nonneg ha hb)
  | succ n ih =>
    simp only [il, ← mul_add]
    rw [ih a (a + b) ha (add_nonneg ha hb), ih (a + b) b (add_nonneg ha hb) hb]
    ring

/-- Midpoint concavity on the nonnegative quadrant, proved by induction on the tree. -/
theorem fr (n : ℕ) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (il n q a b + il n q c d) / 2 ≤
      il n q ((a + c) / 2) ((b + d) / 2) := by
  induction n generalizing a b c d with
  | zero =>
    have h := (Real.concaveOn_rpow hq₀ hq₁).2
      (show a + b ∈ Set.Ici (0 : ℝ) from add_nonneg ha hb)
      (show c + d ∈ Set.Ici (0 : ℝ) from add_nonneg hc hd)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at h
    dsimp only [il]
    convert h using 1 <;> congr 1 <;> ring
  | succ n ih =>
    have h₀ := ih a (a + b) c (c + d) ha (add_nonneg ha hb) hc (add_nonneg hc hd)
    have h₁ := ih (a + b) b (c + d) d (add_nonneg ha hb) hb (add_nonneg hc hd) hd
    dsimp only [il]
    rw [show (a + c) / 2 + (b + d) / 2 = ((a + b) + (c + d)) / 2 by ring]
    linarith

/-- The central block inequality: the balanced input maximizes the fractional il
among all nonnegative states of fixed total mass. No symmetry is assumed as a hypothesis. -/
theorem gv (L : ℕ) (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    il L q a b ≤ hg L q * (a + b) ^ q := by
  have h := fr L q hq₀ hq₁ a b b a ha hb hb ha
  rw [gy L q b a] at h
  have heq : il L q ((a + b) / 2) ((a + b) / 2) =
      hg L q * (a + b) ^ q := by
    have hs := gr L q (a + b) (1 / 2) (1 / 2)
      (add_nonneg ha hb) (by norm_num) (by norm_num)
    simpa [hg, div_eq_mul_inv, mul_comm] using hs
  rw [add_comm b a] at h
  linarith

/-- Applying the block estimate at all leaves of a prefix. -/
theorem gh (n L : ℕ) (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    il (n + L) q a b ≤ hg L q * il n q a b := by
  induction n generalizing a b with
  | zero => simpa [il] using gv L q a b hq₀ hq₁ ha hb
  | succ n ih =>
    simp only [Nat.succ_add, il]
    have h₀ := ih a (a + b) ha (add_nonneg ha hb)
    have h₁ := ih (a + b) b (add_nonneg ha hb) hb
    nlinarith

/-- The block estimate iterates for arbitrarily many blocks. -/
theorem eh (L k : ℕ) (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    il (L * k) q a b ≤ hg L q ^ k * (a + b) ^ q := by
  have hB : 0 ≤ hg L q := gi L q _ _ (by norm_num) (by norm_num)
  induction k with
  | zero => simp [il]
  | succ k ih =>
    rw [Nat.mul_succ]
    calc
      il (L * k + L) q a b ≤ hg L q * il (L * k) q a b :=
        gh _ _ _ _ _ hq₀ hq₁ ha hb
      _ ≤ hg L q * (hg L q ^ k * (a + b) ^ q) :=
        mul_le_mul_of_nonneg_left ih hB
      _ = hg L q ^ (k + 1) * (a + b) ^ q := by ring

/-- The one-bit coefficient, used for a final incomplete block. -/
theorem fv (q : ℝ) : hg 1 q = 2 * (3 / 2 : ℝ) ^ q := by
  norm_num [hg, il]
  ring

/-- The full bound, including a remainder of r bits. -/
theorem cd (L k r : ℕ) (q a b : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    il (L * k + r) q a b ≤
      hg L q ^ k * (2 * (3 / 2 : ℝ) ^ q) ^ r * (a + b) ^ q := by
  have hr := eh 1 r q (1 / 2) (1 / 2) hq₀ hq₁
    (by norm_num) (by norm_num)
  have hBr : hg r q ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r := by
    have h := hr
    simp only [Nat.one_mul, fv, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.one_rpow, mul_one] at h
    exact h
  have hR : 0 ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r := by positivity
  calc
    il (L * k + r) q a b ≤ hg r q * il (L * k) q a b :=
      gh _ _ _ _ _ hq₀ hq₁ ha hb
    _ ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r * il (L * k) q a b :=
      mul_le_mul_of_nonneg_right hBr (gi _ _ _ _ ha hb)
    _ ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r * (hg L q ^ k * (a + b) ^ q) :=
      mul_le_mul_of_nonneg_left (eh L k q a b hq₀ hq₁ ha hb) hR
    _ = _ := by ring

/-- The two final carry states contribute at most a fixed factor times their total mass. -/
theorem en (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ q + b ^ q ≤ (2 : ℝ) ^ (1 - q) * (a + b) ^ q := by
  have h := (Real.concaveOn_rpow hq₀ hq₁).2
    (show a ∈ Set.Ici (0 : ℝ) from ha) (show b ∈ Set.Ici (0 : ℝ) from hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  have hmid : a ^ q + b ^ q ≤ 2 * ((a + b) / 2) ^ q := by
    have heq : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
    rw [heq] at h
    linarith
  calc
    _ ≤ 2 * ((a + b) / 2) ^ q := hmid
    _ = (2 : ℝ) ^ (1 - q) * (a + b) ^ q := by
      rw [Real.div_rpow (add_nonneg ha hb) (by norm_num),
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

end Green25Fractional

end

/- ## Part: `fractional_xor` -/

section

/-
The discrete XOR layer for the Green 25 fractional-il construction.

We model a number below `2^d` by its `d` Boolean bits.  If `c` is an XOR
difference and `x` is one endpoint, the digitwise sum of `x` and `x xor c`
has digits in `{0,1,2}`.  A digit is `1` exactly at a set bit of `c`; hence
different XOR differences give different ternary words.  This supplies the
cardinality bound needed by the union bound without counting endpoint pairs.
-/

namespace Green25Fractional

/-- A `d`-bit word, with the least significant coordinate indexed by `0`. -/
abbrev id (d : ℕ) := Fin d → Bool

def hf (d : ℕ) : id d := fun _ => false

/-- Regard a Boolean bit as a natural number. -/
def ij (b : Bool) : ℕ := if b then 1 else 0

/-- Pointwise XOR of two finite words. -/
def ig {d : ℕ} (x c : id d) : id d :=
  fun i => xor (x i) (c i)

/-- The natural number represented by a finite binary word. -/
def gu {d : ℕ} (x : id d) : ℕ :=
  ∑ i, ij (x i) * 2 ^ (i : ℕ)

/-- The coordinatewise integer sum of `x` and `x xor c`, as digits in `Fin 3`. -/
def ia {d : ℕ} (x c : id d) : Fin d → Fin 3 :=
  fun i => ⟨ij (x i) + ij (ig x c i), by
    have hx : ij (x i) ≤ 1 := by cases x i <;> simp [ij]
    have hy : ij (ig x c i) ≤ 1 := by
      cases ig x c i <;> simp [ij]
    omega⟩

/-- Evaluation of a word with digits `0`, `1`, or `2` in base two. -/
def gs {d : ℕ} (z : Fin d → Fin 3) : ℕ :=
  ∑ i, (z i : ℕ) * 2 ^ (i : ℕ)

/-- XOR differences capable of producing the integer sum `s`. -/
def ew (d s : ℕ) :=
  {c : id d // ∃ x : id d, gu x + gu (ig x c) = s}

/-- Relevant differences for distinct endpoint pairs. -/
def cm (d s : ℕ) :=
  {c : id d // c ≠ hf d ∧
    ∃ x : id d, gu x + gu (ig x c) = s}

/-- Three-valued base-two representations of the integer `s`. -/
def dp (d s : ℕ) :=
  {z : Fin d → Fin 3 // gs z = s}

noncomputable instance capableDifferenceFintype (d s : ℕ) :
    Fintype (ew d s) := by
  classical
  unfold ew
  infer_instance

noncomputable instance nonzeroCapableDifferenceFintype (d s : ℕ) :
    Fintype (cm d s) := by
  classical
  unfold cm
  infer_instance

noncomputable instance ternaryRepresentationFintype (d s : ℕ) :
    Fintype (dp d s) := by
  classical
  unfold dp
  infer_instance

/-- Digitwise addition evaluates to ordinary addition of the two binary words. -/
theorem dm {d : ℕ} (x c : id d) :
    gs (ia x c) =
      gu x + gu (ig x c) := by
  simp only [gs, ia, gu]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.add_mul]

/-- The sum digit is `1` precisely at a set bit of the XOR difference. -/
theorem ei {d : ℕ} (x c : id d) (i : Fin d) :
    (ia x c i : ℕ) = 1 ↔ c i = true := by
  cases hx : x i <;> cases hc : c i <;>
    simp [ia, ig, ij, hx, hc]

/-- The digitwise sum remembers the XOR difference, even though it forgets
which endpoint supplied the `1` at a differing coordinate. -/
theorem dn {d : ℕ} {x y c e : id d}
    (h : ia x c = ia y e) : c = e := by
  funext i
  have hi : (ia x c i : ℕ) = (ia y e i : ℕ) := by
    exact congrArg Fin.val (congrFun h i)
  have htrue : c i = true ↔ e i = true := by
    rw [← ei x c i, ← ei y e i, hi]
  cases hc : c i <;> cases he : e i <;> simp_all

/-- Choose one endpoint witnessing that a difference can produce `s`. -/
noncomputable def fw {d s : ℕ} (c : ew d s) : id d :=
  Classical.choose c.property

/-- Send a capable XOR difference to its three-valued digit representation. -/
noncomputable def cv {d s : ℕ} (c : ew d s) :
    dp d s :=
  ⟨ia (fw c) c.1, by
    rw [dm]
    exact Classical.choose_spec c.property⟩

/-- Distinct XOR differences map to distinct three-valued representations. -/
theorem bg {d s : ℕ} :
    Function.Injective (cv :
      ew d s → dp d s) := by
  intro c e h
  apply Subtype.ext
  exact dn (congrArg Subtype.val h)

/-- The number of relevant XOR differences is at most the number `h_d(s)` of
three-valued base-two representations.  This is the precise estimate used by
the probabilistic union bound. -/
theorem az (d s : ℕ) :
    Nat.card (ew d s) ≤
      Nat.card (dp d s) :=
  Nat.card_le_card_of_injective cv
    bg

def dc {d s : ℕ} (c : cm d s) :
    ew d s := ⟨c.1, c.2.2⟩

theorem bk {d s : ℕ} :
    Function.Injective (dc :
      cm d s → ew d s) := by
  intro c e h
  exact Subtype.ext (congrArg (fun z : ew d s => z.1) h)

theorem af (d s : ℕ) :
    Nat.card (cm d s) ≤
      Nat.card (dp d s) :=
  (Nat.card_le_card_of_injective dc
    bk).trans
      (az d s)

/-- Notation-level definition of the multiplicity `h_d(s)`. -/
noncomputable def em (d s : ℕ) : ℕ :=
  Nat.card (dp d s)

end Green25Fractional

end

/- ## Part: `fractional_carry` -/

section

/-
The two-state carry recurrence for the three-valued base-two representations.

After a fixed string of low output bits has been read, `(a,b)` records the
numbers of digit prefixes with carry `0` and carry `1`.  Reading the next
output bit applies one of

* `T₀(a,b) = (a,a+b)`,
* `T₁(a,b) = (a+b,b)`.

The two entries at a leaf are the multiplicities for the two possible final
carry bits.  This file proves the fractional terminal sum is controlled by
the `il` already used in the finite `B₈` certificate.
-/

namespace Green25Fractional

/-- Fractional sum over both final carries at every leaf. -/
noncomputable def gc : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, q, a, b => a ^ q + b ^ q
  | n + 1, q, a, b =>
      gc n q a (a + b) + gc n q (a + b) b

/-- At every depth, replacing the two final carry multiplicities by their sum
costs only the factor `2^(1-q)`. -/
theorem cr (n : ℕ) (q a b : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gc n q a b ≤ (2 : ℝ) ^ (1 - q) * il n q a b := by
  induction n generalizing a b with
  | zero => simpa [gc, il] using en q a b hq₀ hq₁ ha hb
  | succ n ih =>
      have h₀ := ih a (a + b) ha (add_nonneg ha hb)
      have h₁ := ih (a + b) b (add_nonneg ha hb) hb
      simp only [gc, il]
      linarith

/-- Block iteration plus the terminal-carry factor.  This is the analytic
bound that will be applied to the representation-count histogram. -/
theorem ch (L k r : ℕ) (q a b : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gc (L * k + r) q a b ≤
      (2 : ℝ) ^ (1 - q) * hg L q ^ k *
        (2 * (3 / 2 : ℝ) ^ q) ^ r * (a + b) ^ q := by
  have ht := cr (L * k + r) q a b hq₀ hq₁ ha hb
  have hm := cd L k r q a b hq₀ hq₁ ha hb
  have hc : 0 ≤ (2 : ℝ) ^ (1 - q) := Real.rpow_nonneg (by norm_num) _
  calc
    gc (L * k + r) q a b
        ≤ (2 : ℝ) ^ (1 - q) * il (L * k + r) q a b := ht
    _ ≤ (2 : ℝ) ^ (1 - q) *
          (hg L q ^ k * (2 * (3 / 2 : ℝ) ^ q) ^ r * (a + b) ^ q) :=
      mul_le_mul_of_nonneg_left hm hc
    _ = _ := by ring

/-- The concrete initial carry state for three-valued digits. -/
theorem bw (L k r : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    gc (L * k + r) q 1 0 ≤
      (2 : ℝ) ^ (1 - q) * hg L q ^ k *
        (2 * (3 / 2 : ℝ) ^ q) ^ r := by
  simpa using ch L k r q 1 0 hq₀ hq₁ (by norm_num) (by norm_num)

end Green25Fractional

end

/- ## Part: `fractional_matrix` -/

section

/-
Finite averaging for the random binary linear coloring in Green 25.

The sample space is the finite type of all linear maps
`(Fin d → ZMod 2) →ₗ (Fin t → ZMod 2)`.  Evaluation at a nonzero
difference is surjective.  Rank-nullity in cardinal form therefore says that
exactly a `2^(-t)` fraction of the maps annihilate that difference.
-/

namespace Green25Fractional

abbrev io := ZMod 2
abbrev ii (d : ℕ) := Fin d → io
abbrev ft (d t : ℕ) := ii d →ₗ[io] ii t

/-- The coordinate embedding of Boolean words into the vector space over `F₂`. -/
def gq {d : ℕ} (x : id d) : ii d :=
  fun i => if x i then 1 else 0

theorem dg {d : ℕ} :
    Function.Injective (gq : id d → ii d) := by
  intro x y h
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all [gq]

/-- Boolean XOR becomes vector addition over `F₂`. -/
theorem fi {d : ℕ} (x c : id d) :
    gq (ig x c) = gq x + gq c := by
  ext i
  cases hx : x i <;> cases hc : c i <;>
    simp [gq, ig, hx, hc]
  decide

theorem ez (d : ℕ) :
    gq (hf d) = 0 := by
  ext i
  simp [gq, hf]

theorem ed {d : ℕ} {c : id d}
    (hc : c ≠ hf d) : gq c ≠ 0 := by
  intro h
  apply hc
  apply dg
  simpa [ez] using h

/-- Evaluation of a linear coloring at a fixed difference, itself as a linear map. -/
def fx {d t : ℕ} (c : ii d) :
    ft d t →ₗ[io] ii t where
  toFun H := H c
  map_add' H G := by ext; simp
  map_smul' a H := by ext; simp

/-- Evaluation at a nonzero input is onto: a rank-one map realizes any target. -/
theorem ci {d t : ℕ} {c : ii d} (hc : c ≠ 0) :
    Function.Surjective (fx (t := t) c) := by
  have hex : ∃ i : Fin d, c i ≠ 0 := by
    by_contra h
    push Not at h
    apply hc
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  intro y
  refine ⟨(LinearMap.proj i).smulRight ((c i)⁻¹ • y), ?_⟩
  ext j
  simp [fx, LinearMap.smulRight_apply, hi]

/-- Linear-map colorings identify `x` and `x+c` exactly when they annihilate `c`. -/
theorem ep {d t : ℕ} (H : ft d t) (x c : ii d) :
    H (x + c) = H x ↔ H c = 0 := by
  rw [H.map_add]
  simp

/-- Collision of two Boolean endpoints depends only on their XOR difference. -/
theorem ev {d t : ℕ} (H : ft d t)
    (x c : id d) :
    H (gq (ig x c)) = H (gq x) ↔
      H (gq c) = 0 := by
  rw [fi]
  exact ep H _ _

/-- The finite set/type of colorings that annihilate one difference. -/
def ea (d t : ℕ) (c : ii d) :=
  {H : ft d t // H c = 0}

noncomputable instance linearColoringFintype (d t : ℕ) :
    Fintype (ft d t) :=
  Fintype.ofInjective
    (fun H : ft d t => (H : ii d → ii t))
    LinearMap.coe_injective

noncomputable instance annihilatingColoringFintype (d t : ℕ) (c : ii d) :
    Fintype (ea d t c) := by
  classical
  unfold ea
  infer_instance

noncomputable def ec {d t : ℕ} (c : ii d) :
    ea d t c ≃ LinearMap.ker (fx (t := t) c) where
  toFun H := ⟨H.1, H.2⟩
  invFun H := ⟨H.1, H.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem gx (t : ℕ) : Nat.card (ii t) = 2 ^ t := by
  rw [Nat.card_eq_fintype_card]
  simp [ii, io]

/-- Exact collision count for every nonzero difference.  This is the finite
probability `Pr[Hc=0]=1/2^t`, stated without a measure or division. -/
theorem dq {d t : ℕ} {c : ii d} (hc : c ≠ 0) :
    Nat.card (ea d t c) * 2 ^ t =
      Nat.card (ft d t) := by
  let E := fx (t := t) c
  have hsurj : Function.Surjective E := ci hc
  have hquot : Nat.card (ft d t ⧸ LinearMap.ker E) = Nat.card (ii t) :=
    Nat.card_congr (E.quotKerEquivOfSurjective hsurj).toEquiv
  have hcard := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker E)
  calc
    Nat.card (ea d t c) * 2 ^ t =
        Nat.card (LinearMap.ker E) * Nat.card (ii t) := by
      rw [Nat.card_congr (ec (t := t) c), gx]
    _ = Nat.card (LinearMap.ker E) *
        Nat.card (ft d t ⧸ LinearMap.ker E) := by rw [hquot]
    _ = Nat.card (ft d t) := hcard.symm

noncomputable def eq {d t : ℕ} (c : ii d) :
    Finset (ft d t) := by
  classical
  exact Finset.univ.filter fun H => H c = 0

theorem cu {d t : ℕ} {c : ii d} (hc : c ≠ 0) :
    (eq (t := t) c).card * 2 ^ t =
      Fintype.card (ft d t) := by
  have h := dq (t := t) hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  change Fintype.card {H : ft d t // H c = 0} * 2 ^ t =
    Fintype.card (ft d t) at h
  rw [Fintype.card_subtype (fun H : ft d t => H c = 0)] at h
  simpa [eq] using h

/-- Colorings for which some nonzero difference capable of the sum `s`
collapses to zero. -/
noncomputable def fm (d t s : ℕ) : Finset (ft d t) :=
  by
    classical
    exact Finset.univ.biUnion fun c : cm d s =>
      eq (t := t) (gq c.1)

/-- Integer-form union bound for one sum.  Combining this with
`af` gives the numerator
`h_d(s)` used in the fractional-il estimate. -/
theorem dr (d t s : ℕ) :
    (fm d t s).card * 2 ^ t ≤
      em d s * Fintype.card (ft d t) := by
  classical
  calc
    (fm d t s).card * 2 ^ t ≤
        (∑ c : cm d s,
          (eq (t := t) (gq c.1)).card) * 2 ^ t :=
      Nat.mul_le_mul_right _ (by
        simpa [fm] using
          (Finset.card_biUnion_le (s := Finset.univ)
            (t := fun c : cm d s =>
              eq (t := t) (gq c.1))))
    _ = ∑ c : cm d s,
          (eq (t := t) (gq c.1)).card * 2 ^ t := by
      rw [Finset.sum_mul]
    _ = ∑ _c : cm d s,
          Fintype.card (ft d t) := by
      apply Finset.sum_congr rfl
      intro c _
      exact cu (ed c.2.1)
    _ = Fintype.card (cm d s) *
          Fintype.card (ft d t) := by simp
    _ ≤ em d s * Fintype.card (ft d t) := by
      apply Nat.mul_le_mul_right
      simpa [em, Nat.card_eq_fintype_card] using
        af d s

end Green25Fractional

end

/- ## Part: `fractional_average` -/

section

/-
The finite averaging step, separated from the analytic estimate.

Rows are colorings and columns are candidate integer sums.  Double counting
the incidence relation shows that if the total number of bad incidences is
less than `B * |Omega|`, some coloring has fewer than `B` bad sums.
-/

namespace Green25Fractional

/-- The `0/1` expansion of the cardinality of a filtered finite universe. -/
theorem dh {A : Type*} [Fintype A] (p : A → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ a : A, if p a then 1 else 0 := by
  classical
  rw [Finset.card_eq_sum_ones]
  simp

/-- Swap the two ways of counting a finite incidence relation. -/
theorem bp {A S : Type*} [Fintype A] [Fintype S]
    (bad : A → S → Prop) [DecidableRel bad] :
    (∑ s : S, (Finset.univ.filter fun a : A => bad a s).card) =
      ∑ a : A, (Finset.univ.filter fun s : S => bad a s).card := by
  classical
  simp_rw [dh]
  rw [Finset.sum_comm]

/-- Strict finite averaging in natural-number form. -/
theorem am
    {A S : Type*} [Fintype A] [Fintype S] [Nonempty A]
    (bad : A → S → Prop) [DecidableRel bad] (B : ℕ)
    (hbad : (∑ s : S, (Finset.univ.filter fun a : A => bad a s).card) <
      B * Fintype.card A) :
    ∃ a : A, (Finset.univ.filter fun s : S => bad a s).card < B := by
  classical
  by_contra h
  push Not at h
  have hlower : B * Fintype.card A ≤
      ∑ a : A, (Finset.univ.filter fun s : S => bad a s).card := by
    calc
      B * Fintype.card A = ∑ _a : A, B := by simp [mul_comm]
      _ ≤ ∑ a : A, (Finset.univ.filter fun s : S => bad a s).card :=
        Finset.sum_le_sum fun a _ => h a
  rw [← bp bad] at hlower
  omega

/-- Candidate sums for `d` input bits include the zero coefficient above the
largest possible value; retaining it makes the range a power of two. -/
abbrev gn (d : ℕ) := Fin (2 ^ (d + 1))

/-- Number of candidate sums made bad by one linear coloring. -/
noncomputable def gt (d t : ℕ) (H : ft d t) : ℕ :=
  Nat.card {s : gn d // H ∈ fm d t s}

/-- Once an aggregate incidence estimate is supplied, a single coloring with
the desired number of bad sums exists. -/
theorem bj (d t B : ℕ)
    (hbad : (∑ s : gn d, (fm d t s).card) <
      B * Fintype.card (ft d t)) :
    ∃ H : ft d t, gt d t H < B := by
  classical
  let bad : ft d t → gn d → Prop :=
    fun H s => H ∈ fm d t s
  let : DecidableRel bad := fun _ _ => Classical.propDecidable _
  have hcols :
      (∑ s : gn d,
        (Finset.univ.filter fun H : ft d t => bad H s).card) =
      ∑ s : gn d, (fm d t s).card := by
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    ext H
    simp [bad]
  obtain ⟨H, hH⟩ := am bad B (by
    rw [hcols]
    exact hbad)
  refine ⟨H, ?_⟩
  rw [gt, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun s : gn d => H ∈ fm d t s)]
  convert hH using 1

end Green25Fractional

end

/- ## Part: `fractional_probability` -/

section

/-
The fractional-power conversion used after the finite union bound.
-/

namespace Green25Fractional

/-- For `0 ≤ q ≤ 1`, the fractional power dominates both branches needed
in `min(1,x)`. -/
theorem fq (x q : ℝ) (hx : 0 ≤ x) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    min 1 x ≤ x ^ q := by
  by_cases hx₁ : x ≤ 1
  · rw [min_eq_right hx₁]
    exact Real.self_le_rpow_of_le_one hx hx₁ hq₁
  · rw [min_eq_left (le_of_not_ge hx₁)]
    exact Real.one_le_rpow (le_of_not_ge hx₁) hq₀

/-- Convert an integer union bound into the fractional probability estimate. -/
theorem dk (bad h total K : ℕ) (q : ℝ)
    (htotal : 0 < total) (hK : 0 < K) (hbad : bad ≤ total)
    (hunion : bad * K ≤ h * total) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (bad : ℝ) / total ≤ ((h : ℝ) / K) ^ q := by
  have htotalR : (0 : ℝ) < total := by exact_mod_cast htotal
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hbadR : (bad : ℝ) ≤ total := by exact_mod_cast hbad
  have hunionR : (bad : ℝ) * K ≤ h * total := by exact_mod_cast hunion
  have hone : (bad : ℝ) / total ≤ 1 := (div_le_one htotalR).2 hbadR
  have hratio : (bad : ℝ) / total ≤ (h : ℝ) / K := by
    exact (div_le_div_iff₀ htotalR hKR).2 hunionR
  exact (le_min hone hratio).trans
    (fq ((h : ℝ) / K) q (div_nonneg (by positivity) hKR.le) hq₀ hq₁)

/-- The exact finite-matrix bound in the paper:
`Pr[sum s is bad] ≤ (h_d(s)/2^t)^q`. -/
theorem cc (d t s : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ((fm d t s).card : ℝ) /
        Fintype.card (ft d t) ≤
      ((em d s : ℝ) / ((2 ^ t : ℕ) : ℝ)) ^ q := by
  apply dk _ _ _ (2 ^ t) q
  · exact Fintype.card_pos
  · positivity
  · exact Finset.card_le_card (Finset.subset_univ _)
  · exact dr d t s
  · exact hq₀
  · exact hq₁

end Green25Fractional

end

/- ## Part: `fractional_histogram` -/

section

/-
The exact carry automaton behind the representation histogram `h_d(s)`.

Digits and output bits are read from least significant to most significant.
For a prescribed binary output word, `fa` counts the ternary
words which produce that word and a prescribed final carry.  The four
recurrences below are the literal transition matrices

* `T₀(a,b) = (a,a+b)`,
* `T₁(a,b) = (a+b,b)`.

Thus this file turns the two-state tree in `fractional_carry.lean` into an
exact finite count, rather than merely an abstract recurrence.
-/

namespace Green25Fractional

/-- Output bit of adding a ternary digit and an incoming carry. -/
def gw (z : Fin 3) (c : Bool) : Bool :=
  decide (((z : ℕ) + ij c) % 2 = 1)

/-- Outgoing carry of adding a ternary digit and an incoming carry. -/
def hu (z : Fin 3) (c : Bool) : Bool :=
  decide (2 ≤ (z : ℕ) + ij c)

/-- Run the base-two carry automaton, least significant digit first. -/
def ic : {d : ℕ} → (Fin d → Fin 3) → Bool → id d × Bool
  | 0, _, c => (Fin.elim0, c)
  | _ + 1, z, c =>
      let rest := ic (Fin.tail z) (hu (z 0) c)
      (Fin.cons (gw (z 0) c) rest.1, rest.2)

@[simp] theorem gk (z : Fin 0 → Fin 3) (c : Bool) :
    ic z c = (Fin.elim0, c) := rfl

@[simp] theorem gj {d : ℕ} (z : Fin 3) (zs : Fin d → Fin 3) (c : Bool) :
    ic (Fin.cons z zs) c =
      let rest := ic zs (hu z c)
      (Fin.cons (gw z c) rest.1, rest.2) := by
  simp [ic]

theorem ff {d : ℕ} (z : Fin 3) (zs : Fin d → Fin 3) :
    gs (Fin.cons z zs) = (z : ℕ) + 2 * gs zs := by
  simp only [gs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fh {d : ℕ} (z : Bool) (zs : id d) :
    gu (Fin.cons z zs) = ij z + 2 * gu zs := by
  simp only [gu, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fk (z : Fin 3) (c : Bool) :
    (z : ℕ) + ij c = ij (gw z c) + 2 * ij (hu z c) := by
  cases c <;> fin_cases z <;> norm_num [gw, hu, ij]

/-- Arithmetic correctness of the carry automaton. -/
theorem fy {d : ℕ} (z : Fin d → Fin 3) (c : Bool) :
    gs z + ij c =
      gu (ic z c).1 + ij (ic z c).2 * 2 ^ d := by
  induction d generalizing c with
  | zero =>
      simp [gs, gu, ic]
  | succ d ih =>
      refine Fin.consCases (n := d) ?_ z
      intro digit tail
      let next := hu digit c
      let rest := ic tail next
      have hs := fk digit c
      have hi := ih tail next
      simp only [gj, ff, fh]
      change (digit : ℕ) + 2 * gs tail + ij c =
        ij (gw digit c) + 2 * gu rest.1 +
          ij rest.2 * 2 ^ (d + 1)
      change gs tail + ij next =
        gu rest.1 + ij rest.2 * 2 ^ d at hi
      calc
        (digit : ℕ) + 2 * gs tail + ij c =
            ((digit : ℕ) + ij c) + 2 * gs tail := by ring
        _ = (ij (gw digit c) + 2 * ij next) +
            2 * gs tail := by
              rw [show (digit : ℕ) + ij c =
                ij (gw digit c) + 2 * ij next by
                  simpa only [next] using hs]
        _ = ij (gw digit c) +
            2 * (gs tail + ij next) := by ring
        _ = ij (gw digit c) +
            2 * (gu rest.1 + ij rest.2 * 2 ^ d) := by rw [hi]
        _ = ij (gw digit c) + 2 * gu rest.1 +
            ij rest.2 * 2 ^ (d + 1) := by rw [pow_succ]; ring

/-- A finite binary word has value below the next power of two. -/
theorem df {d : ℕ} (w : id d) :
    gu w < 2 ^ d := by
  induction d with
  | zero => simp [gu]
  | succ d ih =>
      refine Fin.consCases (n := d) ?_ w
      intro bit tail
      rw [fh, pow_succ]
      have ht := ih tail
      have hb : ij bit ≤ 1 := by cases bit <;> simp [ij]
      omega

/-- Fixed-length binary evaluation is injective. -/
theorem ds (d : ℕ) :
    Function.Injective (gu : id d → ℕ) := by
  induction d with
  | zero =>
      intro x y _
      exact Subsingleton.elim _ _
  | succ d ih =>
      intro x
      refine Fin.consCases (n := d) ?_ x
      intro xb xt y
      refine Fin.consCases (n := d) ?_ y
      intro yb yt h
      rw [fh, fh] at h
      cases xb with
      | false =>
          cases yb with
          | false =>
              simp [ij] at h ⊢
              apply ih
              omega
          | true =>
              simp [ij] at h
              omega
      | true =>
          cases yb with
          | false =>
              simp [ij] at h
              omega
          | true =>
              simp [ij] at h ⊢
              apply ih
              omega

/-- Numeric value of a binary output word together with its final carry. -/
def hj {d : ℕ} (w : id d) (c : Bool) : ℕ :=
  gu w + ij c * 2 ^ d

theorem ef (d : ℕ) :
    Function.Injective (fun p : id d × Bool => hj p.1 p.2) := by
  intro p r h
  rcases p with ⟨w, c⟩
  rcases r with ⟨v, e⟩
  cases c <;> cases e <;> simp [hj, ij] at h ⊢
  · exact ds d h
  · have hw := df w
    omega
  · have hv := df v
    omega
  · exact ds d h

/-- Equality of represented integers is equivalent to equality of the unique
binary output word and final carry. -/
theorem bs {d : ℕ} (z : Fin d → Fin 3)
    (w : id d) (c : Bool) :
    gs z = hj w c ↔ ic z false = (w, c) := by
  have hv := fy z false
  rw [show ij false = 0 from rfl, add_zero] at hv
  constructor
  · intro h
    apply ef d
    change hj (ic z false).1 (ic z false).2 = hj w c
    rw [← h]
    simpa only [hj] using hv.symm
  · intro h
    rw [h] at hv
    simpa only [hj] using hv

/-- The encoded output lies in the full `(d+1)`-bit range. -/
def gd {d : ℕ} (p : id d × Bool) : Fin (2 ^ (d + 1)) :=
  ⟨hj p.1 p.2, by
    have hw := df p.1
    cases p.2 <;> simp [hj, ij, pow_succ] <;> omega⟩

theorem cx (d : ℕ) : Function.Injective (@gd d) := by
  intro p r h
  apply ef d
  exact congrArg Fin.val h

theorem cw (d : ℕ) : Function.Bijective (@gd d) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · exact cx d
  · simp [id, pow_succ, Nat.mul_comm]

/-- Canonical reindexing equivalence between output/carry pairs and all
integers below `2^(d+1)`. -/
noncomputable def fo (d : ℕ) :
    (id d × Bool) ≃ Fin (2 ^ (d + 1)) :=
  Equiv.ofBijective gd (cw d)

@[simp] theorem dv {d : ℕ} (p : id d × Bool) :
    fo d p = gd p := rfl

@[simp] theorem ej {α : Type*} {d : ℕ} (z : α) (zs : Fin d → α) :
    (Fin.consEquiv (fun _ : Fin (d + 1) => α)) (z, zs) = Fin.cons z zs := rfl

/-- Number of ternary words producing exactly `w` and the stated final carry. -/
def fa {d : ℕ} (inputCarry : Bool) (w : id d)
    (finalCarry : Bool) : ℕ :=
  ∑ z : Fin d → Fin 3, if ic z inputCarry = (w, finalCarry) then 1 else 0

/-- At the integer encoded by `(w,c)`, the representation number `h_d(s)` is
exactly the corresponding carry-automaton fiber size. -/
theorem bq {d : ℕ} (w : id d) (c : Bool) :
    em d (hj w c) = fa false w c := by
  classical
  unfold em dp fa
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [bs]
  exact (Finset.sum_boole _ _).symm

theorem di (inputCarry finalCarry : Bool) :
    fa inputCarry (hf 0) finalCarry =
      if inputCarry = finalCarry then 1 else 0 := by
  have hfun : Fin.elim0 = hf 0 := Subsingleton.elim _ _
  simp [fa, ic, hfun]

/-- For incoming carry zero and output bit zero, digits `0` and `2` give the
two possible next carries. -/
theorem bb {d : ℕ} (w : id d)
    (finalCarry : Bool) :
    fa false (Fin.cons false w) finalCarry =
      fa false w finalCarry + fa true w finalCarry := by
  unfold fa
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ej, gj]
  simp [Fin.sum_univ_succ, gw, hu, ij]
  simp only [Prod.ext_iff]

/-- For incoming carry zero and output bit one, only digit `1` contributes. -/
theorem bh {d : ℕ} (w : id d)
    (finalCarry : Bool) :
    fa false (Fin.cons true w) finalCarry =
      fa false w finalCarry := by
  unfold fa
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ej, gj]
  simp [Fin.sum_univ_succ, gw, hu, ij]
  simp only [Prod.ext_iff]

/-- For incoming carry one and output bit zero, only digit `1` contributes. -/
theorem bi {d : ℕ} (w : id d)
    (finalCarry : Bool) :
    fa true (Fin.cons false w) finalCarry =
      fa true w finalCarry := by
  unfold fa
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ej, gj]
  simp [Fin.sum_univ_succ, gw, hu, ij]
  simp only [Prod.ext_iff]

/-- For incoming carry one and output bit one, digits `0` and `2` give the
two possible next carries. -/
theorem bm {d : ℕ} (w : id d)
    (finalCarry : Bool) :
    fa true (Fin.cons true w) finalCarry =
      fa false w finalCarry + fa true w finalCarry := by
  unfold fa
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ej, gj]
  simp [Fin.sum_univ_succ, gw, hu, ij,
    Nat.add_comm]
  simp only [Prod.ext_iff]

/-- Apply the carry matrices selected by a low-to-high output word. -/
def hh : {d : ℕ} → id d → ℕ → ℕ → ℕ × ℕ
  | 0, _, a, b => (a, b)
  | _ + 1, w, a, b =>
      if w 0 then
        hh (Fin.tail w) (a + b) b
      else
        hh (Fin.tail w) a (a + b)

@[simp] theorem fn (w : id 0) (a b : ℕ) :
    hh w a b = (a, b) := rfl

@[simp] theorem du {d : ℕ} (w : id d) (a b : ℕ) :
    hh (Fin.cons false w) a b = hh w a (a + b) := by
  simp [hh]

@[simp] theorem ee {d : ℕ} (w : id d) (a b : ℕ) :
    hh (Fin.cons true w) a b = hh w (a + b) b := by
  simp [hh]

/-- Linear combination of the two rows of the carry-transition matrix. -/
def gm {d : ℕ} (w : id d) (a b : ℕ) : ℕ × ℕ :=
  (a * fa false w false + b * fa true w false,
   a * fa false w true + b * fa true w true)

theorem et (w : id 0) (a b : ℕ) :
    gm w a b = (a, b) := by
  have hw : w = hf 0 := Subsingleton.elim _ _
  subst w
  simp [gm, di]

theorem cs {d : ℕ} (w : id d) (a b : ℕ) :
    gm (Fin.cons false w) a b = gm w a (a + b) := by
  apply Prod.ext <;>
    simp [gm, bb,
      bi] <;> ring

theorem dd {d : ℕ} (w : id d) (a b : ℕ) :
    gm (Fin.cons true w) a b = gm w (a + b) b := by
  apply Prod.ext <;>
    simp [gm, bh,
      bm] <;> ring

/-- Exact semantic interpretation of the carry state.  The entries obtained
by multiplying the two transition matrices are the actual fiber counts of
the ternary-digit automaton. -/
theorem cb {d : ℕ} (w : id d) (a b : ℕ) :
    gm w a b = hh w a b := by
  induction d generalizing a b with
  | zero => exact et w a b
  | succ d ih =>
      refine Fin.consCases (n := d) ?_ w
      intro bit tail
      cases bit with
      | false =>
          rw [cs, du]
          exact ih tail a (a + b)
      | true =>
          rw [dd, ee]
          exact ih tail (a + b) b

/-- Starting with carry zero, the two terminal multiplicities are precisely
the two components of the carry-tree state. -/
theorem ay {d : ℕ} (w : id d) :
    (fa false w false, fa false w true) =
      hh w 1 0 := by
  simpa [gm] using cb w 1 0

theorem bl {d : ℕ} (w : id d) :
    fa false w false = (hh w 1 0).1 :=
  congrArg Prod.fst (ay w)

theorem bn {d : ℕ} (w : id d) :
    fa false w true = (hh w 1 0).2 :=
  congrArg Prod.snd (ay w)

/-- Fractional il obtained by summing the two terminal entries over all
binary output words. -/
noncomputable def fj (d : ℕ) (q : ℝ) (a b : ℕ) : ℝ :=
  Finset.univ.sum (fun w : id d =>
    ((hh w a b).1 : ℝ) ^ q + ((hh w a b).2 : ℝ) ^ q)

/-- Summing the exact states over all output words gives the recursive
terminal il from `fractional_carry.lean`. -/
theorem bc (d : ℕ) (q : ℝ) (a b : ℕ) :
    fj d q a b = gc d q a b := by
  induction d generalizing a b with
  | zero =>
      simp [fj, gc]
  | succ d ih =>
      unfold fj
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Bool))]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [ej, ee, du]
      change fj d q (a + b) b + fj d q a (a + b) = _
      rw [ih (a + b) b, ih a (a + b)]
      simp only [gc, Nat.cast_add]
      ring

/-- The fractional il of the actual automaton fiber sizes is exactly the
terminal carry-tree il. -/
theorem ag (d : ℕ) (q : ℝ) :
    (∑ w : id d,
        ((fa false w false : ℝ) ^ q +
          (fa false w true : ℝ) ^ q)) =
      gc d q 1 0 := by
  calc
    (∑ w : id d,
        ((fa false w false : ℝ) ^ q +
          (fa false w true : ℝ) ^ q)) =
        fj d q 1 0 := by
      simp only [fj, bl,
        bn]
    _ = gc d q 1 0 := by
      simpa using bc d q 1 0

/-- Exact identification of the complete representation histogram with the
two-state terminal il.  The finite range is exhaustive because ternary
digits have maximum value `2 * (2^d - 1) < 2^(d+1)`. -/
theorem ae (d : ℕ) (q : ℝ) :
    (∑ s : Fin (2 ^ (d + 1)), (em d (s : ℕ) : ℝ) ^ q) =
      gc d q 1 0 := by
  calc
    (∑ s : Fin (2 ^ (d + 1)), (em d (s : ℕ) : ℝ) ^ q) =
        ∑ p : id d × Bool,
          (em d ((fo d p : Fin (2 ^ (d + 1))) : ℕ) : ℝ) ^ q := by
      symm
      exact Equiv.sum_comp (fo d)
        (fun s : Fin (2 ^ (d + 1)) => (em d (s : ℕ) : ℝ) ^ q)
    _ = ∑ w : id d,
        ((fa false w true : ℝ) ^ q +
          (fa false w false : ℝ) ^ q) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, dv, gd,
        bq]
    _ = gc d q 1 0 := by
      simpa only [add_comm] using ag d q

end Green25Fractional

end

/- ## Part: `fractional_certificate` -/

section

/- The L=8, q=1/16 certificate. Every generated integer is checked by Lean.
No native_decide or external evaluator is trusted for the proof. -/

namespace Green25Fractional


/-- Terminal masses for all bit words; the list retains multiplicities. -/
def gl : ℕ → ℕ → ℕ → List ℕ
  | 0, a, b => [a + b]
  | n + 1, a, b => gl n a (a + b) ++ gl n (a + b) b

/-- The real il agrees with the explicit finite list, at any common scale. -/
theorem db (n : ℕ) (q s : ℝ) (a b : ℕ) :
    il n q (s * a) (s * b) =
      ((gl n a b).map (fun k : ℕ => (s * (k : ℝ)) ^ q)).sum := by
  induction n generalizing a b with
  | zero => simp [il, gl, mul_add]
  | succ n ih =>
    simpa [il, gl, List.map_append, List.sum_append, Nat.cast_add, mul_add]
      using congrArg₂ (fun x y : ℝ => x + y) (ih a (a + b)) (ih (a + b) b)

/-- Upper bounds for 10^6*(n/2)^(1/16), for the 51 masses occurring at depth 8. -/
def hz : ℕ → ℕ
  | 10 => 1105824
  | 17 => 1143112
  | 22 => 1161682
  | 23 => 1164914
  | 25 => 1171000
  | 26 => 1173874
  | 27 => 1176647
  | 28 => 1179324
  | 29 => 1181913
  | 32 => 1189208
  | 33 => 1191497
  | 35 => 1195887
  | 37 => 1200047
  | 38 => 1202049
  | 39 => 1204002
  | 40 => 1205909
  | 41 => 1207772
  | 42 => 1209592
  | 43 => 1211372
  | 45 => 1214819
  | 47 => 1218125
  | 48 => 1219729
  | 49 => 1221302
  | 51 => 1224359
  | 52 => 1225846
  | 53 => 1227307
  | 55 => 1230151
  | 56 => 1231537
  | 57 => 1232900
  | 58 => 1234241
  | 59 => 1235561
  | 60 => 1236859
  | 61 => 1238138
  | 62 => 1239397
  | 63 => 1240637
  | 64 => 1241858
  | 65 => 1243062
  | 66 => 1244249
  | 67 => 1245419
  | 68 => 1246573
  | 69 => 1247711
  | 70 => 1248833
  | 71 => 1249941
  | 73 => 1252113
  | 74 => 1253178
  | 75 => 1254230
  | 76 => 1255269
  | 79 => 1258310
  | 80 => 1259299
  | 81 => 1260277
  | 89 => 1267718
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Checking every leaf of the actual transition tree, not assuming a supplied histogram. -/
theorem gz : ∀ n ∈ gl 8 1 1,
    n * 1000000 ^ 16 ≤ 2 * hz n ^ 16 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem ib : ((gl 8 1 1).map hz).sum = 312445416 := by decide

/-- Lift a certified integer power inequality to a real 16th-root bound. -/
theorem fs (n r : ℕ)
    (h : n * 1000000 ^ 16 ≤ 2 * r ^ 16) :
    ((n : ℝ) / 2) ^ (1 / 16 : ℝ) ≤ (r : ℝ) / 1000000 := by
  have hcast : (n : ℝ) * (1000000 : ℝ) ^ 16 ≤ 2 * (r : ℝ) ^ 16 := by
    exact_mod_cast h
  have hp : (n : ℝ) / 2 ≤ ((r : ℝ) / 1000000) ^ (16 : ℕ) := by
    rw [div_pow]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000 ^ 16)).mpr
    nlinarith
  have hp' : (n : ℝ) / 2 ≤ ((r : ℝ) / 1000000) ^ (16 : ℝ) := by
    rw [Real.rpow_ofNat]
    exact hp
  simpa only [one_div] using
    (Real.rpow_inv_le_iff_of_pos (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
      (by positivity : (0 : ℝ) ≤ (r : ℝ) / 1000000)
      (by norm_num : (0 : ℝ) < 16)).mpr hp'

theorem fz (l : List ℕ) :
    (l.map (fun n : ℕ => (n : ℝ) / 1000000)).sum = ((l.sum : ℕ) : ℝ) / 1000000 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    ring

/-- B_8(1/16) <= 312445416/10^6, with the finite computation checked by the kernel. -/
theorem co :
    hg 8 (1 / 16) ≤ (312445416 : ℝ) / 1000000 := by
  have heq : hg 8 (1 / 16) =
      ((gl 8 1 1).map (fun n : ℕ => ((n : ℝ) / 2) ^ (1 / 16 : ℝ))).sum := by
    simpa [hg, div_eq_mul_inv, mul_comm] using
      db 8 (1 / 16) (1 / 2) 1 1
  calc
    _ = _ := heq
    _ ≤ ((gl 8 1 1).map (fun n => (hz n : ℝ) / 1000000)).sum :=
      List.sum_le_sum (fun n hn => fs n (hz n) (gz n hn))
    _ = (312445416 : ℝ) / 1000000 := by
      simpa [List.map_map, Function.comp_def, ib] using fz ((gl 8 1 1).map hz)

end Green25Fractional

end

/- ## Part: `fractional_decay` -/

section

/- The finite certificate implies actual geometric decay for alpha=23/40. -/

namespace Green25Fractional

-- The certificate needs the concrete integer 2^663 (200 decimal digits).

noncomputable def ik : ℝ :=
  hg 8 (1 / 16) / (2 : ℝ) ^ (8 + 8 * (1 / 16) * (23 / 40) : ℝ)

theorem dj :
    ((2 : ℝ) ^ (8 + 8 * (1 / 16) * (23 / 40) : ℝ)) ^ (80 : ℕ) =
      (2 : ℝ) ^ (663 : ℕ) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem gf : 0 ≤ ik := by
  unfold ik
  exact div_nonneg (gi 8 (1 / 16) _ _ (by norm_num) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _)

/-- The quantitative margin claimed in the paper, now connected to the real B_8. -/
theorem es : ik ^ (80 : ℕ) < (999 : ℝ) / 1000 := by
  have hpow : hg 8 (1 / 16) ^ (80 : ℕ) ≤
      ((312445416 : ℝ) / 1000000) ^ (80 : ℕ) :=
    pow_le_pow_left₀ (gi 8 (1 / 16) _ _ (by norm_num) (by norm_num))
      co 80
  unfold ik
  rw [div_pow, dj]
  calc
    _ ≤ ((312445416 : ℝ) / 1000000) ^ (80 : ℕ) / (2 : ℝ) ^ (663 : ℕ) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ < (999 : ℝ) / 1000 := by
      have hn : 312445416 ^ 80 * 1000 < 999 * (1000000 ^ 80 * 2 ^ 663) := by decide +kernel
      have hr : ((312445416 : ℝ) ^ 80 * 1000 : ℝ) < 999 * (1000000 ^ 80 * 2 ^ 663) := by
        exact_mod_cast hn
      rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      exact hr

theorem ge : ik < 1 := by
  by_contra h
  have hpow : 1 ≤ ik ^ (80 : ℕ) := one_le_pow₀ (le_of_not_gt h)
  linarith [es]

end Green25Fractional

end

/- ## Part: `fractional_aggregate` -/

section

/-
Aggregate the one-sum probability bounds and feed them into finite averaging.

This is the first module in which the matrix union bound, the exact
representation histogram, and the finite `B₈` certificate all meet.
-/

namespace Green25Fractional

/-- Sum the pointwise fractional probability estimates over every candidate
integer sum and replace the histogram by its exact carry il. -/
theorem aw (d t : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (∑ s : gn d,
        ((fm d t s).card : ℝ) /
          Fintype.card (ft d t)) ≤
      gc d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) := by
  calc
    (∑ s : gn d,
        ((fm d t s).card : ℝ) /
          Fintype.card (ft d t)) ≤
        ∑ s : gn d,
          (((em d (s : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ)) ^ q) :=
      Finset.sum_le_sum fun s _ => cc d t s q hq₀ hq₁
    _ = (∑ s : gn d,
          (em d (s : ℕ) : ℝ) ^ q) /
        (((2 ^ t : ℕ) : ℝ) ^ q) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      simpa only [div_eq_mul_inv] using
        Real.div_rpow (show (0 : ℝ) ≤ em d (s : ℕ) by positivity)
          (show (0 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) by positivity) q
    _ = gc d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) := by
      rw [ae]

/-- Convert a strict real aggregate estimate back to the natural-number
incidence inequality required by finite averaging. -/
theorem ak (d t B : ℕ)
    (hbad : (∑ s : gn d,
        ((fm d t s).card : ℝ) /
          Fintype.card (ft d t)) < B) :
    ∃ H : ft d t, gt d t H < B := by
  have hcard : (0 : ℝ) < Fintype.card (ft d t) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ft d t))
  have hratio :
      ((∑ s : gn d, (fm d t s).card : ℕ) : ℝ) /
          Fintype.card (ft d t) < B := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact hbad
  have hreal :
      ((∑ s : gn d, (fm d t s).card : ℕ) : ℝ) <
        (B * Fintype.card (ft d t) : ℕ) := by
    rw [Nat.cast_mul]
    exact (div_lt_iff₀ hcard).mp hratio
  have hnat :
      (∑ s : gn d, (fm d t s).card) <
        B * Fintype.card (ft d t) := by
    exact_mod_cast hreal
  exact bj d t B hnat

/-- A strict terminal-il bound is sufficient for a concrete coloring. -/
theorem ai (d t B : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hterminal : gc d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) < B) :
    ∃ H : ft d t, gt d t H < B := by
  apply ak d t B
  exact (aw d t q hq₀ hq₁).trans_lt hterminal

end Green25Fractional

end

/- ## Part: `fractional_collision` -/

section

/-
Interpret the bad-sum incidence set as an actual same-color restricted
sumset.  This closes the combinatorial soundness direction of the random
linear-coloring construction.
-/

namespace Green25Fractional

theorem eo {d : ℕ} (x y : id d) :
    ig x (ig x y) = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [ig, hx, hy]

theorem eu {d : ℕ} (x : id d) :
    ig x (hf d) = x := by
  funext i
  cases hx : x i <;> simp [ig, hf, hx]

theorem dz {d : ℕ} {x y : id d} (hxy : x ≠ y) :
    ig x y ≠ hf d := by
  intro hzero
  apply hxy
  calc
    x = ig x (hf d) := (eu x).symm
    _ = ig x (ig x y) := by rw [hzero]
    _ = y := eo x y

/-- A sum is realized by two distinct words of the same linear color. -/
def go {d t : ℕ} (H : ft d t) (s : ℕ) : Prop :=
  ∃ x y : id d, x ≠ y ∧
    H (gq x) = H (gq y) ∧
      gu x + gu y = s

/-- Every actual same-color restricted sum belongs to the union-bound bad
set.  The witness difference is the XOR of the two endpoints. -/
theorem cg {d t s : ℕ} {H : ft d t}
    (hs : go H s) : H ∈ fm d t s := by
  rcases hs with ⟨x, y, hxy, hcolor, hsum⟩
  let c : id d := ig x y
  have hcne : c ≠ hf d := dz hxy
  have hvalue : gu x + gu (ig x c) = s := by
    simpa only [c, eo] using hsum
  let nc : cm d s := ⟨c, hcne, ⟨x, hvalue⟩⟩
  have hann : H (gq c) = 0 := by
    apply (ev H x c).mp
    simpa only [c, eo] using hcolor.symm
  simp only [fm, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨nc, ?_⟩
  simpa [eq] using hann

/-- Candidate sums actually realized by a distinct same-color pair. -/
noncomputable def er (d t : ℕ) (H : ft d t) :
    Finset (gn d) := by
  classical
  exact Finset.univ.filter fun s => go H (s : ℕ)

/-- Candidate sums selected by the union-bound event for one coloring. -/
noncomputable def gp (d t : ℕ) (H : ft d t) :
    Finset (gn d) := by
  classical
  exact Finset.univ.filter fun s => H ∈ fm d t s

theorem bu {d t : ℕ} (H : ft d t) :
    er d t H ⊆ gp d t H := by
  classical
  intro s hs
  simp only [er, gp, Finset.mem_filter, Finset.mem_univ,
    true_and] at hs ⊢
  exact cg hs

/-- The probabilistic count bounds the actual restricted-sum union. -/
theorem ar {d t : ℕ} (H : ft d t) :
    (er d t H).card ≤ gt d t H := by
  classical
  rw [gt, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun s : gn d => H ∈ fm d t s)]
  change (er d t H).card ≤ (gp d t H).card
  exact Finset.card_le_card (bu H)

/-- A coloring produced by the aggregate estimate has fewer than `B`
actual same-color restricted sums. -/
theorem ao (d t B : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hterminal : gc d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) < B) :
    ∃ H : ft d t, (er d t H).card < B := by
  obtain ⟨H, hH⟩ :=
    ai d t B q hq₀ hq₁ hterminal
  exact ⟨H, (ar H).trans_lt hH⟩

end Green25Fractional

end

/- ## Part: `fractional_asymptotic` -/

section

/-
Extract a concrete sufficiently-large threshold from the certified decay.
-/

namespace Green25Fractional


/-- A reusable power-only form of the explicit decay estimate. -/
theorem fl {n : ℕ} (hn : 320000 ≤ n) :
    ik ^ n < 1 / 32 := by
  have hpow : (ik ^ (80 : ℕ)) ^ (4000 : ℕ) <
      ((999 : ℝ) / 1000) ^ (4000 : ℕ) :=
    pow_lt_pow_left₀ es (pow_nonneg gf 80) (by norm_num)
  rw [← pow_mul] at hpow
  have hrat : ((999 : ℝ) / 1000) ^ (4000 : ℕ) < 1 / 32 := by
    have hn : 999 ^ 4000 * 32 < 1000 ^ 4000 := by decide +kernel
    have hr : ((999 : ℝ) ^ 4000 * 32 : ℝ) < 1000 ^ 4000 := by exact_mod_cast hn
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul]
    exact hr
  have hsmall : ik ^ (320000 : ℕ) < 1 / 32 := by
    have hex : 80 * 4000 = 320000 := by norm_num
    rw [hex] at hpow
    exact hpow.trans hrat
  have hmono : ik ^ n ≤ ik ^ (320000 : ℕ) :=
    pow_le_pow_of_le_one gf ge.le hn
  exact hmono.trans_lt hsmall

/-- Four certified contraction batches provide enough room for all rounding
and incomplete-block constants in the all-dimension reduction. -/
theorem dw {n : ℕ} (hn : 1280000 ≤ n) :
    ik ^ n < 1 / 1048576 := by
  have hbase := fl (n := 320000) (by norm_num)
  have hfour : (ik ^ (320000 : ℕ)) ^ (4 : ℕ) <
      ((1 / 32 : ℝ) ^ (4 : ℕ)) :=
    pow_lt_pow_left₀ hbase (pow_nonneg gf 320000) (by norm_num)
  rw [← pow_mul] at hfour
  have hfixed : ik ^ (1280000 : ℕ) < 1 / 1048576 := by
    norm_num at hfour ⊢
    exact hfour
  have hmono : ik ^ n ≤ ik ^ (1280000 : ℕ) :=
    pow_le_pow_of_le_one gf ge.le hn
  exact hmono.trans_lt hfixed

end Green25Fractional

end

/- ## Part: `fractional_refinement` -/

section

/- Refining a finite coloring to use exactly a prescribed number of colors. -/

namespace Green25Fractional

open Function Set

/-- If a finite coloring uses at most `k` colors and its domain has at least
`k` points, its color classes can be split until exactly `k` nonempty colors
are used.  The new coloring refines the old one, so every new monochromatic
pair was already monochromatic before the split. -/
theorem bx
    {X C : Type*} [Fintype X] (f : X → C) (k : ℕ)
    (hused : Nat.card (Set.range f) ≤ k)
    (hk : k ≤ Nat.card X) :
    ∃ g : X → Fin k, Function.Surjective g ∧
      ∀ ⦃x y : X⦄, g x = g y → f x = f y := by
  classical
  let R := Set.range f
  let q : X → R := fun x => ⟨f x, x, rfl⟩
  have hq : Function.Surjective q := by
    rintro ⟨c, x, rfl⟩
    exact ⟨x, rfl⟩
  let rep : R ↪ X :=
    ⟨Function.surjInv hq, Function.injective_surjInv hq⟩
  have hqrep (r : R) : q (rep r) = r := by
    exact Function.rightInverse_surjInv hq r
  have hrepCard : (Set.range rep).ncard = Nat.card R := by
    exact Set.ncard_range_of_injective rep.injective
  have hR : Nat.card R = Nat.card (Set.range f) := by rfl
  have hpickCard : (Set.range rep).ncard + (k - Nat.card R) ≤ Nat.card X := by
    rw [hrepCard]
    rw [hR]
    omega
  obtain ⟨pick, hdisj⟩ :=
    Fin.Embedding.exists_embedding_disjoint_range_of_add_le_Nat_card hpickCard
  let raw : X → R ⊕ Fin (k - Nat.card R) := fun x =>
    if hx : x ∈ Set.range pick then Sum.inr (Classical.choose hx)
    else Sum.inl (q x)
  have hraw_surj : Function.Surjective raw := by
    intro z
    rcases z with r | i
    · have hnot : rep r ∉ Set.range pick := by
        intro hr
        exact Set.disjoint_left.mp hdisj ⟨r, rfl⟩ hr
      refine ⟨rep r, ?_⟩
      simp only [raw, dif_neg hnot]
      exact congrArg Sum.inl (hqrep r)
    · have hi : pick i ∈ Set.range pick := ⟨i, rfl⟩
      refine ⟨pick i, ?_⟩
      simp only [raw, dif_pos hi]
      congr 1
      exact pick.injective (Classical.choose_spec hi)
  have hraw_refines :
      ∀ ⦃x y : X⦄, raw x = raw y → f x = f y := by
    intro x y hxy
    by_cases hx : x ∈ Set.range pick
    · by_cases hy : y ∈ Set.range pick
      · have hi : Classical.choose hx = Classical.choose hy := by
          apply Sum.inr_injective
          simpa only [raw, dif_pos hx, dif_pos hy] using hxy
        have hpoint : x = y :=
          (Classical.choose_spec hx).symm.trans
            ((congrArg pick hi).trans (Classical.choose_spec hy))
        exact congrArg f hpoint
      · have hbad : Sum.inr (Classical.choose hx) = Sum.inl (q y) := by
          simpa only [raw, dif_pos hx, dif_neg hy] using hxy
        exact False.elim (Sum.inr_ne_inl hbad)
    · by_cases hy : y ∈ Set.range pick
      · have hbad : Sum.inl (q x) = Sum.inr (Classical.choose hy) := by
          simpa only [raw, dif_neg hx, dif_pos hy] using hxy
        exact False.elim (Sum.inl_ne_inr hbad)
      · have hqxy : q x = q y := by
          apply Sum.inl_injective
          simpa only [raw, dif_neg hx, dif_neg hy] using hxy
        exact congrArg Subtype.val hqxy
  have hsumCard : Fintype.card (R ⊕ Fin (k - Nat.card R)) = k := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card]
    rw [hR]
    omega
  let e : R ⊕ Fin (k - Nat.card R) ≃ Fin k :=
    Fintype.equivOfCardEq (by simpa using hsumCard)
  let g : X → Fin k := fun x => e (raw x)
  refine ⟨g, ?_, ?_⟩
  · intro j
    obtain ⟨x, hx⟩ := hraw_surj (e.symm j)
    refine ⟨x, ?_⟩
    simp only [g, hx, Equiv.apply_symm_apply]
  · intro x y hxy
    apply hraw_refines
    exact e.injective hxy

end Green25Fractional

end

/- ## Part: `fractional_dyadic` -/

section

/- Exact normalization and the unconditional dyadic `23/40` construction. -/

namespace Green25Fractional

/-- A sum realized by two distinct points in one fiber of an arbitrary
finite coloring. -/
def ex {d : ℕ} {K : Type*} (g : id d → K) (s : ℕ) : Prop :=
  ∃ x y : id d, x ≠ y ∧ g x = g y ∧
    gu x + gu y = s

/-- The actual restricted-sum union for an arbitrary coloring of the binary
cube. -/
noncomputable def cy {K : Type*}
    (d : ℕ) (g : id d → K) : Finset (gn d) := by
  classical
  exact Finset.univ.filter fun s => ex g (s : ℕ)

/-- Refining color classes cannot create a new monochromatic restricted sum. -/
theorem al {d t : ℕ} {K : Type*}
    (H : ft d t) (g : id d → K)
    (hrefines : ∀ ⦃x y : id d⦄, g x = g y →
      H (gq x) = H (gq y)) :
    cy d g ⊆ er d t H := by
  classical
  intro s hs
  simp only [cy, er, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs ⊢
  rcases hs with ⟨x, y, hxy, hcolor, hsum⟩
  exact ⟨x, y, hxy, hrefines hcolor, hsum⟩

end Green25Fractional

end

/- ## Part: `fractional_interval` -/

section

/- Transport the exact dyadic coloring from bit words to the interval
`{1, ..., 2^d}`. -/

namespace Green25Fractional

/-- Binary evaluation, with its sharp range proof bundled into `Fin`. -/
def fu {d : ℕ} (w : id d) : Fin (2 ^ d) :=
  ⟨gu w, df w⟩

theorem cn (d : ℕ) :
    Function.Bijective (@fu d) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro x y h
    exact ds d (congrArg Fin.val h)
  · simp [id]

/-- Canonical equivalence between `d`-bit words and integers below `2^d`. -/
noncomputable def fg (d : ℕ) : id d ≃ Fin (2 ^ d) :=
  Equiv.ofBijective fu (cn d)

@[simp] theorem de {d : ℕ} (w : id d) :
    fg d w = fu w := rfl

/-- A restricted monochromatic sum after indexing `Fin N` as the interval
`{1, ..., N}`. -/
def ct {N : ℕ} {K : Type*}
    (g : Fin N → K) (s : ℕ) : Prop :=
  ∃ x y : Fin N, x ≠ y ∧ g x = g y ∧
    (x : ℕ) + 1 + ((y : ℕ) + 1) = s

/-- All restricted monochromatic sums of an interval coloring. -/
noncomputable def bv {K : Type*}
    (N : ℕ) (g : Fin N → K) : Finset (Fin (2 * N + 2)) := by
  classical
  exact Finset.univ.filter fun s => ct g (s : ℕ)

/-- Adding one to each endpoint shifts a binary-cube sum by exactly two. -/
def ga (d : ℕ) (s : gn d) : Fin (2 * 2 ^ d + 2) :=
  ⟨(s : ℕ) + 2, by
    have hs := s.isLt
    have hs' : (s : ℕ) < 2 * 2 ^ d := by
      calc
        (s : ℕ) < 2 ^ (d + 1) := hs
        _ = 2 * 2 ^ d := by rw [pow_succ]; omega
    omega⟩

/-- The interval sums of the transported coloring inject into the shifted
binary-cube collision sums. -/
theorem aj {d k : ℕ}
    (g : id d → Fin k) :
    bv (2 ^ d)
        (fun i => g ((fg d).symm i)) ⊆
      (cy d g).image (ga d) := by
  classical
  intro s hs
  simp only [bv, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs
  rcases hs with ⟨x, y, hxy, hcolor, hsum⟩
  let wx : id d := (fg d).symm x
  let wy : id d := (fg d).symm y
  have hxval : gu wx = (x : ℕ) := by
    have h := congrArg Fin.val ((fg d).apply_symm_apply x)
    simpa only [de, fu] using h
  have hyval : gu wy = (y : ℕ) := by
    have h := congrArg Fin.val ((fg d).apply_symm_apply y)
    simpa only [de, fu] using h
  have hword : wx ≠ wy := by
    intro h
    apply hxy
    exact (fg d).symm.injective h
  let old : gn d :=
    ⟨gu wx + gu wy, by
      have hx := df wx
      have hy := df wy
      rw [pow_succ]
      omega⟩
  have hold : old ∈ cy d g := by
    simp only [cy, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨wx, wy, hword, ?_, rfl⟩
    simpa only [wx, wy] using hcolor
  refine Finset.mem_image.mpr ⟨old, hold, ?_⟩
  apply Fin.ext
  simp only [ga, old]
  omega

end Green25Fractional

end

/- ## Part: `fractional_finpartition` -/

section

/- Package a surjective interval coloring as a `Finpartition`. -/

namespace Green25Fractional

open Finset

/-- The interval point corresponding to an index in `Fin N`. -/
def ie {N : ℕ} (x : Fin N) : ℕ := (x : ℕ) + 1

theorem fb {N : ℕ} :
    Function.Injective (@ie N) := by
  intro x y h
  apply Fin.ext
  simp only [ie] at h
  omega

theorem fp {N : ℕ} (x : Fin N) :
    ie x ∈ Icc 1 N := by
  simp only [mem_Icc, ie]
  omega

theorem cj {N a : ℕ} (ha : a ∈ Icc 1 N) :
    ∃ x : Fin N, ie x = a := by
  simp only [mem_Icc] at ha
  let x : Fin N := ⟨a - 1, by omega⟩
  exact ⟨x, by simp only [ie, x]; omega⟩

/-- One color class, represented as a finset in `{1, ..., N}`. -/
noncomputable def gg {N k : ℕ} (g : Fin N → Fin k) (c : Fin k) :
    Finset ℕ := by
  classical
  exact (Finset.univ.filter fun x => g x = c).image ie

theorem fd {N k : ℕ} (g : Fin N → Fin k) (c : Fin k) (a : ℕ) :
    a ∈ gg g c ↔
      ∃ x : Fin N, g x = c ∧ ie x = a := by
  classical
  simp [gg]

theorem cp {N k : ℕ} (g : Fin N → Fin k) (c : Fin k) :
    gg g c ⊆ Icc 1 N := by
  intro a ha
  obtain ⟨x, -, rfl⟩ := (fd g c a).mp ha
  exact fp x

theorem dl {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) (c : Fin k) :
    (gg g c).Nonempty := by
  obtain ⟨x, hx⟩ := hsurj c
  exact ⟨ie x, (fd g c _).mpr ⟨x, hx, rfl⟩⟩

theorem da {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) :
    Function.Injective (gg g) := by
  intro c d hcd
  obtain ⟨x, hx⟩ := hsurj c
  have hmemc : ie x ∈ gg g c :=
    (fd g c _).mpr ⟨x, hx, rfl⟩
  have hmemd : ie x ∈ gg g d := by
    rw [← hcd]
    exact hmemc
  obtain ⟨y, hy, hyx⟩ := (fd g d _).mp hmemd
  have heq : y = x := fb hyx
  calc
    c = g x := hx.symm
    _ = g y := congrArg g heq.symm
    _ = d := hy

/-- The partition into the nonempty fibers of a surjective coloring. -/
noncomputable def eg {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) : Finpartition (Icc 1 N) := by
  classical
  let parts : Finset (Finset ℕ) := Finset.univ.image (gg g)
  apply Finpartition.ofExistsUnique parts
  · intro p hp
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
    exact cp g c
  · intro a ha
    obtain ⟨x, hx⟩ := cj ha
    refine ⟨gg g (g x), ?_, ?_⟩
    · exact ⟨Finset.mem_image.mpr ⟨g x, Finset.mem_univ _, rfl⟩,
        (fd g (g x) _).mpr ⟨x, rfl, hx⟩⟩
    · intro t ht
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht.1
      obtain ⟨y, hy, hya⟩ := (fd g c a).mp ht.2
      have hyx : y = x := fb (hya.trans hx.symm)
      have hc : c = g x := hy.symm.trans (congrArg g hyx)
      exact congrArg (gg g) hc
  · intro hempty
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hempty
    have hcne := dl g hsurj c
    rw [hc] at hcne
    exact Finset.not_nonempty_empty hcne

@[simp] theorem ce {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) :
    (eg g hsurj).parts =
      Finset.univ.image (gg g) := rfl

theorem bo {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) :
    (eg g hsurj).parts.card = k := by
  rw [ce,
    Finset.card_image_of_injective _ (da g hsurj),
    Finset.card_univ, Fintype.card_fin]

end Green25Fractional

end

/- ## Part: `fractional_fc_bridge` -/

section

/- Connect the exact dyadic construction to the current Formal Conjectures
definition of Green 25. -/

namespace Green25Fractional

open Finset

/-- Forget the bounded-value wrapper on the interval collision sums. -/
noncomputable def cz {N k : ℕ} (g : Fin N → Fin k) :
    Finset ℕ := by
  classical
  exact (bv N g).image Fin.val

theorem bz {N k : ℕ} (g : Fin N → Fin k) :
    (cz g).card =
      (bv N g).card := by
  classical
  exact Finset.card_image_of_injective _ Fin.val_injective

/-- Every restricted sum in a color-class part is one of the collision sums
counted by the interval model. -/
theorem aa
    {N k : ℕ} (g : Fin N → Fin k) (hsurj : Function.Surjective g) :
    (eg g hsurj).parts.biUnion Finset.restrictedSumset ⊆
      cz g := by
  classical
  intro s hs
  rw [Finset.mem_biUnion] at hs
  obtain ⟨A, hAP, hsA⟩ := hs
  rw [ce] at hAP
  obtain ⟨c, -, hcA⟩ := Finset.mem_image.mp hAP
  subst A
  rw [Finset.restrictedSumset, Finset.mem_image] at hsA
  obtain ⟨p, hp, hpsum⟩ := hsA
  have hp' := Finset.mem_offDiag.mp hp
  obtain ⟨x, hxc, hxval⟩ :=
    (fd g c p.1).mp hp'.1
  obtain ⟨y, hyc, hyval⟩ :=
    (fd g c p.2).mp hp'.2.1
  have hxy : x ≠ y := by
    intro h
    apply hp'.2.2
    calc
      p.1 = ie x := hxval.symm
      _ = ie y := congrArg ie h
      _ = p.2 := hyval
  have hcolor : g x = g y := hxc.trans hyc.symm
  have hsum : (x : ℕ) + 1 + ((y : ℕ) + 1) = s := by
    simpa only [ie] using
      (congrArg₂ (· + ·) hxval hyval).trans hpsum
  have hsBound : s < 2 * N + 2 := by
    have hxN := x.isLt
    have hyN := y.isLt
    omega
  let sf : Fin (2 * N + 2) := ⟨s, hsBound⟩
  have hsf : sf ∈ bv N g := by
    simp only [bv, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨x, y, hxy, hcolor, hsum⟩
  exact Finset.mem_image.mpr ⟨sf, hsf, rfl⟩

/-- The FC restricted-sum union is bounded by the collision finset used in
the probabilistic construction. -/
theorem ax {N k : ℕ}
    (g : Fin N → Fin k) (hsurj : Function.Surjective g) :
    ((eg g hsurj).parts.biUnion
      Finset.restrictedSumset).card ≤
      (bv N g).card := by
  calc
    ((eg g hsurj).parts.biUnion
      Finset.restrictedSumset).card ≤ (cz g).card :=
        Finset.card_le_card
          (aa g hsurj)
    _ = (bv N g).card := bz g

end Green25Fractional

end

/- ## Part: `fractional_restrict` -/

section

/- Restrict an interval coloring and then split its fibers to recover an
exact prescribed number of nonempty colors. -/

namespace Green25Fractional

/-- Restriction from an interval of length `M` to its first `N` points. -/
def dx {N M k : ℕ} (hNM : N ≤ M)
    (g : Fin M → Fin k) : Fin N → Fin k :=
  fun x => g (Fin.castLE hNM x)

/-- Splitting color classes cannot create interval collision sums. -/
theorem ad
    {N k ell : ℕ} (old : Fin N → Fin k) (new : Fin N → Fin ell)
    (hrefines : ∀ ⦃x y : Fin N⦄, new x = new y → old x = old y) :
    bv N new ⊆
      bv N old := by
  classical
  intro s hs
  simp only [bv, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs ⊢
  rcases hs with ⟨x, y, hxy, hcolor, hsum⟩
  exact ⟨x, y, hxy, hrefines hcolor, hsum⟩

/-- Restricting to the first `N` points cannot create a new numerical sum. -/
theorem ap
    {N M k : ℕ} (hNM : N ≤ M) (g : Fin M → Fin k) :
    cz (dx hNM g) ⊆
      cz g := by
  classical
  intro s hs
  rw [cz, Finset.mem_image] at hs ⊢
  obtain ⟨sf, hsf, hsval⟩ := hs
  simp only [bv, Finset.mem_filter,
    Finset.mem_univ, true_and] at hsf
  rcases hsf with ⟨x, y, hxy, hcolor, hsum⟩
  let x' : Fin M := Fin.castLE hNM x
  let y' : Fin M := Fin.castLE hNM y
  have hxy' : x' ≠ y' := by
    intro h
    apply hxy
    apply Fin.ext
    simpa only [x', y', Fin.castLE] using congrArg Fin.val h
  have hcolor' : g x' = g y' := by
    simpa only [dx, x', y'] using hcolor
  have hsum' : (x' : ℕ) + 1 + ((y' : ℕ) + 1) = s := by
    have hsfeq : (sf : ℕ) = s := hsval
    simpa only [x', y', Fin.castLE] using hsum.trans hsfeq
  have hsBound : s < 2 * M + 2 := by
    have hxM := x'.isLt
    have hyM := y'.isLt
    omega
  let sf' : Fin (2 * M + 2) := ⟨s, hsBound⟩
  refine ⟨sf', ?_, rfl⟩
  simp only [bv, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨x', y', hxy', hcolor', hsum'⟩

/-- Generic all-interval reduction.  If the old coloring has `k` available
colors, then on any prefix of length `N` one may use exactly `ell` nonempty
colors whenever `k ≤ ell ≤ N`, while keeping no more collision sums than the
old coloring. -/
theorem ba
    {N M k ell : ℕ} (hNM : N ≤ M) (g : Fin M → Fin k)
    (hkell : k ≤ ell) (hellN : ell ≤ N) :
    ∃ new : Fin N → Fin ell, Function.Surjective new ∧
      (bv N new).card ≤
        (bv M g).card := by
  let old : Fin N → Fin k := dx hNM g
  have hused : Nat.card (Set.range old) ≤ ell := by
    calc
      Nat.card (Set.range old) ≤ Nat.card (Fin k) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = k := by simp
      _ ≤ ell := hkell
  have hdomain : ell ≤ Nat.card (Fin N) := by simpa using hellN
  obtain ⟨new, hsurj, hrefines⟩ :=
    bx old ell hused hdomain
  refine ⟨new, hsurj, ?_⟩
  calc
    (bv N new).card =
        (cz new).card :=
      (bz new).symm
    _ ≤ (cz old).card :=
      Finset.card_le_card (by
        intro s hs
        rw [cz, Finset.mem_image] at hs ⊢
        obtain ⟨sf, hsf, rfl⟩ := hs
        exact ⟨sf,
          ad old new hrefines hsf,
          rfl⟩)
    _ ≤ (cz g).card :=
      Finset.card_le_card (ap hNM g)
    _ = (bv M g).card :=
      bz g

end Green25Fractional

end

/- ## Part: `fractional_general` -/

section

/- The combinatorial all-dimension pipeline.  Only one explicit scalar
inequality remains to instantiate it for a chosen interval size. -/

namespace Green25Fractional

/-- A conservative output-bit count for restricting a `2^d` coloring to an
arbitrary interval whose size is larger than `2^(d-1)`. -/
def gb (d : ℕ) : ℕ := 23 * (d - 1) / 40

theorem dy (d : ℕ) :
    40 * gb d ≤ 23 * (d - 1) ∧
      23 * (d - 1) < 40 * (gb d + 1) := by
  constructor
  · simpa only [gb, Nat.mul_comm] using
      Nat.div_mul_le_self (23 * (d - 1)) 40
  · simpa only [gb] using
      Nat.lt_mul_div_succ (23 * (d - 1)) (by norm_num : 0 < 40)

theorem fe (d : ℕ) : gb d ≤ d := by
  unfold gb
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 40)]
  omega

/-- Arbitrary numbers of complete 8-bit blocks and remainder bits. -/
theorem ah
    (ell r t B : ℕ)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hg 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ H : ft (8 * ell + r) t,
      (er (8 * ell + r) t H).card < B := by
  apply ao
    (8 * ell + r) t B (1 / 16) (by norm_num) (by norm_num)
  have hb := bw 8 ell r (1 / 16 : ℝ)
    (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num] at hb
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_lt hscalar

/-- Under the same scalar estimate, all `2^t` colors can be made nonempty on
the binary cube, without increasing the collision set. -/
theorem au
    (ell r t B : ℕ) (ht : t ≤ 8 * ell + r)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hg 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ g : id (8 * ell + r) → Fin (2 ^ t),
      Function.Surjective g ∧
      (cy (8 * ell + r) g).card < B := by
  obtain ⟨H, hH⟩ :=
    ah ell r t B hscalar
  let f : id (8 * ell + r) → ii t :=
    fun x => H (gq x)
  have hused : Nat.card (Set.range f) ≤ 2 ^ t := by
    calc
      Nat.card (Set.range f) ≤ Nat.card (ii t) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ t := gx t
  have hdomain : Nat.card (id (8 * ell + r)) = 2 ^ (8 * ell + r) := by
    rw [Nat.card_eq_fintype_card]
    simp [id]
  have hk : 2 ^ t ≤ Nat.card (id (8 * ell + r)) := by
    rw [hdomain]
    exact Nat.pow_le_pow_right (by norm_num) ht
  obtain ⟨g, hsurj, hrefines⟩ :=
    bx f (2 ^ t) hused hk
  refine ⟨g, hsurj, ?_⟩
  exact (Finset.card_le_card
    (al H g hrefines)).trans_lt hH

/-- Interval form of the arbitrary-dimension exact coloring. -/
theorem ab
    (ell r t B : ℕ) (ht : t ≤ 8 * ell + r)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hg 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ g : Fin (2 ^ (8 * ell + r)) → Fin (2 ^ t),
      Function.Surjective g ∧
      (bv (2 ^ (8 * ell + r)) g).card < B := by
  obtain ⟨g, hsurj, hsum⟩ :=
    au ell r t B ht hscalar
  let e := fg (8 * ell + r)
  let g' : Fin (2 ^ (8 * ell + r)) → Fin (2 ^ t) :=
    fun i => g (e.symm i)
  have hsurj' : Function.Surjective g' := by
    intro c
    obtain ⟨w, hw⟩ := hsurj c
    exact ⟨e w, by simpa only [g', e, Equiv.symm_apply_apply] using hw⟩
  refine ⟨g', hsurj', ?_⟩
  calc
    (bv (2 ^ (8 * ell + r)) g').card ≤
        ((cy (8 * ell + r) g).image
          (ga (8 * ell + r))).card :=
      Finset.card_le_card (by
        simpa only [g', e] using
          aj g)
    _ ≤ (cy (8 * ell + r) g).card := Finset.card_image_le
    _ < B := hsum

/-- Once the analytic estimate is known on a containing binary interval, the
already-proved restriction/refinement layer gives exactly `K` nonempty colors
on the desired prefix. -/
theorem av
    (ell r t B N K : ℕ)
    (ht : t ≤ 8 * ell + r)
    (hN : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ t ≤ K) (hKN : K ≤ N)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hg 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ g : Fin N → Fin K, Function.Surjective g ∧
      (bv N g).card < B := by
  obtain ⟨old, -, hold⟩ :=
    ab ell r t B ht hscalar
  obtain ⟨new, hsurj, hle⟩ :=
    ba hN old hcolors hKN
  exact ⟨new, hsurj, hle.trans_lt hold⟩

end Green25Fractional

end

/- ## Part: `fractional_allN_scalar` -/

section

/- Explicit control of the scalar estimate for arbitrary binary dimensions. -/

namespace Green25Fractional


/-- The floor in `gb` costs less than one output bit.  After
clearing denominators, this is exactly the exponent comparison needed below. -/
theorem cq (ell r : ℕ) :
    5304 * ell ≤
      40 * gb (8 * ell + r) + 640 * ((8 * ell + r) + 1) := by
  have hround := (dy (8 * ell + r)).2
  generalize gb (8 * ell + r) = t at hround ⊢
  omega

/-- Real-exponent form of `cq`. -/
theorem cl (ell r : ℕ) :
    (663 / 80 : ℝ) * (ell : ℝ) ≤
      (gb (8 * ell + r) : ℝ) * (1 / 16 : ℝ) +
        (((8 * ell + r) + 1 : ℕ) : ℝ) := by
  have h := cq ell r
  have hcast : ((5304 * ell : ℕ) : ℝ) ≤
      ((40 * gb (8 * ell + r) +
        640 * ((8 * ell + r) + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  norm_num at hcast ⊢
  linarith

/-- The large power inside the 8-bit block coefficient is cancelled by the
chosen number of colors, up to one harmless input bit. -/
theorem dt (ell r : ℕ) :
    (((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
        (((2 ^ gb (8 * ell + r) : ℕ) : ℝ) ^ (1 / 16 : ℝ)) ≤
      ((2 ^ ((8 * ell + r) + 1) : ℕ) : ℝ) := by
  let t := gb (8 * ell + r)
  let d := 8 * ell + r
  have hexp : (663 / 80 : ℝ) * (ell : ℝ) ≤
      (((d + 1 : ℕ) : ℝ)) + (t : ℝ) * (1 / 16 : ℝ) := by
    simpa only [t, d, add_comm] using cl ell r
  have hmono := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hnum : (((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) =
      (2 : ℝ) ^ ((663 / 80 : ℝ) * (ell : ℝ)) := by
    exact (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) _ ell).symm
  have hden : (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) =
      (2 : ℝ) ^ ((t : ℝ) * (1 / 16 : ℝ)) := by
    calc
      (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) =
          (((2 : ℝ) ^ (t : ℕ)) ^ (1 / 16 : ℝ)) := by norm_num
      _ = (((2 : ℝ) ^ (t : ℝ)) ^ (1 / 16 : ℝ)) := by
        rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((t : ℝ) * (1 / 16 : ℝ)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hrhs : ((2 ^ (d + 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ)) := by
    calc
      ((2 ^ (d + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (d + 1 : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ)) :=
        (Real.rpow_natCast 2 (d + 1)).symm
  have hdenpos : 0 < (2 : ℝ) ^ ((t : ℝ) * (1 / 16 : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [show gb (8 * ell + r) = t by rfl,
    show 8 * ell + r = d by rfl, hnum, hden, hrhs]
  rw [div_le_iff₀ hdenpos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact hmono

/-- At most seven remainder bits contribute less than `2^12`. -/
theorem el (r : ℕ) (hr : r < 8) :
    (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r < 4096 := by
  have hroot : (3 / 2 : ℝ) ^ (1 / 16 : ℝ) < 3 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3 / 2)
        (by norm_num : (1 / 16 : ℝ) < 1)
  have hbase : 0 ≤ 2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ) := by positivity
  have hbasele : 2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ) ≤ 3 := by
    linarith
  calc
    (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r ≤ (3 : ℝ) ^ r :=
      pow_le_pow_left₀ hbase hbasele r
    _ ≤ (3 : ℝ) ^ 7 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
    _ < 4096 := by norm_num

/-- The arbitrary-dimension scalar estimate.  The threshold is conservative:
it spends four certified contraction batches to absorb all floor and remainder
constants. -/
theorem bt {ell r : ℕ}
    (hell : 1280000 ≤ ell) (hr : r < 8) :
    ((2 : ℝ) ^ (15 / 16 : ℝ) * hg 8 (1 / 16) ^ ell *
        (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
        (((2 ^ gb (8 * ell + r) : ℕ) : ℝ) ^ (1 / 16 : ℝ)) <
      (2 ^ ((8 * ell + r) - 6) : ℕ) := by
  let d := 8 * ell + r
  let t := gb d
  have hd6 : 6 ≤ d := by simp only [d]; omega
  have hlead : (2 : ℝ) ^ (15 / 16 : ℝ) < 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (15 / 16 : ℝ) < 1)
  have hdecay : ik ^ ell < 1 / 1048576 := dw hell
  have hrem : (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r < 4096 :=
    el r hr
  have hscale : (((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
        (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) ≤
      ((2 ^ (d + 1) : ℕ) : ℝ) := by
    simpa only [t, d] using dt ell r
  have hexp :
      (8 + 8 * (1 / 16 : ℝ) * (23 / 40 : ℝ)) = 663 / 80 := by norm_num
  have hbase :
      hg 8 (1 / 16) = ik * (2 : ℝ) ^ (663 / 80 : ℝ) := by
    unfold ik
    rw [hexp]
    field_simp
  have hdenpos : 0 < (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hreassoc :
      ((2 : ℝ) ^ (15 / 16 : ℝ) *
          (ik ^ ell * (((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell)) *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) =
        (2 : ℝ) ^ (15 / 16 : ℝ) * ik ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r *
          ((((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
            (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ))) := by
    field_simp
  have hdecayNonneg : 0 ≤ ik ^ ell := pow_nonneg gf ell
  have hprele :
      (2 : ℝ) ^ (15 / 16 : ℝ) * ik ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r *
          ((((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
            (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ))) ≤
        2 * ik ^ ell * 4096 * ((2 ^ (d + 1) : ℕ) : ℝ) := by
    gcongr
  have hbound :
      (2 : ℝ) ^ (15 / 16 : ℝ) * ik ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r *
          ((((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
            (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ))) <
        2 * (1 / 1048576 : ℝ) * 4096 * ((2 ^ (d + 1) : ℕ) : ℝ) := by
    calc
      _ ≤ 2 * ik ^ ell * 4096 * ((2 ^ (d + 1) : ℕ) : ℝ) := hprele
      _ < 2 * (1 / 1048576 : ℝ) * 4096 *
          ((2 ^ (d + 1) : ℕ) : ℝ) := by
        gcongr
  have hseven : 7 ≤ d + 1 := by omega
  have hpowNat : 2 ^ (d - 6) * 2 ^ 7 = 2 ^ (d + 1) := by
    have h := pow_sub_mul_pow 2 hseven
    have hsub : d + 1 - 7 = d - 6 := by omega
    simpa only [hsub] using h
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hpowNat
  have hconst :
      2 * (1 / 1048576 : ℝ) * 4096 * ((2 ^ (d + 1) : ℕ) : ℝ) =
        ((2 ^ (d - 6) : ℕ) : ℝ) := by
    norm_num at hcast ⊢
    linarith
  rw [show 8 * ell + r = d by rfl, show gb d = t by rfl,
    hbase, mul_pow, hreassoc]
  exact hbound.trans_eq hconst

end Green25Fractional

end

/- ## Part: `fractional_allN` -/

section

/- The arbitrary-dimension and arbitrary-prefix Green 25 counterexample. -/

namespace Green25Fractional

open Finset

/-- The collision allowance `2^(d-6)` is already less than one tenth of
every prefix lying above `2^(d-1)`. -/
theorem br {d : ℕ} (hd : 6 ≤ d) :
    10 * 2 ^ (d - 6) < 2 ^ (d - 1) := by
  have hfive : 5 ≤ d - 1 := by omega
  have hpow : 2 ^ (d - 6) * 2 ^ 5 = 2 ^ (d - 1) := by
    have h := pow_sub_mul_pow 2 hfive
    have hsub : d - 1 - 5 = d - 6 := by omega
    simpa only [hsub] using h
  have hpos : 0 < 2 ^ (d - 6) := pow_pos (by norm_num) _
  norm_num at hpow ⊢
  omega

/-- Exact `K`-color counterexample on an arbitrary prefix of a sufficiently
large binary interval.  The output is stated in the `10 * card < N` form
needed by the current Formal Conjectures predicate. -/
theorem bd
    {ell r N K : ℕ} (hell : 1280000 ≤ ell) (hr : r < 8)
    (hlower : 2 ^ ((8 * ell + r) - 1) < N)
    (hupper : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ gb (8 * ell + r) ≤ K)
    (hKN : K ≤ N) :
    ∃ g : Fin N → Fin K, Function.Surjective g ∧
      10 * (bv N g).card < N := by
  let d := 8 * ell + r
  let t := gb d
  have hd6 : 6 ≤ d := by simp only [d]; omega
  obtain ⟨g, hsurj, hsmall⟩ :=
    av ell r t (2 ^ (d - 6)) N K
      (by simpa only [t, d] using fe d)
      (by simpa only [d] using hupper)
      (by simpa only [t, d] using hcolors) hKN
      (by simpa only [t, d] using bt hell hr)
  refine ⟨g, hsurj, ?_⟩
  have hbudget : 10 * 2 ^ (d - 6) < N := by
    calc
      10 * 2 ^ (d - 6) < 2 ^ (d - 1) := br hd6
      _ < N := by simpa only [d] using hlower
  omega

/-- Finpartition form of the arbitrary-prefix construction. -/
theorem ac
    {ell r N K : ℕ} (hell : 1280000 ≤ ell) (hr : r < 8)
    (hlower : 2 ^ ((8 * ell + r) - 1) < N)
    (hupper : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ gb (8 * ell + r) ≤ K)
    (hKN : K ≤ N) :
    ∃ P : Finpartition (Icc 1 N), P.parts.card = K ∧
      10 * (P.parts.biUnion Finset.restrictedSumset).card < N := by
  obtain ⟨g, hsurj, hsmall⟩ :=
    bd hell hr hlower hupper hcolors hKN
  let P := eg g hsurj
  refine ⟨P, bo g hsurj, ?_⟩
  have hle := ax g hsurj
  change 10 * ((eg g hsurj).parts.biUnion
    Finset.restrictedSumset).card < N
  omega

/-- Direct statement against `Green25.Property25`: every `K` in the stated
range fails the property on every sufficiently large binary prefix. -/
theorem ca
    {ell r N K : ℕ} (hell : 1280000 ≤ ell) (hr : r < 8)
    (hlower : 2 ^ ((8 * ell + r) - 1) < N)
    (hupper : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ gb (8 * ell + r) ≤ K)
    (hKN : K ≤ N) :
    ¬ Green25.Property25 K N := by
  obtain ⟨P, hparts, hsmall⟩ :=
    ac
      hell hr hlower hupper hcolors hKN
  intro hproperty
  have hlowerFC := hproperty.2.2 P hparts
  omega

end Green25Fractional

end

/- ## Part: `fractional_target` -/

section

/- Specialize the arbitrary-prefix theorem to
`k(N) = ceil (N^(23/40))` and choose the binary interval automatically. -/

namespace Green25Fractional

/-- The requested number of colors, with the real power and ceiling made
explicit in Lean. -/
noncomputable def fc (N : ℕ) : ℕ :=
  Nat.ceil ((N : ℝ) ^ (23 / 40 : ℝ))

/-- Explicit bit threshold used by the certified all-`N` theorem.  Keeping it
as a definition prevents the kernel from expanding the astronomically large
integer `2^(10239999)`. -/
def ey : ℕ := 8 * 1280000

theorem eb : ey = 10240000 := by
  rfl

/-- The conservative output-bit count available below `N` fits inside
`ceil (N^(23/40))`. -/
theorem aq {d N : ℕ}
    (hlower : 2 ^ (d - 1) < N) :
    2 ^ gb d ≤ fc N := by
  let t := gb d
  have hround := (dy d).1
  have hroundReal : ((40 * t : ℕ) : ℝ) ≤
      ((23 * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast hround
  have hexp : (t : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (23 / 40 : ℝ) := by
    push_cast at hroundReal
    norm_num at hroundReal ⊢
    linarith
  have hcastT : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ (t : ℝ) := by
    calc
      ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ (t : ℕ) := by norm_num
      _ = (2 : ℝ) ^ (t : ℝ) := (Real.rpow_natCast 2 t).symm
  have hpowD :
      (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (23 / 40 : ℝ)) =
        (((2 ^ (d - 1) : ℕ) : ℝ) ^ (23 / 40 : ℝ)) := by
    calc
      (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (23 / 40 : ℝ)) =
          (((2 : ℝ) ^ (((d - 1 : ℕ) : ℝ))) ^ (23 / 40 : ℝ)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (((2 : ℝ) ^ (d - 1 : ℕ)) ^ (23 / 40 : ℝ)) := by
        rw [Real.rpow_natCast]
      _ = (((2 ^ (d - 1) : ℕ) : ℝ) ^ (23 / 40 : ℝ)) := by norm_num
  have hbase : ((2 ^ (d - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hlower.le
  have hreal : ((2 ^ t : ℕ) : ℝ) ≤
      (N : ℝ) ^ (23 / 40 : ℝ) := by
    calc
      ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ (t : ℝ) := hcastT
      _ ≤ (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) * (23 / 40 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (((2 ^ (d - 1) : ℕ) : ℝ) ^ (23 / 40 : ℝ)) := hpowD
      _ ≤ (N : ℝ) ^ (23 / 40 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hceil : ((2 ^ t : ℕ) : ℝ) ≤
      (fc N : ℝ) := by
    exact hreal.trans (by
      simpa only [fc] using
        (Nat.le_ceil ((N : ℝ) ^ (23 / 40 : ℝ))))
  exact_mod_cast hceil

end Green25Fractional

end

open Asymptotics Filter

namespace Green25Fractional

theorem bf {N K : ℕ}
    (hlarge : 2 ^ (ey - 1) < N)
    (hK1 : fc N ≤ K) (hKN : K ≤ N) :
    ¬ Green25.Property25 K N := by
  let d := Nat.clog 2 N
  let ell := d / 8
  let r := d % 8
  have hN : 1 < N := by
    have hpowpos : 0 < 2 ^ (ey - 1) := pow_pos (by norm_num) _
    omega
  have hdlarge : ey ≤ d := by
    have hclog : ey - 1 < Nat.clog 2 N :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 hlarge
    have hthreshold : 0 < ey := by
      rw [eb]
      norm_num
    change ey ≤ Nat.clog 2 N
    omega
  have hell : 1280000 ≤ ell := by
    rw [show ell = d / 8 by rfl, Nat.le_div_iff_mul_le (by norm_num : 0 < 8)]
    rw [eb] at hdlarge
    omega
  have hr : r < 8 := Nat.mod_lt d (by norm_num)
  have hdecomp : 8 * ell + r = d := by
    simp only [ell, r]
    omega
  have hlowerD : 2 ^ (d - 1) < N := by
    simpa only [d, Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hN
  have hupperD : N ≤ 2 ^ d := by
    simpa only [d] using Nat.le_pow_clog (by norm_num : 1 < 2) N
  have hcolorsD : 2 ^ gb d ≤ K :=
    (aq hlowerD).trans hK1
  apply ca (ell := ell) (r := r) (N := N) (K := K) hell hr
  · simpa only [hdecomp] using hlowerD
  · simpa only [hdecomp] using hupperD
  · simpa only [hdecomp] using hcolorsD
  · exact hKN

theorem cf :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (23 / 40 : ℝ) ≤ (N : ℝ) / Real.log N := by
  have hlog : (fun N : ℕ => Real.log (N : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ (17 / 40 : ℝ)) :=
    IsLittleO.natCast_atTop
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 40))
  have hb := hlog.bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, Ici_mem_atTop 3] with N hN h3
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast h3
    linarith
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by
    have : (3 : ℝ) ≤ N := by exact_mod_cast h3
    linarith)
  have hpos2 : (0 : ℝ) < (N : ℝ) ^ (17 / 40 : ℝ) := Real.rpow_pos_of_pos hNpos _
  rw [Real.norm_of_nonneg hlogpos.le, Real.norm_of_nonneg hpos2.le, one_mul] at hN
  have hsplit : (N : ℝ) = (N : ℝ) ^ (23 / 40 : ℝ) * (N : ℝ) ^ (17 / 40 : ℝ) := by
    rw [← Real.rpow_add hNpos]; norm_num
  rw [le_div_iff₀ hlogpos]
  calc (N : ℝ) ^ (23 / 40 : ℝ) * Real.log N
      ≤ (N : ℝ) ^ (23 / 40 : ℝ) * (N : ℝ) ^ (17 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hNpos.le _)
    _ = N := hsplit.symm

noncomputable def im (N : ℕ) : ℕ := Nat.ceil ((N : ℝ) / Real.log N)

theorem ho : ∀ᶠ N : ℕ in atTop, 1 ≤ im N ∧ im N ≤ N := by
  filter_upwards [Ici_mem_atTop 3] with N h3
  have h3' : (3 : ℝ) ≤ N := by exact_mod_cast h3
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have := Real.exp_one_lt_d9
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  constructor
  · exact Nat.one_le_iff_ne_zero.2 (by
      intro h
      have := Nat.ceil_eq_zero.1 h
      have hp : 0 < (N : ℝ) / Real.log N := div_pos (by linarith) hlogpos
      linarith)
  · apply Nat.ceil_le.2
    rw [div_le_iff₀ hlogpos]
    nlinarith

theorem hl : (fun N : ℕ => (im N : ℝ)) =Θ[atTop] Green25.bestUpper := by
  constructor
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [Ici_mem_atTop 3] with N h3
    have h3' : (3 : ℝ) ≤ N := by exact_mod_cast h3
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hle : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have hge1 : 1 ≤ (N : ℝ) / Real.log N := by
      rw [le_div_iff₀ hlogpos]; linarith
    have hceil := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ N) hlogpos.le)
    have hp : 0 ≤ (N : ℝ) / Real.log N := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by simpa only [Green25.bestUpper] using hp)]
    simp only [im, Green25.bestUpper]
    linarith
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [Ici_mem_atTop 3] with N h3
    have h3' : (3 : ℝ) ≤ N := by exact_mod_cast h3
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hp : 0 ≤ (N : ℝ) / Real.log N := div_nonneg (by linarith) hlogpos.le
    rw [Real.norm_of_nonneg (by simpa only [Green25.bestUpper] using hp), Real.norm_of_nonneg (by positivity)]
    simp only [im, Green25.bestUpper]
    rw [one_mul]
    exact Nat.le_ceil _

theorem ek :
    ¬ ∀ᶠ N : ℕ in atTop, Green25.Property25 (im N) N := by
  intro hproperty
  have hnot : ∀ᶠ N : ℕ in atTop, ¬ Green25.Property25 (im N) N := by
    filter_upwards [eventually_gt_atTop (2 ^ (ey - 1)),
      cf, ho] with N hN hr hv
    apply bf hN _ hv.2
    exact Nat.ceil_mono hr
  have hfalse : ∀ᶠ _N : ℕ in atTop, False :=
    (hnot.and hproperty).mono (fun _N h => h.1 h.2)
  obtain ⟨_N, h⟩ := hfalse.exists
  exact h

theorem ck :
    ∃ k : ℕ → ℕ,
      (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧
      (fun N => (k N : ℝ)) =Θ[atTop] Green25.bestUpper ∧
      ¬ ∀ᶠ N in atTop, Green25.Property25 (k N) N :=
  ⟨im, ho, hl, ek⟩

end Green25Fractional


theorem OMA.solution : type_of% @Green25.green_25.variants.upper_ess89 :=
  Green25Fractional.ck
