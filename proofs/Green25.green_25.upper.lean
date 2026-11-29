import FormalConjectures.GreensOpenProblems.«25»

/-
Green's Open Problem 25, upper bound: k(N) = ⌈N^(23/40)⌉ parts already make the property fail.

Adapted from green-25-upper-bound by Kenta Kitamura (with ChatGPT, OpenAI Codex/GPT-6 Astra and
Claude Code/Claude Opus 5.5), commit 3a54a688dfc4d7b9c8990bbaeb1a124c075454e4, file
lean/Green25UpperFC.lean, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Modified: ported to Lean 4.33.1 and the board's checker rules.
-/

/-!
# Green's Open Problem 25: an improved upper bound

This file imports Formal Conjectures and proves a new theorem with the body of
`Green25.green_25.upper` after replacing its `answer(sorry)` placeholder by
the explicit answer `N ↦ ⌈N ^ (23 / 40)⌉`.
The main theorem `Green25.green_25` and the lower-bound question
`Green25.green_25.lower` are not claimed here.
-/

/- ## Part: `fractional_block` -/

section

/-
The analytic block estimate for Green 25, valid for any block length.
`ip n q a b` sums the q-th power of the terminal mass over all n-bit words,
using the carry transitions T₀(a,b)=(a,a+b), T₁(a,b)=(a+b,b).
The correspondence with integer sums and the final FC theorem are separate work.
-/

namespace Green25Fractional

/-- Sum of terminal mass to the power q over the full binary transition tree. -/
noncomputable def ip : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, q, a, b => (a + b) ^ q
  | n + 1, q, a, b => ip n q a (a + b) + ip n q (a + b) b

/-- This is B_L(q) in the paper, with normalized initial state (1/2,1/2). -/
noncomputable def hu (L : ℕ) (q : ℝ) : ℝ :=
  ip L q (1 / 2) (1 / 2)

theorem gn (n : ℕ) (q a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ip n q a b := by
  induction n generalizing a b with
  | zero => exact Real.rpow_nonneg (add_nonneg ha hb) q
  | succ n ih =>
    exact add_nonneg (ih _ _ ha (add_nonneg ha hb)) (ih _ _ (add_nonneg ha hb) hb)

theorem hj (n : ℕ) (q a b : ℝ) : ip n q a b = ip n q b a := by
  induction n generalizing a b with
  | zero => simp [ip, add_comm]
  | succ n ih =>
    simp only [ip]
    rw [ih a (a + b), ih (a + b) b]
    simp [add_comm]

theorem gw (n : ℕ) (q c a b : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ip n q (c * a) (c * b) = c ^ q * ip n q a b := by
  induction n generalizing a b with
  | zero =>
    simp only [ip, ← mul_add]
    exact Real.mul_rpow hc (add_nonneg ha hb)
  | succ n ih =>
    simp only [ip, ← mul_add]
    rw [ih a (a + b) ha (add_nonneg ha hb), ih (a + b) b (add_nonneg ha hb) hb]
    ring

/-- Midpoint concavity on the nonnegative quadrant, proved by induction on the tree. -/
theorem fw (n : ℕ) (q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (ip n q a b + ip n q c d) / 2 ≤
      ip n q ((a + c) / 2) ((b + d) / 2) := by
  induction n generalizing a b c d with
  | zero =>
    have h := (Real.concaveOn_rpow hq₀ hq₁).2
      (show a + b ∈ Set.Ici (0 : ℝ) from add_nonneg ha hb)
      (show c + d ∈ Set.Ici (0 : ℝ) from add_nonneg hc hd)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at h
    dsimp only [ip]
    convert h using 1 <;> congr 1 <;> ring
  | succ n ih =>
    have h₀ := ih a (a + b) c (c + d) ha (add_nonneg ha hb) hc (add_nonneg hc hd)
    have h₁ := ih (a + b) b (c + d) d (add_nonneg ha hb) hb (add_nonneg hc hd) hd
    dsimp only [ip]
    rw [show (a + c) / 2 + (b + d) / 2 = ((a + b) + (c + d)) / 2 by ring]
    linarith

/-- The central block inequality: the balanced input maximizes the fractional ip
among all nonnegative states of fixed total mass. No symmetry is assumed as a hypothesis. -/
theorem hf (L : ℕ) (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ip L q a b ≤ hu L q * (a + b) ^ q := by
  have h := fw L q hq₀ hq₁ a b b a ha hb hb ha
  rw [hj L q b a] at h
  have heq : ip L q ((a + b) / 2) ((a + b) / 2) =
      hu L q * (a + b) ^ q := by
    have hs := gw L q (a + b) (1 / 2) (1 / 2)
      (add_nonneg ha hb) (by norm_num) (by norm_num)
    simpa [hu, div_eq_mul_inv, mul_comm] using hs
  rw [add_comm b a] at h
  linarith

/-- Applying the block estimate at all leaves of a prefix. -/
theorem gm (n L : ℕ) (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ip (n + L) q a b ≤ hu L q * ip n q a b := by
  induction n generalizing a b with
  | zero => simpa [ip] using hf L q a b hq₀ hq₁ ha hb
  | succ n ih =>
    simp only [Nat.succ_add, ip]
    have h₀ := ih a (a + b) ha (add_nonneg ha hb)
    have h₁ := ih (a + b) b (add_nonneg ha hb) hb
    nlinarith

/-- The block estimate iterates for arbitrarily many blocks. -/
theorem en (L k : ℕ) (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ip (L * k) q a b ≤ hu L q ^ k * (a + b) ^ q := by
  have hB : 0 ≤ hu L q := gn L q _ _ (by norm_num) (by norm_num)
  induction k with
  | zero => simp [ip]
  | succ k ih =>
    rw [Nat.mul_succ]
    calc
      ip (L * k + L) q a b ≤ hu L q * ip (L * k) q a b :=
        gm _ _ _ _ _ hq₀ hq₁ ha hb
      _ ≤ hu L q * (hu L q ^ k * (a + b) ^ q) :=
        mul_le_mul_of_nonneg_left ih hB
      _ = hu L q ^ (k + 1) * (a + b) ^ q := by ring

/-- The one-bit coefficient, used for a final incomplete block. -/
theorem ga (q : ℝ) : hu 1 q = 2 * (3 / 2 : ℝ) ^ q := by
  norm_num [hu, ip]
  ring

/-- The full bound, including a remainder of r bits. -/
theorem cj (L k r : ℕ) (q a b : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ip (L * k + r) q a b ≤
      hu L q ^ k * (2 * (3 / 2 : ℝ) ^ q) ^ r * (a + b) ^ q := by
  have hr := en 1 r q (1 / 2) (1 / 2) hq₀ hq₁
    (by norm_num) (by norm_num)
  have hBr : hu r q ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r := by
    simpa only [Nat.one_mul, ga, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.one_rpow, mul_one] using! hr
  have hR : 0 ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r := by positivity
  calc
    ip (L * k + r) q a b ≤ hu r q * ip (L * k) q a b :=
      gm _ _ _ _ _ hq₀ hq₁ ha hb
    _ ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r * ip (L * k) q a b :=
      mul_le_mul_of_nonneg_right hBr (gn _ _ _ _ ha hb)
    _ ≤ (2 * (3 / 2 : ℝ) ^ q) ^ r * (hu L q ^ k * (a + b) ^ q) :=
      mul_le_mul_of_nonneg_left (en L k q a b hq₀ hq₁ ha hb) hR
    _ = _ := by ring

/-- The two final carry states contribute at most a fixed factor times their total mass. -/
theorem es (q a b : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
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
The discrete XOR layer for the Green 25 fractional-ip construction.

We model a number below `2^d` by its `d` Boolean bits.  If `c` is an XOR
difference and `x` is one endpoint, the digitwise sum of `x` and `x xor c`
has digits in `{0,1,2}`.  A digit is `1` exactly at a set bit of `c`; hence
different XOR differences give different ternary words.  This supplies the
cardinality bound needed by the union bound without counting endpoint pairs.
-/

namespace Green25Fractional

/-- A `d`-bit word, with the least significant coordinate indexed by `0`. -/
abbrev ii (d : ℕ) := Fin d → Bool

def ho (d : ℕ) : ii d := fun _ => false

/-- Regard a Boolean bit as a natural number. -/
def im (b : Bool) : ℕ := if b then 1 else 0

/-- Pointwise XOR of two finite words. -/
def ik {d : ℕ} (x c : ii d) : ii d :=
  fun i => xor (x i) (c i)

/-- The natural number represented by a finite binary word. -/
def gz {d : ℕ} (x : ii d) : ℕ :=
  ∑ i, im (x i) * 2 ^ (i : ℕ)

/-- The coordinatewise integer sum of `x` and `x xor c`, as digits in `Fin 3`. -/
def id {d : ℕ} (x c : ii d) : Fin d → Fin 3 :=
  fun i => ⟨im (x i) + im (ik x c i), by
    have hx : im (x i) ≤ 1 := by cases x i <;> simp [im]
    have hy : im (ik x c i) ≤ 1 := by
      cases ik x c i <;> simp [im]
    omega⟩

/-- Evaluation of a word with digits `0`, `1`, or `2` in base two. -/
def gx {d : ℕ} (z : Fin d → Fin 3) : ℕ :=
  ∑ i, (z i : ℕ) * 2 ^ (i : ℕ)

/-- XOR differences capable of producing the integer sum `s`. -/
def fb (d s : ℕ) :=
  {c : ii d // ∃ x : ii d, gz x + gz (ik x c) = s}

/-- Relevant differences for distinct endpoint pairs. -/
def cq (d s : ℕ) :=
  {c : ii d // c ≠ ho d ∧
    ∃ x : ii d, gz x + gz (ik x c) = s}

/-- Three-valued base-two representations of the integer `s`. -/
def du (d s : ℕ) :=
  {z : Fin d → Fin 3 // gx z = s}

noncomputable instance capableDifferenceFintype (d s : ℕ) :
    Fintype (fb d s) := by
  classical
  unfold fb
  infer_instance

noncomputable instance nonzeroCapableDifferenceFintype (d s : ℕ) :
    Fintype (cq d s) := by
  classical
  unfold cq
  infer_instance

noncomputable instance ternaryRepresentationFintype (d s : ℕ) :
    Fintype (du d s) := by
  classical
  unfold du
  infer_instance

/-- Digitwise addition evaluates to ordinary addition of the two binary words. -/
theorem ds {d : ℕ} (x c : ii d) :
    gx (id x c) =
      gz x + gz (ik x c) := by
  simp only [gx, id, gz]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.add_mul]

/-- The sum digit is `1` precisely at a set bit of the XOR difference. -/
theorem eo {d : ℕ} (x c : ii d) (i : Fin d) :
    (id x c i : ℕ) = 1 ↔ c i = true := by
  cases hx : x i <;> cases hc : c i <;>
    simp [id, ik, im, hx, hc]

/-- The digitwise sum remembers the XOR difference, even though it forgets
which endpoint supplied the `1` at a differing coordinate. -/
theorem dt {d : ℕ} {x y c e : ii d}
    (h : id x c = id y e) : c = e := by
  funext i
  have hi : (id x c i : ℕ) = (id y e i : ℕ) := by
    exact congrArg Fin.val (congrFun h i)
  have htrue : c i = true ↔ e i = true := by
    rw [← eo x c i, ← eo y e i, hi]
  cases hc : c i <;> cases he : e i <;> simp_all

/-- Choose one endpoint witnessing that a difference can produce `s`. -/
noncomputable def gb {d s : ℕ} (c : fb d s) : ii d :=
  Classical.choose c.property

/-- Send a capable XOR difference to its three-valued digit representation. -/
noncomputable def cz {d s : ℕ} (c : fb d s) :
    du d s :=
  ⟨id (gb c) c.1, by
    rw [ds]
    exact Classical.choose_spec c.property⟩

/-- Distinct XOR differences map to distinct three-valued representations. -/
theorem bk {d s : ℕ} :
    Function.Injective (cz :
      fb d s → du d s) := by
  intro c e h
  apply Subtype.ext
  exact dt (congrArg Subtype.val h)

/-- The number of relevant XOR differences is at most the number `h_d(s)` of
three-valued base-two representations.  This is the precise estimate used by
the probabilistic union bound. -/
theorem bd (d s : ℕ) :
    Nat.card (fb d s) ≤
      Nat.card (du d s) :=
  Nat.card_le_card_of_injective cz
    bk

def dh {d s : ℕ} (c : cq d s) :
    fb d s := ⟨c.1, c.2.2⟩

theorem bo {d s : ℕ} :
    Function.Injective (dh :
      cq d s → fb d s) := by
  intro c e h
  exact Subtype.ext (congrArg (fun z : fb d s => z.1) h)

theorem af (d s : ℕ) :
    Nat.card (cq d s) ≤
      Nat.card (du d s) :=
  (Nat.card_le_card_of_injective dh
    bo).trans
      (bd d s)

/-- Notation-level definition of the multiplicity `h_d(s)`. -/
noncomputable def er (d s : ℕ) : ℕ :=
  Nat.card (du d s)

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
the `ip` already used in the finite `B₈` certificate.
-/

namespace Green25Fractional

/-- Fractional sum over both final carries at every leaf. -/
noncomputable def gh : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, q, a, b => a ^ q + b ^ q
  | n + 1, q, a, b =>
      gh n q a (a + b) + gh n q (a + b) b

/-- At every depth, replacing the two final carry multiplicities by their sum
costs only the factor `2^(1-q)`. -/
theorem cv (n : ℕ) (q a b : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gh n q a b ≤ (2 : ℝ) ^ (1 - q) * ip n q a b := by
  induction n generalizing a b with
  | zero => simpa [gh, ip] using es q a b hq₀ hq₁ ha hb
  | succ n ih =>
      have h₀ := ih a (a + b) ha (add_nonneg ha hb)
      have h₁ := ih (a + b) b (add_nonneg ha hb) hb
      simp only [gh, ip]
      linarith

/-- Block iteration plus the terminal-carry factor.  This is the analytic
bound that will be applied to the representation-count histogram. -/
theorem cm (L k r : ℕ) (q a b : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gh (L * k + r) q a b ≤
      (2 : ℝ) ^ (1 - q) * hu L q ^ k *
        (2 * (3 / 2 : ℝ) ^ q) ^ r * (a + b) ^ q := by
  have ht := cv (L * k + r) q a b hq₀ hq₁ ha hb
  have hm := cj L k r q a b hq₀ hq₁ ha hb
  have hc : 0 ≤ (2 : ℝ) ^ (1 - q) := Real.rpow_nonneg (by norm_num) _
  calc
    gh (L * k + r) q a b
        ≤ (2 : ℝ) ^ (1 - q) * ip (L * k + r) q a b := ht
    _ ≤ (2 : ℝ) ^ (1 - q) *
          (hu L q ^ k * (2 * (3 / 2 : ℝ) ^ q) ^ r * (a + b) ^ q) :=
      mul_le_mul_of_nonneg_left hm hc
    _ = _ := by ring

/-- The concrete initial carry state for three-valued digits. -/
theorem cd (L k r : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    gh (L * k + r) q 1 0 ≤
      (2 : ℝ) ^ (1 - q) * hu L q ^ k *
        (2 * (3 / 2 : ℝ) ^ q) ^ r := by
  simpa using cm L k r q 1 0 hq₀ hq₁ (by norm_num) (by norm_num)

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

abbrev iq := ZMod 2
abbrev il (d : ℕ) := Fin d → iq
abbrev fy (d t : ℕ) := il d →ₗ[iq] il t

/-- The coordinate embedding of Boolean words into the vector space over `F₂`. -/
def gv {d : ℕ} (x : ii d) : il d :=
  fun i => if x i then 1 else 0

theorem dl {d : ℕ} :
    Function.Injective (gv : ii d → il d) := by
  intro x y h
  funext i
  have hi := congrFun h i
  cases hx : x i <;> cases hy : y i <;> simp_all [gv]

/-- Boolean XOR becomes vector addition over `F₂`. -/
theorem fn {d : ℕ} (x c : ii d) :
    gv (ik x c) = gv x + gv c := by
  ext i
  cases hx : x i <;> cases hc : c i <;>
    simp [gv, ik, hx, hc]
  decide

theorem fe (d : ℕ) :
    gv (ho d) = 0 := by
  ext i
  simp [gv, ho]

theorem ei {d : ℕ} {c : ii d}
    (hc : c ≠ ho d) : gv c ≠ 0 := by
  intro h
  apply hc
  apply dl
  simpa [fe] using h

/-- Evaluation of a linear coloring at a fixed difference, itself as a linear map. -/
def gc {d t : ℕ} (c : il d) :
    fy d t →ₗ[iq] il t where
  toFun H := H c
  map_add' H G := by ext; simp
  map_smul' a H := by ext; simp

/-- Evaluation at a nonzero input is onto: a rank-one map realizes any target. -/
theorem cn {d t : ℕ} {c : il d} (hc : c ≠ 0) :
    Function.Surjective (gc (t := t) c) := by
  have hex : ∃ i : Fin d, c i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hc
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  intro y
  refine ⟨(LinearMap.proj i).smulRight ((c i)⁻¹ • y), ?_⟩
  ext j
  simp [gc, LinearMap.smulRight_apply, hi]

/-- Linear-map colorings identify `x` and `x+c` exactly when they annihilate `c`. -/
theorem eu {d t : ℕ} (H : fy d t) (x c : il d) :
    H (x + c) = H x ↔ H c = 0 := by
  rw [H.map_add]
  simp

/-- Collision of two Boolean endpoints depends only on their XOR difference. -/
theorem fa {d t : ℕ} (H : fy d t)
    (x c : ii d) :
    H (gv (ik x c)) = H (gv x) ↔
      H (gv c) = 0 := by
  rw [fn]
  exact eu H _ _

/-- The finite set/type of colorings that annihilate one difference. -/
def ef (d t : ℕ) (c : il d) :=
  {H : fy d t // H c = 0}

noncomputable instance linearColoringFintype (d t : ℕ) :
    Fintype (fy d t) :=
  Fintype.ofInjective
    (fun H : fy d t => (H : il d → il t))
    LinearMap.coe_injective

noncomputable instance annihilatingColoringFintype (d t : ℕ) (c : il d) :
    Fintype (ef d t c) := by
  classical
  unfold ef
  infer_instance

noncomputable def eh {d t : ℕ} (c : il d) :
    ef d t c ≃ LinearMap.ker (gc (t := t) c) where
  toFun H := ⟨H.1, H.2⟩
  invFun H := ⟨H.1, H.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hh (t : ℕ) : Nat.card (il t) = 2 ^ t := by
  rw [Nat.card_eq_fintype_card]
  simp [il, iq]

/-- Exact collision count for every nonzero difference.  This is the finite
probability `Pr[Hc=0]=1/2^t`, stated without a measure or division. -/
theorem dv {d t : ℕ} {c : il d} (hc : c ≠ 0) :
    Nat.card (ef d t c) * 2 ^ t =
      Nat.card (fy d t) := by
  let E := gc (t := t) c
  have hsurj : Function.Surjective E := cn hc
  have hquot : Nat.card (fy d t ⧸ LinearMap.ker E) = Nat.card (il t) :=
    Nat.card_congr (E.quotKerEquivOfSurjective hsurj).toEquiv
  have hcard := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker E)
  calc
    Nat.card (ef d t c) * 2 ^ t =
        Nat.card (LinearMap.ker E) * Nat.card (il t) := by
      rw [Nat.card_congr (eh (t := t) c), hh]
    _ = Nat.card (LinearMap.ker E) *
        Nat.card (fy d t ⧸ LinearMap.ker E) := by rw [hquot]
    _ = Nat.card (fy d t) := hcard.symm

noncomputable def ev {d t : ℕ} (c : il d) :
    Finset (fy d t) := by
  classical
  exact Finset.univ.filter fun H => H c = 0

theorem cy {d t : ℕ} {c : il d} (hc : c ≠ 0) :
    (ev (t := t) c).card * 2 ^ t =
      Fintype.card (fy d t) := by
  have h := dv (t := t) hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  change Fintype.card {H : fy d t // H c = 0} * 2 ^ t =
    Fintype.card (fy d t) at h
  rw [Fintype.card_subtype (fun H : fy d t => H c = 0)] at h
  simpa [ev] using h

/-- Colorings for which some nonzero difference capable of the sum `s`
collapses to zero. -/
noncomputable def fr (d t s : ℕ) : Finset (fy d t) :=
  by
    classical
    exact Finset.univ.biUnion fun c : cq d s =>
      ev (t := t) (gv c.1)

/-- Integer-form union bound for one sum.  Combining this with
`af` gives the numerator
`h_d(s)` used in the fractional-ip estimate. -/
theorem dw (d t s : ℕ) :
    (fr d t s).card * 2 ^ t ≤
      er d s * Fintype.card (fy d t) := by
  classical
  calc
    (fr d t s).card * 2 ^ t ≤
        (∑ c : cq d s,
          (ev (t := t) (gv c.1)).card) * 2 ^ t :=
      Nat.mul_le_mul_right _ (by
        simpa [fr] using
          (Finset.card_biUnion_le (s := Finset.univ)
            (t := fun c : cq d s =>
              ev (t := t) (gv c.1))))
    _ = ∑ c : cq d s,
          (ev (t := t) (gv c.1)).card * 2 ^ t := by
      rw [Finset.sum_mul]
    _ = ∑ _c : cq d s,
          Fintype.card (fy d t) := by
      apply Finset.sum_congr rfl
      intro c _
      exact cy (ei c.2.1)
    _ = Fintype.card (cq d s) *
          Fintype.card (fy d t) := by simp
    _ ≤ er d s * Fintype.card (fy d t) := by
      apply Nat.mul_le_mul_right
      simpa [er, Nat.card_eq_fintype_card] using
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
theorem dm {A : Type*} [Fintype A] (p : A → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ a : A, if p a then 1 else 0 := by
  classical
  rw [Finset.card_eq_sum_ones]
  simp

/-- Swap the two ways of counting a finite incidence relation. -/
theorem bt {A S : Type*} [Fintype A] [Fintype S]
    (bad : A → S → Prop) [DecidableRel bad] :
    (∑ s : S, (Finset.univ.filter fun a : A => bad a s).card) =
      ∑ a : A, (Finset.univ.filter fun s : S => bad a s).card := by
  classical
  simp_rw [dm]
  rw [Finset.sum_comm]

/-- Strict finite averaging in natural-number form. -/
theorem aq
    {A S : Type*} [Fintype A] [Fintype S] [Nonempty A]
    (bad : A → S → Prop) [DecidableRel bad] (B : ℕ)
    (hbad : (∑ s : S, (Finset.univ.filter fun a : A => bad a s).card) <
      B * Fintype.card A) :
    ∃ a : A, (Finset.univ.filter fun s : S => bad a s).card < B := by
  classical
  by_contra h
  push_neg at h
  have hlower : B * Fintype.card A ≤
      ∑ a : A, (Finset.univ.filter fun s : S => bad a s).card := by
    calc
      B * Fintype.card A = ∑ _a : A, B := by simp [mul_comm]
      _ ≤ ∑ a : A, (Finset.univ.filter fun s : S => bad a s).card :=
        Finset.sum_le_sum fun a _ => h a
  rw [← bt bad] at hlower
  omega

/-- Candidate sums for `d` input bits include the zero coefficient above the
largest possible value; retaining it makes the range a power of two. -/
abbrev gs (d : ℕ) := Fin (2 ^ (d + 1))

/-- Number of candidate sums made bad by one linear coloring. -/
noncomputable def gy (d t : ℕ) (H : fy d t) : ℕ :=
  Nat.card {s : gs d // H ∈ fr d t s}

/-- Once an aggregate incidence estimate is supplied, a single coloring with
the desired number of bad sums exists. -/
theorem bn (d t B : ℕ)
    (hbad : (∑ s : gs d, (fr d t s).card) <
      B * Fintype.card (fy d t)) :
    ∃ H : fy d t, gy d t H < B := by
  classical
  let bad : fy d t → gs d → Prop :=
    fun H s => H ∈ fr d t s
  letI : DecidableRel bad := fun _ _ => Classical.propDecidable _
  have hcols :
      (∑ s : gs d,
        (Finset.univ.filter fun H : fy d t => bad H s).card) =
      ∑ s : gs d, (fr d t s).card := by
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    ext H
    simp [bad]
  obtain ⟨H, hH⟩ := aq bad B (by
    rw [hcols]
    exact hbad)
  refine ⟨H, ?_⟩
  rw [gy, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun s : gs d => H ∈ fr d t s)]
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
theorem fv (x q : ℝ) (hx : 0 ≤ x) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    min 1 x ≤ x ^ q := by
  by_cases hx₁ : x ≤ 1
  · rw [min_eq_right hx₁]
    exact Real.self_le_rpow_of_le_one hx hx₁ hq₁
  · rw [min_eq_left (le_of_not_ge hx₁)]
    exact Real.one_le_rpow (le_of_not_ge hx₁) hq₀

/-- Convert an integer union bound into the fractional probability estimate. -/
theorem dq (bad h total K : ℕ) (q : ℝ)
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
    (fv ((h : ℝ) / K) q (div_nonneg (by positivity) hKR.le) hq₀ hq₁)

/-- The exact finite-matrix bound in the paper:
`Pr[sum s is bad] ≤ (h_d(s)/2^t)^q`. -/
theorem ci (d t s : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ((fr d t s).card : ℝ) /
        Fintype.card (fy d t) ≤
      ((er d s : ℝ) / ((2 ^ t : ℕ) : ℝ)) ^ q := by
  apply dq _ _ _ (2 ^ t) q
  · exact Fintype.card_pos
  · positivity
  · exact Finset.card_le_card (Finset.subset_univ _)
  · exact dw d t s
  · exact hq₀
  · exact hq₁

end Green25Fractional

end

/- ## Part: `fractional_histogram` -/

section

/-
The exact carry automaton behind the representation histogram `h_d(s)`.

Digits and output bits are read from least significant to most significant.
For a prescribed binary output word, `ff` counts the ternary
words which produce that word and a prescribed final carry.  The four
recurrences below are the literal transition matrices

* `T₀(a,b) = (a,a+b)`,
* `T₁(a,b) = (a+b,b)`.

Thus this file turns the two-state tree in `fractional_carry.lean` into an
exact finite count, rather than merely an abstract recurrence.
-/

namespace Green25Fractional

/-- Output bit of adding a ternary digit and an incoming carry. -/
def hg (z : Fin 3) (c : Bool) : Bool :=
  decide (((z : ℕ) + im c) % 2 = 1)

/-- Outgoing carry of adding a ternary digit and an incoming carry. -/
def ib (z : Fin 3) (c : Bool) : Bool :=
  decide (2 ≤ (z : ℕ) + im c)

/-- Run the base-two carry automaton, least significant digit first. -/
def ig : {d : ℕ} → (Fin d → Fin 3) → Bool → ii d × Bool
  | 0, _, c => (Fin.elim0, c)
  | _ + 1, z, c =>
      let rest := ig (Fin.tail z) (ib (z 0) c)
      (Fin.cons (hg (z 0) c) rest.1, rest.2)

@[simp] theorem gp (z : Fin 0 → Fin 3) (c : Bool) :
    ig z c = (Fin.elim0, c) := rfl

@[simp] theorem go {d : ℕ} (z : Fin 3) (zs : Fin d → Fin 3) (c : Bool) :
    ig (Fin.cons z zs) c =
      let rest := ig zs (ib z c)
      (Fin.cons (hg z c) rest.1, rest.2) := by
  simp [ig]

theorem fk {d : ℕ} (z : Fin 3) (zs : Fin d → Fin 3) :
    gx (Fin.cons z zs) = (z : ℕ) + 2 * gx zs := by
  simp only [gx, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fm {d : ℕ} (z : Bool) (zs : ii d) :
    gz (Fin.cons z zs) = im z + 2 * gz zs := by
  simp only [gz, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fp (z : Fin 3) (c : Bool) :
    (z : ℕ) + im c = im (hg z c) + 2 * im (ib z c) := by
  cases c <;> fin_cases z <;> norm_num [hg, ib, im]

/-- Arithmetic correctness of the carry automaton. -/
theorem gd {d : ℕ} (z : Fin d → Fin 3) (c : Bool) :
    gx z + im c =
      gz (ig z c).1 + im (ig z c).2 * 2 ^ d := by
  induction d generalizing c with
  | zero =>
      simp [gx, gz, ig]
  | succ d ih =>
      refine Fin.consCases (n := d) ?_ z
      intro digit tail
      let next := ib digit c
      let rest := ig tail next
      have hs := fp digit c
      have hi := ih tail next
      simp only [go, fk, fm]
      change (digit : ℕ) + 2 * gx tail + im c =
        im (hg digit c) + 2 * gz rest.1 +
          im rest.2 * 2 ^ (d + 1)
      change gx tail + im next =
        gz rest.1 + im rest.2 * 2 ^ d at hi
      calc
        (digit : ℕ) + 2 * gx tail + im c =
            ((digit : ℕ) + im c) + 2 * gx tail := by ring
        _ = (im (hg digit c) + 2 * im next) +
            2 * gx tail := by
              rw [show (digit : ℕ) + im c =
                im (hg digit c) + 2 * im next by
                  simpa only [next] using hs]
        _ = im (hg digit c) +
            2 * (gx tail + im next) := by ring
        _ = im (hg digit c) +
            2 * (gz rest.1 + im rest.2 * 2 ^ d) := by rw [hi]
        _ = im (hg digit c) + 2 * gz rest.1 +
            im rest.2 * 2 ^ (d + 1) := by rw [pow_succ]; ring

/-- A finite binary word has value below the next power of two. -/
theorem dk {d : ℕ} (w : ii d) :
    gz w < 2 ^ d := by
  induction d with
  | zero => simp [gz]
  | succ d ih =>
      refine Fin.consCases (n := d) ?_ w
      intro bit tail
      rw [fm, pow_succ]
      have ht := ih tail
      have hb : im bit ≤ 1 := by cases bit <;> simp [im]
      omega

/-- Fixed-length binary evaluation is injective. -/
theorem dx (d : ℕ) :
    Function.Injective (gz : ii d → ℕ) := by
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
      rw [fm, fm] at h
      cases xb with
      | false =>
          cases yb with
          | false =>
              simp [im] at h ⊢
              apply ih
              omega
          | true =>
              simp [im] at h
              omega
      | true =>
          cases yb with
          | false =>
              simp [im] at h
              omega
          | true =>
              simp [im] at h ⊢
              apply ih
              omega

/-- Numeric value of a binary output word together with its final carry. -/
def ia {d : ℕ} (w : ii d) (c : Bool) : ℕ :=
  gz w + im c * 2 ^ d

theorem ek (d : ℕ) :
    Function.Injective (fun p : ii d × Bool => ia p.1 p.2) := by
  intro p r h
  rcases p with ⟨w, c⟩
  rcases r with ⟨v, e⟩
  cases c <;> cases e <;> simp [ia, im] at h ⊢
  · exact dx d h
  · have hw := dk w
    omega
  · have hv := dk v
    omega
  · exact dx d h

/-- Equality of represented integers is equivalent to equality of the unique
binary output word and final carry. -/
theorem bx {d : ℕ} (z : Fin d → Fin 3)
    (w : ii d) (c : Bool) :
    gx z = ia w c ↔ ig z false = (w, c) := by
  have hv := gd z false
  simp only [im] at hv
  constructor
  · intro h
    apply ek d
    change ia (ig z false).1 (ig z false).2 = ia w c
    rw [← h]
    simpa only [ia] using! hv.symm
  · intro h
    rw [h] at hv
    simpa only [ia] using! hv

/-- The encoded output lies in the full `(d+1)`-bit range. -/
def gi {d : ℕ} (p : ii d × Bool) : Fin (2 ^ (d + 1)) :=
  ⟨ia p.1 p.2, by
    have hw := dk p.1
    cases p.2 <;> simp [ia, im, pow_succ] <;> omega⟩

theorem db (d : ℕ) : Function.Injective (@gi d) := by
  intro p r h
  apply ek d
  exact congrArg Fin.val h

theorem da (d : ℕ) : Function.Bijective (@gi d) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · exact db d
  · simp [ii, pow_succ, Nat.mul_comm]

/-- Canonical reindexing equivalence between output/carry pairs and all
integers below `2^(d+1)`. -/
noncomputable def ft (d : ℕ) :
    (ii d × Bool) ≃ Fin (2 ^ (d + 1)) :=
  Equiv.ofBijective gi (da d)

@[simp] theorem ea {d : ℕ} (p : ii d × Bool) :
    ft d p = gi p := rfl

@[simp] theorem ep {α : Type*} {d : ℕ} (z : α) (zs : Fin d → α) :
    (Fin.consEquiv (fun _ : Fin (d + 1) => α)) (z, zs) = Fin.cons z zs := rfl

/-- Number of ternary words producing exactly `w` and the stated final carry. -/
def ff {d : ℕ} (inputCarry : Bool) (w : ii d)
    (finalCarry : Bool) : ℕ :=
  ∑ z : Fin d → Fin 3, if ig z inputCarry = (w, finalCarry) then 1 else 0

/-- At the integer encoded by `(w,c)`, the representation number `h_d(s)` is
exactly the corresponding carry-automaton fiber size. -/
theorem bu {d : ℕ} (w : ii d) (c : Bool) :
    er d (ia w c) = ff false w c := by
  classical
  unfold er du ff
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [bx]
  exact (Finset.sum_boole _ _).symm

theorem dn (inputCarry finalCarry : Bool) :
    ff inputCarry (ho 0) finalCarry =
      if inputCarry = finalCarry then 1 else 0 := by
  have hfun : Fin.elim0 = ho 0 := Subsingleton.elim _ _
  simp [ff, ig, hfun]

/-- For incoming carry zero and output bit zero, digits `0` and `2` give the
two possible next carries. -/
theorem bg {d : ℕ} (w : ii d)
    (finalCarry : Bool) :
    ff false (Fin.cons false w) finalCarry =
      ff false w finalCarry + ff true w finalCarry := by
  unfold ff
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ep, go]
  simp [Fin.sum_univ_succ, hg, ib, im]
  simp only [Prod.ext_iff]

/-- For incoming carry zero and output bit one, only digit `1` contributes. -/
theorem bl {d : ℕ} (w : ii d)
    (finalCarry : Bool) :
    ff false (Fin.cons true w) finalCarry =
      ff false w finalCarry := by
  unfold ff
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ep, go]
  simp [Fin.sum_univ_succ, hg, ib, im]
  simp only [Prod.ext_iff]

/-- For incoming carry one and output bit zero, only digit `1` contributes. -/
theorem bm {d : ℕ} (w : ii d)
    (finalCarry : Bool) :
    ff true (Fin.cons false w) finalCarry =
      ff true w finalCarry := by
  unfold ff
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ep, go]
  simp [Fin.sum_univ_succ, hg, ib, im]
  simp only [Prod.ext_iff]

/-- For incoming carry one and output bit one, digits `0` and `2` give the
two possible next carries. -/
theorem bq {d : ℕ} (w : ii d)
    (finalCarry : Bool) :
    ff true (Fin.cons true w) finalCarry =
      ff false w finalCarry + ff true w finalCarry := by
  unfold ff
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Fin 3))]
  rw [Fintype.sum_prod_type]
  simp only [ep, go]
  simp [Fin.sum_univ_succ, hg, ib, im,
    Nat.add_comm]
  simp only [Prod.ext_iff]

/-- Apply the carry matrices selected by a low-to-high output word. -/
def hz : {d : ℕ} → ii d → ℕ → ℕ → ℕ × ℕ
  | 0, _, a, b => (a, b)
  | _ + 1, w, a, b =>
      if w 0 then
        hz (Fin.tail w) (a + b) b
      else
        hz (Fin.tail w) a (a + b)

@[simp] theorem fs (w : ii 0) (a b : ℕ) :
    hz w a b = (a, b) := rfl

@[simp] theorem dz {d : ℕ} (w : ii d) (a b : ℕ) :
    hz (Fin.cons false w) a b = hz w a (a + b) := by
  simp [hz]

@[simp] theorem ej {d : ℕ} (w : ii d) (a b : ℕ) :
    hz (Fin.cons true w) a b = hz w (a + b) b := by
  simp [hz]

/-- Linear combination of the two rows of the carry-transition matrix. -/
def gr {d : ℕ} (w : ii d) (a b : ℕ) : ℕ × ℕ :=
  (a * ff false w false + b * ff true w false,
   a * ff false w true + b * ff true w true)

theorem ey (w : ii 0) (a b : ℕ) :
    gr w a b = (a, b) := by
  have hw : w = ho 0 := Subsingleton.elim _ _
  subst w
  simp [gr, dn]

theorem cw {d : ℕ} (w : ii d) (a b : ℕ) :
    gr (Fin.cons false w) a b = gr w a (a + b) := by
  apply Prod.ext <;>
    simp [gr, bg,
      bm] <;> ring

theorem di {d : ℕ} (w : ii d) (a b : ℕ) :
    gr (Fin.cons true w) a b = gr w (a + b) b := by
  apply Prod.ext <;>
    simp [gr, bl,
      bq] <;> ring

/-- Exact semantic interpretation of the carry state.  The entries obtained
by multiplying the two transition matrices are the actual fiber counts of
the ternary-digit automaton. -/
theorem ch {d : ℕ} (w : ii d) (a b : ℕ) :
    gr w a b = hz w a b := by
  induction d generalizing a b with
  | zero => exact ey w a b
  | succ d ih =>
      refine Fin.consCases (n := d) ?_ w
      intro bit tail
      cases bit with
      | false =>
          rw [cw, dz]
          exact ih tail a (a + b)
      | true =>
          rw [di, ej]
          exact ih tail (a + b) b

/-- Starting with carry zero, the two terminal multiplicities are precisely
the two components of the carry-tree state. -/
theorem bc {d : ℕ} (w : ii d) :
    (ff false w false, ff false w true) =
      hz w 1 0 := by
  simpa [gr] using ch w 1 0

theorem bp {d : ℕ} (w : ii d) :
    ff false w false = (hz w 1 0).1 :=
  congrArg Prod.fst (bc w)

theorem br {d : ℕ} (w : ii d) :
    ff false w true = (hz w 1 0).2 :=
  congrArg Prod.snd (bc w)

/-- Fractional ip obtained by summing the two terminal entries over all
binary output words. -/
noncomputable def fo (d : ℕ) (q : ℝ) (a b : ℕ) : ℝ :=
  Finset.univ.sum (fun w : ii d =>
    ((hz w a b).1 : ℝ) ^ q + ((hz w a b).2 : ℝ) ^ q)

/-- Summing the exact states over all output words gives the recursive
terminal ip from `fractional_carry.lean`. -/
theorem bh (d : ℕ) (q : ℝ) (a b : ℕ) :
    fo d q a b = gh d q a b := by
  induction d generalizing a b with
  | zero =>
      simp [fo, gh]
  | succ d ih =>
      unfold fo
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d + 1) => Bool))]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [ep, ej, dz]
      change fo d q (a + b) b + fo d q a (a + b) = _
      rw [ih (a + b) b, ih a (a + b)]
      simp only [gh, Nat.cast_add]
      ring

/-- The fractional ip of the actual automaton fiber sizes is exactly the
terminal carry-tree ip. -/
theorem ag (d : ℕ) (q : ℝ) :
    (∑ w : ii d,
        ((ff false w false : ℝ) ^ q +
          (ff false w true : ℝ) ^ q)) =
      gh d q 1 0 := by
  calc
    (∑ w : ii d,
        ((ff false w false : ℝ) ^ q +
          (ff false w true : ℝ) ^ q)) =
        fo d q 1 0 := by
      simp only [fo, bp,
        br]
    _ = gh d q 1 0 := by
      simpa using bh d q 1 0

/-- Exact identification of the complete representation histogram with the
two-state terminal ip.  The finite range is exhaustive because ternary
digits have maximum value `2 * (2^d - 1) < 2^(d+1)`. -/
theorem ae (d : ℕ) (q : ℝ) :
    (∑ s : Fin (2 ^ (d + 1)), (er d (s : ℕ) : ℝ) ^ q) =
      gh d q 1 0 := by
  calc
    (∑ s : Fin (2 ^ (d + 1)), (er d (s : ℕ) : ℝ) ^ q) =
        ∑ p : ii d × Bool,
          (er d ((ft d p : Fin (2 ^ (d + 1))) : ℕ) : ℝ) ^ q := by
      symm
      exact Equiv.sum_comp (ft d)
        (fun s : Fin (2 ^ (d + 1)) => (er d (s : ℕ) : ℝ) ^ q)
    _ = ∑ w : ii d,
        ((ff false w true : ℝ) ^ q +
          (ff false w false : ℝ) ^ q) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ea, gi,
        bu]
    _ = gh d q 1 0 := by
      simpa only [add_comm] using ag d q

end Green25Fractional

end

/- ## Part: `fractional_certificate` -/

section

/- The L=8, q=1/16 certificate. Every generated integer is checked by Lean.
No native_decide or external evaluator is trusted for the proof. -/

namespace Green25Fractional

/-- Terminal masses for all bit words; the list retains multiplicities. -/
def gq : ℕ → ℕ → ℕ → List ℕ
  | 0, a, b => [a + b]
  | n + 1, a, b => gq n a (a + b) ++ gq n (a + b) b

/-- The real ip agrees with the explicit finite list, at any common scale. -/
theorem dg (n : ℕ) (q s : ℝ) (a b : ℕ) :
    ip n q (s * a) (s * b) =
      ((gq n a b).map (fun k : ℕ => (s * (k : ℝ)) ^ q)).sum := by
  induction n generalizing a b with
  | zero => simp [ip, gq, mul_add]
  | succ n ih =>
    simpa [ip, gq, List.map_append, List.sum_append, Nat.cast_add, mul_add]
      using congrArg₂ (fun x y : ℝ => x + y) (ih a (a + b)) (ih (a + b) b)

/-- Upper bounds for 10^6*(n/2)^(1/16), for the 51 masses occurring at depth 8. -/
def ic : ℕ → ℕ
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
/-- Checking every leaf of the actual transition tree, not assuming a supplied histogram. -/
theorem hl : ∀ n ∈ gq 8 1 1,
    n * 1000000 ^ 16 ≤ 2 * ic n ^ 16 := by decide

set_option maxRecDepth 10000 in
theorem ie : ((gq 8 1 1).map ic).sum = 312445416 := by decide

/-- Lift a certified integer power inequality to a real 16th-root bound. -/
theorem fx (n r : ℕ)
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

theorem ge (l : List ℕ) :
    (l.map (fun n : ℕ => (n : ℝ) / 1000000)).sum = ((l.sum : ℕ) : ℝ) / 1000000 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    ring

/-- B_8(1/16) <= 312445416/10^6, with the finite computation checked by the kernel. -/
theorem cs :
    hu 8 (1 / 16) ≤ (312445416 : ℝ) / 1000000 := by
  have heq : hu 8 (1 / 16) =
      ((gq 8 1 1).map (fun n : ℕ => ((n : ℝ) / 2) ^ (1 / 16 : ℝ))).sum := by
    simpa [hu, div_eq_mul_inv, mul_comm] using
      dg 8 (1 / 16) (1 / 2) 1 1
  calc
    _ = _ := heq
    _ ≤ ((gq 8 1 1).map (fun n => (ic n : ℝ) / 1000000)).sum :=
      List.sum_le_sum (fun n hn => fx n (ic n) (hl n hn))
    _ = (312445416 : ℝ) / 1000000 := by
      simpa [List.map_map, ie] using! ge ((gq 8 1 1).map ic)

end Green25Fractional

end

/- ## Part: `fractional_decay` -/

section

/- The finite certificate implies actual geometric decay for alpha=23/40. -/

namespace Green25Fractional

-- The certificate needs the concrete integer 2^663 (200 decimal digits).

noncomputable def io : ℝ :=
  hu 8 (1 / 16) / (2 : ℝ) ^ (8 + 8 * (1 / 16) * (23 / 40) : ℝ)

theorem dp :
    ((2 : ℝ) ^ (8 + 8 * (1 / 16) * (23 / 40) : ℝ)) ^ (80 : ℕ) =
      (2 : ℝ) ^ (663 : ℕ) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem gk : 0 ≤ io := by
  unfold io
  exact div_nonneg (gn 8 (1 / 16) _ _ (by norm_num) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _)

/-- The quantitative margin claimed in the paper, now connected to the real B_8. -/
theorem ex : io ^ (80 : ℕ) < (999 : ℝ) / 1000 := by
  have hpow : hu 8 (1 / 16) ^ (80 : ℕ) ≤
      ((312445416 : ℝ) / 1000000) ^ (80 : ℕ) :=
    pow_le_pow_left₀ (gn 8 (1 / 16) _ _ (by norm_num) (by norm_num))
      cs 80
  unfold io
  rw [div_pow, dp]
  calc
    _ ≤ ((312445416 : ℝ) / 1000000) ^ (80 : ℕ) / (2 : ℝ) ^ (663 : ℕ) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ < (999 : ℝ) / 1000 := by
      rw [show (2 : ℝ) ^ (663 : ℕ) = ((2 : ℝ) ^ 221) ^ 3 from pow_mul 2 221 3]
      norm_num

theorem gj : io < 1 := by
  by_contra h
  have hpow : 1 ≤ io ^ (80 : ℕ) := one_le_pow₀ (le_of_not_gt h)
  linarith [ex]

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
integer sum and replace the histogram by its exact carry ip. -/
theorem az (d t : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (∑ s : gs d,
        ((fr d t s).card : ℝ) /
          Fintype.card (fy d t)) ≤
      gh d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) := by
  calc
    (∑ s : gs d,
        ((fr d t s).card : ℝ) /
          Fintype.card (fy d t)) ≤
        ∑ s : gs d,
          (((er d (s : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ)) ^ q) :=
      Finset.sum_le_sum fun s _ => ci d t s q hq₀ hq₁
    _ = (∑ s : gs d,
          (er d (s : ℕ) : ℝ) ^ q) /
        (((2 ^ t : ℕ) : ℝ) ^ q) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      simpa only [div_eq_mul_inv] using
        Real.div_rpow (show (0 : ℝ) ≤ er d (s : ℕ) by positivity)
          (show (0 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) by positivity) q
    _ = gh d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) := by
      rw [ae]

/-- Convert a strict real aggregate estimate back to the natural-number
incidence inequality required by finite averaging. -/
theorem ak (d t B : ℕ)
    (hbad : (∑ s : gs d,
        ((fr d t s).card : ℝ) /
          Fintype.card (fy d t)) < B) :
    ∃ H : fy d t, gy d t H < B := by
  have hcard : (0 : ℝ) < Fintype.card (fy d t) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (fy d t))
  have hratio :
      ((∑ s : gs d, (fr d t s).card : ℕ) : ℝ) /
          Fintype.card (fy d t) < B := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact hbad
  have hreal :
      ((∑ s : gs d, (fr d t s).card : ℕ) : ℝ) <
        (B * Fintype.card (fy d t) : ℕ) := by
    rw [Nat.cast_mul]
    exact (div_lt_iff₀ hcard).mp hratio
  have hnat :
      (∑ s : gs d, (fr d t s).card) <
        B * Fintype.card (fy d t) := by
    exact_mod_cast hreal
  exact bn d t B hnat

/-- A strict terminal-ip bound is sufficient for a concrete coloring. -/
theorem ai (d t B : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hterminal : gh d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) < B) :
    ∃ H : fy d t, gy d t H < B := by
  apply ak d t B
  exact (az d t q hq₀ hq₁).trans_lt hterminal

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

theorem et {d : ℕ} (x y : ii d) :
    ik x (ik x y) = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [ik, hx, hy]

theorem ez {d : ℕ} (x : ii d) :
    ik x (ho d) = x := by
  funext i
  cases hx : x i <;> simp [ik, ho, hx]

theorem ee {d : ℕ} {x y : ii d} (hxy : x ≠ y) :
    ik x y ≠ ho d := by
  intro hzero
  apply hxy
  calc
    x = ik x (ho d) := (ez x).symm
    _ = ik x (ik x y) := by rw [hzero]
    _ = y := et x y

/-- A sum is realized by two distinct words of the same linear color. -/
def gt {d t : ℕ} (H : fy d t) (s : ℕ) : Prop :=
  ∃ x y : ii d, x ≠ y ∧
    H (gv x) = H (gv y) ∧
      gz x + gz y = s

/-- Every actual same-color restricted sum belongs to the union-bound bad
set.  The witness difference is the XOR of the two endpoints. -/
theorem cl {d t s : ℕ} {H : fy d t}
    (hs : gt H s) : H ∈ fr d t s := by
  rcases hs with ⟨x, y, hxy, hcolor, hsum⟩
  let c : ii d := ik x y
  have hcne : c ≠ ho d := ee hxy
  have hvalue : gz x + gz (ik x c) = s := by
    simpa only [c, et] using hsum
  let nc : cq d s := ⟨c, hcne, ⟨x, hvalue⟩⟩
  have hann : H (gv c) = 0 := by
    apply (fa H x c).mp
    simpa only [c, et] using hcolor.symm
  simp only [fr, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨nc, ?_⟩
  simpa [ev] using hann

/-- Candidate sums actually realized by a distinct same-color pair. -/
noncomputable def ew (d t : ℕ) (H : fy d t) :
    Finset (gs d) := by
  classical
  exact Finset.univ.filter fun s => gt H (s : ℕ)

/-- Candidate sums selected by the union-bound event for one coloring. -/
noncomputable def gu (d t : ℕ) (H : fy d t) :
    Finset (gs d) := by
  classical
  exact Finset.univ.filter fun s => H ∈ fr d t s

theorem ca {d t : ℕ} (H : fy d t) :
    ew d t H ⊆ gu d t H := by
  classical
  intro s hs
  simp only [ew, gu, Finset.mem_filter, Finset.mem_univ,
    true_and] at hs ⊢
  exact cl hs

/-- The probabilistic count bounds the actual restricted-sum union. -/
theorem aw {d t : ℕ} (H : fy d t) :
    (ew d t H).card ≤ gy d t H := by
  classical
  rw [gy, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun s : gs d => H ∈ fr d t s)]
  change (ew d t H).card ≤ (gu d t H).card
  exact Finset.card_le_card (ca H)

/-- A coloring produced by the aggregate estimate has fewer than `B`
actual same-color restricted sums. -/
theorem ar (d t B : ℕ) (q : ℝ)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hterminal : gh d q 1 0 / (((2 ^ t : ℕ) : ℝ) ^ q) < B) :
    ∃ H : fy d t, (ew d t H).card < B := by
  obtain ⟨H, hH⟩ :=
    ai d t B q hq₀ hq₁ hterminal
  exact ⟨H, (aw H).trans_lt hH⟩

end Green25Fractional

end

/- ## Part: `fractional_asymptotic` -/

section

/-
Extract a concrete sufficiently-large threshold from the certified decay.
-/

namespace Green25Fractional

/-- A reusable power-only form of the explicit decay estimate. -/
theorem fq {n : ℕ} (hn : 320000 ≤ n) :
    io ^ n < 1 / 32 := by
  have hpow : (io ^ (80 : ℕ)) ^ (4000 : ℕ) <
      ((999 : ℝ) / 1000) ^ (4000 : ℕ) :=
    pow_lt_pow_left₀ ex (pow_nonneg gk 80) (by norm_num)
  rw [← pow_mul] at hpow
  have hrat : ((999 : ℝ) / 1000) ^ (4000 : ℕ) < 1 / 32 := by
    calc
      ((999 : ℝ) / 1000) ^ (4000 : ℕ) = (((999 : ℝ) / 1000) ^ 200) ^ 20 := pow_mul _ 200 20
      _ < ((819 : ℝ) / 1000) ^ 20 :=
        pow_lt_pow_left₀ (by norm_num) (by positivity) (by norm_num)
      _ < 1 / 32 := by norm_num
  have hsmall : io ^ (320000 : ℕ) < 1 / 32 := by
    have hex : 80 * 4000 = 320000 := by norm_num
    rw [hex] at hpow
    exact hpow.trans hrat
  have hmono : io ^ n ≤ io ^ (320000 : ℕ) :=
    pow_le_pow_of_le_one gk gj.le hn
  exact hmono.trans_lt hsmall

/-- Four certified contraction batches provide enough room for all rounding
and incomplete-block constants in the all-dimension reduction. -/
theorem eb {n : ℕ} (hn : 1280000 ≤ n) :
    io ^ n < 1 / 1048576 := by
  have hbase := fq (n := 320000) (by norm_num)
  have hfour : (io ^ (320000 : ℕ)) ^ (4 : ℕ) <
      ((1 / 32 : ℝ) ^ (4 : ℕ)) :=
    pow_lt_pow_left₀ hbase (pow_nonneg gk 320000) (by norm_num)
  rw [← pow_mul] at hfour
  have hfixed : io ^ (1280000 : ℕ) < 1 / 1048576 := by
    norm_num at hfour ⊢
    exact hfour
  have hmono : io ^ n ≤ io ^ (1280000 : ℕ) :=
    pow_le_pow_of_le_one gk gj.le hn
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
theorem ce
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
def fc {d : ℕ} {K : Type*} (g : ii d → K) (s : ℕ) : Prop :=
  ∃ x y : ii d, x ≠ y ∧ g x = g y ∧
    gz x + gz y = s

/-- The actual restricted-sum union for an arbitrary coloring of the binary
cube. -/
noncomputable def dc {K : Type*}
    (d : ℕ) (g : ii d → K) : Finset (gs d) := by
  classical
  exact Finset.univ.filter fun s => fc g (s : ℕ)

/-- Refining color classes cannot create a new monochromatic restricted sum. -/
theorem al {d t : ℕ} {K : Type*}
    (H : fy d t) (g : ii d → K)
    (hrefines : ∀ ⦃x y : ii d⦄, g x = g y →
      H (gv x) = H (gv y)) :
    dc d g ⊆ ew d t H := by
  classical
  intro s hs
  simp only [dc, ew, Finset.mem_filter,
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
def fz {d : ℕ} (w : ii d) : Fin (2 ^ d) :=
  ⟨gz w, dk w⟩

theorem cr (d : ℕ) :
    Function.Bijective (@fz d) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro x y h
    exact dx d (congrArg Fin.val h)
  · simp [ii]

/-- Canonical equivalence between `d`-bit words and integers below `2^d`. -/
noncomputable def fl (d : ℕ) : ii d ≃ Fin (2 ^ d) :=
  Equiv.ofBijective fz (cr d)

@[simp] theorem dj {d : ℕ} (w : ii d) :
    fl d w = fz w := rfl

/-- A restricted monochromatic sum after indexing `Fin N` as the interval
`{1, ..., N}`. -/
def cx {N : ℕ} {K : Type*}
    (g : Fin N → K) (s : ℕ) : Prop :=
  ∃ x y : Fin N, x ≠ y ∧ g x = g y ∧
    (x : ℕ) + 1 + ((y : ℕ) + 1) = s

/-- All restricted monochromatic sums of an interval coloring. -/
noncomputable def cb {K : Type*}
    (N : ℕ) (g : Fin N → K) : Finset (Fin (2 * N + 2)) := by
  classical
  exact Finset.univ.filter fun s => cx g (s : ℕ)

/-- Adding one to each endpoint shifts a binary-cube sum by exactly two. -/
def gf (d : ℕ) (s : gs d) : Fin (2 * 2 ^ d + 2) :=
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
    (g : ii d → Fin k) :
    cb (2 ^ d)
        (fun i => g ((fl d).symm i)) ⊆
      (dc d g).image (gf d) := by
  classical
  intro s hs
  simp only [cb, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs
  rcases hs with ⟨x, y, hxy, hcolor, hsum⟩
  let wx : ii d := (fl d).symm x
  let wy : ii d := (fl d).symm y
  have hxval : gz wx = (x : ℕ) := by
    have h := congrArg Fin.val ((fl d).apply_symm_apply x)
    simpa only [dj, fz] using h
  have hyval : gz wy = (y : ℕ) := by
    have h := congrArg Fin.val ((fl d).apply_symm_apply y)
    simpa only [dj, fz] using h
  have hword : wx ≠ wy := by
    intro h
    apply hxy
    exact (fl d).symm.injective h
  let old : gs d :=
    ⟨gz wx + gz wy, by
      have hx := dk wx
      have hy := dk wy
      rw [pow_succ]
      omega⟩
  have hold : old ∈ dc d g := by
    simp only [dc, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨wx, wy, hword, ?_, rfl⟩
    simpa only [wx, wy] using hcolor
  refine Finset.mem_image.mpr ⟨old, hold, ?_⟩
  apply Fin.ext
  simp only [gf, old]
  omega

end Green25Fractional

end

/- ## Part: `fractional_finpartition` -/

section

/- Package a surjective interval coloring as a `Finpartition`. -/

namespace Green25Fractional

open Finset

/-- The interval point corresponding to an index in `Fin N`. -/
def ij {N : ℕ} (x : Fin N) : ℕ := (x : ℕ) + 1

theorem fg {N : ℕ} :
    Function.Injective (@ij N) := by
  intro x y h
  apply Fin.ext
  simp only [ij] at h
  omega

theorem fu {N : ℕ} (x : Fin N) :
    ij x ∈ Icc 1 N := by
  simp only [mem_Icc, ij]
  omega

theorem co {N a : ℕ} (ha : a ∈ Icc 1 N) :
    ∃ x : Fin N, ij x = a := by
  simp only [mem_Icc] at ha
  let x : Fin N := ⟨a - 1, by omega⟩
  exact ⟨x, by simp only [ij, x]; omega⟩

/-- One color class, represented as a finset in `{1, ..., N}`. -/
noncomputable def gl {N k : ℕ} (g : Fin N → Fin k) (c : Fin k) :
    Finset ℕ := by
  classical
  exact (Finset.univ.filter fun x => g x = c).image ij

theorem fi {N k : ℕ} (g : Fin N → Fin k) (c : Fin k) (a : ℕ) :
    a ∈ gl g c ↔
      ∃ x : Fin N, g x = c ∧ ij x = a := by
  classical
  simp [gl]

theorem ct {N k : ℕ} (g : Fin N → Fin k) (c : Fin k) :
    gl g c ⊆ Icc 1 N := by
  intro a ha
  obtain ⟨x, -, rfl⟩ := (fi g c a).mp ha
  exact fu x

theorem dr {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) (c : Fin k) :
    (gl g c).Nonempty := by
  obtain ⟨x, hx⟩ := hsurj c
  exact ⟨ij x, (fi g c _).mpr ⟨x, hx, rfl⟩⟩

theorem df {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) :
    Function.Injective (gl g) := by
  intro c d hcd
  obtain ⟨x, hx⟩ := hsurj c
  have hmemc : ij x ∈ gl g c :=
    (fi g c _).mpr ⟨x, hx, rfl⟩
  have hmemd : ij x ∈ gl g d := by
    rw [← hcd]
    exact hmemc
  obtain ⟨y, hy, hyx⟩ := (fi g d _).mp hmemd
  have heq : y = x := fg hyx
  calc
    c = g x := hx.symm
    _ = g y := congrArg g heq.symm
    _ = d := hy

/-- The partition into the nonempty fibers of a surjective coloring. -/
noncomputable def em {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) : Finpartition (Icc 1 N) := by
  classical
  let parts : Finset (Finset ℕ) := Finset.univ.image (gl g)
  apply Finpartition.ofExistsUnique parts
  · intro p hp
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
    exact ct g c
  · intro a ha
    obtain ⟨x, hx⟩ := co ha
    refine ⟨gl g (g x), ?_, ?_⟩
    · exact ⟨Finset.mem_image.mpr ⟨g x, Finset.mem_univ _, rfl⟩,
        (fi g (g x) _).mpr ⟨x, rfl, hx⟩⟩
    · intro t ht
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ht.1
      obtain ⟨y, hy, hya⟩ := (fi g c a).mp ht.2
      have hyx : y = x := fg (hya.trans hx.symm)
      have hc : c = g x := hy.symm.trans (congrArg g hyx)
      exact congrArg (gl g) hc
  · intro hempty
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hempty
    have hcne := dr g hsurj c
    rw [hc] at hcne
    exact Finset.not_nonempty_empty hcne

@[simp] theorem ck {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) :
    (em g hsurj).parts =
      Finset.univ.image (gl g) := rfl

theorem bs {N k : ℕ} (g : Fin N → Fin k)
    (hsurj : Function.Surjective g) :
    (em g hsurj).parts.card = k := by
  rw [ck,
    Finset.card_image_of_injective _ (df g hsurj),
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
noncomputable def de {N k : ℕ} (g : Fin N → Fin k) :
    Finset ℕ := by
  classical
  exact (cb N g).image Fin.val

theorem cf {N k : ℕ} (g : Fin N → Fin k) :
    (de g).card =
      (cb N g).card := by
  classical
  exact Finset.card_image_of_injective _ Fin.val_injective

/-- Every restricted sum in a color-class part is one of the collision sums
counted by the interval model. -/
theorem aa
    {N k : ℕ} (g : Fin N → Fin k) (hsurj : Function.Surjective g) :
    (em g hsurj).parts.biUnion Finset.restrictedSumset ⊆
      de g := by
  classical
  intro s hs
  rw [Finset.mem_biUnion] at hs
  obtain ⟨A, hAP, hsA⟩ := hs
  rw [ck] at hAP
  obtain ⟨c, -, hcA⟩ := Finset.mem_image.mp hAP
  subst A
  rw [Finset.restrictedSumset, Finset.mem_image] at hsA
  obtain ⟨p, hp, hpsum⟩ := hsA
  have hp' := Finset.mem_offDiag.mp hp
  obtain ⟨x, hxc, hxval⟩ :=
    (fi g c p.1).mp hp'.1
  obtain ⟨y, hyc, hyval⟩ :=
    (fi g c p.2).mp hp'.2.1
  have hxy : x ≠ y := by
    intro h
    apply hp'.2.2
    calc
      p.1 = ij x := hxval.symm
      _ = ij y := congrArg ij h
      _ = p.2 := hyval
  have hcolor : g x = g y := hxc.trans hyc.symm
  have hsum : (x : ℕ) + 1 + ((y : ℕ) + 1) = s := by
    simpa only [ij] using
      (congrArg₂ (· + ·) hxval hyval).trans hpsum
  have hsBound : s < 2 * N + 2 := by
    have hxN := x.isLt
    have hyN := y.isLt
    omega
  let sf : Fin (2 * N + 2) := ⟨s, hsBound⟩
  have hsf : sf ∈ cb N g := by
    simp only [cb, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨x, y, hxy, hcolor, hsum⟩
  exact Finset.mem_image.mpr ⟨sf, hsf, rfl⟩

/-- The FC restricted-sum union is bounded by the collision finset used in
the probabilistic construction. -/
theorem ba {N k : ℕ}
    (g : Fin N → Fin k) (hsurj : Function.Surjective g) :
    ((em g hsurj).parts.biUnion
      Finset.restrictedSumset).card ≤
      (cb N g).card := by
  calc
    ((em g hsurj).parts.biUnion
      Finset.restrictedSumset).card ≤ (de g).card :=
        Finset.card_le_card
          (aa g hsurj)
    _ = (cb N g).card := cf g

end Green25Fractional

end

/- ## Part: `fractional_restrict` -/

section

/- Restrict an interval coloring and then split its fibers to recover an
exact prescribed number of nonempty colors. -/

namespace Green25Fractional

/-- Restriction from an interval of length `M` to its first `N` points. -/
def ec {N M k : ℕ} (hNM : N ≤ M)
    (g : Fin M → Fin k) : Fin N → Fin k :=
  fun x => g (Fin.castLE hNM x)

/-- Splitting color classes cannot create interval collision sums. -/
theorem ad
    {N k ell : ℕ} (old : Fin N → Fin k) (new : Fin N → Fin ell)
    (hrefines : ∀ ⦃x y : Fin N⦄, new x = new y → old x = old y) :
    cb N new ⊆
      cb N old := by
  classical
  intro s hs
  simp only [cb, Finset.mem_filter,
    Finset.mem_univ, true_and] at hs ⊢
  rcases hs with ⟨x, y, hxy, hcolor, hsum⟩
  exact ⟨x, y, hxy, hrefines hcolor, hsum⟩

/-- Restricting to the first `N` points cannot create a new numerical sum. -/
theorem au
    {N M k : ℕ} (hNM : N ≤ M) (g : Fin M → Fin k) :
    de (ec hNM g) ⊆
      de g := by
  classical
  intro s hs
  rw [de, Finset.mem_image] at hs ⊢
  obtain ⟨sf, hsf, hsval⟩ := hs
  simp only [cb, Finset.mem_filter,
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
    simpa only [ec, x', y'] using hcolor
  have hsum' : (x' : ℕ) + 1 + ((y' : ℕ) + 1) = s := by
    have hsfeq : (sf : ℕ) = s := hsval
    simpa only [x', y', Fin.castLE] using hsum.trans hsfeq
  have hsBound : s < 2 * M + 2 := by
    have hxM := x'.isLt
    have hyM := y'.isLt
    omega
  let sf' : Fin (2 * M + 2) := ⟨s, hsBound⟩
  refine ⟨sf', ?_, rfl⟩
  simp only [cb, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨x', y', hxy', hcolor', hsum'⟩

/-- Generic all-interval reduction.  If the old coloring has `k` available
colors, then on any prefix of length `N` one may use exactly `ell` nonempty
colors whenever `k ≤ ell ≤ N`, while keeping no more collision sums than the
old coloring. -/
theorem bf
    {N M k ell : ℕ} (hNM : N ≤ M) (g : Fin M → Fin k)
    (hkell : k ≤ ell) (hellN : ell ≤ N) :
    ∃ new : Fin N → Fin ell, Function.Surjective new ∧
      (cb N new).card ≤
        (cb M g).card := by
  let old : Fin N → Fin k := ec hNM g
  have hused : Nat.card (Set.range old) ≤ ell := by
    calc
      Nat.card (Set.range old) ≤ Nat.card (Fin k) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = k := by simp
      _ ≤ ell := hkell
  have hdomain : ell ≤ Nat.card (Fin N) := by simpa using hellN
  obtain ⟨new, hsurj, hrefines⟩ :=
    ce old ell hused hdomain
  refine ⟨new, hsurj, ?_⟩
  calc
    (cb N new).card =
        (de new).card :=
      (cf new).symm
    _ ≤ (de old).card :=
      Finset.card_le_card (by
        intro s hs
        rw [de, Finset.mem_image] at hs ⊢
        obtain ⟨sf, hsf, rfl⟩ := hs
        exact ⟨sf,
          ad old new hrefines hsf,
          rfl⟩)
    _ ≤ (de g).card :=
      Finset.card_le_card (au hNM g)
    _ = (cb M g).card :=
      cf g

end Green25Fractional

end

/- ## Part: `fractional_general` -/

section

/- The combinatorial all-dimension pipeline.  Only one explicit scalar
inequality remains to instantiate it for a chosen interval size. -/

namespace Green25Fractional

/-- A conservative output-bit count for restricting a `2^d` coloring to an
arbitrary interval whose size is larger than `2^(d-1)`. -/
def gg (d : ℕ) : ℕ := 23 * (d - 1) / 40

theorem ed (d : ℕ) :
    40 * gg d ≤ 23 * (d - 1) ∧
      23 * (d - 1) < 40 * (gg d + 1) := by
  constructor
  · simpa only [gg, Nat.mul_comm] using
      Nat.div_mul_le_self (23 * (d - 1)) 40
  · simpa only [gg] using
      Nat.lt_mul_div_succ (23 * (d - 1)) (by norm_num : 0 < 40)

theorem fj (d : ℕ) : gg d ≤ d := by
  unfold gg
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 40)]
  omega

/-- Arbitrary numbers of complete 8-bit blocks and remainder bits. -/
theorem ah
    (ell r t B : ℕ)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hu 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ H : fy (8 * ell + r) t,
      (ew (8 * ell + r) t H).card < B := by
  apply ar
    (8 * ell + r) t B (1 / 16) (by norm_num) (by norm_num)
  have hb := cd 8 ell r (1 / 16 : ℝ)
    (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 16 = 15 / 16 by norm_num] at hb
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_lt hscalar

/-- Under the same scalar estimate, all `2^t` colors can be made nonempty on
the binary cube, without increasing the collision set. -/
theorem ax
    (ell r t B : ℕ) (ht : t ≤ 8 * ell + r)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hu 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ g : ii (8 * ell + r) → Fin (2 ^ t),
      Function.Surjective g ∧
      (dc (8 * ell + r) g).card < B := by
  obtain ⟨H, hH⟩ :=
    ah ell r t B hscalar
  let f : ii (8 * ell + r) → il t :=
    fun x => H (gv x)
  have hused : Nat.card (Set.range f) ≤ 2 ^ t := by
    calc
      Nat.card (Set.range f) ≤ Nat.card (il t) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ t := hh t
  have hdomain : Nat.card (ii (8 * ell + r)) = 2 ^ (8 * ell + r) := by
    rw [Nat.card_eq_fintype_card]
    simp [ii]
  have hk : 2 ^ t ≤ Nat.card (ii (8 * ell + r)) := by
    rw [hdomain]
    exact Nat.pow_le_pow_right (by norm_num) ht
  obtain ⟨g, hsurj, hrefines⟩ :=
    ce f (2 ^ t) hused hk
  refine ⟨g, hsurj, ?_⟩
  exact (Finset.card_le_card
    (al H g hrefines)).trans_lt hH

/-- Interval form of the arbitrary-dimension exact coloring. -/
theorem ab
    (ell r t B : ℕ) (ht : t ≤ 8 * ell + r)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hu 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ g : Fin (2 ^ (8 * ell + r)) → Fin (2 ^ t),
      Function.Surjective g ∧
      (cb (2 ^ (8 * ell + r)) g).card < B := by
  obtain ⟨g, hsurj, hsum⟩ :=
    ax ell r t B ht hscalar
  let e := fl (8 * ell + r)
  let g' : Fin (2 ^ (8 * ell + r)) → Fin (2 ^ t) :=
    fun i => g (e.symm i)
  have hsurj' : Function.Surjective g' := by
    intro c
    obtain ⟨w, hw⟩ := hsurj c
    exact ⟨e w, by simpa only [g', e, Equiv.symm_apply_apply] using hw⟩
  refine ⟨g', hsurj', ?_⟩
  calc
    (cb (2 ^ (8 * ell + r)) g').card ≤
        ((dc (8 * ell + r) g).image
          (gf (8 * ell + r))).card :=
      Finset.card_le_card (by
        simpa only [g', e] using
          aj g)
    _ ≤ (dc (8 * ell + r) g).card := Finset.card_image_le
    _ < B := hsum

/-- Once the analytic estimate is known on a containing binary interval, the
already-proved restriction/refinement layer gives exactly `K` nonempty colors
on the desired prefix. -/
theorem ay
    (ell r t B N K : ℕ)
    (ht : t ≤ 8 * ell + r)
    (hN : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ t ≤ K) (hKN : K ≤ N)
    (hscalar :
      ((2 : ℝ) ^ (15 / 16 : ℝ) * hu 8 (1 / 16) ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) < B) :
    ∃ g : Fin N → Fin K, Function.Surjective g ∧
      (cb N g).card < B := by
  obtain ⟨old, -, hold⟩ :=
    ab ell r t B ht hscalar
  obtain ⟨new, hsurj, hle⟩ :=
    bf hN old hcolors hKN
  exact ⟨new, hsurj, hle.trans_lt hold⟩

end Green25Fractional

end

/- ## Part: `fractional_allN_scalar` -/

section

/- Explicit control of the scalar estimate for arbitrary binary dimensions. -/

namespace Green25Fractional

/-- The floor in `gg` costs less than one output bit.  After
clearing denominators, this is exactly the exponent comparison needed below. -/
theorem cu (ell r : ℕ) :
    5304 * ell ≤
      40 * gg (8 * ell + r) + 640 * ((8 * ell + r) + 1) := by
  have hround := (ed (8 * ell + r)).2
  generalize gg (8 * ell + r) = t at hround ⊢
  omega

/-- Real-exponent form of `cu`. -/
theorem cp (ell r : ℕ) :
    (663 / 80 : ℝ) * (ell : ℝ) ≤
      (gg (8 * ell + r) : ℝ) * (1 / 16 : ℝ) +
        (((8 * ell + r) + 1 : ℕ) : ℝ) := by
  have h := cu ell r
  have hcast : ((5304 * ell : ℕ) : ℝ) ≤
      ((40 * gg (8 * ell + r) +
        640 * ((8 * ell + r) + 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  norm_num at hcast ⊢
  linarith

/-- The large power inside the 8-bit block coefficient is cancelled by the
chosen number of colors, up to one harmless input bit. -/
theorem dy (ell r : ℕ) :
    (((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
        (((2 ^ gg (8 * ell + r) : ℕ) : ℝ) ^ (1 / 16 : ℝ)) ≤
      ((2 ^ ((8 * ell + r) + 1) : ℕ) : ℝ) := by
  let t := gg (8 * ell + r)
  let d := 8 * ell + r
  have hexp : (663 / 80 : ℝ) * (ell : ℝ) ≤
      (((d + 1 : ℕ) : ℝ)) + (t : ℝ) * (1 / 16 : ℝ) := by
    simpa only [t, d, add_comm] using cp ell r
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
  rw [show gg (8 * ell + r) = t by rfl,
    show 8 * ell + r = d by rfl, hnum, hden, hrhs]
  rw [div_le_iff₀ hdenpos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact hmono

/-- At most seven remainder bits contribute less than `2^12`. -/
theorem eq (r : ℕ) (hr : r < 8) :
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
theorem bz {ell r : ℕ}
    (hell : 1280000 ≤ ell) (hr : r < 8) :
    ((2 : ℝ) ^ (15 / 16 : ℝ) * hu 8 (1 / 16) ^ ell *
        (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
        (((2 ^ gg (8 * ell + r) : ℕ) : ℝ) ^ (1 / 16 : ℝ)) <
      (2 ^ ((8 * ell + r) - 6) : ℕ) := by
  let d := 8 * ell + r
  let t := gg d
  have hd6 : 6 ≤ d := by simp only [d]; omega
  have hlead : (2 : ℝ) ^ (15 / 16 : ℝ) < 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (15 / 16 : ℝ) < 1)
  have hdecay : io ^ ell < 1 / 1048576 := eb hell
  have hrem : (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r < 4096 :=
    eq r hr
  have hscale : (((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
        (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) ≤
      ((2 ^ (d + 1) : ℕ) : ℝ) := by
    simpa only [t, d] using dy ell r
  have hexp :
      (8 + 8 * (1 / 16 : ℝ) * (23 / 40 : ℝ)) = 663 / 80 := by norm_num
  have hbase :
      hu 8 (1 / 16) = io * (2 : ℝ) ^ (663 / 80 : ℝ) := by
    unfold io
    rw [hexp]
    field_simp
  have hdenpos : 0 < (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hreassoc :
      ((2 : ℝ) ^ (15 / 16 : ℝ) *
          (io ^ ell * (((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell)) *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r) /
          (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ)) =
        (2 : ℝ) ^ (15 / 16 : ℝ) * io ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r *
          ((((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
            (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ))) := by
    field_simp
  have hdecayNonneg : 0 ≤ io ^ ell := pow_nonneg gk ell
  have hprele :
      (2 : ℝ) ^ (15 / 16 : ℝ) * io ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r *
          ((((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
            (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ))) ≤
        2 * io ^ ell * 4096 * ((2 ^ (d + 1) : ℕ) : ℝ) := by
    gcongr
  have hbound :
      (2 : ℝ) ^ (15 / 16 : ℝ) * io ^ ell *
          (2 * (3 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ r *
          ((((2 : ℝ) ^ (663 / 80 : ℝ)) ^ ell) /
            (((2 ^ t : ℕ) : ℝ) ^ (1 / 16 : ℝ))) <
        2 * (1 / 1048576 : ℝ) * 4096 * ((2 ^ (d + 1) : ℕ) : ℝ) := by
    calc
      _ ≤ 2 * io ^ ell * 4096 * ((2 ^ (d + 1) : ℕ) : ℝ) := hprele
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
  rw [show 8 * ell + r = d by rfl, show gg d = t by rfl,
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
theorem bw {d : ℕ} (hd : 6 ≤ d) :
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
theorem bi
    {ell r N K : ℕ} (hell : 1280000 ≤ ell) (hr : r < 8)
    (hlower : 2 ^ ((8 * ell + r) - 1) < N)
    (hupper : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ gg (8 * ell + r) ≤ K)
    (hKN : K ≤ N) :
    ∃ g : Fin N → Fin K, Function.Surjective g ∧
      10 * (cb N g).card < N := by
  let d := 8 * ell + r
  let t := gg d
  have hd6 : 6 ≤ d := by simp only [d]; omega
  obtain ⟨g, hsurj, hsmall⟩ :=
    ay ell r t (2 ^ (d - 6)) N K
      (by simpa only [t, d] using fj d)
      (by simpa only [d] using hupper)
      (by simpa only [t, d] using hcolors) hKN
      (by simpa only [t, d] using bz hell hr)
  refine ⟨g, hsurj, ?_⟩
  have hbudget : 10 * 2 ^ (d - 6) < N := by
    calc
      10 * 2 ^ (d - 6) < 2 ^ (d - 1) := bw hd6
      _ < N := by simpa only [d] using hlower
  omega

/-- Finpartition form of the arbitrary-prefix construction. -/
theorem ac
    {ell r N K : ℕ} (hell : 1280000 ≤ ell) (hr : r < 8)
    (hlower : 2 ^ ((8 * ell + r) - 1) < N)
    (hupper : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ gg (8 * ell + r) ≤ K)
    (hKN : K ≤ N) :
    ∃ P : Finpartition (Icc 1 N), P.parts.card = K ∧
      10 * (P.parts.biUnion Finset.restrictedSumset).card < N := by
  obtain ⟨g, hsurj, hsmall⟩ :=
    bi hell hr hlower hupper hcolors hKN
  let P := em g hsurj
  refine ⟨P, bs g hsurj, ?_⟩
  have hle := ba g hsurj
  change 10 * ((em g hsurj).parts.biUnion
    Finset.restrictedSumset).card < N
  omega

/-- Direct statement against `Green25.Property25`: every `K` in the stated
range fails the property on every sufficiently large binary prefix. -/
theorem cg
    {ell r N K : ℕ} (hell : 1280000 ≤ ell) (hr : r < 8)
    (hlower : 2 ^ ((8 * ell + r) - 1) < N)
    (hupper : N ≤ 2 ^ (8 * ell + r))
    (hcolors : 2 ^ gg (8 * ell + r) ≤ K)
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
noncomputable def fh (N : ℕ) : ℕ :=
  Nat.ceil ((N : ℝ) ^ (23 / 40 : ℝ))

/-- Explicit bit threshold used by the certified all-`N` theorem.  Keeping it
as a definition prevents the kernel from expanding the astronomically large
integer `2^(10239999)`. -/
def fd : ℕ := 8 * 1280000

theorem eg : fd = 10240000 := by
  rfl

/-- Since `23/40 ≤ 1`, the requested number of colors never exceeds `N`
once `N` is positive. -/
theorem el {N : ℕ} (hN : 1 ≤ N) :
    fh N ≤ N := by
  rw [fh, Nat.ceil_le]
  exact Real.rpow_le_self_of_one_le (by exact_mod_cast hN)
    (by norm_num : (23 / 40 : ℝ) ≤ 1)

/-- The conservative output-bit count available below `N` fits inside
`ceil (N^(23/40))`. -/
theorem av {d N : ℕ}
    (hlower : 2 ^ (d - 1) < N) :
    2 ^ gg d ≤ fh N := by
  let t := gg d
  have hround := (ed d).1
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
      (fh N : ℝ) := by
    exact hreal.trans (by
      simpa only [fh] using
        (Nat.le_ceil ((N : ℝ) ^ (23 / 40 : ℝ))))
  exact_mod_cast hceil

/-- Complete all-sufficiently-large-`N` statement for the concrete color
function.  The huge threshold is explicit and comes solely from the deliberately
coarse certified contraction estimate. -/
theorem ap {N : ℕ}
    (hlarge : 2 ^ (fd - 1) < N) :
    ¬ Green25.Property25 (fh N) N := by
  let d := Nat.clog 2 N
  let ell := d / 8
  let r := d % 8
  have hN : 1 < N := by
    have hpowpos : 0 < 2 ^ (fd - 1) := pow_pos (by norm_num) _
    omega
  have hdlarge : fd ≤ d := by
    have hclog : fd - 1 < Nat.clog 2 N :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).2 hlarge
    change fd ≤ Nat.clog 2 N
    have hthreshold : 0 < fd := by
      rw [eg]
      norm_num
    omega
  have hell : 1280000 ≤ ell := by
    rw [show ell = d / 8 by rfl, Nat.le_div_iff_mul_le (by norm_num : 0 < 8)]
    rw [eg] at hdlarge
    omega
  have hr : r < 8 := by
    exact Nat.mod_lt d (by norm_num)
  have hdecomp : 8 * ell + r = d := by
    simp only [ell, r]
    omega
  have hlowerD : 2 ^ (d - 1) < N := by
    simpa only [d, Nat.pred_eq_sub_one] using
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hN
  have hupperD : N ≤ 2 ^ d := by
    simpa only [d] using Nat.le_pow_clog (by norm_num : 1 < 2) N
  have hcolorsD : 2 ^ gg d ≤ fh N :=
    av hlowerD
  have hKN : fh N ≤ N :=
    el hN.le
  apply cg (ell := ell) (r := r)
    (N := N) (K := fh N) hell hr
  · simpa only [hdecomp] using hlowerD
  · simpa only [hdecomp] using hupperD
  · simpa only [hdecomp] using hcolorsD
  · exact hKN

end Green25Fractional

end

/- ## Part: `fractional_upper_witness` -/

section

/- The asymptotic part of the concrete Green 25 upper-bound witness. -/

open Asymptotics Filter

namespace Green25Fractional

/-- The underlying real power is little-o of `N / log N`. -/
theorem bv :
    (fun N : ℕ => (N : ℝ) ^ (23 / 40 : ℝ)) =o[atTop]
      (fun N : ℕ => Green25.bestUpper N) := by
  have hlog : (fun N : ℕ => Real.log (N : ℝ)) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ (17 / 40 : ℝ)) :=
    IsLittleO.natCast_atTop
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 40))
  have hraw :=
    (isBigO_refl (fun N : ℕ => (N : ℝ) ^ (23 / 40 : ℝ)) atTop).mul_isLittleO hlog
  have hproduct :
      (fun N : ℕ => Real.log (N : ℝ) * (N : ℝ) ^ (23 / 40 : ℝ))
        =o[atTop] (fun N : ℕ => (N : ℝ)) := by
    refine hraw.congr' (Eventually.of_forall fun N => by ring) ?_
    filter_upwards [Ici_mem_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [← Real.rpow_add hNpos]
    norm_num
  have hlogNe : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≠ 0 := by
    filter_upwards [Ici_mem_atTop 2] with N hN
    exact ne_of_gt (Real.log_pos (by exact_mod_cast hN))
  have hdiv := (isLittleO_mul_iff_isLittleO_div hlogNe).mp hproduct
  simpa only [Green25.bestUpper] using hdiv

/-- Taking the natural ceiling changes the power by only a constant factor. -/
theorem cc :
    (fun N : ℕ => (fh N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (23 / 40 : ℝ)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  have hbase : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ (23 / 40 : ℝ) :=
    Real.one_le_rpow hbase (by norm_num)
  have hceil := Nat.ceil_lt_add_one
    (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ N) (23 / 40 : ℝ))
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  change (fh N : ℝ) ≤
    2 * (N : ℝ) ^ (23 / 40 : ℝ)
  rw [fh]
  linarith

/-- The requested ceiling-valued color count is little-o of the best-known
`N / log N` upper scale. -/
theorem bb :
    (fun N : ℕ => (fh N : ℝ)) =o[atTop]
      (fun N : ℕ => Green25.bestUpper N) :=
  cc.trans_isLittleO
    bv

/-- The concrete color count is eventually a valid partition size. -/
theorem bj :
    ∀ᶠ N : ℕ in atTop, 1 ≤ fh N ∧ fh N ≤ N := by
  filter_upwards [Ici_mem_atTop 1] with N hN
  constructor
  · have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (23 / 40 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    have hceil := hpow.trans
      (Nat.le_ceil ((N : ℝ) ^ (23 / 40 : ℝ)))
    exact_mod_cast hceil
  · exact el hN

/-- The all-`N` construction gives counterexamples eventually, not merely on
an unbounded subsequence. -/
theorem am :
    ∀ᶠ N : ℕ in atTop, ¬ Green25.Property25 (fh N) N := by
  filter_upwards [eventually_gt_atTop (2 ^ (fd - 1))] with N hN
  exact ap hN

theorem ao :
    ¬ ∀ᶠ N : ℕ in atTop, Green25.Property25 (fh N) N := by
  intro hproperty
  have hfalse : ∀ᶠ _N : ℕ in atTop, False :=
    (am.and hproperty).mono
      (fun _N h => h.1 h.2)
  obtain ⟨_N, h⟩ := hfalse.exists
  exact h

/-- The body of `Green25.green_25.upper`, with its opaque `answer(sorry)`
replaced by the explicit function proved in this development. -/
theorem dd :
    let ans := fh
    (∀ᶠ N in atTop, 1 ≤ ans N ∧ ans N ≤ N) ∧
    (fun N => (ans N : ℝ)) =o[atTop] Green25.bestUpper ∧
    ¬ ∀ᶠ N in atTop, Green25.Property25 (ans N) N := by
  exact ⟨bj,
    bb,
    ao⟩

end Green25Fractional

end

/- ## The Formal Conjectures target -/

open Asymptotics Filter

namespace Green25Fractional

end Green25Fractional

noncomputable def OMA.answer : ℕ → ℕ := fun N => ⌈(N : ℝ) ^ (23 / 40 : ℝ)⌉₊

theorem OMA.solution : Green25.green_25.upper.answer = OMA.answer → type_of% @Green25.green_25.upper := by
  intro h
  rw [h]
  exact Green25Fractional.dd
