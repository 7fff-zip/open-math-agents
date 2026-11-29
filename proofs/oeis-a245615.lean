import OMAStatements.S_oeis_a245615
import Mathlib

-- Credit: @jsnider3

namespace OMAproof

-- For j = 2*t+1 the least-factor test depends only on t modulo 3*5*7*11.
abbrev M := 1155
abbrev R := Fin M
def shift (x : R) (d : ℕ) : R := ⟨(x.val+d)%M, Nat.mod_lt _ (by decide)⟩
def wt (x : R) : ℤ :=
  let j := 2*x.val+1
  if j%11=0 ∧ j%3≠0 ∧ j%5≠0 ∧ j%7≠0 then 1 else 0
def g (x : R) : ℤ := if x.val%3=1 then -2 else 1

-- A block of four consecutive Thue–Morse subblocks has signs +, -, -, +.
-- The row at level k starts at residue x and has length 4^k.
def stepSize (k : ℕ) : ℕ := 4^(k%30)%M
def trans (d : ℕ) (f : R → ℤ) (x : R) : ℤ :=
  f x - f (shift x d) - f (shift x (2*d)) + f (shift x (3*d))
def row (f : R → ℤ) : ℕ → R → ℤ
  | 0 => f
  | k+1 => trans (stepSize k) (row f k)

lemma stepSize_eq (k : ℕ) : stepSize k = 4^k%M := by
  unfold stepSize
  have h : 4^30%M = 1 := by decide
  have hh : (4^30)^(k/30)%M = 1 := by rw [Nat.pow_mod, h, one_pow]; decide
  conv_rhs => rw [← Nat.mod_add_div k 30, pow_add, pow_mul, Nat.mul_mod, hh, mul_one, Nat.mod_mod]

lemma trans_g (k : ℕ) (x : R) : trans (stepSize k) g x = 3 * g x := by
  have h : stepSize k % 3 = 1 := by
    rw [stepSize_eq, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ M), Nat.pow_mod]
    simp
  simp only [trans, g, shift, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ M)]
  split_ifs <;> omega

-- The three residue classes modulo 3 contain 24, 0, 24 selected residues.
-- Subtracting their means from 385*wt leaves a function centered in each class.
def err (x : R) : ℤ := 385 * wt x - 8 * g x - 16

lemma row_decomp (k : ℕ) (x : R) :
    385 * row wt k x = row err k x + 8 * 3^k * g x + (if k=0 then 16 else 0) := by
  induction k generalizing x with
  | zero => simp [row, err]; ring
  | succ k ih =>
    have h := trans_g k x
    unfold trans at h
    simp only [row, trans, Nat.add_one_ne_zero, if_false, pow_succ]
    linear_combination ih x - ih (shift x (stepSize k)) - ih (shift x (2*stepSize k)) +
      ih (shift x (3*stepSize k)) + 8 * 3^k * h

def atR (x : ℕ) : R := ⟨x%M, Nat.mod_lt _ (by decide)⟩

lemma shift_add (x : R) (d : ℕ) : shift x d = x + atR d := by
  apply Fin.ext
  simp only [shift, atR, Fin.val_add, Nat.add_mod_mod]

def conv (f h : R → ℤ) (x : R) : ℤ := ∑ i : R, f i * h (x-i)

lemma conv_comm (f h : R → ℤ) : conv f h = conv h f := by
  funext x
  unfold conv
  rw [← (Equiv.subLeft x).sum_comp (fun i => h i * f (x-i))]
  simp [mul_comm]

def point (x : R) : ℤ := if x=0 then 1 else 0

lemma conv_point (f : R → ℤ) : conv f point = f := by
  funext x
  simp [conv, point, sub_eq_zero, mul_ite]

lemma conv_row (f h : R → ℤ) (k : ℕ) : row (conv f h) k = conv f (row h k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [row, ih, trans, conv, shift_add, sub_add_eq_add_sub, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]

-- These class medians can be subtracted from the level-30 convolution kernel
-- because err is centered. The remaining entries are bounded by kern_bound.
def cent (x : R) : ℤ :=
  if x.val%3=0 then 356489801977 else -178277840585
def kern (x : R) : ℤ := row point 30 x - cent x

lemma row_shift (f : R → ℤ) (L : ℕ) (hL : L%30=0) (k : ℕ) :
    row f (L+k) = row (row f L) k := by
  induction k with
  | zero => rw [Nat.add_zero, row]
  | succ k ih =>
    change trans (stepSize (L+k)) (row f (L+k)) = trans (stepSize k) (row (row f L) k)
    have h : stepSize (L+k) = stepSize k := by
      unfold stepSize
      rw [Nat.add_mod, hL, Nat.zero_add, Nat.mod_mod]
    rw [h, ih]

def numSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => numSum f n + f n

lemma numSum_eq (f : ℕ → ℤ) (n : ℕ) : numSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [numSum]
  | succ n ih => rw [numSum, Finset.sum_range_succ, ih]

lemma sumR (f : R → ℤ) : (∑ i : R, f i) = numSum (fun i => f (atR i)) M := by
  rw [numSum_eq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt)).symm

set_option maxRecDepth 7000 in
lemma conv_center_zero (x : R) :
    conv err cent x = 0 := by
  let res (r : Fin 3) := ∑ i : R, err i *
    (if (r.val + 3 - i.val%3)%3 = 0 then 356489801977 else -178277840585)
  have he : conv err cent x = res ⟨x.val%3, Nat.mod_lt _ (by decide)⟩ := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [cent, Fin.val_sub]
    have hi := i.isLt
    change i.val < 1155 at hi
    have hz : (((1155-i.val)+x.val)%1155)%3 = (x.val%3+3-i.val%3)%3 := by omega
    change err i * (if (((1155-i.val)+x.val)%1155)%3=0 then _ else _) = _
    rw [hz]
  rw [he]
  have hr : ∀ r : Fin 3, res r = 0 := by
    intro r
    dsimp only [res]
    rw [sumR]
    fin_cases r <;> decide +kernel
  apply hr

lemma block_kernel : row err 30 = conv kern err := by
  rw [conv_comm kern err]
  funext x
  change _ = ∑ i : R, err i * (row point 30 (x-i) - cent (x-i))
  simp only [mul_sub, Finset.sum_sub_distrib]
  change _ = conv err (row point 30) x - conv err cent x
  rw [conv_center_zero, sub_zero, ← conv_row, conv_point]

def sign (n : ℕ) : ℤ := (-1)^((Nat.digits 2 n).sum)

lemma sign_split (k q r : ℕ) (hr : r < 2^k) :
    sign (2^k*q+r) = sign q * sign r := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp [sign]
  have hl : (Nat.digits 2 r).length ≤ k := by
    exact (Nat.digits_length_le_iff (by decide) r).mpr hr
  have h := Nat.digits_append_zeroes_append_digits (b:=2) (n:=r)
    (k:=k-(Nat.digits 2 r).length) (by decide) hq
  rw [Nat.add_sub_of_le hl, add_comm] at h
  unfold sign
  rw [← h]
  simp [pow_add, mul_comm]

lemma sign_four (k q r : ℕ) (hr : r < 4^k) :
    sign (4^k*q+r) = sign q * sign r := by
  have h : 4^k = 2^(2*k) := by rw [pow_mul]; rfl
  rw [h] at hr ⊢
  exact sign_split _ _ _ hr

def pref (f : R → ℤ) (n : ℕ) (x : R) : ℤ :=
  ∑ i ∈ Finset.range n, sign i * f (shift x i)

lemma pref_split (f : R → ℤ) (k q r : ℕ) (hr : r ≤ 4^k) (x : R) :
    pref f (4^k*q+r) x = pref f (4^k*q) x + sign q * pref f r (shift x (4^k*q)) := by
  simp only [pref, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [sign_four _ _ _ (lt_of_lt_of_le (Finset.mem_range.mp hi) hr), mul_assoc]
  congr 3
  apply Fin.ext
  simp only [shift, Nat.mod_add_mod, Nat.add_assoc]

lemma pref_blocks (f : R → ℤ) (k q : ℕ) (x : R) :
    pref f (4^k*q) x = ∑ i ∈ Finset.range q, sign i * pref f (4^k) (shift x (4^k*i)) := by
  induction q with
  | zero => simp [pref]
  | succ q ih => rw [Nat.mul_succ, pref_split _ _ _ _ le_rfl, ih, Finset.sum_range_succ]

lemma shift_scale (x : R) (k j : ℕ) : shift x (4^k*j) = shift x (j*stepSize k) := by
  rw [stepSize_eq]
  apply Fin.ext
  simp only [shift]
  rw [Nat.add_mod, Nat.add_mod x.val (j*(4^k%M)), Nat.mul_comm, Nat.mul_mod,
    Nat.mul_mod j (4^k%M), Nat.mod_mod]

lemma shift_zero (x : R) : shift x 0 = x := Fin.ext (by simp [shift, Nat.mod_eq_of_lt x.isLt])

lemma s0 : sign 0 = 1 := by decide
lemma s1 : sign 1 = -1 := by decide
lemma s2 : sign 2 = -1 := by decide
lemma s3 : sign 3 = 1 := by decide

lemma pref_full (f : R → ℤ) (k : ℕ) (x : R) : pref f (4^k) x = row f k x := by
  induction k generalizing x with
  | zero => simp [pref, row, s0, shift_zero]
  | succ k ih =>
    rw [pow_succ, pref_blocks]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, s0, s1, s2, s3, ih,
      shift_scale, Nat.zero_mul, Nat.one_mul, shift_zero, row, trans]
    ring

-- A 64-bit field stores one signed table entry after adding the bias.
def bias : ℕ := 2^60
def readLane (p i : ℕ) : ℤ := ((p >>> (64*i)) % 2^64 : ℕ) - (bias : ℤ)

def dataRow (f : R → ℤ) : ℕ → Array ℤ
  | 0 => Array.ofFn f
  | k+1 =>
    let prev := dataRow f k
    Array.ofFn (trans (stepSize k) (fun i => prev[i.val]!))

def encodeRow (a : Array ℤ) : ℕ :=
  a.foldr (fun (v : ℤ) (acc : ℕ) => (acc <<< 64) + (v + (bias : ℤ)).toNat) 0

-- These numerals are witnesses. Their initial values and every transition are checked below.
def wtData : List ℕ := eval% (List.range 31).map (fun k => encodeRow (dataRow wt k))
def pointData : List ℕ := eval% (List.range 31).map (fun k => encodeRow (dataRow point k))
def entry (data : List ℕ) (k : ℕ) : ℕ := data[k]?.getD 0

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

lemma every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    obtain rfl | he := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · exact h.1
    · exact ih h.2 he

def localCheck (k a b : ℕ) : Bool :=
  every (fun i => decide (readLane b i =
    trans (stepSize k) (fun x => readLane a x.val) (atR i))) M

def packetOK (data : List ℕ) : Bool := every (fun k =>
  localCheck k (entry data k) (entry data (k+1))) 30

def initialOK (data : List ℕ) (f : R → ℤ) : Bool :=
  every (fun i => decide (readLane (entry data 0) i = f (atR i))) M

lemma packet_eq (f : R → ℤ) (data : List ℕ)
    (h0 : initialOK data f = true)
    (hs : packetOK data = true) (k : ℕ) (hk : k ≤ 30) (x : R) :
    readLane (entry data k) x.val = row f k x := by
  have hx (i : R) : atR i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  induction k generalizing x with
  | zero =>
    simpa only [row, hx, decide_eq_true_eq] using every_spec h0 x.val x.isLt
  | succ k ih =>
    have h := every_spec (every_spec hs k (by omega)) x.val x.isLt
    simp only [hx, decide_eq_true_eq, trans] at h
    simpa only [row, trans, ih (by omega)] using h

-- The early row maxima bound the three complete subblocks that can precede
-- the remainder. The tail bounds include the factor 385.
def maxW (k : ℕ) : ℤ := ([1,1,2,4,11,21,57,127,358,987,3054,8253,23668,68922,
  207108,621256,1834121,5423411,16270820,48634284] : List ℤ)[k]?.getD 0

def tail (k : ℕ) : ℤ :=
  if k<20 then 385 * ([1,4,7,13,25,58,121,292,673,1747,4708,13870,38629,109633,
    316399,937723,2801491,8303854,24574087,73386547] : List ℤ)[k]?.getD 0
  else 30*3^k

def term (k : ℕ) : ℤ := if k<20 then 385 * maxW k else 17*3^k
def allowance (k : ℕ) : ℤ := if k<20 then 400 else 1

def valuesOK (k : ℕ) : Bool :=
  let p := entry wtData k
  every (fun i =>
    let v := readLane p i
    decide ((k<20 → |v| ≤ maxW k) ∧
      |385*v-8*3^k*g (atR i)-(if k=0 then 16 else 0)| ≤ allowance k * 3^k)) M

def pointOK : Bool := every (fun i => decide
  (|readLane (entry pointData 30) i - cent (atR i)| ≤ 300000000)) M

structure Checks : Prop where
  wtInit : initialOK wtData wt = true
  wtSteps : packetOK wtData = true
  ptInit : initialOK pointData point = true
  ptSteps : packetOK pointData = true
  values : every valuesOK 30 = true
  pointBound : pointOK = true

lemma kern_bound (cert : Checks) (x : R) : |kern x| ≤ 300000000 := by
  have h := every_spec cert.pointBound x.val x.isLt
  simpa only [decide_eq_true_eq, kern, packet_eq point pointData cert.ptInit cert.ptSteps 30 le_rfl,
    show atR x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)] using h

lemma early (cert : Checks) (k : ℕ) (hk : k < 30) (x : R) :
    (k<20 → |row wt k x| ≤ maxW k) ∧ |row err k x| ≤ allowance k * 3^k := by
  have h := every_spec (every_spec cert.values k hk) x.val x.isLt
  simp only [decide_eq_true_eq, packet_eq wt wtData cert.wtInit cert.wtSteps k hk.le,
    show atR x.val = x from Fin.ext (Nat.mod_eq_of_lt x.isLt)] at h
  have hd := row_decomp k x
  rw [show row err k x = 385*row wt k x - 8*3^k*g x - (if k=0 then 16 else 0) by linarith]
  exact h

lemma err_bound (cert : Checks) (k : ℕ) (x : R) : |row err k x| ≤ allowance k * 3^k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hk : k < 30
    · exact (early cert k hk x).2
    let l := k-30
    have he : k = 30+l := by dsimp [l]; omega
    have hlt : l<k := by dsimp [l]; omega
    have haux (i : R) : |row err l i| ≤ 400*3^l := by
      refine (ih l hlt i).trans ?_
      exact mul_le_mul_of_nonneg_right (by unfold allowance; split <;> norm_num) (by positivity)
    rw [he, row_shift err 30 (by decide), block_kernel, conv_row]
    unfold conv
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : R, (300000000 : ℤ)*(400*3^l) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (kern_bound cert _) (haux _) (abs_nonneg _) (by decide)
      _ ≤ allowance (30+l) * 3^(30+l) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, allowance,
          if_neg (show ¬30+l<20 by omega), one_mul, pow_add]
        norm_num [M]
        nlinarith [show 0 ≤ (3:ℤ)^l by positivity]

lemma term_bound (cert : Checks) (k : ℕ) (x : R) : 385*|row wt k x| ≤ term k := by
  unfold term
  split <;> rename_i h
  · exact mul_le_mul_of_nonneg_left ((early cert k (by omega) x).1 h) (by decide)
  · have he := abs_le.mp (err_bound cert k x)
    have hd := row_decomp k x
    simp only [allowance, if_neg h, one_mul] at he
    rw [if_neg (show k ≠ 0 by omega)] at hd
    unfold g at hd
    split at hd <;> rw [← abs_of_nonneg (show (0:ℤ) ≤ 385 by decide), ← abs_mul, abs_le] <;>
      constructor <;> linarith [show 0 ≤ (3:ℤ)^k by positivity]

lemma tail_step (k : ℕ) : tail k + 3*term k ≤ tail (k+1) := by
  by_cases hk : k<20
  · interval_cases k <;> decide
  · simp only [tail, term, if_neg hk, if_neg (show ¬k+1<20 by omega), pow_succ]
    linarith [show 0 ≤ (3:ℤ)^k by positivity]

lemma sign_abs (n : ℕ) : |sign n| = 1 := abs_neg_one_pow _

lemma tail_bound (cert : Checks) (k r : ℕ) (hr : r < 4^k) (x : R) : 385*|pref wt r x| ≤ tail k := by
  induction k generalizing r x with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    simp [pref, tail]
  | succ k ih =>
    let q := r / 4^k
    let t := r % 4^k
    have hb : 0 < 4^k := by positivity
    have ht : t < 4^k := Nat.mod_lt _ hb
    have hq : q < 4 := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ, mul_comm] using hr)
    have de : r = 4^k*q+t := (Nat.div_add_mod r _).symm
    rw [de, pref_split _ k q t ht.le, pref_blocks]
    have hc : 385 * |∑ i ∈ Finset.range q, sign i * pref wt (4^k) (shift x (4^k*i))| ≤ 3*term k := by
      apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by decide : (0:ℤ) ≤ 385)).trans
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _ ∈ Finset.range q, term k := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, sign_abs, one_mul, pref_full]
          apply term_bound cert
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hpos := (show 0 ≤ 385 * |row wt k x| by positivity).trans (term_bound cert k x)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show q ≤ 3 by omega)) hpos
    have hab := abs_add_le (∑ i ∈ Finset.range q, sign i * pref wt (4^k) (shift x (4^k*i)))
      (sign q * pref wt t (shift x (4^k*q)))
    rw [abs_mul, sign_abs, one_mul] at hab
    linarith [ih t ht (shift x (4^k*q)), tail_step k]

def scan (f : ℕ → ℤ) (test : ℕ → ℤ → Bool) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | d+1, i, acc => test i acc && scan f test d (i+1) (acc+f i)

lemma scan_sound (f : ℕ → ℤ) (test : ℕ → ℤ → Bool) (d i q : ℕ)
    (h : scan f test d i (numSum f i) = true) (hl : i ≤ q) (hu : q < i+d) :
    test q (numSum f q) = true := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at h
    obtain rfl | hlt := eq_or_lt_of_le hl
    · exact h.1
    · exact ih (i+1) h.2 hlt (by omega)

-- Write the prefix length as 4^k*q+r with 64 ≤ q < 256. The sum over q
-- complete blocks dominates the remaining prefix uniformly in r.
def leadTerm (k i : ℕ) : ℤ :=
  sign i * readLane (entry wtData k) ((i*stepSize k)%M)
def modelTerm (i : ℕ) : ℤ := sign i * g (atR i)
def startTerm (i : ℕ) : ℤ := sign i * wt (atR i)
def leadingOK : Bool := every (fun k => decide (k<2) ||
  scan (leadTerm k) (fun q acc => decide (64 ≤ q → tail k < 385*acc)) 256 0 0) 20
def modelOK : Bool := scan modelTerm (fun q acc => decide (64 ≤ q → 30 < 8*acc-q)) 256 0 0
def startOK : Bool := scan startTerm (fun q acc => decide (6 ≤ q → 0 < acc)) 1024 0 0

lemma shift0 (d : ℕ) : shift 0 d = atR d := by apply Fin.ext; simp [shift, atR]
lemma gscale (k i : ℕ) : g (shift 0 (4^k*i)) = g (atR i) := by
  rw [shift0]
  have h : 4^k%3=1 := by rw [Nat.pow_mod]; simp
  simp only [g, atR, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ M)]
  rw [Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod]

lemma leading (cert : Checks) (cSmall : leadingOK = true) (cModel : modelOK = true)
    (k q : ℕ) (hk : 2 ≤ k) (hl : 64 ≤ q) (hu : q < 256) :
    tail k < 385 * pref wt (4^k*q) 0 := by
  rw [pref_blocks]
  simp only [pref_full]
  by_cases he : k<20
  · have hh := every_spec cSmall k he
    simp only [show ¬k<2 by omega, decide_false, Bool.false_or] at hh
    have h := scan_sound (leadTerm k) _ 256 0 q hh (by omega) (by omega)
    have hb : tail k < 385 * numSum (leadTerm k) q := (of_decide_eq_true h) hl
    rw [numSum_eq] at hb
    convert hb using 2
    apply Finset.sum_congr rfl
    intro i _
    rw [shift_scale, shift0]
    exact congrArg (fun z => sign i * z) (packet_eq wt wtData cert.wtInit cert.wtSteps
      k (by omega) (atR (i*stepSize k))).symm
  · have bound : (∑ i ∈ Finset.range q, (8*3^k*modelTerm i - 3^k)) ≤
          ∑ i ∈ Finset.range q, 385*(sign i*row wt k (shift 0 (4^k*i))) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := abs_le.mp (err_bound cert k (shift 0 (4^k*i)))
      have hd := row_decomp k (shift 0 (4^k*i))
      simp only [allowance, if_neg he, one_mul] at hb
      rw [if_neg (by omega : k ≠ 0), add_zero, gscale] at hd
      obtain hp | hn := neg_one_pow_eq_or ℤ (Nat.digits 2 i).sum
      · change sign i = 1 at hp
        simp only [modelTerm, hp, one_mul]; linarith
      · change sign i = -1 at hn
        simp only [modelTerm, hn, neg_one_mul]; linarith
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at bound
    have h := scan_sound modelTerm _ 256 0 q cModel (by omega) (by omega)
    have hm : 30 < 8*numSum modelTerm q-q := (of_decide_eq_true h) hl
    rw [numSum_eq] at hm
    have hh := mul_lt_mul_of_pos_right hm (show (0:ℤ) < 3^k by positivity)
    rw [tail, if_neg he]
    linarith only [bound, hh]

lemma scale_exists (n : ℕ) (hn : 1024 ≤ n) : ∃ k q r : ℕ,
    2 ≤ k ∧ 64 ≤ q ∧ q < 256 ∧ r < 4^k ∧ n = 4^k*q+r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4096
    · exact ⟨2,n/16,n%16,by decide,by omega,by omega,by norm_num; omega, by norm_num; omega⟩
    · obtain ⟨k,q,r,hk,hl,hu,hr,he⟩ := ih (n/4) (by omega) (by omega)
      refine ⟨k+1,q,4*r+n%4,by omega,hl,hu,?_,?_⟩
      · rw [pow_succ]; omega
      · have hh : n = 4*(n/4)+n%4 := by omega
        conv_lhs => rw [hh, he]
        rw [pow_succ]; ring

lemma positive_pref (cert : Checks) (cs : leadingOK=true) (cm : modelOK=true)
    (c0 : startOK=true) (n : ℕ) (hn : 6 ≤ n) : 0 < pref wt n 0 := by
  by_cases hs : n<1024
  · have h := scan_sound startTerm _ 1024 0 n c0 (by omega) (by omega)
    have hh : 0 < numSum startTerm n := (of_decide_eq_true h) hn
    simpa only [numSum_eq, startTerm, pref, shift0] using hh
  · obtain ⟨k,q,r,hk,hl,hu,hr,rfl⟩ := scale_exists n (by omega)
    rw [pref_split _ k q _ hr.le]
    have hh := tail_bound cert k r hr (shift 0 (4^k*q))
    have hlower := leading cert cs cm k q hk hl hu
    have hb := neg_abs_le (sign q * pref wt r (shift 0 (4^k*q)))
    rw [abs_mul, sign_abs, one_mul] at hb
    linarith

def contribution (j : ℕ) : ℤ := if j.minFac=11 then -sign j else 0

lemma even_term (t : ℕ) : contribution (2*t) = 0 := by
  have he : (2*t).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (dvd_mul_right _ _)
  simp [contribution, he]

lemma odd_test (t : ℕ) :
    (2*t+1).minFac=11 ↔ (2*t+1)%11=0 ∧ (2*t+1)%3≠0 ∧ (2*t+1)%5≠0 ∧ (2*t+1)%7≠0 := by
  let m := 2*t+1
  change m.minFac=11 ↔ _
  constructor
  · intro h
    have hd := Nat.minFac_dvd m
    rw [h] at hd
    have smaller (p : ℕ) (h2 : 2 ≤ p) (hp : p < 11) : ¬p ∣ m := by
      intro hdiv
      have := Nat.minFac_le_of_dvd h2 hdiv
      omega
    exact ⟨Nat.mod_eq_zero_of_dvd hd, fun z => smaller 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero z),
      fun z => smaller 5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero z),
      fun z => smaller 7 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero z)⟩
  · rintro ⟨h11,h3,h5,h7⟩
    have hm : m ≠ 1 := by dsimp [m]; omega
    have hp := Nat.minFac_prime hm
    have hd := Nat.minFac_dvd m
    have hl : m.minFac ≤ 11 := Nat.minFac_le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h11)
    generalize m.minFac = p at *
    dsimp [m] at hd
    have hd' := Nat.mod_eq_zero_of_dvd hd
    interval_cases p <;> first | omega | norm_num at hp

lemma odd_term (t : ℕ) : contribution (2*t+1) = sign t * wt (atR t) := by
  have h : sign (2*t+1) = -sign t := by
    have hh := sign_split 1 t 1 (by decide)
    simpa [s1] using hh
  unfold contribution wt
  simp only [atR, odd_test, h, neg_neg]
  change (if _ then _ else _) = sign t * (if (2*(t%1155)+1)%11=0 ∧
    (2*(t%1155)+1)%3≠0 ∧ (2*(t%1155)+1)%5≠0 ∧ (2*(t%1155)+1)%7≠0 then 1 else 0)
  split_ifs <;> omega

lemma pair_sum (t : ℕ) : numSum contribution (2*t) = pref wt t 0 := by
  induction t with
  | zero => simp [numSum, pref]
  | succ t ih =>
    rw [Nat.mul_succ]
    change numSum contribution (2*t)+contribution (2*t)+contribution (2*t+1) = _
    rw [ih, even_term, odd_term]
    simp only [pref, Finset.sum_range_succ, shift0, add_zero]

lemma sum_through (n : ℕ) : numSum contribution n = pref wt (n/2) 0 := by
  by_cases h : n%2=0
  · have hh : n = 2*(n/2) := by omega
    conv_lhs => rw [hh]
    apply pair_sum
  · have hh : n = 2*(n/2)+1 := by omega
    conv_lhs => rw [hh]
    rw [numSum, even_term, add_zero, pair_sum]

lemma solve (cert : Checks) (cl : leadingOK=true) (cm : modelOK=true) (c0 : startOK=true)
    (n : ℕ) : 0 ≤ OMA.S_oeis_a245615.rareSum n := by
  unfold OMA.S_oeis_a245615.rareSum
  rw [Finset.sum_filter]
  change 0 ≤ ∑ j ∈ Finset.Ioc 11 n, (if j.minFac=11 then _ else 0)
  simp only [pow_succ, mul_neg_one]
  change 0 ≤ ∑ j ∈ Finset.Ioc 11 n, contribution j
  by_cases h : 11≤n
  · rw [← Finset.Ico_add_one_add_one_eq_Ioc]
    have he := Finset.sum_range_add_sum_Ico contribution (show 11+1 ≤ n+1 by omega)
    rw [← numSum_eq, ← numSum_eq, sum_through (n+1)] at he
    have hz : numSum contribution (11+1) = 1 := calc
      _ = pref wt 6 0 := pair_sum 6
      _ = numSum startTerm 6 := by simp only [pref, numSum_eq, startTerm, shift0]
      _ = 1 := by decide +kernel
    have hh := positive_pref cert cl cm c0 ((n+1)/2) (by omega)
    omega
  · have hh : Finset.Ioc 11 n = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hh]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
lemma checked : Checks := by
  constructor <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
lemma leadingChecked : leadingOK = true := by decide +kernel

set_option maxRecDepth 12000 in
lemma modelChecked : modelOK = true := by decide +kernel

set_option maxRecDepth 12000 in
lemma startChecked : startOK = true := by decide +kernel

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a245615.main := by
  intro n _
  exact OMAproof.solve OMAproof.checked OMAproof.leadingChecked OMAproof.modelChecked OMAproof.startChecked _
