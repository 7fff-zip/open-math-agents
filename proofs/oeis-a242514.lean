import OMAStatements.S_oeis_a242514

/-! Reused from the checked A242513 proof, PRs 50057 and 54630.
The coordinate-square comparison is developed separately. -/
namespace OMA.S_oeis_a242514
def ordinate (n : ℕ) : ℤ := ((n+1)%2 : ℕ)

def axisMax (n : ℕ) : ℕ := ways n (2*(n:ℤ)-3) (ordinate n)

end OMA.S_oeis_a242514

namespace KnightCount
open OMA.S_oeis_a242514

/-- Two available displacements along a face of the knight's octagon. -/
def spread (w : ℤ) (f : ℤ → ℕ) (q : ℤ) := f (q-w) + f (q+w)

def impulse (q : ℤ) : ℕ := if q=0 then 1 else 0

def wave (w : ℤ) (a b : ℕ) : ℤ → ℕ :=
  (spread 1)^[a] ((spread w)^[b] impulse)

theorem stepA (w : ℤ) (a b : ℕ) :
    wave w (a+1) b = spread 1 (wave w a b) := by
  simp only [wave,Function.iterate_succ_apply']

theorem stepB (w : ℤ) (a b : ℕ) :
    wave w a (b+1) = spread w (wave w a b) := by
  induction a with
  | zero => simp [wave,Function.iterate_succ_apply']
  | succ a ih =>
    rw [stepA,stepA,ih]
    funext q
    simp only [spread]
    ring_nf

def term (w : ℤ) (n k : ℕ) (q : ℤ) := n.choose k * wave w (n-k) k q

theorem first (w : ℤ) (n : ℕ) (q : ℤ) :
    term w (n+1) 0 q = spread 1 (term w n 0) q := by
  simp [term,stepA,spread]

theorem next (w : ℤ) (n k : ℕ) (q : ℤ) :
    term w (n+1) (k+1) q =
      spread 1 (term w n (k+1)) q + spread w (term w n k) q := by
  by_cases hl : n < k
  · simp [term,spread,Nat.choose_eq_zero_of_lt hl,
      Nat.choose_eq_zero_of_lt (show n+1 < k+1 by omega),
      Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]
  by_cases he : n=k
  · subst n
    simp [term,spread,stepB]
  · have ha : n-k=(n-(k+1))+1 := by omega
    rw [term,Nat.choose_succ_succ,Nat.add_sub_add_right]
    conv_lhs =>
      rw [add_mul]
      lhs
      rw [stepB]
    conv_lhs =>
      rhs
      rw [ha,stepA]
    simp only [spread,term]
    ring

/-- Deficit from a supporting line; the other coordinate records position
along that line. The four pairs have deficits 0, u, c, c+u respectively. -/
def row (u c w : ℤ) : ℕ → ℤ → ℤ → ℕ
  | 0,d,q => if d=0 then impulse q else 0
  | n+1,d,q => spread 1 (row u c w n d) q + spread w (row u c w n (d-u)) q +
      spread w (row u c w n (d-c)) q + spread 1 (row u c w n (d-(c+u))) q

theorem row_neg {u c w d : ℤ} (hu : 0 ≤ u) (hc : 0 ≤ c) (hd : d < 0)
    (n : ℕ) (q : ℤ) : row u c w n d q=0 := by
  induction n generalizing d q with
  | zero => simp [row,show d≠0 by omega]
  | succ n ih =>
    simp only [row,spread,ih hd,ih (show d-u<0 by omega),ih (show d-c<0 by omega),
      ih (show d-(c+u)<0 by omega),Nat.zero_add]

theorem axis_eq (n : ℕ) (x y : ℤ) : ways n x y = row 1 3 2 n (2*(n:ℤ)-x) y := by
  induction n generalizing x y with
  | zero => simp [ways,row,impulse]; split_ifs <;> omega
  | succ n ih =>
    simp only [ways,row,spread,ih,Nat.cast_succ]
    ring_nf

theorem diag_eq (n : ℕ) (x y : ℤ) :
    ways n x y = row 2 4 3 n (3*(n:ℤ)-(x+y)) (x-y) := by
  induction n generalizing x y with
  | zero => simp [ways,row,impulse]; split_ifs <;> omega
  | succ n ih =>
    simp only [ways,row,spread,ih,Nat.cast_succ]
    ring_nf

theorem axis_rows (n : ℕ) (q : ℤ) :
    row 1 3 2 n 0 q=term 2 n 0 q ∧ row 1 3 2 n 1 q=term 2 n 1 q ∧
    row 1 3 2 n 2 q=term 2 n 2 q ∧ row 1 3 2 n 3 q=term 2 n 3 q+term 2 n 1 q := by
  induction n generalizing q with
  | zero => norm_num [row,term,wave]
  | succ n ih =>
    have f0 (q : ℤ) := (ih q).1
    have f1 (q : ℤ) := (ih q).2.1
    have f2 (q : ℤ) := (ih q).2.2.1
    have f3 (q : ℤ) := (ih q).2.2.2
    have z (d q : ℤ) (hd : d<0) := row_neg (w := 2) (by decide : (0:ℤ)≤1) (by decide : (0:ℤ)≤3) hd n q
    simp only [row,first,next,spread]
    norm_num only [Int.reduceSub,Int.reduceAdd] at *
    simp only [f0,f1,f2,f3,z _ _ (by decide : (-1:ℤ)<0),z _ _ (by decide : (-2:ℤ)<0),
      z _ _ (by decide : (-3:ℤ)<0),z _ _ (by decide : (-4:ℤ)<0)]
    omega

theorem diag_rows (n : ℕ) (q : ℤ) :
    row 2 4 3 n 0 q=term 3 n 0 q ∧ row 2 4 3 n 1 q=0 ∧
    row 2 4 3 n 2 q=term 3 n 1 q ∧ row 2 4 3 n 3 q=0 ∧
    row 2 4 3 n 4 q=term 3 n 2 q+term 3 n 1 q := by
  induction n generalizing q with
  | zero => norm_num [row,term,wave]
  | succ n ih =>
    have f0 (q : ℤ) := (ih q).1
    have f1 (q : ℤ) := (ih q).2.1
    have f2 (q : ℤ) := (ih q).2.2.1
    have f3 (q : ℤ) := (ih q).2.2.2.1
    have f4 (q : ℤ) := (ih q).2.2.2.2
    have z (d q : ℤ) (hd : d<0) := row_neg (w := 3) (by decide : (0:ℤ)≤2) (by decide : (0:ℤ)≤4) hd n q
    simp only [row,first,next,spread]
    norm_num only [Int.reduceSub,Int.reduceAdd] at *
    simp only [f0,f1,f2,f3,f4,z _ _ (by decide : (-1:ℤ)<0),z _ _ (by decide : (-2:ℤ)<0),
      z _ _ (by decide : (-3:ℤ)<0),z _ _ (by decide : (-4:ℤ)<0),
      z _ _ (by decide : (-5:ℤ)<0),z _ _ (by decide : (-6:ℤ)<0)]
    simp only [true_and,Nat.add_zero]
    omega

/-- Symmetry together with monotonicity on each of the two parity classes. -/
def Peak (f : ℤ → ℕ) : Prop :=
  (∀ q, f (-q)=f q) ∧ (∀ q, 0 ≤ q → f (q+2) ≤ f q)

theorem decline {f : ℤ → ℕ} (h : Peak f) {q : ℤ} (hq : 0 ≤ q) (k : ℕ) :
    f (q+2*(k:ℤ)) ≤ f q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := h.2 (q+2*(k:ℤ)) (by omega)
    have he : q+2*((k+1:ℕ):ℤ)=q+2*(k:ℤ)+2 := by push_cast; ring
    rw [he]; exact ht.trans ih

theorem compareEnds {f : ℤ → ℕ} (h : Peak f) (r q : ℤ)
    (hr : 0 ≤ r) (hq : 0 ≤ q) : f (q+r+2) ≤ f (q-r) := by
  by_cases hz : r ≤ q
  · have ht := decline h (q := q-r) (by omega) (r+1).toNat
    convert ht using 2; omega
  · have ht := decline h (q := r-q) (by omega) (q+1).toNat
    have he : f (q-r)=f (r-q) := by rw [← h.1 (r-q)]; congr 1; omega
    rw [he]
    convert ht using 2; omega

theorem symSpread {f : ℤ → ℕ} (hf : ∀ q, f (-q)=f q) (w q : ℤ) :
    spread w f (-q) = spread w f q := by
  simp only [spread]
  rw [show -q-w = -(q+w) by ring,show -q+w = -(q-w) by ring,hf,hf,add_comm]

theorem peakA {f : ℤ → ℕ} (h : Peak f) : Peak (spread 1 f) := by
  refine ⟨symSpread h.1 1,?_⟩
  intro q hq
  have ht := compareEnds h 1 q (by decide) hq
  simp only [spread]
  rw [show q+2-1=q+1 by ring,show q+2+1=q+1+2 by ring]
  omega

/-- The kernel of two unit spreads and one double spread has coefficients
1,2,2,2,1. Its consecutive differences telescope to pairs at radii 2 and 4. -/
theorem peakBlock {f : ℤ → ℕ} (h : Peak f) :
    Peak (spread 2 (spread 1 (spread 1 f))) := by
  refine ⟨symSpread (symSpread (symSpread h.1 1) 1) 2,?_⟩
  intro q hq
  have ha := compareEnds h 4 q (by decide) hq
  have hb := compareEnds h 2 q (by decide) hq
  simp only [spread]
  ring_nf at *
  omega

theorem peak_unit (w : ℤ) (n : ℕ) : Peak (wave w n 0) := by
  induction n with
  | zero =>
    change Peak impulse
    constructor
    · intro q; simp [impulse]
    · intro q hq; simp [impulse,show q+2≠0 by omega]
  | succ n ih => rw [stepA]; exact peakA ih

theorem peak_axis (a b : ℕ) (hab : 2*b ≤ a) : Peak (wave 2 a b) := by
  induction b generalizing a with
  | zero => exact peak_unit 2 a
  | succ b ih =>
    obtain ⟨a,rfl⟩ : ∃ t, a=t+2 := ⟨a-2,by omega⟩
    rw [stepB,stepA,stepA]
    exact peakBlock (ih a (by omega))

theorem wave_parity (w : ℤ) (a b : ℕ) (q : ℤ)
    (hp : (q-((a:ℤ)+w*(b:ℤ)))%2 ≠ 0) : wave w a b q=0 := by
  induction a generalizing q with
  | zero =>
    induction b generalizing q with
    | zero =>
      change impulse q=0
      simp [impulse,show q≠0 by rintro rfl; simp at hp]
    | succ b ih =>
      rw [stepB,spread]
      push_cast at hp
      rw [ih (q-w) (by push_cast; ring_nf at hp ⊢; omega),
        ih (q+w) (by push_cast; ring_nf at hp ⊢; omega)]
  | succ a ih =>
    rw [stepA,spread]
    push_cast at hp
    rw [ih (q-1) (by omega),ih (q+1) (by omega)]

theorem center {f : ℤ → ℕ} (h : Peak f) (p : ℤ)
    (hf : ∀ q, (q-p)%2 ≠ 0 → f q=0) (q : ℤ) : f q ≤ f (p%2) := by
  suffices hh : ∀ z : ℤ, 0 ≤ z → f z ≤ f (p%2) by
    by_cases hz : 0 ≤ q
    · exact hh q hz
    · rw [← h.1 q]; exact hh (-q) (by omega)
  intro z hz
  by_cases hp : (z-p)%2=0
  · have ht := decline h (q := p%2) (by omega) ((z-p%2)/2).toNat
    convert ht using 2; omega
  · rw [hf z hp]; omega


def H (k : ℕ) := wave 2 k 0 ((k:ℤ)%2)

theorem extra (w : ℤ) (k d b : ℕ) (q : ℤ) :
    wave w (k+d) b q ≤ 2^(d+b)*H k := by
  induction b generalizing q with
  | zero =>
    induction d generalizing q with
    | zero =>
      have hh := center (peak_unit 2 k) (k:ℤ)
        (fun z hz => wave_parity 2 k 0 z (by simpa using hz)) q
      simpa [H,wave] using hh
    | succ d ih =>
      rw [← Nat.add_assoc,stepA,spread]
      have hh := ih (q-1); have hh' := ih (q+1)
      simp only [Nat.add_zero,pow_succ] at *
      nlinarith
  | succ b ih =>
    rw [stepB,spread]
    have hh := ih (q-w); have hh' := ih (q+w)
    rw [←Nat.add_assoc,pow_succ]
    nlinarith

theorem small_term (w : ℤ) (k j : ℕ) (hj : j ≤ 3) (q : ℤ) :
    term w (k+3) j q ≤ (k+3).choose j * (8*H k) := by
  have ht := extra w k (3-j) j q
  rw [Nat.sub_add_cancel hj] at ht
  simp only [term]
  rw [show k+3-j=k+(3-j) by omega]
  exact Nat.mul_le_mul_left _ ht

theorem axis_best (n j : ℕ) (hj : 2*j ≤ n-j) (ho : j%2=1) (q : ℤ) :
    term 2 n j q ≤ term 2 n j (ordinate n) := by
  have hh := center (peak_axis (n-j) j hj) ((n-j:ℕ)+2*(j:ℤ))
    (wave_parity 2 (n-j) j) q
  have he : (((n-j:ℕ):ℤ)+2*(j:ℤ))%2=ordinate n := by unfold ordinate; omega
  rw [he] at hh
  exact Nat.mul_le_mul_left _ hh

theorem central_row (n : ℕ) (hn : 12 ≤ n) (q : ℤ) :
    row 1 3 2 n 3 q ≤ axisMax n := by
  unfold axisMax
  rw [axis_eq,show 2*(n:ℤ)-(2*(n:ℤ)-3)=3 by ring]
  rw [(axis_rows _ _).2.2.2,(axis_rows _ _).2.2.2]
  exact add_le_add (axis_best n 3 (by omega) (by decide) q)
    (axis_best n 1 (by omega) (by decide) q)

theorem three (k : ℕ) :
    3*H k ≤ wave 2 k 3 ((k:ℤ)%2+2) := by
  rw [stepB 2 k 2,stepB 2 k 1,stepB 2 k 0]
  simp only [spread,H]
  ring_nf
  omega

theorem target_lo (k : ℕ) (hk : 12 ≤ k+3) :
    (k+3).choose 3 * (3*H k) ≤ axisMax (k+3) := by
  have hh := central_row (k+3) hk ((k:ℤ)%2+2)
  rw [(axis_rows _ _).2.2.2] at hh
  have ht := Nat.mul_le_mul_left ((k+3).choose 3) (three k)
  have he : k+3-3=k := by omega
  simp only [term,he] at hh
  omega

theorem binom_dom (n : ℕ) (hn : 12 ≤ n) :
    8*(n+n.choose 2) ≤ 3*n.choose 3 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+12 := ⟨n-12,by omega⟩
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (k+12) 2
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (k+12) 3
  norm_num [Nat.descFactorial,Nat.factorial] at h2 h3
  rw [show k+12-2=k+10 by omega] at h3
  nlinarith [Nat.zero_le (k^3),Nat.zero_le (k^2)]

theorem low_axis (k j : ℕ) (hk : 12 ≤ k+3) (hj : j ≤ 2) (q : ℤ) :
    term 2 (k+3) j q ≤ axisMax (k+3) := by
  apply le_trans (small_term 2 k j (by omega) q)
  apply le_trans _ (target_lo k hk)
  have hdom := binom_dom (k+3) hk
  have hcoef : (k+3).choose j ≤ k+3+(k+3).choose 2 := by
    interval_cases j <;> simp; omega
  calc
    _ = (8*(k+3).choose j)*H k := by ring
    _ ≤ (3*(k+3).choose 3)*H k := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem low_diag (k : ℕ) (hk : 12 ≤ k+3) (q : ℤ) :
    term 3 (k+3) 2 q + term 3 (k+3) 1 q ≤ axisMax (k+3) := by
  apply le_trans (add_le_add (small_term 3 k 2 (by decide) q) (small_term 3 k 1 (by decide) q))
  apply le_trans _ (target_lo k hk)
  rw [Nat.choose_one_right]
  calc
    _ = (8*((k+3)+(k+3).choose 2))*H k := by ring
    _ ≤ (3*(k+3).choose 3)*H k := Nat.mul_le_mul_right _ (binom_dom (k+3) hk)
    _ = _ := by ring

theorem layers (n : ℕ) (hn : 12 ≤ n) (x y : ℤ) (_hy : 0 ≤ y) (_hx : y ≤ x)
    (hout : 2*(n:ℤ)-3 ≤ x ∨ 3*(n:ℤ)-4 ≤ x+y) : ways n x y ≤ axisMax n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  rcases hout with ax|dg
  · rw [axis_eq]
    generalize hd : 2*((k+3:ℕ):ℤ)-x=d
    by_cases hz : d<0
    · rw [row_neg (by decide) (by decide) hz]; omega
    have hh : d ≤ 3 := by omega
    obtain ⟨h0,h1,h2,_⟩ := axis_rows (k+3) y
    interval_cases d
    · rw [h0]; exact low_axis k 0 hn (by decide) y
    · rw [h1]; exact low_axis k 1 hn (by decide) y
    · rw [h2]; exact low_axis k 2 hn (by decide) y
    · exact central_row (k+3) hn y
  · rw [diag_eq]
    generalize hd : 3*((k+3:ℕ):ℤ)-(x+y)=d
    by_cases hz : d<0
    · rw [row_neg (by decide) (by decide) hz]; omega
    have hh : d ≤ 4 := by omega
    obtain ⟨h0,h1,h2,h3,h4⟩ := diag_rows (k+3) (x-y)
    have ht := low_diag k hn (x-y)
    have hbase : term 3 (k+3) 0 (x-y)=term 2 (k+3) 0 (x-y) := rfl
    interval_cases d
    · rw [h0,hbase]; exact low_axis k 0 hn (by decide) (x-y)
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
    · rwa [h4]


end KnightCount

namespace KnightShell
open OMA.S_oeis_a242514

/-- Precomputed ordered path counts in the fundamental octant for lengths zero to eleven. -/
def packed : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x100000000000000000000000000000000
  | 2 => 0x1000000000000000200000002000000000000000200000000000000000000000000000002000000020000000000000008
  | 3 => 0x1000000000000000300000000000000000000000300000000000000060000000000000006000000000000000300000000000000060000000000000000000000090000000000000006000000000000001500000000000000000000000c00000000
  | 4 => 0x100000000000000040000000000000006000000000000000000000004000000000000000c00000000000000100000000000000006000000000000000c00000000000000120000000000000018000000080000000000000018000000000000001c00000000000000200000000000000034000000000000004e000000480000000000000054000000000000003600000000000000600000006000000000000000a8
  | 5 => 0x10000000000000005000000000000000a0000000000000000000000000000000000000005000000000000001400000000000000230000000000000028000000000000000a000000000000001e00000000000000320000000000000046000000000000000000000019000000000000003c000000000000005f00000000000000640000000000000055000000000000009100000000000000dc0000000000000000000000c8000000000000014a0000000000000154000000000000011800000000000001900000000000000000000001ea00000000000001cc00000000000002da00000000000000000000029400000000
  | 6 => 0x10000000000000006000000000000000f00000000000000140000000000000000000000000000000000000006000000000000001e0000000000000042000000000000005a0000000000000000000000000000000f000000000000003c000000000000007800000000000000b400000000000000d20000001400000000000000420000000000000096000000000000010a000000000000014a000000000000003c00000000000000c9000000000000018c000000000000025800000000000002d0000000f0000000000000021c00000000000003de00000000000004ce0000000000000258000000000000044700000000000005dc00000000000006fe000003fc0000000000000726000000000000088e00000000000008340000000000000b310000000000000dd400000cf80000000000000f780000000000000e1000000000000011d00000124800000000000016d0
  | 7 => 0x100000000000000070000000000000015000000000000002300000000000000000000000000000000000000000000000000000007000000000000002a000000000000007000000000000000b600000000000000d200000000000000000000000000000015000000000000006900000000000000fc00000000000001a400000000000002220000000000000000000000230000000000000093000000000000016500000000000002a000000000000003b8000000000000041a000000000000009300000000000001ce00000000000003f00000000000000651000000000000083b00000000000000000000024c000000000000057f0000000000000a6b0000000000000eee000000000000106800000000000006740000000000000d6d00000000000014190000000000001960000000000000000000000dc8000000000000181700000000000021a900000000000024180000000000001ce00000000000002abd000000000000368d0000000000000000000031c400000000000046690000000000004aa6000000000000468c00000000000058de00000000000000000000647d000000000000682e0000000000007fd500000000000000000000834000000000
  | 8 => 0x10000000000000008000000000000001c0000000000000038000000000000004600000000000000000000000000000000000000000000000000000008000000000000003800000000000000b0000000000000015000000000000001c000000000000000000000000000000000000000000000001c00000000000000a800000000000001dc0000000000000380000000000000050800000000000005b000000000000000000000003800000000000001200000000000000310000000000000062800000000000009a00000000000000bd00000000000000046000000000000015000000000000004140000000000000970000000000000105a00000000000016c000000000000019980000015000000000000005400000000000000d900000000000001ab000000000000029c8000000000000333000000000000005e800000000000010d800000000000025300000000000003db000000000000052cc0000000000005c50000011f00000000000002a700000000000004c90000000000000731000000000000089980000000000002b500000000000005ba800000000000095bc000000000000c6d8000000000000debe00006430000000000000b1a00000000000010bc00000000000013f28000000000000bb780000000000012c90000000000001857c000000000001b4a000012e50000000000001c2d80000000000021320000000000001e50600000000000270c0000000000002c2900002a1c000000000000317e000000000000315b000000000000380e000039f80000000000003fea8
  | 9 => 0x1000000000000000900000000000000240000000000000054000000000000007e000000000000000000000000000000000000000000000000000000000000000000000009000000000000004800000000000001050000000000000240000000000000037200000000000003f000000000000000000000000000000000000000000000002400000000000000fc000000000000033c00000000000006e40000000000000af80000000000000dc80000000000000000000000000000000000000054000000000000020100000000000006300000000000000d7d00000000000016ec0000000000001f020000000000002220000000000000007e00000000000002be00000000000008e5000000000000158d00000000000028260000000000003bd600000000000049560000000000000000000002f40000000000000b9a0000000000001fc800000000000041be0000000000006d8c000000000000932a000000000000a1700000000000000dec00000000000029ac0000000000005fc4000000000000ac44000000000000f8dc0000000000012c3c000000000000000000002f0a0000000000007668000000000000e32e0000000000016794000000000001d60a000000000001fde8000000000000801c00000000000112ec000000000001e006000000000002a7b60000000000032f8e0000000000000000000139080000000000024da40000000000039c54000000000004b65a00000000000517f800000000000287b80000000000045858000000000006097800000000000730c800000000000000000004a034000000000007143c000000000009284a000000000009d218000000000007e76200000000000ae49200000000000cf9c60000000000000000000c003c00000000000f8d4e0000000000109a8800000000001054a4000000000013604400000000000000000015268e000000000016722000000000001923d80000000000000000001a9be000000000
  | 10 => 0x1000000000000000a000000000000002d000000000000007800000000000000d200000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000a000000000000005a000000000000017200000000000003a200000000000006540000000000000834000000000000000000000000000000000000000000000000000000000000002d000000000000016800000000000005460000000000000ca800000000000016530000000000001ef00000000000002274000000000000000000000000000000000000007800000000000003520000000000000b9a0000000000001bb200000000000032fa0000000000004b3c0000000000005ab4000000000000000000000000000000d2000000000000054600000000000012700000000000002f080000000000005d84000000000000956a000000000000c53a000000000000d890000000fc000000000000065400000000000018f6000000000000475e0000000000009bbe00000000000112260000000000018c90000000000001d9e800000000000006900000000000001f1d00000000000061f8000000000000ea7e000000000001c098000000000002b86300000000000385e0000000000003d860000021fc000000000000754e000000000001339e000000000002743e000000000004192e000000000005bd88000000000006bf580000000000007bc000000000000161d9000000000003110a0000000000059bf500000000000879d800000000000ad0e800000000000bc430000170ac000000000003942c0000000000071e4400000000000bac840000000000103b78000000000012ff48000000000003ce100000000000082a2800000000000e9f70000000000015c42600000000001b792000000000001dd2d00008802c000000000010730400000000001a4b0400000000002412d8000000000029dfd800000000001101c000000000001debd800000000002c202c000000000037503c00000000003c0ff0001f8ccc000000000031e78c0000000000444a8000000000004f0ec0000000000033e91000000000004bf3de00000000005e70400000000000668d48004ddb4c000000000069f96000000000007a265000000000006effa00000000000898a46000000000095a2f40090234c0000000000a5e6dc0000000000a985d00000000000b88d1400beb0cc0000000000c91ec0
  | 11 => 0x1000000000000000b000000000000003700000000000000a5000000000000014a00000000000001ce000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000000000000006e00000000000001fa00000000000005960000000000000af50000000000000ffc000000000000120c000000000000000000000000000000000000000000000000000000000000003700000000000001ef000000000000082a00000000000015ea0000000000002ac100000000000041190000000000004fec000000000000000000000000000000000000000000000000000000a500000000000005330000000000001469000000000000358a0000000000006ac7000000000000aacd000000000000e02b000000000000f4ec0000000000000000000000000000014a000000000000097400000000000024230000000000006203000000000000cf530000000000016247000000000001f57200000000000254100000000000000000000001ce0000000000000cc300000000000033fe0000000000009a7900000000000162ec0000000000029303000000000003f7020000000000051bc10000000000058c8c0000000000000e2e000000000000431e000000000000dc6e00000000000226dc000000000004551c0000000000072b32000000000009ed4200000000000bac0c000000000000000000004dfd00000000000116de000000000002f5c100000000000661ac00000000000b436b000000000010be22000000000015218d000000000016ca4c0000000000013689000000000003989b000000000008529b00000000000fdfdb00000000001962cf00000000002269f8000000000028163a00000000000000000003eec2000000000009fb91000000000014b5ea000000000023a66f0000000000343a0700000000004170030000000000465ff000000000000b1012000000000018bd2a00000000002e022a0000000000486813000000000060ffdb00000000007061d00000000000000000001ad60f000000000036065a00000000005ac4a4000000000082b9ff0000000000a2448e0000000000add27000000000003a34eb000000000069a6770000000000a401690000000000d991d00000000000fb22b40000000000000000007335c00000000000bf4f5a0000000001116eac0000000001525b12000000000169aec80000000000cdc44000000000013c9dac0000000001a0c28c0000000001df95680000000000000000015182820000000001ddc7ec00000000024cc3a20000000002738d48000000000204b7ba0000000002a4f23600000000030a0656000000000000000002d8262c00000000038087220000000003b9e0440000000003b5560c0000000004413a440000000000000000048f71460000000004d7ce6400000000053b7ade0000000000000000058d551800000000
  | _ => 0

def lookup (n i : ℕ) := (packed n >>> (32*i)) % 4294967296

def counts (n : ℕ) : Array ℕ :=
  Array.ofFn (fun i : Fin ((2*n+1)*(2*n+2)/2) => lookup n i)

def tab (n x y : ℕ) : ℕ :=
  if x ≤ 2*n then lookup n (x*(x+1)/2+y) else 0

def tableZ (n : ℕ) (x y : ℤ) : ℕ :=
  tab n (max x.natAbs y.natAbs) (min x.natAbs y.natAbs)

def addMoves (f : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  f (x-2) (y-1) + f (x-2) (y+1) + f (x-1) (y-2) + f (x-1) (y+2) +
  f (x+1) (y-2) + f (x+1) (y+2) + f (x+2) (y-1) + f (x+2) (y+1)

def checkedTable (n : ℕ) : Prop :=
  (∀ (x : Fin (2*n+1)) (y : Fin (x.val+1)),
    tab n x y = (if n=0 then if (x:ℕ)=0 ∧ (y:ℕ)=0 then 1 else 0
      else addMoves (tableZ (n-1)) (x:ℕ) (y:ℕ)) ∧
    ((n<2 ∨ tab (n-2) x y=0) →
      tab n x y ≤ tableZ (max 5 n) (2*((max 5 n:ℕ):ℤ)-3) (ordinate (max 5 n)))) ∧
  (counts n).size = (2*n+1)*(2*n+2)/2


def upto (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => upto p n && p n

theorem atUpto {p : ℕ → Bool} {n k : ℕ} (h : upto p n = true) (hk : k < n) : p k=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : k=n
    · simpa [he] using h2
    · exact ih h1 (by omega)

def cell (n x y : ℕ) : Bool :=
  decide (tab n x y = (if n=0 then if x=0 ∧ y=0 then 1 else 0
      else addMoves (tableZ (n-1)) (x:ℤ) (y:ℤ)) ∧
      ((n<2 ∨ tab (n-2) x y=0) →
        tab n x y ≤ tableZ (max 5 n) (2*((max 5 n:ℕ):ℤ)-3) (ordinate (max 5 n))))

def scan (n : ℕ) := upto (fun x => upto (cell n x) (x+1)) (2*n+1)

theorem scan_sound {n : ℕ} (hh : scan n=true) : checkedTable n := by
  refine ⟨?_,by simp [counts]⟩
  intro x y
  exact of_decide_eq_true (atUpto (atUpto (p := fun x => upto (cell n x) (x+1)) hh x.isLt) y.isLt)
theorem checked0 : checkedTable 0 := scan_sound (by decide +kernel)
theorem checked1 : checkedTable 1 := scan_sound (by decide +kernel)
theorem checked2 : checkedTable 2 := scan_sound (by decide +kernel)
theorem checked3 : checkedTable 3 := scan_sound (by decide +kernel)
theorem checked4 : checkedTable 4 := scan_sound (by decide +kernel)
theorem checked5 : checkedTable 5 := scan_sound (by decide +kernel)
theorem checked6 : checkedTable 6 := scan_sound (by decide +kernel)
theorem checked7 : checkedTable 7 := scan_sound (by decide +kernel)
theorem checked8 : checkedTable 8 := scan_sound (by decide +kernel)
theorem checked9 : checkedTable 9 := scan_sound (by decide +kernel)
theorem checked10 : checkedTable 10 := scan_sound (by decide +kernel)
theorem checked11 : checkedTable 11 := scan_sound (by decide +kernel)

theorem checkedAll {n : ℕ} (h : n ≤ 11) : checkedTable n := by
  interval_cases n
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11

end KnightShell


namespace KnightShell
open OMA.S_oeis_a242514

theorem reflX (n : ℕ) (x y : ℤ) : ways n (-x) y = ways n x y := by
  induction n generalizing x y with
  | zero => simp [ways]
  | succ n ih =>
    simp only [ways, show -x - 2 = -(x+2) by omega, show -x - 1 = -(x+1) by omega,
      show -x + 1 = -(x-1) by omega, show -x + 2 = -(x-2) by omega, ih]
    omega

theorem swapXY (n : ℕ) (x y : ℤ) : ways n y x = ways n x y := by
  induction n generalizing x y with
  | zero => simp [ways, and_comm]
  | succ n ih =>
    unfold ways
    conv_lhs => simp only [ih (x-1) (y-2), ih (x+1) (y-2), ih (x-2) (y-1),
      ih (x+2) (y-1), ih (x-2) (y+1), ih (x+2) (y+1), ih (x-1) (y+2), ih (x+1) (y+2)]
    omega

theorem reflY (n : ℕ) (x y : ℤ) : ways n x (-y) = ways n x y := by
  rw [swapXY n (-y) x, reflX, swapXY n x y]

theorem canon (n : ℕ) (x y : ℤ) :
    ways n x y = ways n (max |x| |y|) (min |x| |y|) := by
  have hx : ways n x y = ways n |x| y := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,reflX]
  have hy : ways n |x| y = ways n |x| |y| := by
    rcases le_or_gt 0 y with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,reflY]
  rw [hx, hy]
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,min_eq_left h,swapXY]
  · rw [max_eq_left h,min_eq_right h]

theorem bounds {n : ℕ} {x y : ℤ} (hp : 0 < ways n x y) :
    x ≤ 2*(n:ℤ) ∧ y ≤ 2*(n:ℤ) ∧ (x+y)%2=(n:ℤ)%2 := by
  induction n generalizing x y with
  | zero =>
    simp only [ways] at hp
    split at hp <;> simp_all
  | succ n ih =>
    have addpos (u v : ℕ) : 0<u+v ↔ 0<u ∨ 0<v := by omega
    simp only [ways, addpos] at hp
    push_cast
    rcases hp with ((((((h|h)|h)|h)|h)|h)|h)|h <;> have hh := ih h <;> omega

end KnightShell


namespace KnightShell
open OMA.S_oeis_a242514

theorem zeroOutside {n x y : ℕ} (hn : n ≤ 11) (hx : 2*n < x) : tab n x y = 0 := by
  simp [tab,show ¬x ≤ 2*n by omega]

theorem table_eq {n : ℕ} (hn : n ≤ 11) (x y : ℤ) : ways n x y = tableZ n x y := by
  induction n generalizing x y with
  | zero =>
    have zz (x y : ℕ) (hy : y ≤ x) : ways 0 x y = tab 0 x y := by
      by_cases h : x=0
      · have : y=0 := by omega
        subst x; subst y; decide
      · rw [zeroOutside (by decide) (by omega)]
        simp [ways,h]
    rw [canon]
    simpa [tableZ, Nat.cast_max, Nat.cast_min, Int.natCast_natAbs] using
      zz (max x.natAbs y.natAbs) (min x.natAbs y.natAbs) min_le_max
  | succ n ih =>
    have inside (xx yy : ℕ) (hy : yy ≤ xx) : ways (n+1) xx yy = tab (n+1) xx yy := by
      by_cases h : xx ≤ 2*(n+1)
      · have r := ((checkedAll hn).1 ⟨xx,by omega⟩ ⟨yy,by change yy<xx+1; omega⟩).1
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at r
        change addMoves (ways n) xx yy = _
        rw [r]
        unfold addMoves
        simp only [ih (by omega)]
      · rw [zeroOutside hn (by omega)]
        by_contra hpos
        have hh := (bounds (show 0 < ways (n+1) xx yy by omega)).1
        omega
    rw [canon]
    simpa [tableZ, Nat.cast_max, Nat.cast_min, Int.natCast_natAbs] using
      inside (max x.natAbs y.natAbs) (min x.natAbs y.natAbs) min_le_max

theorem reach3 (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x) (hh : x ≤ 6)
    (hs : x+y ≤ 9) (hc : (x+y)%2=1) : 0 < ways 3 x y := by
  rw [table_eq (by decide : 3 ≤ 11)]
  have hx0 : 0 ≤ x := by omega
  interval_cases x
  · omega
  · have h : y=0 := by omega
    rcases h with rfl <;> decide
  · have h : y=1 := by omega
    rcases h with rfl <;> decide
  · have h : y=0 ∨ y=2 := by omega
    rcases h with rfl | rfl <;> decide
  · have h : y=1 ∨ y=3 := by omega
    rcases h with rfl | rfl <;> decide
  · have h : y=0 ∨ y=2 ∨ y=4 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  · have h : y=1 ∨ y=3 := by omega
    rcases h with rfl | rfl <;> decide

theorem full {n : ℕ} (hn : 3 ≤ n) (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x)
    (hh : x ≤ 2*(n:ℤ)) (hs : x+y ≤ 3*(n:ℤ)) (hc : (x+y)%2=(n:ℤ)%2) :
    0 < ways n x y := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base => exact reach3 x y hy hx (by omega) (by omega) (by omega)
  | succ n hn ih =>
    let a := x-2
    let b := y-1
    have ha : |a| ≤ 2*(n:ℤ) := by dsimp [a]; rw [abs_le]; omega
    have hb : |b| ≤ 2*(n:ℤ) := by dsimp [b]; rw [abs_le]; omega
    have hab : |a|+|b| ≤ 3*(n:ℤ) := by
      dsimp [a,b]; simp only [abs,max_def]; split <;> split <;> omega
    have hp : (max |a| |b| + min |a| |b|)%2 = (n:ℤ)%2 := by
      rw [max_add_min]; dsimp [a,b]; simp only [abs,max_def]; split <;> split <;> omega
    have hm := ih (max |a| |b|) (min |a| |b|) (le_min (abs_nonneg _) (abs_nonneg _))
      (by exact le_trans (min_le_left _ _) (le_max_left _ _)) (max_le ha hb) (by rwa [max_add_min]) hp
    rw [← canon] at hm
    dsimp [a,b] at hm
    simp only [ways]; omega

theorem inc (n : ℕ) : axisMax n ≤ axisMax (n+1) := by
  unfold axisMax
  rw [ways]
  push_cast
  have ha : 2*((n:ℤ)+1)-3-2=2*(n:ℤ)-3 := by omega
  rw [ha]
  have ho : ordinate (n+1)-1=ordinate n ∨ ordinate (n+1)+1=ordinate n := by
    unfold ordinate; omega
  rcases ho with h|h <;> rw [h] <;> omega

theorem monotoneMax : Monotone axisMax := monotone_nat_of_le_succ inc

theorem smallMax {m : ℕ} (hm : m ≤ 11) {x y : ℤ} (hs : Shortest m x y)
    (hy : 0 ≤ y) (hx : y ≤ x) : ways m x y ≤ axisMax (max 5 m) := by
  lift x to ℕ using (by omega)
  lift y to ℕ using hy
  have hb := (bounds hs.1).1
  have hxy : y ≤ x := by omega
  have hbound : x ≤ 2*m := by omega
  have ht (i : ℕ) (hi : i ≤ 11) : ways i x y = tab i x y := by
    rw [table_eq hi]
    simp [tableZ,max_eq_left hxy,min_eq_right hxy]
  have hr := ((checkedAll hm).1 ⟨x,by omega⟩ ⟨y,by change y<x+1; omega⟩).2
  have hprev : m<2 ∨ tab (m-2) x y=0 := by
    by_cases h : m < 2
    · exact Or.inl h
    · exact Or.inr ((ht (m-2) (by omega)).symm.trans (hs.2 _ (by omega)))
  unfold axisMax
  rw [ht m hm, table_eq (by omega : max 5 m ≤ 11)]
  exact hr hprev

theorem finish (layers : ∀ (n : ℕ), 12 ≤ n → ∀ x y : ℤ, 0 ≤ y → y ≤ x →
    (2*(n:ℤ)-3 ≤ x ∨ 3*(n:ℤ)-4 ≤ x+y) → ways n x y ≤ axisMax n) :
    ∀ n : ℕ, 5 ≤ n →
    Shortest n (2*(n:ℤ)-3) (ordinate n) ∧
    ∀ (m : ℕ), m ≤ n → ∀ x y : ℤ, Shortest m x y → ways m x y ≤ axisMax n := by
  intro n hn
  have seed : 0 < axisMax 5 := by
    unfold axisMax; rw [table_eq (by decide : 5 ≤ 11)]; decide
  have pos : 0 < axisMax n := lt_of_lt_of_le seed (monotoneMax hn)
  constructor
  · refine ⟨pos,?_⟩
    intro m hm
    by_contra h
    have hm' := bounds (show 0 < ways m (2*(n:ℤ)-3) (ordinate n) by omega)
    have hn' := (bounds pos).2.2
    omega
  · intro m hm x y sh
    let X := max |x| |y|
    let Y := min |x| |y|
    have Hy : 0 ≤ Y := le_min (abs_nonneg _) (abs_nonneg _)
    have Hx : Y ≤ X := min_le_max
    have sh' : Shortest m X Y :=
      ⟨by rw [← canon]; exact sh.1, fun j hj => by rw [← canon]; exact sh.2 _ hj⟩
    rw [canon]; change ways m X Y ≤ _
    by_cases sm : m ≤ 11
    · exact (smallMax sm sh' Hy Hx).trans (monotoneMax (by omega))
    · apply le_trans _ (monotoneMax hm)
      apply layers m (by omega) X Y Hy Hx
      by_contra! h
      have hpar := (bounds sh'.1).2.2
      have hp := full (n:=m-2) (by omega) X Y Hy Hx (by omega) (by omega) (by omega)
      have hz := sh'.2 (m-2) (by omega)
      omega

end KnightShell

namespace SquareKnights
open OMA.S_oeis_a242514 KnightCount

lemma dxdy (d : ℕ) : dx d+dy d=3*(d:ℤ)-4 ∧ dx d-dy d=(d:ℤ)%2 := by
  obtain ⟨k,h|h⟩ : ∃ k,d=2*k ∨ d=2*k+1 := ⟨d/2,by omega⟩
  all_goals subst d;unfold dx dy;push_cast;constructor <;> omega
lemma diag_repr (d : ℕ) : diagCount d=term 3 d 2 ((d:ℤ)%2)+term 3 d 1 ((d:ℤ)%2) := by
  unfold diagCount
  rw [diag_eq,(dxdy d).1,(dxdy d).2,show 3*(d:ℤ)-(3*d-4)=4 by ring,(diag_rows _ _).2.2.2.2]
lemma diag_mono : Monotone diagCount := by
  apply monotone_nat_of_le_succ
  intro d
  unfold diagCount
  rw [ways]
  have e : (dx (d+1)-2=dx d ∧ dy (d+1)-1=dy d) ∨ (dx (d+1)-1=dx d ∧ dy (d+1)-2=dy d) := by
    unfold dx dy;push_cast;omega
  rcases e with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] <;> omega
lemma peakSix {f : ℤ→ℕ} (hf : Peak f) : Peak (spread 3 ((spread 1)^[6] f)) := by
  have hs : ∀ q, ((spread 1)^[6] f) (-q)=((spread 1)^[6] f) q :=
    ((peakA (peakA (peakA (peakA (peakA (peakA hf))))))).1
  refine ⟨symSpread hs 3,?_⟩
  intro q hq
  have a:=compareEnds hf 9 q (by decide) hq
  have b:=compareEnds hf 7 q (by decide) hq
  have c:=compareEnds hf 5 q (by decide) hq
  have d:=compareEnds hf 3 q (by decide) hq
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,spread]
  ring_nf at *
  omega
lemma peakDiag (a b : ℕ) (h:6*b≤ a) : Peak (wave 3 a b) := by
  induction b generalizing a with
  | zero => exact peak_unit _ _
  | succ b ih =>
    obtain ⟨k,rfl⟩ : ∃ k,a=k+6:=⟨a-6,by omega⟩
    rw [stepB]
    repeat' rw [stepA]
    exact peakSix (ih k (by omega))

lemma term_peak (m j : ℕ) (hj:j≤ m) (hl:6*j≤ m-j) (q : ℤ) :
    term 3 m j q≤ term 3 m j ((m:ℤ)%2) := by
  have b:=center (peakDiag (m-j) j hl) (((m-j:ℕ):ℤ)+3*(j:ℤ)) (wave_parity 3 (m-j) j) q
  rw [show (((m-j:ℕ):ℤ)+3*(j:ℤ))%2=(m:ℤ)%2 by omega] at b
  exact Nat.mul_le_mul_left _ b

lemma Hgrow (k : ℕ) : H k≤ H (k+1) := by
  unfold H;rw [stepA,spread]
  have ee : (((k+1:ℕ):ℤ)%2-1=(k:ℤ)%2) ∨ (((k+1:ℕ):ℤ)%2+1=(k:ℤ)%2) := by omega
  rcases ee with h|h <;> rw [h] <;> omega
lemma Hpair (k : ℕ) : 2*H k≤ H (k+2) := by
  unfold H
  rw [stepA,stepA];simp only [spread]
  rw [show ((k+2:ℕ):ℤ)%2=(k:ℤ)%2 by omega]
  ring_nf
  omega
lemma diag_lo (k : ℕ) : (k+2).choose 2*(2*H k)≤ diagCount (k+2) := by
  rw [diag_repr]
  have e:2*H k≤ wave 3 k 2 (((k+2:ℕ):ℤ)%2) := by
    rw [stepB 3 k 1,stepB 3 k 0]
    simp only [spread]
    rw [show ((k+2:ℕ):ℤ)%2=(k:ℤ)%2 by omega]
    change 2*wave 3 k 0 ((k:ℤ)%2) ≤ _
    ring_nf;omega
  have l:=Nat.mul_le_mul_left ((k+2).choose 2) e
  simp only [term,show k+2-2=k by omega]
  omega
lemma diag0 (k : ℕ) (q : ℤ) : term 3 (k+2) 0 q ≤ diagCount (k+2) := by
  by_cases hk:k=0
  · subst k;simp [term,wave,Function.iterate_succ_apply',spread,impulse,diag_repr];split_ifs <;> omega
  have h₁:=extra 3 k 2 0 q
  have hh : 2≤(k+2).choose 2 := by
    have hh:=Nat.choose_le_choose 2 (show 3≤ k+2 by omega)
    norm_num at hh;omega
  apply le_trans _ (diag_lo k)
  simp only [term,Nat.choose_zero_right,Nat.sub_zero,one_mul]
  simpa only [Nat.add_zero,show 2^2=4 by decide] using h₁.trans (show 4*H k≤(k+2).choose 2*(2*H k) by nlinarith [Nat.mul_le_mul_right (H k) hh])

end SquareKnights

namespace SquareKnights
open OMA.S_oeis_a242514 KnightCount

def bin (n k : ℕ) := if k≤ n then n.factorial/(k.factorial*(n-k).factorial) else 0
lemma bin_eq (n k : ℕ) : bin n k=n.choose k := by
  by_cases h:k≤ n
  · simp [bin,h,Nat.choose_eq_factorial_div_factorial h]
  · simp [bin,h,Nat.choose_eq_zero_of_lt (by omega : n< k)]
def pick (n : ℕ) (i : ℤ) := if 0≤ i then bin n i.toNat else 0
lemma pick_succ (n : ℕ) (i : ℤ) : pick (n+1) i=pick n (i-1)+pick n i := by
  by_cases hi:i<0
  · simp only [pick,if_neg (show ¬0≤ i by omega),if_neg (show ¬0≤ i-1 by omega),zero_add]
  by_cases iz:i=0
  · subst i;simp [pick,bin_eq]
  have ne : 0≤ i := by omega
  have ne' : 0≤ i-1 := by omega
  simp only [pick,if_pos ne,if_pos ne',bin_eq]
  have eq : i.toNat=(i-1).toNat+1 := by omega
  rw [eq,Nat.choose_succ_succ]

def simple (n : ℕ) (q : ℤ) := if ((n:ℤ)+q)%2=0 then pick n (((n:ℤ)+q)/2) else 0
lemma unit (w : ℤ) (n : ℕ) (q : ℤ) : wave w n 0 q = simple n q := by
  induction n generalizing q with
  | zero =>
    change impulse q=_
    by_cases h:q=0
    · subst q;decide
    unfold impulse simple pick
    rw [if_neg h]
    simp only [Nat.cast_zero,zero_add,bin_eq]
    split_ifs with h1 h2
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    all_goals rfl
  | succ n ih =>
    rw [stepA,spread,ih,ih];unfold simple
    push_cast
    by_cases h:((n:ℤ)+1+q)%2=0
    · rw [if_pos h,if_pos (by omega),if_pos (by omega),pick_succ]
      congr 2 <;> omega
    · rw [if_neg h,if_neg (by omega),if_neg (by omega)]
def evalWave (w : ℤ) (a : ℕ) : ℕ → ℤ → ℕ
  | 0,q => simple a q
  | b+1,q => evalWave w a b (q-w)+evalWave w a b (q+w)
lemma wave_eval (w : ℤ) (a b : ℕ) (q : ℤ) : wave w a b q=evalWave w a b q := by
  induction b generalizing q with
  | zero => exact unit _ _ _
  | succ b ih => rw [stepB,spread,ih,ih];rfl

def et (w : ℤ) (d j : ℕ) (q : ℤ) := bin d j*evalWave w (d-j) j q
lemma term_eval (w : ℤ) (d j : ℕ) (q : ℤ) : term w d j q=et w d j q := by
  unfold term et;rw [bin_eq,wave_eval]
def evAx (d : ℕ) := et 2 d 3 (ordinate d)+et 2 d 1 (ordinate d)
def evDiag (d : ℕ) := et 3 d 2 ((d:ℤ)%2)+et 3 d 1 ((d:ℤ)%2)
lemma axis_val (d : ℕ) : axisMax d=evAx d := by
  unfold axisMax evAx
  rw [axis_eq,show 2*(d:ℤ)-(2*d-3)=3 by ring,(axis_rows _ _).2.2.2,term_eval,term_eval]

end SquareKnights

namespace SquareKnights
open OMA.S_oeis_a242514 KnightCount
lemma Hsteps (k t : ℕ) : 2^t*H k ≤ H (k+2*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,show k+2*(t+1)=(k+2*t)+2 by omega]
    have := Hpair (k+2*t)
    nlinarith [Nat.mul_le_mul_left 2 ih]
lemma Hgap {k j : ℕ} (h:k≤ j) : 2^((j-k)/2)*H k ≤ H j := by
  exact (Hsteps k ((j-k)/2)).trans ((monotone_nat_of_le_succ Hgrow) (by omega))
lemma expRank (t : ℕ) (ht:9≤ t) : 24*t+24≤2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ];omega

lemma chooseRank {m D : ℕ} (hm:64≤ m) (hd:m≤ D) :
    m.choose 3+m≤ m*D.choose 2 := by
  have h3:=Nat.descFactorial_eq_factorial_mul_choose m 3
  have h2:=Nat.descFactorial_eq_factorial_mul_choose m 2
  norm_num [Nat.descFactorial,Nat.factorial] at h2 h3
  have cm:=Nat.choose_le_choose 2 hd
  have ca:=Nat.choose_le_choose 2 (show 3≤ m by omega)
  norm_num at ca
  have a:m-1+1=m := by omega
  have b:m-2+2=m := by omega
  have hh : 3*m.choose 3=(m-2)*m.choose 2 := by
    subst_vars
    nlinarith only [h2,h3,congrArg (fun x=> (m-2)*x) h2]
  nlinarith [Nat.mul_le_mul_left m cm,Nat.mul_le_mul_left m ca,
    Nat.mul_le_mul_right (m.choose 2) (show m-2≤ m by omega)]
lemma axis_large {m D : ℕ} (hm:64≤ m) (hd:4*m≤3*D+4) : axisMax m≤ diagCount D := by
  obtain ⟨k,rfl⟩ : ∃k,m=k+3 := ⟨m-3,by omega⟩
  obtain ⟨j,rfl⟩ : ∃j,D=j+2 := ⟨D-2,by omega⟩
  have hmono : k+3≤ j+2 := by omega
  have coeff:=chooseRank hm hmono
  have gap:=Hgap (k:=k) (j:=j) (by omega)
  let t:=(j-k)/2
  have te:9≤ t := by dsimp [t];omega
  have ex:=expRank t te
  have dlim : 4*(k+3)≤2^t := by dsimp [t] at *;omega
  have ine : 8*((k+3).choose 3+(k+3))≤ 2*(j+2).choose 2*2^t := by
    nlinarith [Nat.mul_le_mul_right ((j+2).choose 2) dlim]
  have b3:=small_term 2 k 3 (by decide) (ordinate (k+3))
  have b1:=small_term 2 k 1 (by decide) (ordinate (k+3))
  rw [Nat.choose_one_right] at b1
  unfold axisMax
  rw [axis_eq,show 2*((k+3:ℕ):ℤ)-(2*((k+3:ℕ):ℤ)-3)=3 by ring,(axis_rows _ _).2.2.2]
  apply le_trans _ (diag_lo j)
  change 2^t*H k≤ H j at gap
  nlinarith only [b3,b1,Nat.mul_le_mul_right (H k) ine,Nat.mul_le_mul_left (2*(j+2).choose 2) gap]
end SquareKnights

namespace SquareKnights
open OMA.S_oeis_a242514 KnightCount KnightShell
def minD (m : ℕ) := (4*m-2)/3
lemma diag_val (d : ℕ) : diagCount d=evDiag d := by rw [diag_repr,evDiag,term_eval,term_eval]

/-- The supplied endpoints at all radii below the coarse exponential crossover. -/
lemma smallAx (m : ℕ) (h : 5≤ m) (hm:m<64) : axisMax m ≤ diagCount (minD m) := by
  have ck : upto (fun m=> decide (5≤ m → evAx m≤ evDiag (minD m))) 64=true := by decide +kernel
  rw [axis_val,diag_val]
  exact (of_decide_eq_true (atUpto ck hm)) h

lemma smallDg (m : ℕ) (hm:5≤ m) (h':m<14) (q : ℤ) (hq:0≤ q) (hQ:q≤2*(m:ℤ)) :
    term 3 m 0 q ≤ diagCount m ∧ term 3 m 2 q+term 3 m 1 q ≤ diagCount m := by
  have ck : upto (fun m=> upto (fun q=> decide (5≤ m →
    et 3 m 0 q ≤ evDiag m ∧ et 3 m 2 q+et 3 m 1 q≤ evDiag m)) (2*m+1)) 14 = true := by decide +kernel
  lift q to ℕ using hq
  rw [diag_val,term_eval,term_eval,term_eval]
  exact (of_decide_eq_true (atUpto (atUpto (p:=fun m=> upto (fun q=> decide (5≤ m →
    et 3 m 0 q ≤ evDiag m ∧ et 3 m 2 q+et 3 m 1 q≤ evDiag m)) (2*m+1)) ck h') (k:=q) (by omega))) hm

lemma tiny {m : ℕ} (hm:m<5) {x y : ℤ} (hy:0≤ y) (hx:y≤ x) (sh:Shortest m x y) :
    ways m x y≤ diagCount 5 := by
  have ck : upto (fun m=> upto (fun x=> upto (fun y=> decide ((m<2 ∨ tab (m-2) x y=0) → tab m x y≤85)) (x+1)) (2*m+1)) 5=true := by decide +kernel
  have bx:=(bounds sh.1).1
  lift x to ℕ using (by omega)
  lift y to ℕ using hy
  have hxy:y≤ x := by omega
  have tt (i : ℕ) (hi:i≤11) : ways i x y=tab i x y := by
    rw [table_eq hi];simp [tableZ,max_eq_left hxy,min_eq_right hxy]
  have prev : m<2 ∨ tab (m-2) x y=0 := by
    by_cases hh:m<2
    · exact Or.inl hh
    · exact Or.inr ((tt _ (by omega)).symm.trans (sh.2 _ (by omega)))
  rw [tt m (by omega),diag_val,show evDiag 5=85 by decide +kernel]
  let cell := fun m x y:ℕ=> decide ((m<2 ∨ tab (m-2) x y=0) → tab m x y≤85)
  have cm:=atUpto (p:=fun m=> upto (fun x=> upto (cell m x) (x+1)) (2*m+1)) ck hm
  have cx:=atUpto (p:=fun x=> upto (cell m x) (x+1)) cm (k:=x) (by omega)
  exact (of_decide_eq_true (atUpto cx (k:=y) (by omega))) prev

end SquareKnights

namespace SquareKnights
open OMA.S_oeis_a242514 KnightCount KnightShell
lemma sumBound {m : ℕ} {x y : ℤ} (h:0< ways m x y) : x+y≤3*(m:ℤ) := by
  by_contra! hh
  rw [diag_eq,row_neg (by decide) (by decide) (by omega)] at h
  omega
lemma attained {N : ℕ} (hn:5< N) : |dx (radius N)|≤(N:ℤ) ∧ |dy (radius N)|≤(N:ℤ) ∧
    Shortest (radius N) (dx (radius N)) (dy (radius N)) := by
  let d:=radius N
  have dr : d=(2*N+4)/3 := rfl
  have dbase : 5≤ d := by omega
  have hsum:=(dxdy d).1
  have xpos : 0≤ dx d := by unfold dx;omega
  have ypos : 0≤ dy d := by unfold dy;omega
  have yx:dy d≤ dx d := by have:=(dxdy d).2;omega
  change |dx d| ≤ _ ∧ |dy d| ≤ _ ∧ Shortest d _ _
  rw [abs_of_nonneg xpos,abs_of_nonneg ypos]
  have xN:dx d≤(N:ℤ) := by unfold dx;omega
  refine ⟨xN,by omega,?_,?_⟩
  · apply full (by omega) _ _ ypos yx (by unfold dx;omega) (by omega) (by omega)
  intro m hm
  by_contra hh
  have hpos : 0< ways m (dx d) (dy d) := Nat.pos_of_ne_zero hh
  change m<d at hm
  have b:=sumBound hpos
  have pa:=(bounds hpos).2.2
  omega

lemma diagonal_bound {m : ℕ} (hm:5≤ m) (x y : ℤ) (hy:0≤ y) (hx:y≤ x)
    (sm : Shortest m x y) (hd:3*(m:ℤ)-4≤ x+y) : ways m x y≤ diagCount m := by
  let q:=x-y
  have qc : 0≤ q := by dsimp [q];omega
  have qu : q≤2*(m:ℤ) := by have:=(bounds sm.1).1;dsimp [q];omega
  have c : term 3 m 0 q ≤ diagCount m ∧ term 3 m 2 q+term 3 m 1 q≤ diagCount m := by
    by_cases hh:m<14
    · exact smallDg m hm hh q qc qu
    have eq:m=m-2+2 := by omega
    constructor
    · conv_lhs => rw [eq]
      exact (diag0 (m-2) q).trans_eq (congrArg diagCount eq.symm)
    · rw [diag_repr];exact add_le_add (term_peak m 2 (by omega) (by omega) q) (term_peak m 1 (by omega) (by omega) q)
  have hs:=sumBound sm.1
  have hh:3*(m:ℤ)-(x+y) = 0 ∨ 3*(m:ℤ)-(x+y)=2 ∨ 3*(m:ℤ)-(x+y)=4 := by
    have hp:=(bounds sm.1).2.2;omega
  rw [diag_eq]
  change row 2 4 3 m _ q≤_
  obtain ⟨c0,_,c2,_,c4⟩:=diag_rows m q
  rcases hh with hh|hh|hh
  · rw [hh,c0];exact c.1
  · rw [hh,c2];omega
  · rw [hh,c4];exact c.2

lemma main_octant {N m : ℕ} (hn:5< N) (x y : ℤ) (hy:0≤ y) (hx:y≤ x) (xN:x≤(N:ℤ))
    (sm:Shortest m x y) : ways m x y ≤ diagCount (radius N) := by
  have dr : radius N=(2*N+4)/3 := rfl
  have d5 : 5≤ radius N := by omega
  by_cases tiny':m<5
  · exact (tiny tiny' hy hx sm).trans (diag_mono d5)
  by_cases ax:2*(m:ℤ)-3≤ x
  · have ball:=((KnightShell.finish KnightCount.layers m (by omega)).2 m le_rfl x y sm)
    have hd : 4*m≤3*radius N+4 := by omega
    apply ball.trans
    by_cases mb:m<64
    · apply (smallAx m (by omega) mb).trans (diag_mono _)
      unfold minD;omega
    exact axis_large (by omega) hd
  have dg : 3*(m:ℤ)-4≤ x+y := by
    by_contra! hh
    have hpar:= (bounds sm.1).2.2
    have hp:=full (n:=m-2) (by omega) x y hy hx (by omega) (by omega) (by omega)
    have hz:=sm.2 (m-2) (by omega)
    omega
  exact (diagonal_bound (by omega) x y hy hx sm dg).trans (diag_mono (by omega))
theorem result : Statement := by
  intro N hn
  obtain ⟨hx,hy,hp⟩:=attained hn
  refine ⟨hx,hy,hp,?_⟩
  intro x y bx byy m sm
  have sh : Shortest m (max |x| |y|) (min |x| |y|) :=
    ⟨by rw [←canon];exact sm.1, fun j hj=> by rw [←canon];exact sm.2 _ hj⟩
  rw [canon]
  exact main_octant hn _ _ (le_min (abs_nonneg _) (abs_nonneg _)) min_le_max (max_le bx byy) sh
end SquareKnights

theorem OMA.solution : type_of% @OMA.S_oeis_a242514.main := SquareKnights.result
