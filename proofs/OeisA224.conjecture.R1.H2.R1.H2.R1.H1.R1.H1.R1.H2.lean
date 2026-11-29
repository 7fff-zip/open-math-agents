import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! For exponents one and two, cancelling the three factors of the form
`p + 1` gives `64 * (N² - 1) = k * L * (L - 8)`. Each factor of `L / N`
is either `1 + 1/p` or `1 - 1/p + 2/p²`. Monotonicity gives outward-rounded
integer bounds for these ratios on intervals, including unbounded intervals.

The four tables below specify covers of the ordered prime triples. The kernel
checks each box using the resulting integer interval for `k`, the equation
modulo the smallest prime, or exact divisibility on a singleton. -/

namespace A224Box

def mass (p : ℕ) (d : Bool) := if d then p*p else p

def cnt (p : ℕ) (d : Bool) := if d then p*(p-1)+2 else p+1

def scale : ℕ := 2^80

lemma simplifyFactor (p e : ℕ) (hp : 3 ≤ p) (he : 0 < e) (he' : e ≤ 2) :
    p ^ e = mass p (e == 2) ∧
    p*p^e+(if Even e then p+2 else 2*p+1) = (p+1)*cnt p (e == 2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl <;>
    constructor <;> norm_num [cnt, mass, show 3+i-1 = 2+i by omega] <;> ring

lemma cancelEq (A L N k : ℕ) (hA : 0 < A)
    (h : (8*A)^2*(N^2-1) = k*(A*L)*(A*L-8*A)) :
    64*(N^2-1) = k*L*(L-8) := by
  rw [show 8*A=A*8 by ring, ←Nat.mul_sub_left_distrib] at h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hA 2 : 0 < A^2)
  linear_combination (norm := ring) h

lemma stepMono (a b : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) :
    cnt a true * mass b true ≤ cnt b true * mass a true := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [cnt, mass, if_true]
  rw [show 4+i-1=3+i by omega, show 4+i+j-1=3+i+j by omega]
  ring_nf
  omega

lemma oneMono (a b : ℕ) (hab : a ≤ b) :
    cnt b false * mass a false ≤ cnt a false * mass b false := by
  simp [cnt, mass]
  nlinarith

lemma cnt_le (p : ℕ) (hp : 3 ≤ p) : cnt p true ≤ mass p true := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  simp [cnt, mass, show 3+i-1=2+i by omega]
  nlinarith

lemma cnt_lo (p : ℕ) (hp : 3 ≤ p) : 7*mass p true ≤ 8*cnt p true := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  simp [cnt, mass, show 3+i-1=2+i by omega]
  cases i with
  | zero => decide
  | succ i => nlinarith

def lowAt (p : ℕ) (d : Bool) := scale*cnt p d / mass p d

def highAt (p : ℕ) (d : Bool) := scale*cnt p d / mass p d + 1

def low (a b : ℕ) (d : Bool) :=
  if d then
    if a = b ∨ 4 ≤ a then lowAt a true else 7*scale/8
  else if b = 0 then scale else lowAt b false

def high (a b : ℕ) (d : Bool) :=
  if d then
    if b = 0 then scale else if a = b ∨ 4 ≤ a then highAt b true else scale
  else highAt a false

def InRange (p a b : ℕ) : Prop := a ≤ p ∧ (b = 0 ∨ p ≤ b)

lemma mass_pos {p : ℕ} (d : Bool) (hp : 0 < p) : 0 < mass p d := by
  cases d <;> simp [mass, hp]

lemma atLow {p t : ℕ} (d : Bool) (ht : 0 < t)
    (h : cnt t d * mass p d ≤ cnt p d * mass t d) :
    lowAt t d * mass p d ≤ scale*cnt p d := by
  apply Nat.le_of_mul_le_mul_right _ (mass_pos d ht)
  calc
    _ = (scale * cnt t d / mass t d * mass t d) * mass p d := by unfold lowAt; ring
    _ ≤ (scale * cnt t d) * mass p d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left scale h

lemma atHigh {p t : ℕ} (d : Bool) (ht : 0 < t)
    (h : cnt p d * mass t d ≤ cnt t d * mass p d) :
    scale*cnt p d ≤ highAt t d * mass p d := by
  apply Nat.le_of_mul_le_mul_right _ (mass_pos d ht)
  calc
    _ ≤ (scale * cnt t d) * mass p d := by
      simpa only [mul_assoc] using Nat.mul_le_mul_left scale h
    _ ≤ ((scale * cnt t d / mass t d + 1) * mass t d) * mass p d :=
      Nat.mul_le_mul_right _ (by simpa only [Nat.mul_comm (mass t d)] using
        (Nat.lt_mul_div_succ (scale * cnt t d) (mass_pos d ht)).le)
    _ = _ := by unfold highAt; ring

lemma localBounds {p a b : ℕ} (d : Bool) (ha : 3 ≤ a) (hr : InRange p a b) :
    low a b d * mass p d ≤ scale * cnt p d ∧
    scale * cnt p d ≤ high a b d * mass p d := by
  obtain ⟨hl,hu⟩ := hr
  have hp : 3 ≤ p := ha.trans hl
  cases d
  · simp only [low, high, Bool.false_eq_true, if_false]
    refine ⟨?_,atHigh false (by omega) (oneMono _ _ hl)⟩
    split
    · exact Nat.mul_le_mul_left _ (by simp [cnt, mass])
    · apply atLow false (by omega) (oneMono _ _ (by omega))
  · simp only [low, high, if_true]
    have generalHi := Nat.mul_le_mul_left scale (cnt_le p hp)
    constructor
    · split
      next h =>
        apply atLow true (by omega)
        rcases h with h | h
        · have heq : p = a := by omega
          simp [heq]
        · exact stepMono _ _ h hl
      next =>
        calc
          _ = scale / 8 * (7 * mass p true) := by change (7 * (2^80) / 8) * _ = (2^80 / 8) * _; ring
          _ ≤ scale / 8 * (8 * cnt p true) := Nat.mul_le_mul_left _ (cnt_lo p hp)
          _ = _ := by change (2^80 / 8) * _ = 2^80 * _; ring
    · split
      · exact generalHi
      · split
        next h =>
          apply atHigh true (by omega)
          rcases h with h | h
          · have heq : p = b := by omega
            simp [heq]
          · exact stepMono _ _ (by omega) (by omega)
        next => exact generalHi

structure Band where
  l : ℕ
  h : ℕ

structure Box where
  x : Band
  y : Band
  z : Band

structure Powers where
  u : Bool
  v : Bool
  w : Bool

def Holds (B : Box) (p q r : ℕ) : Prop :=
  InRange p B.x.l B.x.h ∧ InRange q B.y.l B.y.h ∧ InRange r B.z.l B.z.h

def volume (d : Powers) (p q r : ℕ) := mass p d.u * mass q d.v * mass r d.w

def countAll (d : Powers) (p q r : ℕ) := cnt p d.u * cnt q d.v * cnt r d.w

def bottom (d : Powers) (B : Box) :=
  low B.x.l B.x.h d.u * low B.y.l B.y.h d.v * low B.z.l B.z.h d.w

def topVal (d : Powers) (B : Box) :=
  high B.x.l B.x.h d.u * high B.y.l B.y.h d.v * high B.z.l B.z.h d.w

def unitVal := scale^3

lemma threeBounds {d : Powers} {p q r : ℕ} {B : Box} (hb : Holds B p q r)
    (hx : 3 ≤ B.x.l) (hy : 3 ≤ B.y.l) (hz : 3 ≤ B.z.l) :
    bottom d B * volume d p q r ≤ unitVal * countAll d p q r ∧
    unitVal * countAll d p q r ≤ topVal d B * volume d p q r := by
  obtain ⟨xp,xq,xr⟩ := hb
  obtain ⟨pl,ph⟩ := localBounds d.u hx xp
  obtain ⟨ql,qh⟩ := localBounds d.v hy xq
  obtain ⟨rl,rh⟩ := localBounds d.w hz xr
  constructor
  · simpa only [bottom, volume, countAll, unitVal, pow_succ, pow_zero, one_mul, mul_one,
      mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul pl ql) rl
  · simpa only [topVal, volume, countAll, unitVal, pow_succ, pow_zero, one_mul, mul_one,
      mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul (Nat.mul_le_mul ph qh) rh

lemma mass_mono {p q : ℕ} (d : Bool) (h : p ≤ q) : mass p d ≤ mass q d := by
  cases d
  · exact h
  · exact Nat.mul_le_mul h h

lemma volume_le {d : Powers} {p q r : ℕ} {B : Box} (hb : Holds B p q r) :
    volume d B.x.l B.y.l B.z.l ≤ volume d p q r :=
  Nat.mul_le_mul (Nat.mul_le_mul (mass_mono _ hb.1.1) (mass_mono _ hb.2.1.1))
    (mass_mono _ hb.2.2.1)

def denominator (a n : ℕ) := a * (a*n - 8*unitVal)

/-- With `a ≤ unitVal * L / N ≤ b` and `n ≤ N`, bound the integer quotient. -/
def betweenCheck (banned : List ℕ) (a b n : ℕ) : Bool :=
  let lower := 64*unitVal^2 / b^2 + 1
  let upper := 64*unitVal^2*n / denominator a n
  denominator a n != 0 &&
    (upper < lower || (upper == lower && (lower.sqrt^2 == lower || banned.contains lower)))

lemma betweenSound {a b n N L k : ℕ} (hN : 1 < N) (hk : 25 < k) (hs : ¬IsSquare k)
    (ha : a*N ≤ unitVal*L) (hb : unitVal*L ≤ b*N) (hn : n ≤ N)
    (heq : 64*(N^2-1) = k*L*(L-8)) {banned : List ℕ} (hban : k ∉ banned) :
    betweenCheck banned a b n = false := by
  have hN2 : 1 < N^2 := Nat.one_lt_pow (by decide) hN
  have hL : 8 < L := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, mul_zero] at heq
    omega
  have hstrict : 64*N^2 < k*L^2 := calc
    64*N^2 = k*L*(L-8)+64 := by omega
    _ < k*L*(L-8)+k*L*8 := by
      have := Nat.mul_le_mul (show 26 ≤ k by omega) (show 9 ≤ L by omega)
      omega
    _ = k*L^2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 8 ≤ L)]
      ring
  have hbpos : 0 < b := by
    by_contra! h
    have := Nat.mul_pos (by decide : 0 < unitVal) (show 0 < L by omega)
    rw [show b = 0 by omega, zero_mul] at hb
    exact this.not_ge hb
  have hklo : 64*unitVal^2 / b^2 < k := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos hbpos 2)).mpr
    apply Nat.lt_of_mul_lt_mul_right (a := N^2)
    calc
      _ = (64*N^2) * unitVal^2 := by ring
      _ < (k*L^2) * unitVal^2 := Nat.mul_lt_mul_of_pos_right hstrict (by decide)
      _ = k*(unitVal*L)^2 := by ring
      _ ≤ k*(b*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = _ := by ring
  have hsub : (a*n-8*unitVal)*N ≤ (unitVal*n)*(L-8) := by
    rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
    apply tsub_le_tsub
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_right n ha
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left (8*unitVal) hn
  have hc : k*denominator a n ≤ 64*unitVal^2*n := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < N) 2)
    calc
      _ = k * ((a*N)*((a*n-8*unitVal)*N)) := by unfold denominator; ring
      _ ≤ k * ((unitVal*L)*((unitVal*n)*(L-8))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hsub)
      _ = (k*L*(L-8))*(unitVal^2*n) := by ring
      _ = 64*(N^2-1)*(unitVal^2*n) := by rw [← heq]
      _ ≤ 64*N^2*(unitVal^2*n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = _ := by ring
  by_cases hd : denominator a n = 0
  · simp [betweenCheck, hd]
  have hkhi := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr hc
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [betweenCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h.2 with h | ⟨h₁,h₂⟩
  · omega
  · have he : 64*unitVal^2 / b^2 + 1 = k := by omega
    rw [he] at h₂
    rcases h₂ with h₂ | h₂
    · exact hs ⟨k.sqrt, by rw [←pow_two, h₂]⟩
    · exact hban (by simpa using h₂)

def badDiv (d t : ℕ) := t != d && t % d == 0

def composite (t : ℕ) := badDiv 2 t || badDiv 3 t || badDiv 5 t ||
  badDiv 7 t || badDiv 11 t || badDiv 13 t

lemma badDiv_false {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : 1 < d) : badDiv d p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have ⟨hne,hmod⟩ := Bool.and_eq_true_iff.mp h
  have hne := bne_iff_ne.mp hne
  have hmod := beq_iff_eq.mp hmod
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

lemma composite_false {p : ℕ} (hp : p.Prime) : composite p = false := by
  simp [composite, badDiv_false hp _ (by decide : 1 < 2), badDiv_false hp _ (by decide : 1 < 3),
    badDiv_false hp _ (by decide : 1 < 5), badDiv_false hp _ (by decide : 1 < 7),
    badDiv_false hp _ (by decide : 1 < 11), badDiv_false hp _ (by decide : 1 < 13)]

def up : ℕ → ℕ → ℕ
  | 0, t => t
  | m+1, t => if composite t then up m (t+1) else t

lemma up_le {p : ℕ} (hp : p.Prime) (m t : ℕ) (h : t ≤ p) : up m t ≤ p := by
  induction m generalizing t with
  | zero => exact h
  | succ m ih =>
    simp only [up]
    split
    next hc =>
      apply ih
      have hn : t ≠ p := fun he => by rw [he, composite_false hp] at hc; contradiction
      omega
    next => exact h

lemma le_up (m t : ℕ) : t ≤ up m t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    simp only [up]
    split
    · exact Nat.le_trans (Nat.le_succ _) (ih _)
    · rfl

/-- The residue of `L` must solve `k * L² + 64 ≡ 8 * k * L` modulo `p`. -/
def noResidue (p k : ℕ) := (List.range p).all fun t => (k*t*t+64)%p != (8*k*t)%p

lemma prime_dvd_mass (p : ℕ) (d : Bool) : p ∣ mass p d := by
  cases d <;> simp [mass]

lemma residue_possible {p q r k : ℕ} {d : Powers} (hp : 0 < p)
    (hn : 1 < volume d p q r)
    (heq : 64*(volume d p q r ^ 2-1) = k*countAll d p q r*(countAll d p q r-8)) :
    noResidue p k = false := by
  let N := volume d p q r
  let L := countAll d p q r
  change 64*(N^2-1) = k*L*(L-8) at heq
  change 1 < N at hn
  have hN2 : 1 < N^2 := Nat.one_lt_pow (by decide) hn
  have hL : 8 < L := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, mul_zero] at heq
    omega
  have h1 : k*L*L+64 = 64*N^2+8*k*L := calc
    _ = k*L*((L-8)+8)+64 := by rw [Nat.sub_add_cancel (by omega : 8 ≤ L)]
    _ = k*L*(L-8)+64+8*k*L := by ring
    _ = _ := by omega
  have hdiv : p ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (prime_dvd_mass p d.u) _) _
  have hpow := dvd_mul_of_dvd_right (dvd_pow hdiv (by decide : 2 ≠ 0)) 64
  have hm : (k*L*L+64)%p = (8*k*L)%p := by
    rw [h1, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpow, zero_add, Nat.mod_mod]
  have hmod : (k*(L%p)*(L%p)+64)%p = (8*k*(L%p))%p := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hm
  apply Bool.eq_false_iff.mpr
  intro h
  have ht := List.all_eq_true.mp h (L%p) (List.mem_range.mpr (Nat.mod_lt _ hp))
  simp [hmod] at ht

def nextBase (b : ℕ) := up 16 (max 3 (b+1))

lemma next_le {p b : ℕ} (hp : p.Prime) (ha : 3 ≤ p) (hb : b < p) : nextBase b ≤ p :=
  up_le hp _ _ (max_le ha hb)

lemma le_next (b : ℕ) : 3 ≤ nextBase b := (le_max_left ..).trans (le_up ..)

/-- Check successive intervals until the unbounded tail has been checked. -/
def slices {α : Type} (test : ℕ → ℕ → α → Bool) : ℕ → List (ℕ × α) → Bool
  | _, [] => false
  | a, (b,x)::xs => test a b x && (b == 0 || slices test (nextBase b) xs)

lemma slices_hit {α : Type} {test : ℕ → ℕ → α → Bool} {p : ℕ} (hp : p.Prime)
    (xs : List (ℕ × α)) (a : ℕ) (ha3 : 3 ≤ a) (ha : a ≤ p) (h : slices test a xs = true) :
    ∃ l b x, 3 ≤ l ∧ InRange p l b ∧ test l b x = true := by
  induction xs generalizing a with
  | nil => contradiction
  | cons bx xs ih =>
    obtain ⟨b,x⟩ := bx
    obtain ⟨ht,hh⟩ := Bool.and_eq_true_iff.mp h
    by_cases hb : b = 0 ∨ p ≤ b
    · exact ⟨a,b,x,ha3,⟨ha,hb⟩,ht⟩
    · have hb0 : b ≠ 0 := by omega
      have hh' : slices test (nextBase b) xs = true := by simpa [hb0] using hh
      obtain ⟨l,u,y,hlo,hy,ht'⟩ := ih _ (le_next b) (next_le hp (by omega) (by omega)) hh'
      exact ⟨l,u,y,hlo,hy,ht'⟩

def exactTest (d : Powers) (p q r : ℕ) :=
  let L := countAll d p q r
  64*(volume d p q r ^ 2 - 1) % (L*(L-8)) != 0

def leaf (d : Powers) (banned : List ℕ) (B : Box) : Bool :=
  if B.x.l == B.x.h && B.y.l == B.y.h && B.z.l == B.z.h then
    exactTest d B.x.l B.y.l B.z.l
  else betweenCheck banned (bottom d B) (topVal d B) (volume d B.x.l B.y.l B.z.l)

lemma band_eq {t : ℕ} {b : Band} (h : InRange t b.l b.h) (hp : 3 ≤ b.l)
    (hs : (b.l == b.h) = true) : b.l = t := by
  have := beq_iff_eq.mp hs
  obtain ⟨hl,hu⟩ := h
  omega

lemma leaf_false {p q r k : ℕ} {d : Powers} {B : Box} {ban : List ℕ} (h : Holds B p q r)
    (hl : 3 ≤ B.x.l ∧ 3 ≤ B.y.l ∧ 3 ≤ B.z.l) (hk : 25 < k) (hs : ¬IsSquare k)
    (hn : 1 < volume d p q r) (hban : k ∉ ban)
    (heq : 64*(volume d p q r ^ 2-1) = k*countAll d p q r*(countAll d p q r-8)) :
    leaf d ban B = false := by
  unfold leaf
  split
  next hh =>
    obtain ⟨⟨hx,hy⟩,hz⟩ := (Bool.and_eq_true_iff.mp hh).imp_left Bool.and_eq_true_iff.mp
    rw [band_eq h.1 hl.1 hx, band_eq h.2.1 hl.2.1 hy, band_eq h.2.2 hl.2.2 hz]
    unfold exactTest
    rw [heq, mul_assoc]
    simp
  next =>
    obtain ⟨ha,hb⟩ := threeBounds h hl.1 hl.2.1 hl.2.2
    exact betweenSound hn hk hs ha hb (volume_le h) heq hban

abbrev Rows := List (ℕ × List ℕ)
abbrev Table := List (ℕ × (List ℕ × Rows))

def rSlices (test : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | a, [] => test a 0
  | a, b::bs => test a b && rSlices test (nextBase b) bs

lemma rSlices_hit {test : ℕ → ℕ → Bool} {p : ℕ} (hp : p.Prime)
    (xs : List ℕ) (a : ℕ) (ha3 : 3 ≤ a) (ha : a ≤ p) (h : rSlices test a xs = true) :
    ∃ l b, 3 ≤ l ∧ InRange p l b ∧ test l b = true := by
  induction xs generalizing a with
  | nil => exact ⟨a,0,ha3,⟨ha,Or.inl rfl⟩,h⟩
  | cons b bs ih =>
    obtain ⟨ht,hrest⟩ := Bool.and_eq_true_iff.mp h
    by_cases hb : p ≤ b
    · exact ⟨a,b,ha3,⟨ha,Or.inr hb⟩,ht⟩
    · obtain ⟨l,u,hl,hu,hh⟩ := ih _ (le_next b) (next_le hp (by omega) (by omega)) hrest
      exact ⟨l,u,hl,hu,hh⟩

def rowTest (d : Powers) (ban : List ℕ) (x : Band) (a b : ℕ) (rs : List ℕ) :=
  rSlices (fun l h => leaf d ban ⟨x,⟨a,b⟩,⟨l,h⟩⟩) (up 16 (a+1)) rs

def blockTest (d : Powers) (pl ph : ℕ) (data : List ℕ × Rows) :=
  (data.1.isEmpty || (pl == ph && data.1.all (noResidue pl))) &&
    slices (rowTest d data.1 ⟨pl,ph⟩) (up 16 (pl+1)) data.2

def certify (d : Powers) (data : Table) := slices (blockTest d) 3 data

lemma certify_false {p q r k : ℕ} {d : Powers} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hk : 25 < k) (hs : ¬IsSquare k)
    (hn : 1 < volume d p q r)
    (heq : 64*(volume d p q r ^ 2-1) = k*countAll d p q r*(countAll d p q r-8))
    (data : Table) : certify d data = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨pl,ph,⟨ban,rows⟩,hp3',hx,hb⟩ := slices_hit hp data 3 le_rfl hp3 hc
  obtain ⟨hb,ht⟩ := Bool.and_eq_true_iff.mp hb
  have hban : k ∉ ban := by
    intro hmem
    rcases Bool.or_eq_true_iff.mp hb with h | h
    · have hnil : ban = [] := List.isEmpty_iff.mp h
      simp [hnil] at hmem
    · obtain ⟨he, hall⟩ := Bool.and_eq_true_iff.mp h
      have he' : pl = ph := beq_iff_eq.mp he
      have heq' : pl = p := by obtain ⟨_,_⟩ := hx; omega
      have hbad := List.all_eq_true.mp hall k hmem
      rw [heq', residue_possible hp.pos hn heq] at hbad
      contradiction
  have hq0 := up_le hq 16 (pl+1) (by have := hx.1; omega)
  obtain ⟨ql,qh,rs,hql,hy,hrow⟩ := slices_hit hq rows _ (by have := le_up 16 (pl+1); omega) hq0 ht
  have hr0 := up_le hr 16 (ql+1) (by have := hy.1; omega)
  obtain ⟨rl,rh,hrl,hz,hleaf⟩ := rSlices_hit hr rs _ (by have := le_up 16 (ql+1); omega) hr0 hrow
  exact Bool.noConfusion (hleaf.symm.trans (leaf_false (B := ⟨⟨pl,ph⟩,⟨ql,qh⟩,⟨rl,rh⟩⟩)
    ⟨hx,hy,hz⟩ ⟨hp3',hql,hrl⟩ hk hs hn hban heq))

/- The tables record inclusive upper endpoints. Zero denotes an unbounded
interval. A row lists the finite cuts for the largest prime, with its final
unbounded interval implicit. Each block also lists any quotients excluded
by the residue test at its smallest prime. -/

def rows0p3c0 : Rows :=
  [(5,[8,13,25,60]), (7,[11,15,25,65]), (11,[16,20,41,85]), (13,[28,44]), (17,[26,83]),
   (19,[57,223]), (23,[80]), (29,[48]), (31,[43]), (71,[73]), (73,[3487]), (79,[776]), (83,[532]),
   (89,[375]), (97,[280]), (101,[251]), (103,[240]), (109,[213]), (113,[199]), (127,[167]),
   (133,[158]), (138,[151]), (140,[149]), (0,[])]

def rows0p5c0 : Rows :=
  [(7,[13,21,27,58]), (11,[13,19,32,48,824]), (13,[23,31,87]), (17,[20,38,177]), (19,[31,92]),
   (31,[33,53,126]), (37,[77,485]), (41,[221]), (43,[179]), (47,[134]), (53,[102]), (60,[83]),
   (62,[80]), (67,[73]), (359,[289]), (0,[])]

def rows0p7c0 : Rows :=
  [(11,[15,23,40,62]), (13,[21,27,37,118]), (17,[19,23,43,222]), (20,[32,83,392]), (23,[56]),
   (29,[61,149]), (31,[114]), (37,[73,260]), (41,[61,158]), (43,[57,135]), (47,[107]), (54,[83]),
   (59,[74]), (61,[71]), (97,[]), (101,[2863]), (103,[1865]), (107,[1124]), (109,[946]), (113,[728]),
   (127,[429]), (131,[389]), (138,[339]), (139,[333]), (150,[284]), (152,[277]), (158,[259]),
   (165,[242]), (169,[234]), (173,[227]), (183,[212]), (194,[199]), (0,[])]

def rows0p11c0 : Rows :=
  [(13,[21,34,82]), (17,[22,37,101,691]), (19,[30,66,152]), (23,[42,68,169]), (29,[31,43,71]),
   (31,[39,62]), (37,[47,311]), (67,[67,175]), (212,[151]), (483,[]), (487,[67522]), (491,[31810]),
   (493,[25221]), (499,[15650]), (503,[12541]), (509,[9704]), (521,[6754]), (523,[6437]),
   (527,[5889]), (529,[5652]), (541,[4573]), (547,[4187]), (551,[3967]), (557,[3683]), (563,[3442]),
   (569,[3234]), (571,[3171]), (577,[2999]), (587,[2756]), (589,[2712]), (593,[2631]), (599,[2519]),
   (601,[2485]), (607,[2388]), (613,[2299]), (617,[2245]), (619,[2219]), (629,[2100]), (631,[2078]),
   (641,[1976]), (643,[1958]), (647,[1922]), (653,[1871]), (659,[1823]), (662,[1801]), (667,[1765]),
   (673,[1724]), (677,[1699]), (683,[1662]), (691,[1617]), (697,[1585]), (702,[1560]), (703,[1555]),
   (709,[1526]), (714,[1503]), (719,[1482]), (727,[1449]), (731,[1433]), (733,[1426]), (739,[1404]),
   (743,[1389]), (751,[1362]), (757,[1343]), (762,[1328])]

def rows0p11c1 : Rows :=
  [(769,[1307]), (774,[1293]), (779,[1279]), (790,[1250]), (798,[1231]), (799,[1229]), (811,[1201]),
   (817,[1188]), (825,[1172]), (829,[1164]), (842,[1139]), (851,[1123]), (854,[1118]), (859,[1109]),
   (863,[1103]), (877,[1081]), (882,[1073]), (885,[1069]), (889,[1063]), (897,[1052]), (899,[1049]),
   (906,[1040]), (908,[1037]), (911,[1033]), (921,[1021]), (931,[1009]), (941,[997]), (946,[992]),
   (948,[989]), (954,[983]), (966,[971]), (0,[])]

def rows0p13c0 : Rows :=
  [(17,[21,25,46,75]), (19,[37,53,534]), (23,[37,102]), (38,[38,58,120]), (41,[98,705]),
   (43,[89,404]), (47,[230]), (53,[150]), (60,[114]), (61,[110]), (70,[90]), (75,[83]), (134,[]),
   (137,[8090]), (139,[4417]), (149,[1429]), (151,[1270]), (157,[965]), (163,[789]), (167,[708]),
   (173,[618]), (179,[553]), (181,[535]), (191,[464]), (193,[452]), (197,[432]), (199,[423]),
   (212,[374]), (226,[337]), (229,[331]), (233,[323]), (239,[312]), (242,[307]), (251,[294]),
   (259,[283]), (265,[277]), (270,[271]), (0,[])]

def rows0p17c0 : Rows :=
  [(19,[29,58,952]), (23,[39,112,1285]), (29,[58,114,1912]), (31,[92,396]), (37,[63,136]),
   (41,[54,101]), (43,[51,91]), (49,[73]), (56,[61]), (59,[]), (61,[1988]), (67,[524]), (71,[368]),
   (73,[323]), (79,[244]), (83,[213]), (89,[182]), (99,[151]), (105,[139]), (110,[131]), (113,[127]),
   (127,[6320]), (131,[2543]), (137,[1388]), (139,[1214]), (149,[770]), (151,[722]), (157,[611]),
   (163,[536]), (167,[497]), (173,[451]), (180,[410]), (181,[405]), (191,[362]), (193,[355]),
   (199,[337]), (211,[307]), (224,[283]), (228,[277]), (232,[272]), (234,[269]), (244,[257]), (0,[])]

def rows0p19c0 : Rows :=
  [(26,[31,64,136]), (29,[52,357]), (31,[76,207]), (37,[103,717]), (41,[82,260]), (43,[75,204]),
   (47,[65,147]), (53,[109,1424]), (59,[91,396]), (61,[86,327]), (67,[77,223]), (72,[182]),
   (73,[176]), (79,[149]), (83,[137]), (95,[113]), (98,[109]), (104,[103]), (480,[]), (487,[38153]),
   (491,[23344]), (493,[19588]), (499,[13280]), (503,[10972]), (509,[8737]), (521,[6271]),
   (523,[5997]), (527,[5519]), (529,[5310]), (541,[4346]), (547,[3996]), (551,[3796]), (557,[3534]),
   (563,[3311]), (569,[3119]), (571,[3060]), (577,[2899]), (587,[2671]), (589,[2631]), (593,[2554]),
   (599,[2449]), (601,[2416]), (607,[2324]), (613,[2240]), (617,[2189]), (619,[2164]), (629,[2050]),
   (631,[2030]), (641,[1933]), (643,[1915]), (647,[1880]), (653,[1832]), (659,[1786]), (661,[1772]),
   (668,[1723]), (673,[1691]), (677,[1666]), (683,[1631]), (691,[1587]), (697,[1557]), (701,[1537]),
   (704,[1523]), (709,[1500]), (713,[1482])]

def rows0p19c1 : Rows :=
  [(719,[1457]), (727,[1425]), (731,[1410]), (733,[1403]), (739,[1381]), (743,[1368]), (753,[1335]),
   (757,[1323]), (762,[1308]), (770,[1285]), (773,[1277]), (779,[1261]), (788,[1238]), (798,[1214]),
   (801,[1207]), (809,[1189]), (813,[1181]), (817,[1172]), (821,[1164]), (823,[1160]), (827,[1152]),
   (830,[1147]), (839,[1130]), (843,[1123]), (851,[1109]), (854,[1104]), (858,[1097]), (860,[1094]),
   (864,[1087]), (880,[1063]), (881,[1062]), (888,[1052]), (897,[1039]), (899,[1037]), (902,[1033]),
   (911,[1021]), (921,[1009]), (931,[997]), (938,[989]), (944,[983]), (949,[977]), (955,[971]),
   (0,[])]

def rows0p23c0 : Rows :=
  [(29,[54,485]), (32,[47,200]), (37,[112,1269]), (41,[87,309]), (43,[80,233]), (47,[162]),
   (53,[118,4304]), (59,[96,487]), (61,[91,387]), (67,[81,250]), (72,[74,200]), (73,[192]),
   (80,[157]), (85,[141]), (89,[131]), (97,[117,7024]), (101,[112,1857]), (103,[109,1378]),
   (107,[927]), (109,[802]), (113,[639]), (127,[396]), (131,[362]), (137,[324]), (139,[313]),
   (149,[272]), (152,[263]), (160,[242]), (164,[233]), (167,[228]), (177,[211]), (187,[199]),
   (192,[193]), (528,[]), (529,[553412]), (541,[22986]), (547,[15705]), (551,[13008]), (557,[10381]),
   (563,[8668]), (569,[7462]), (571,[7136]), (577,[6319]), (587,[5329]), (589,[5170]), (593,[4883]),
   (599,[4512]), (601,[4402]), (607,[4106]), (613,[3852]), (617,[3702]), (619,[3632]), (629,[3323]),
   (631,[3268]), (641,[3025]), (643,[2981]), (647,[2898]), (653,[2784]), (659,[2680]), (661,[2648]),
   (667,[2556]), (673,[2472]), (677,[2419]), (683,[2346])]

def rows0p23c1 : Rows :=
  [(691,[2257]), (698,[2185]), (701,[2156]), (703,[2138]), (709,[2084]), (713,[2050]), (719,[2002]),
   (727,[1943]), (731,[1915]), (733,[1902]), (739,[1862]), (744,[1831]), (751,[1790]), (757,[1757]),
   (761,[1736]), (769,[1696]), (774,[1672]), (779,[1649]), (787,[1615]), (797,[1574]), (801,[1559]),
   (810,[1526]), (812,[1519]), (817,[1502]), (821,[1488]), (823,[1482]), (830,[1460]), (839,[1433]),
   (841,[1427]), (851,[1399]), (855,[1388]), (857,[1383]), (861,[1373]), (863,[1368]), (877,[1334]),
   (882,[1323]), (883,[1320]), (889,[1307]), (894,[1297]), (900,[1284]), (902,[1280]), (913,[1259]),
   (919,[1247]), (929,[1229]), (938,[1214]), (942,[1207]), (946,[1201]), (951,[1193]), (953,[1190]),
   (965,[1172]), (971,[1163]), (978,[1153]), (988,[1139]), (996,[1129]), (1000,[1124]),
   (1005,[1117]), (1012,[1109]), (1017,[1103]), (1022,[1097]), (1031,[1087]), (1036,[1081]),
   (1044,[1073]), (1054,[1063]), (0,[])]

def rows0p29c0 : Rows :=
  [(36,[64,135]), (37,[61,7764]), (41,[94,390]), (43,[85,275]), (47,[182]), (53,[128]),
   (59,[103,657]), (61,[98,487]), (67,[85,289]), (71,[80,234]), (73,[215]), (79,[176]), (83,[159]),
   (90,[139]), (106,[113]), (109,[109]), (611,[]), (613,[201254]), (617,[64544]), (619,[48298]),
   (629,[21613]), (631,[19499]), (641,[13176]), (643,[12387]), (647,[11074]), (653,[9575]),
   (659,[8451]), (661,[8137]), (667,[7328]), (673,[6677]), (677,[6309]), (683,[5833]), (691,[5310]),
   (697,[4981]), (701,[4787]), (703,[4696]), (709,[4446]), (713,[4295]), (719,[4090]), (727,[3850]),
   (731,[3742]), (733,[3690]), (739,[3546]), (743,[3457]), (751,[3294]), (757,[3184]), (761,[3115]),
   (769,[2988]), (773,[2929]), (779,[2846]), (787,[2745]), (797,[2630]), (799,[2608]), (809,[2507]),
   (812,[2479]), (818,[2425]), (821,[2399]), (823,[2382]), (827,[2349]), (829,[2333]), (839,[2258]),
   (841,[2243]), (851,[2175]), (853,[2162])]

def rows0p29c1 : Rows :=
  [(857,[2137]), (860,[2119]), (863,[2101]), (877,[2022]), (881,[2001]), (883,[1991]), (889,[1961]),
   (895,[1933]), (899,[1914]), (902,[1901]), (907,[1879]), (911,[1862]), (919,[1830]), (929,[1791]),
   (938,[1759]), (941,[1748]), (943,[1742]), (948,[1725]), (956,[1699]), (961,[1683]), (967,[1665]),
   (972,[1651]), (978,[1634]), (983,[1620]), (990,[1601]), (991,[1599]), (997,[1583]), (1003,[1568]),
   (1007,[1559]), (1009,[1554]), (1013,[1545]), (1019,[1531]), (1022,[1524]), (1032,[1502]),
   (1033,[1500]), (1038,[1490]), (1039,[1488]), (1053,[1460]), (1064,[1439]), (1070,[1429]),
   (1073,[1423]), (1081,[1409]), (1087,[1399]), (1094,[1388]), (1098,[1382]), (1103,[1374]),
   (1110,[1363]), (1119,[1350]), (1123,[1344]), (1131,[1333]), (1139,[1322]), (1150,[1307]),
   (1153,[1303]), (1163,[1291]), (1173,[1279]), (1190,[1259]), (1199,[1249]), (1201,[1247]),
   (1207,[1241]), (1216,[1231]), (1218,[1229]), (1224,[1223]), (0,[])]

def rows0p31c0 : Rows :=
  [(37,[45,71]), (41,[60,2494]), (43,[56,687]), (47,[302]), (53,[178]), (59,[134]), (64,[114]),
   (68,[103]), (71,[97]), (76,[89]), (81,[83]), (127,[]), (131,[5032]), (137,[1901]), (139,[1590]),
   (149,[906]), (151,[840]), (157,[694]), (163,[598]), (167,[550]), (173,[494]), (179,[452]),
   (181,[439]), (191,[390]), (193,[382]), (197,[367]), (199,[361]), (212,[325]), (228,[293]),
   (230,[290]), (234,[284]), (239,[277]), (243,[272]), (256,[257]), (0,[])]

def rows0p37c0 : Rows :=
  [(62,[51,89,325]), (91,[123]), (97,[1546]), (101,[958]), (103,[812]), (107,[631]), (109,[570]),
   (113,[483]), (128,[323]), (133,[296]), (137,[278]), (139,[270]), (149,[239]), (151,[234]),
   (162,[212]), (170,[199]), (175,[193]), (186,[181]), (373,[]), (379,[28097]), (383,[15889]),
   (389,[9718]), (391,[8624]), (397,[6479]), (401,[5578]), (409,[4391]), (419,[3500]), (421,[3367]),
   (431,[2843]), (433,[2759]), (437,[2608]), (439,[2539]), (443,[2414]), (449,[2251]), (457,[2070]),
   (461,[1992]), (463,[1956]), (467,[1888]), (479,[1715]), (487,[1620]), (491,[1577]), (493,[1557]),
   (499,[1500]), (503,[1465]), (509,[1417]), (521,[1332]), (523,[1319]), (527,[1294]), (529,[1282]),
   (541,[1217]), (547,[1188]), (552,[1165]), (558,[1139]), (563,[1119]), (569,[1096]), (571,[1089]),
   (578,[1064]), (587,[1035]), (591,[1023]), (594,[1014]), (600,[997]), (602,[991]), (607,[978]),
   (613,[963])]

def rows0p37c1 : Rows :=
  [(617,[953]), (619,[949]), (632,[920]), (641,[901]), (645,[893]), (648,[888]), (654,[877]),
   (662,[863]), (668,[853]), (675,[842]), (683,[829]), (692,[817]), (697,[810]), (705,[799]),
   (715,[787]), (721,[780]), (727,[773]), (738,[761]), (741,[757]), (747,[751]), (0,[])]

def rows0p41c0 : Rows :=
  [(45,[53,378]), (77,[86,284]), (225,[83,261]), (10757,[]), (10763,[22707958]), (10771,[8847490]),
   (10781,[5022130]), (10783,[4622824]), (10789,[3733047]), (10793,[3308860]), (10799,[2827389]),
   (10807,[2368471]), (10811,[2190867]), (10817,[1969538]), (10819,[1905421]), (10823,[1789006]),
   (10831,[1594397]), (10837,[1474273]), (10841,[1403828]), (10847,[1310019]), (10849,[1281495]),
   (10853,[1228047]), (10859,[1155804]), (10861,[1133592]), (10867,[1071841]), (10873,[1016529]),
   (10877,[982750]), (10883,[936132]), (10889,[893781]), (10891,[880512]), (10897,[842996]),
   (10903,[808582]), (10909,[776902]), (10919,[729345]), (10921,[720533]), (10931,[679529]),
   (10937,[657125]), (10939,[649987]), (10943,[636173]), (10949,[616537]), (10951,[610263]),
   (10957,[592196]), (10961,[580745]), (10963,[575187]), (10973,[548947]), (10979,[534342]),
   (10981,[529648]), (10987,[516059]), (10991,[507388]), (10993,[503163]), (10999,[490909]),
   (11003,[483073]), (11009,[471787]), (11017,[457552]), (11021,[450759]), (11023,[447440]),
   (11027,[440949]), (11029,[437775]), (11041,[419675]), (11047,[411188]), (11051,[405723]),
   (11057,[397800]), (11059,[395229]), (11069,[382871])]

def rows0p41c1 : Rows :=
  [(11071,[380494]), (11083,[366846]), (11087,[362518]), (11093,[356220]), (11101,[348165]),
   (11107,[342366]), (11111,[338609]), (11113,[336763]), (11117,[333132]), (11119,[331346]),
   (11129,[322707]), (11131,[321035]), (11147,[308276]), (11149,[306755]), (11153,[303758]),
   (11159,[299375]), (11161,[297943]), (11171,[290991]), (11173,[289641]), (11177,[286979]),
   (11183,[283081]), (11189,[279290]), (11191,[278050]), (11197,[274398]), (11201,[272018]),
   (11203,[270844]), (11213,[265129]), (11227,[257538]), (11233,[254421]), (11237,[252387]),
   (11239,[251382]), (11243,[249398]), (11251,[245526]), (11257,[242704]), (11261,[240860]),
   (11267,[238148]), (11269,[237258]), (11273,[235499]), (11279,[232912]), (11281,[232062]),
   (11287,[229553]), (11293,[227099]), (11299,[224700]), (11303,[223131]), (11309,[220818]),
   (11311,[220059]), (11317,[217813]), (11321,[216342]), (11327,[214174]), (11329,[213462]),
   (11339,[209974]), (11351,[205943]), (11353,[205287]), (11357,[203988]), (11359,[203345]),
   (11369,[200194]), (11371,[199576]), (11377,[197746]), (11381,[196546]), (11383,[195951]),
   (11387,[194774]), (11393,[193035]), (11399,[191329]), (11411,[188011])]

def rows0p41c2 : Rows :=
  [(11413,[187470]), (11419,[185866]), (11423,[184813]), (11437,[181225]), (11441,[180227]),
   (11443,[179732]), (11447,[178751]), (11449,[178265]), (11461,[175406]), (11467,[174013]),
   (11471,[173097]), (11477,[171743]), (11483,[170411]), (11489,[169100]), (11491,[168669]),
   (11497,[167387]), (11503,[166125]), (11507,[165296]), (11509,[164884]), (11513,[164068]),
   (11519,[162859]), (11521,[162460]), (11527,[161277]), (11533,[160112]), (11537,[159345]),
   (11549,[157091]), (11551,[156722]), (11563,[154547]), (11567,[153836]), (11569,[153483]),
   (11573,[152782]), (11579,[151745]), (11581,[151402]), (11587,[150384]), (11591,[149714]),
   (11593,[149381]), (11597,[148720]), (11603,[147741]), (11611,[146456]), (11617,[145508]),
   (11621,[144884]), (11623,[144574]), (11629,[143652]), (11633,[143045]), (11639,[142144]),
   (11647,[140962]), (11651,[140379]), (11653,[140089]), (11657,[139514]), (11659,[139228]),
   (11663,[138660]), (11677,[136712]), (11681,[136166]), (11689,[135088]), (11699,[133767]),
   (11701,[133506]), (11707,[132730]), (11717,[131459]), (11719,[131208]), (11723,[130708]),
   (11729,[129967]), (11731,[129722]), (11741,[128512]), (11743,[128273])]

def rows0p41c3 : Rows :=
  [(11747,[127798]), (11749,[127562]), (11761,[126164]), (11771,[125025]), (11773,[124800]),
   (11777,[124352]), (11779,[124130]), (11783,[123688]), (11789,[123030]), (11797,[122166]),
   (11801,[121739]), (11807,[121104]), (11813,[120477]), (11819,[119856]), (11821,[119651]),
   (11827,[119040]), (11831,[118636]), (11833,[118435]), (11839,[117838]), (11849,[116856]),
   (11857,[116084]), (11861,[115702]), (11863,[115512]), (11867,[115135]), (11873,[114573]),
   (11881,[113833]), (11887,[113286]), (11897,[112386]), (11899,[112207]), (11903,[111853]),
   (11909,[111326]), (11911,[111152]), (11917,[110632]), (11923,[110118]), (11927,[109778]),
   (11929,[109609]), (11933,[109272]), (11939,[108772]), (11941,[108606]), (11951,[107786]),
   (11953,[107623]), (11959,[107140]), (11969,[106344]), (11971,[106186]), (11981,[105406]),
   (11983,[105251]), (11987,[104944]), (11989,[104791]), (11993,[104486]), (12007,[103436]),
   (12011,[103140]), (12013,[102993]), (12017,[102700]), (12029,[101832]), (12031,[101689]),
   (12037,[101262]), (12041,[100980]), (12043,[100840]), (12049,[100421]), (12053,[100144]),
   (12059,[99732]), (12071,[98919]), (12073,[98785]), (12079,[98385])]

def rows0p41c4 : Rows :=
  [(12083,[98120]), (12091,[97596]), (12097,[97207]), (12101,[96950]), (12107,[96566]),
   (12109,[96439]), (12113,[96186]), (12119,[95810]), (12121,[95685]), (12127,[95313]),
   (12137,[94700]), (12139,[94578]), (12143,[94336]), (12149,[93975]), (12151,[93856]),
   (12157,[93500]), (12161,[93264]), (12163,[93146]), (12167,[92912]), (12169,[92796]),
   (12179,[92219]), (12191,[91537]), (12193,[91424]), (12197,[91200]), (12203,[90866]),
   (12209,[90535]), (12211,[90425]), (12217,[90097]), (12223,[89772]), (12227,[89557]),
   (12239,[88919]), (12241,[88813]), (12247,[88499]), (12251,[88290]), (12253,[88187]),
   (12263,[87672]), (12269,[87367]), (12277,[86963]), (12281,[86763]), (12283,[86664]),
   (12289,[86366]), (12293,[86169]), (12301,[85778]), (12307,[85488]), (12317,[85008]),
   (12319,[84913]), (12323,[84724]), (12329,[84441]), (12343,[83790]), (12347,[83607]),
   (12349,[83515]), (12359,[83061]), (12361,[82970]), (12367,[82701]), (12371,[82523]),
   (12373,[82434]), (12377,[82257]), (12379,[82169]), (12391,[81644]), (12401,[81212]),
   (12403,[81127]), (12407,[80956]), (12409,[80871]), (12413,[80702])]

def rows0p41c5 : Rows :=
  [(12421,[80365]), (12427,[80115]), (12431,[79949]), (12433,[79867]), (12437,[79702]),
   (12443,[79456]), (12449,[79213]), (12451,[79132]), (12457,[78890]), (12461,[78730]),
   (12469,[78413]), (12473,[78255]), (12479,[78019]), (12487,[77708]), (12491,[77554]),
   (12497,[77323]), (12499,[77247]), (12503,[77094]), (12511,[76792]), (12517,[76566]),
   (12521,[76417]), (12527,[76194]), (12533,[75973]), (12539,[75754]), (12541,[75681]),
   (12547,[75463]), (12553,[75247]), (12557,[75103]), (12559,[75032]), (12563,[74889]),
   (12569,[74677]), (12577,[74396]), (12581,[74256]), (12583,[74187]), (12587,[74048]),
   (12589,[73979]), (12599,[73635]), (12601,[73567]), (12611,[73228]), (12613,[73161]),
   (12619,[72960]), (12629,[72627]), (12631,[72561]), (12637,[72364]), (12641,[72233]),
   (12643,[72168]), (12647,[72038]), (12653,[71844]), (12659,[71651]), (12667,[71396]),
   (12671,[71269]), (12673,[71206]), (12679,[71017]), (12689,[70705]), (12697,[70458]),
   (12703,[70273]), (12707,[70151]), (12709,[70090]), (12713,[69969]), (12721,[69728]),
   (12731,[69429]), (12737,[69251]), (12739,[69192]), (12743,[69074])]

def rows0p41c6 : Rows :=
  [(12751,[68840]), (12757,[68666]), (12763,[68493]), (12767,[68378]), (12769,[68320]),
   (12773,[68206]), (12781,[67979]), (12787,[67810]), (12791,[67697]), (12797,[67530]),
   (12799,[67474]), (12809,[67198]), (12811,[67143]), (12821,[66869]), (12823,[66815]),
   (12827,[66707]), (12829,[66653]), (12833,[66545]), (12839,[66384]), (12841,[66331]),
   (12847,[66171]), (12851,[66065]), (12853,[66012]), (12863,[65750]), (12869,[65594]),
   (12871,[65542]), (12877,[65387]), (12889,[65079]), (12893,[64977]), (12899,[64825]),
   (12907,[64624]), (12911,[64524]), (12913,[64474]), (12917,[64374]), (12919,[64325]),
   (12923,[64226]), (12931,[64029]), (12937,[63882]), (12941,[63785]), (12949,[63591]),
   (12953,[63495]), (12959,[63351]), (12967,[63161]), (12973,[63019]), (12977,[62925]),
   (12979,[62878]), (12983,[62784]), (12989,[62644]), (12997,[62459]), (13001,[62367]),
   (13003,[62321]), (13007,[62229]), (13009,[62183]), (13019,[61956]), (13021,[61911]),
   (13031,[61686]), (13033,[61641]), (13037,[61551]), (13043,[61418]), (13049,[61285]),
   (13051,[61241]), (13061,[61022]), (13063,[60979]), (13067,[60892])]

def rows0p41c7 : Rows :=
  [(13073,[60762]), (13081,[60589]), (13087,[60461]), (13093,[60333]), (13099,[60206]),
   (13103,[60122]), (13109,[59996]), (13121,[59746]), (13127,[59622]), (13129,[59581]),
   (13133,[59498]), (13141,[59335]), (13147,[59213]), (13151,[59132]), (13157,[59011]),
   (13159,[58971]), (13163,[58890]), (13171,[58731]), (13177,[58612]), (13183,[58493]),
   (13187,[58415]), (13193,[58297]), (13199,[58181]), (13201,[58142]), (13207,[58026]),
   (13213,[57910]), (13217,[57833]), (13219,[57795]), (13229,[57605]), (13231,[57567]),
   (13241,[57378]), (13243,[57341]), (13249,[57229]), (13253,[57154]), (13259,[57043]),
   (13261,[57006]), (13267,[56895]), (13271,[56822]), (13283,[56603]), (13289,[56494]),
   (13291,[56458]), (13297,[56350]), (13301,[56278]), (13303,[56243]), (13309,[56136]),
   (13313,[56065]), (13319,[55959]), (13327,[55818]), (13331,[55748]), (13333,[55713]),
   (13337,[55643]), (13339,[55608]), (13356,[55315]), (13357,[55298]), (13361,[55229]),
   (13367,[55127]), (13369,[55093]), (13373,[55025]), (13379,[54924]), (13381,[54890]),
   (13393,[54689]), (13397,[54623]), (13399,[54589]), (13411,[54391])]

def rows0p41c8 : Rows :=
  [(13417,[54293]), (13421,[54227]), (13423,[54195]), (13427,[54130]), (13439,[53935]),
   (13441,[53903]), (13451,[53743]), (13457,[53648]), (13459,[53616]), (13463,[53552]),
   (13469,[53458]), (13471,[53426]), (13477,[53332]), (13483,[53238]), (13487,[53176]),
   (13493,[53083]), (13499,[52990]), (13501,[52960]), (13511,[52806]), (13513,[52776]),
   (13523,[52624]), (13529,[52533]), (13537,[52413]), (13543,[52323]), (13547,[52264]),
   (13549,[52234]), (13553,[52174]), (13561,[52056]), (13567,[51968]), (13571,[51909]),
   (13577,[51822]), (13579,[51793]), (13583,[51735]), (13589,[51648]), (13591,[51619]),
   (13597,[51533]), (13603,[51447]), (13609,[51361]), (13613,[51304]), (13619,[51219]),
   (13621,[51191]), (13627,[51106]), (13631,[51050]), (13633,[51022]), (13639,[50938]),
   (13649,[50799]), (13661,[50634]), (13667,[50551]), (13669,[50524]), (13679,[50388]),
   (13681,[50361]), (13687,[50280]), (13691,[50226]), (13693,[50199]), (13697,[50145]),
   (13703,[50065]), (13709,[49985]), (13711,[49958]), (13721,[49826]), (13723,[49800]),
   (13729,[49721]), (13733,[49669]), (13747,[49486]), (13751,[49435])]

def rows0p41c9 : Rows :=
  [(13753,[49409]), (13757,[49357]), (13759,[49331]), (13763,[49280]), (13771,[49178]),
   (13777,[49102]), (13781,[49051]), (13787,[48975]), (13789,[48950]), (13799,[48824]),
   (13801,[48799]), (13807,[48724]), (13813,[48650]), (13817,[48600]), (13823,[48526]),
   (13829,[48452]), (13831,[48428]), (13837,[48354]), (13841,[48306]), (13843,[48281]),
   (13847,[48233]), (13859,[48088]), (13861,[48064]), (13873,[47920]), (13877,[47872]),
   (13879,[47848]), (13883,[47801]), (13890,[47718]), (13891,[47706]), (13901,[47589]),
   (13903,[47565]), (13907,[47519]), (13913,[47449]), (13919,[47379]), (13921,[47356]),
   (13927,[47287]), (13931,[47241]), (13933,[47218]), (13939,[47149]), (13943,[47103]),
   (13957,[46944]), (13961,[46899]), (13963,[46876]), (13967,[46831]), (13969,[46809]),
   (13973,[46764]), (13987,[46608]), (13991,[46563]), (13997,[46497]), (13999,[46475]),
   (14009,[46365]), (14011,[46343]), (14017,[46278]), (14023,[46213]), (14029,[46148]),
   (14033,[46104]), (14039,[46040]), (14041,[46018]), (14051,[45911]), (14057,[45847]),
   (14059,[45826]), (14071,[45699]), (14081,[45594]), (14083,[45573])]

def rows0p41c10 : Rows :=
  [(14087,[45531]), (14089,[45510]), (14093,[45468]), (14099,[45406]), (14101,[45385]),
   (14107,[45323]), (14111,[45282]), (14117,[45220]), (14123,[45159]), (14129,[45098]),
   (14137,[45016]), (14141,[44976]), (14143,[44956]), (14149,[44895]), (14153,[44855]),
   (14159,[44795]), (14167,[44715]), (14171,[44675]), (14173,[44655]), (14177,[44616]),
   (14191,[44478]), (14197,[44419]), (14207,[44321]), (14213,[44263]), (14219,[44205]),
   (14221,[44185]), (14227,[44128]), (14233,[44070]), (14237,[44032]), (14240,[44003]),
   (14243,[43974]), (14249,[43917]), (14251,[43898]), (14257,[43842]), (14263,[43785]),
   (14269,[43728]), (14279,[43635]), (14281,[43616]), (14291,[43523]), (14293,[43505]),
   (14298,[43458]), (14299,[43449]), (14303,[43412]), (14309,[43357]), (14317,[43284]),
   (14321,[43247]), (14323,[43229]), (14327,[43193]), (14341,[43066]), (14347,[43012]),
   (14351,[42976]), (14353,[42958]), (14359,[42904]), (14363,[42869]), (14369,[42815]),
   (14381,[42709]), (14383,[42692]), (14387,[42656]), (14389,[42639]), (14393,[42604]),
   (14401,[42534]), (14407,[42482]), (14411,[42447]), (14419,[42378])]

def rows0p41c11 : Rows :=
  [(14423,[42343]), (14430,[42283]), (14431,[42274]), (14437,[42223]), (14447,[42138]),
   (14449,[42121]), (14453,[42087]), (14460,[42027]), (14461,[42019]), (14467,[41968]),
   (14471,[41935]), (14473,[41918]), (14477,[41884]), (14479,[41868]), (14489,[41784]),
   (14491,[41768]), (14501,[41685]), (14503,[41668]), (14507,[41635]), (14513,[41586]),
   (14519,[41537]), (14527,[41472]), (14533,[41423]), (14537,[41390]), (14543,[41342]),
   (14549,[41293]), (14551,[41277]), (14557,[41229]), (14561,[41197]), (14563,[41181]),
   (14569,[41133]), (14579,[41054]), (14587,[40990]), (14592,[40951]), (14593,[40943]),
   (14603,[40864]), (14611,[40802]), (14617,[40755]), (14621,[40724]), (14627,[40678]),
   (14629,[40662]), (14633,[40631]), (14639,[40585]), (14647,[40524]), (14653,[40478]),
   (14657,[40448]), (14659,[40432]), (14669,[40356]), (14672,[40334]), (14681,[40266]),
   (14683,[40251]), (14687,[40221]), (14689,[40206]), (14699,[40131]), (14701,[40116]),
   (14711,[40042]), (14713,[40027]), (14717,[39998]), (14719,[39983]), (14723,[39953]),
   (14731,[39895]), (14737,[39851]), (14741,[39821]), (14743,[39807])]

def rows0p41c12 : Rows :=
  [(14747,[39778]), (14753,[39734]), (14759,[39691]), (14761,[39676]), (14767,[39633]),
   (14771,[39604]), (14779,[39547]), (14783,[39518]), (14789,[39475]), (14798,[39411]),
   (14802,[39383]), (14803,[39376]), (14809,[39334]), (14813,[39305]), (14822,[39242]),
   (14827,[39207]), (14831,[39179]), (14837,[39137]), (14844,[39089]), (14849,[39054]),
   (14851,[39040]), (14857,[38999]), (14863,[38958]), (14868,[38923]), (14869,[38916]),
   (14873,[38889]), (14880,[38841]), (14881,[38834]), (14887,[38794]), (14891,[38767]),
   (14893,[38753]), (14897,[38726]), (14899,[38712]), (14909,[38645]), (14921,[38565]),
   (14923,[38551]), (14929,[38511]), (14933,[38485]), (14939,[38445]), (14941,[38432]),
   (14947,[38392]), (14952,[38359]), (14953,[38353]), (14957,[38326]), (14969,[38248]),
   (14977,[38196]), (14981,[38170]), (14983,[38157]), (14999,[38053]), (15007,[38002]),
   (15012,[37970]), (15013,[37964]), (15017,[37938]), (15020,[37919]), (15023,[37900]),
   (15031,[37849]), (15047,[37748]), (15049,[37735]), (15054,[37704]), (15061,[37660]),
   (15074,[37579]), (15077,[37560]), (15079,[37548]), (15083,[37523])]

def rows0p41c13 : Rows :=
  [(15089,[37486]), (15091,[37474]), (15099,[37425]), (15101,[37412]), (15108,[37369]),
   (15109,[37363]), (15122,[37284]), (15131,[37229]), (15133,[37217]), (15137,[37193]),
   (15139,[37181]), (15143,[37157]), (15149,[37121]), (15151,[37109]), (15157,[37073]),
   (15161,[37049]), (15163,[37037]), (15167,[37013]), (15173,[36978]), (15179,[36942]),
   (15181,[36930]), (15187,[36895]), (15193,[36859]), (15199,[36824]), (15203,[36801]),
   (15209,[36766]), (15217,[36719]), (15221,[36696]), (15227,[36661]), (15229,[36649]),
   (15233,[36626]), (15241,[36580]), (15247,[36545]), (15251,[36522]), (15259,[36477]),
   (15263,[36454]), (15269,[36420]), (15272,[36403]), (15277,[36374]), (15284,[36335]),
   (15287,[36318]), (15290,[36301]), (15294,[36278]), (15299,[36250]), (15307,[36205]),
   (15311,[36183]), (15313,[36172]), (15317,[36149]), (15319,[36138]), (15329,[36083]),
   (15331,[36072]), (15341,[36016]), (15344,[36000]), (15347,[35983]), (15349,[35972]),
   (15360,[35912]), (15362,[35901]), (15371,[35852]), (15373,[35841]), (15378,[35814]),
   (15384,[35782]), (15391,[35744]), (15399,[35701]), (15401,[35690])]

def rows0p41c14 : Rows :=
  [(15403,[35679]), (15409,[35647]), (15413,[35626]), (15419,[35594]), (15427,[35551]),
   (15438,[35493]), (15440,[35482]), (15443,[35467]), (15451,[35424]), (15461,[35372]),
   (15467,[35341]), (15469,[35330]), (15473,[35309]), (15481,[35268]), (15487,[35237]),
   (15493,[35206]), (15497,[35185]), (15503,[35154]), (15511,[35113]), (15517,[35082]),
   (15523,[35052]), (15527,[35031]), (15529,[35021]), (15539,[34970]), (15543,[34950]),
   (15551,[34910]), (15553,[34900]), (15557,[34880]), (15560,[34864]), (15563,[34849]),
   (15569,[34819]), (15571,[34809]), (15577,[34779]), (15581,[34760]), (15583,[34750]),
   (15594,[34695]), (15599,[34670]), (15603,[34651]), (15607,[34631]), (15611,[34611]),
   (15619,[34572]), (15623,[34552]), (15629,[34523]), (15637,[34484]), (15642,[34460]),
   (15643,[34455]), (15648,[34431]), (15649,[34426]), (15661,[34368]), (15667,[34339]),
   (15671,[34320]), (15677,[34291]), (15680,[34277]), (15683,[34262]), (15689,[34234]),
   (15704,[34163]), (15707,[34148]), (15711,[34130]), (15713,[34120]), (15721,[34082]),
   (15727,[34054]), (15731,[34036]), (15734,[34022]), (15737,[34008])]

def rows0p41c15 : Rows :=
  [(15739,[33998]), (15749,[33952]), (15751,[33942]), (15761,[33896]), (15768,[33864]),
   (15773,[33841]), (15779,[33813]), (15782,[33799]), (15787,[33776]), (15791,[33758]),
   (15793,[33749]), (15797,[33731]), (15803,[33703]), (15809,[33676]), (15811,[33667]),
   (15817,[33640]), (15823,[33613]), (15834,[33563]), (15839,[33541]), (15855,[33469]),
   (15857,[33460]), (15861,[33443]), (15863,[33434]), (15872,[33394]), (15878,[33367]),
   (15881,[33354]), (15888,[33323]), (15889,[33319]), (15893,[33301]), (15901,[33266]),
   (15907,[33240]), (15913,[33214]), (15920,[33183]), (15923,[33170]), (15930,[33140]),
   (15931,[33136]), (15937,[33110]), (15941,[33092]), (15943,[33084]), (15947,[33067]),
   (15950,[33054]), (15959,[33015]), (15972,[32960]), (15973,[32955]), (15979,[32930]),
   (15989,[32887]), (15992,[32875]), (15998,[32849]), (16002,[32833]), (16008,[32807]),
   (16013,[32786]), (16019,[32761]), (16022,[32749]), (16032,[32707]), (16033,[32703]),
   (16039,[32678]), (16044,[32657]), (16057,[32604]), (16061,[32587]), (16063,[32579]),
   (16067,[32562]), (16069,[32554]), (16073,[32538]), (16087,[32481])]

def rows0p41c16 : Rows :=
  [(16093,[32456]), (16097,[32440]), (16099,[32432]), (16103,[32415]), (16110,[32387]),
   (16111,[32383]), (16117,[32359]), (16125,[32327]), (16127,[32319]), (16129,[32311]),
   (16139,[32271]), (16141,[32263]), (16147,[32239]), (16153,[32215]), (16159,[32191]),
   (16170,[32147]), (16171,[32143]), (16183,[32096]), (16187,[32080]), (16190,[32069]),
   (16193,[32057]), (16199,[32033]), (16201,[32026]), (16209,[31994]), (16213,[31979]),
   (16217,[31963]), (16223,[31940]), (16231,[31909]), (16243,[31863]), (16251,[31832]),
   (16254,[31820]), (16259,[31801]), (16267,[31771]), (16271,[31756]), (16273,[31748]),
   (16278,[31729]), (16279,[31725]), (16283,[31710]), (16297,[31657]), (16301,[31642]),
   (16308,[31616]), (16309,[31612]), (16319,[31574]), (16321,[31567]), (16327,[31544]),
   (16333,[31522]), (16338,[31503]), (16342,[31489]), (16343,[31485]), (16349,[31463]),
   (16351,[31455]), (16361,[31418]), (16363,[31411]), (16369,[31389]), (16383,[31337]),
   (16391,[31308]), (16399,[31279]), (16404,[31261]), (16409,[31243]), (16412,[31232]),
   (16417,[31214]), (16422,[31196]), (16427,[31178]), (16434,[31153])]

def rows0p41c17 : Rows :=
  [(16439,[31135]), (16441,[31127]), (16447,[31106]), (16451,[31092]), (16454,[31081]),
   (16459,[31063]), (16463,[31049]), (16469,[31028]), (16477,[30999]), (16481,[30985]),
   (16483,[30978]), (16488,[30960]), (16493,[30943]), (16501,[30915]), (16507,[30894]),
   (16517,[30859]), (16519,[30852]), (16529,[30817]), (16531,[30810]), (16537,[30789]),
   (16544,[30765]), (16548,[30751]), (16553,[30734]), (16559,[30713]), (16562,[30703]),
   (16567,[30686]), (16571,[30672]), (16574,[30662]), (16579,[30644]), (16590,[30607]),
   (16591,[30604]), (16604,[30559]), (16610,[30539]), (16613,[30529]), (16619,[30509]),
   (16631,[30468]), (16633,[30462]), (16639,[30442]), (16650,[30405]), (16652,[30398]),
   (16657,[30382]), (16661,[30368]), (16663,[30362]), (16669,[30342]), (16674,[30325]),
   (16691,[30269]), (16694,[30259]), (16699,[30243]), (16703,[30230]), (16711,[30204]),
   (16718,[30181]), (16721,[30171]), (16729,[30145]), (16733,[30132]), (16740,[30109]),
   (16742,[30103]), (16748,[30083]), (16759,[30048]), (16764,[30032]), (16770,[30013]),
   (16771,[30009]), (16777,[29990]), (16781,[29978]), (16787,[29958])]

def rows0p41c18 : Rows :=
  [(16789,[29952]), (16800,[29917]), (16804,[29904]), (16811,[29882]), (16814,[29873]),
   (16817,[29863]), (16824,[29841]), (16831,[29819]), (16838,[29797]), (16844,[29779]),
   (16847,[29769]), (16853,[29750]), (16861,[29726]), (16867,[29707]), (16871,[29695]),
   (16874,[29685]), (16879,[29670]), (16883,[29657]), (16889,[29639]), (16898,[29611]),
   (16902,[29599]), (16904,[29593]), (16910,[29575]), (16921,[29541]), (16927,[29523]),
   (16931,[29510]), (16938,[29489]), (16943,[29474]), (16950,[29453]), (16957,[29432]),
   (16963,[29414]), (16967,[29402]), (16971,[29390]), (16980,[29363]), (16982,[29357]),
   (16988,[29339]), (16994,[29321]), (16997,[29312]), (17000,[29303]), (17010,[29274]),
   (17011,[29271]), (17023,[29235]), (17027,[29223]), (17030,[29214]), (17034,[29203]),
   (17042,[29179]), (17051,[29153]), (17053,[29147]), (17058,[29132]), (17065,[29112]),
   (17071,[29095]), (17077,[29077]), (17082,[29063]), (17089,[29042]), (17094,[29028]),
   (17100,[29011]), (17107,[28991]), (17111,[28979]), (17114,[28971]), (17117,[28962]),
   (17121,[28951]), (17123,[28945]), (17131,[28922]), (17138,[28902])]

def rows0p41c19 : Rows :=
  [(17142,[28891]), (17153,[28859]), (17159,[28843]), (17161,[28837]), (17168,[28817]),
   (17178,[28789]), (17180,[28783]), (17184,[28772]), (17189,[28758]), (17191,[28753]),
   (17198,[28733]), (17201,[28725]), (17206,[28711]), (17208,[28705]), (17211,[28697]),
   (17219,[28675]), (17221,[28669]), (17234,[28633]), (17239,[28619]), (17243,[28608]),
   (17249,[28592]), (17261,[28559]), (17264,[28551]), (17267,[28542]), (17275,[28521]),
   (17280,[28507]), (17287,[28488]), (17291,[28477]), (17293,[28472]), (17300,[28453]),
   (17311,[28423]), (17318,[28404]), (17322,[28393]), (17324,[28388]), (17329,[28375]),
   (17333,[28364]), (17342,[28340]), (17352,[28313]), (17358,[28297]), (17360,[28292]),
   (17363,[28284]), (17371,[28263]), (17377,[28247]), (17383,[28231]), (17387,[28221]),
   (17390,[28213]), (17394,[28202]), (17399,[28189]), (17401,[28184]), (17411,[28158]),
   (17417,[28142]), (17422,[28129]), (17429,[28111]), (17432,[28103]), (17441,[28079]),
   (17443,[28074]), (17449,[28059]), (17455,[28043]), (17461,[28028]), (17468,[28010]),
   (17471,[28002]), (17473,[27997]), (17478,[27984]), (17483,[27971])]

def rows0p41c20 : Rows :=
  [(17490,[27953]), (17491,[27951]), (17498,[27933]), (17503,[27920]), (17510,[27902]),
   (17513,[27895]), (17520,[27877]), (17528,[27857]), (17532,[27847]), (17539,[27829]),
   (17543,[27819]), (17551,[27799]), (17559,[27779]), (17561,[27774]), (17570,[27751]),
   (17573,[27744]), (17582,[27721]), (17588,[27707]), (17594,[27692]), (17597,[27684]),
   (17599,[27679]), (17604,[27667]), (17609,[27655]), (17618,[27632]), (17622,[27623]),
   (17623,[27620]), (17628,[27608]), (17634,[27593]), (17639,[27581]), (17651,[27552]),
   (17655,[27542]), (17660,[27530]), (17668,[27510]), (17672,[27501]), (17681,[27479]),
   (17683,[27474]), (17687,[27464]), (17701,[27431]), (17708,[27414]), (17711,[27407]),
   (17715,[27397]), (17725,[27373]), (17730,[27361]), (17737,[27345]), (17742,[27333]),
   (17748,[27319]), (17751,[27312]), (17755,[27302]), (17763,[27283]), (17768,[27271]),
   (17781,[27241]), (17784,[27234]), (17789,[27222]), (17791,[27217]), (17804,[27187]),
   (17807,[27180]), (17814,[27164]), (17819,[27152]), (17823,[27143]), (17827,[27134]),
   (17833,[27120]), (17837,[27110]), (17840,[27103]), (17851,[27078])]

def rows0p41c21 : Rows :=
  [(17864,[27048]), (17869,[27037]), (17875,[27023]), (17880,[27012]), (17882,[27007]),
   (17888,[26993]), (17891,[26987]), (17893,[26982]), (17903,[26959]), (17911,[26941]),
   (17917,[26928]), (17924,[26912]), (17929,[26901]), (17933,[26892]), (17943,[26869]),
   (17948,[26858]), (17952,[26849]), (17957,[26838]), (17959,[26833]), (17973,[26802]),
   (17978,[26791]), (17981,[26784]), (17987,[26771]), (17992,[26760]), (17995,[26753]),
   (17999,[26745]), (18002,[26738]), (18013,[26714]), (18019,[26701]), (18025,[26687]),
   (18038,[26659]), (18041,[26652]), (18043,[26648]), (18047,[26639]), (18050,[26633]),
   (18063,[26605]), (18074,[26581]), (18077,[26574]), (18079,[26570]), (18093,[26540]),
   (18097,[26531]), (18102,[26520]), (18105,[26514]), (18110,[26503]), (18113,[26497]),
   (18119,[26484]), (18121,[26480]), (18129,[26463]), (18135,[26450]), (18144,[26431]),
   (18149,[26420]), (18158,[26401]), (18164,[26388]), (18167,[26382]), (18172,[26372]),
   (18176,[26363]), (18181,[26353]), (18192,[26330]), (18198,[26317]), (18201,[26311]),
   (18204,[26304]), (18209,[26294]), (18212,[26288]), (18221,[26269])]

def rows0p41c22 : Rows :=
  [(18224,[26263]), (18229,[26252]), (18235,[26240]), (18241,[26228]), (18250,[26209]),
   (18251,[26207]), (18253,[26203]), (18259,[26190]), (18270,[26168]), (18283,[26141]),
   (18289,[26129]), (18300,[26107]), (18302,[26102]), (18309,[26088]), (18311,[26084]),
   (18314,[26078]), (18324,[26058]), (18332,[26042]), (18341,[26024]), (18351,[26003]),
   (18353,[25999]), (18368,[25969]), (18374,[25957]), (18377,[25951]), (18381,[25943]),
   (18383,[25939]), (18393,[25920]), (18401,[25904]), (18407,[25892]), (18414,[25878]),
   (18419,[25868]), (18428,[25850]), (18433,[25841]), (18439,[25829]), (18444,[25819]),
   (18450,[25807]), (18453,[25801]), (18457,[25794]), (18462,[25784]), (18465,[25778]),
   (18468,[25772]), (18481,[25747]), (18493,[25724]), (18500,[25710]), (18503,[25704]),
   (18509,[25693]), (18512,[25687]), (18519,[25673]), (18522,[25668]), (18525,[25662]),
   (18527,[25658]), (18535,[25643]), (18540,[25633]), (18541,[25631]), (18552,[25610]),
   (18553,[25608]), (18562,[25591]), (18563,[25589]), (18569,[25578]), (18584,[25550]),
   (18588,[25542]), (18590,[25538]), (18598,[25523]), (18611,[25499])]

def rows0p41c23 : Rows :=
  [(18619,[25484]), (18633,[25457]), (18638,[25448]), (18643,[25439]), (18648,[25430]),
   (18649,[25428]), (18658,[25411]), (18659,[25409]), (18665,[25398]), (18671,[25387]),
   (18674,[25381]), (18678,[25374]), (18680,[25370]), (18691,[25350]), (18701,[25332]),
   (18703,[25328]), (18711,[25313]), (18713,[25310]), (18720,[25297]), (18727,[25284]),
   (18733,[25273]), (18739,[25262]), (18744,[25253]), (18749,[25244]), (18753,[25237]),
   (18757,[25230]), (18763,[25219]), (18774,[25199]), (18779,[25190]), (18789,[25172]),
   (18794,[25163]), (18799,[25154]), (18803,[25147]), (18817,[25122]), (18830,[25099]),
   (18833,[25093]), (18841,[25079]), (18850,[25063]), (18853,[25058]), (18858,[25049]),
   (18861,[25044]), (18870,[25028]), (18874,[25021]), (18878,[25014]), (18881,[25009]),
   (18885,[25002]), (18899,[24977]), (18902,[24972]), (18913,[24953]), (18918,[24944]),
   (18925,[24932]), (18930,[24923]), (18937,[24911]), (18943,[24901]), (18950,[24889]),
   (18965,[24863]), (18971,[24853]), (18974,[24847]), (18979,[24839]), (18988,[24823]),
   (18989,[24822]), (19002,[24800]), (19003,[24798]), (19013,[24781])]

def rows0p41c24 : Rows :=
  [(19021,[24767]), (19027,[24757]), (19032,[24749]), (19039,[24737]), (19045,[24727]),
   (19049,[24720]), (19055,[24710]), (19060,[24701]), (19071,[24683]), (19073,[24680]),
   (19080,[24668]), (19085,[24660]), (19089,[24653]), (19091,[24650]), (19095,[24643]),
   (19102,[24631]), (19110,[24618]), (19113,[24613]), (19121,[24600]), (19127,[24590]),
   (19138,[24572]), (19139,[24570]), (19145,[24560]), (19149,[24554]), (19153,[24547]),
   (19158,[24539]), (19164,[24529]), (19171,[24517]), (19180,[24503]), (19182,[24499]),
   (19187,[24491]), (19189,[24488]), (19193,[24482]), (19201,[24469]), (19208,[24457]),
   (19213,[24449]), (19219,[24439]), (19223,[24433]), (19231,[24420]), (19239,[24407]),
   (19241,[24404]), (19249,[24391]), (19260,[24373]), (19268,[24361]), (19276,[24348]),
   (19280,[24341]), (19294,[24319]), (19298,[24313]), (19301,[24308]), (19305,[24302]),
   (19310,[24294]), (19329,[24264]), (19333,[24257]), (19337,[24251]), (19339,[24248]),
   (19345,[24239]), (19351,[24229]), (19364,[24209]), (19368,[24203]), (19375,[24192]),
   (19382,[24181]), (19387,[24173]), (19393,[24164]), (19401,[24151])]

def rows0p41c25 : Rows :=
  [(19409,[24139]), (19417,[24127]), (19422,[24119]), (19426,[24113]), (19428,[24110]),
   (19429,[24108]), (19436,[24097]), (19445,[24083]), (19449,[24077]), (19453,[24071]),
   (19459,[24062]), (19465,[24053]), (19469,[24047]), (19471,[24044]), (19480,[24030]),
   (19484,[24024]), (19495,[24007]), (19499,[24001]), (19504,[23994]), (19508,[23987]),
   (19511,[23983]), (19519,[23971]), (19531,[23953]), (19547,[23929]), (19551,[23923]),
   (19555,[23917]), (19559,[23911]), (19567,[23899]), (19571,[23893]), (19575,[23887]),
   (19580,[23880]), (19584,[23874]), (19592,[23862]), (19599,[23851]), (19604,[23844]),
   (19611,[23834]), (19621,[23819]), (19628,[23809]), (19633,[23801]), (19640,[23791]),
   (19652,[23773]), (19662,[23759]), (19670,[23747]), (19673,[23743]), (19681,[23731]),
   (19689,[23719]), (19693,[23714]), (19697,[23708]), (19702,[23701]), (19707,[23693]),
   (19710,[23689]), (19711,[23688]), (19718,[23677]), (19728,[23663]), (19731,[23659]),
   (19743,[23641]), (19752,[23629]), (19753,[23627]), (19766,[23609]), (19770,[23603]),
   (19773,[23599]), (19777,[23593]), (19781,[23587]), (19785,[23582])]

def rows0p41c26 : Rows :=
  [(19787,[23579]), (19795,[23567]), (19802,[23557]), (19808,[23549]), (19815,[23539]),
   (19819,[23533]), (19828,[23521]), (19829,[23519]), (19840,[23504]), (19842,[23501]),
   (19845,[23497]), (19850,[23490]), (19855,[23483]), (19862,[23473]), (19871,[23461]),
   (19879,[23449]), (19888,[23437]), (19892,[23431]), (19898,[23423]), (19907,[23411]),
   (19909,[23408]), (19915,[23399]), (19920,[23393]), (19927,[23383]), (19931,[23377]),
   (19936,[23371]), (19937,[23369]), (19941,[23364]), (19950,[23351]), (19953,[23347]),
   (19963,[23334]), (19968,[23327]), (19971,[23323]), (19979,[23312]), (19993,[23293]),
   (20001,[23282]), (20003,[23279]), (20012,[23267]), (20024,[23251]), (20033,[23239]),
   (20042,[23227]), (20052,[23213]), (20059,[23204]), (20064,[23197]), (20074,[23184]),
   (20082,[23173]), (20091,[23161]), (20101,[23148]), (20109,[23137]), (20114,[23131]),
   (20120,[23123]), (20123,[23119]), (20138,[23099]), (20147,[23087]), (20150,[23083]),
   (20159,[23071]), (20161,[23069]), (20173,[23053]), (20178,[23047]), (20182,[23041]),
   (20184,[23039]), (20191,[23030]), (20197,[23022]), (20201,[23017])]

def rows0p41c27 : Rows :=
  [(20205,[23011]), (20214,[23000]), (20219,[22993]), (20221,[22991]), (20235,[22973]),
   (20242,[22964]), (20244,[22961]), (20252,[22951]), (20258,[22943]), (20263,[22937]),
   (20270,[22928]), (20284,[22910]), (20289,[22903]), (20291,[22901]), (20300,[22889]),
   (20308,[22879]), (20310,[22877]), (20313,[22873]), (20324,[22859]), (20329,[22853]),
   (20337,[22843]), (20341,[22837]), (20348,[22829]), (20352,[22824]), (20356,[22819]),
   (20357,[22817]), (20362,[22811]), (20370,[22801]), (20381,[22787]), (20389,[22777]),
   (20396,[22769]), (20408,[22754]), (20413,[22747]), (20418,[22741]), (20429,[22728]),
   (20433,[22723]), (20437,[22718]), (20444,[22709]), (20454,[22697]), (20459,[22691]),
   (20467,[22681]), (20476,[22670]), (20478,[22667]), (20481,[22664]), (20483,[22661]),
   (20491,[22651]), (20498,[22643]), (20516,[22621]), (20522,[22614]), (20536,[22597]),
   (20541,[22591]), (20550,[22580]), (20552,[22577]), (20557,[22571]), (20567,[22559]),
   (20572,[22553]), (20590,[22532]), (20597,[22523]), (20605,[22514]), (20610,[22508]),
   (20616,[22501]), (20617,[22499]), (20622,[22493]), (20626,[22489])]

def rows0p41c28 : Rows :=
  [(20627,[22487]), (20641,[22471]), (20651,[22459]), (20653,[22457]), (20661,[22447]),
   (20666,[22441]), (20678,[22427]), (20681,[22424]), (20687,[22417]), (20692,[22411]),
   (20693,[22409]), (20704,[22397]), (20709,[22391]), (20712,[22387]), (20717,[22381]),
   (20728,[22369]), (20729,[22367]), (20734,[22362]), (20738,[22357]), (20745,[22349]),
   (20750,[22343]), (20753,[22340]), (20759,[22333]), (20776,[22313]), (20781,[22307]),
   (20795,[22291]), (20805,[22280]), (20807,[22277]), (20811,[22273]), (20821,[22261]),
   (20832,[22249]), (20833,[22248]), (20839,[22241]), (20849,[22229]), (20855,[22223]),
   (20858,[22219]), (20863,[22213]), (20869,[22207]), (20874,[22201]), (20881,[22193]),
   (20892,[22181]), (20895,[22177]), (20901,[22171]), (20908,[22163]), (20922,[22147]),
   (20934,[22134]), (20943,[22123]), (20949,[22117]), (20954,[22111]), (20961,[22103]),
   (20967,[22097]), (20972,[22091]), (20981,[22081]), (20983,[22079]), (20988,[22073]),
   (20992,[22069]), (21008,[22051]), (21019,[22039]), (21027,[22031]), (21030,[22027]),
   (21036,[22021]), (21037,[22020]), (21043,[22013]), (21058,[21997])]

def rows0p41c29 : Rows :=
  [(21063,[21991]), (21074,[21979]), (21081,[21972]), (21091,[21961]), (21098,[21953]),
   (21102,[21949]), (21104,[21947]), (21107,[21943]), (21113,[21937]), (21130,[21919]),
   (21137,[21911]), (21141,[21907]), (21148,[21899]), (21154,[21893]), (21159,[21887]),
   (21163,[21883]), (21169,[21877]), (21174,[21871]), (21182,[21863]), (21193,[21851]),
   (21203,[21841]), (21214,[21829]), (21221,[21821]), (21225,[21817]), (21231,[21811]),
   (21233,[21809]), (21242,[21799]), (21248,[21793]), (21254,[21787]), (21259,[21781]),
   (21273,[21767]), (21278,[21762]), (21288,[21751]), (21296,[21743]), (21300,[21739]),
   (21311,[21727]), (21319,[21719]), (21325,[21713]), (21336,[21701]), (21346,[21691]),
   (21348,[21689]), (21354,[21683]), (21363,[21673]), (21369,[21667]), (21383,[21653]),
   (21389,[21647]), (21393,[21643]), (21404,[21631]), (21418,[21617]), (21422,[21613]),
   (21434,[21601]), (21446,[21589]), (21451,[21584]), (21457,[21577]), (21471,[21563]),
   (21475,[21559]), (21483,[21551]), (21487,[21547]), (21501,[21533]), (21505,[21529]),
   (21511,[21523]), (0,[])]

def rows0p47c0 : Rows :=
  [(54,[90]), (59,[79]), (63,[73]), (74,[]), (79,[1306]), (83,[738]), (89,[466]), (97,[328]),
   (101,[290]), (103,[275]), (108,[245]), (109,[240]), (113,[223]), (128,[181]), (132,[174]),
   (139,[163]), (149,[151]), (191,[]), (193,[26166]), (197,[7051]), (199,[5206]), (211,[2110]),
   (223,[1377]), (227,[1243]), (229,[1187]), (233,[1091]), (239,[977]), (241,[945]), (251,[818]),
   (257,[761]), (263,[713]), (269,[673]), (271,[660]), (278,[622]), (281,[608]), (283,[599]),
   (289,[574]), (293,[559]), (309,[509]), (311,[503]), (315,[493]), (317,[488]), (326,[468]),
   (332,[457]), (339,[444]), (347,[431]), (354,[421]), (363,[409]), (369,[401]), (373,[397]),
   (380,[389]), (0,[])]

def rows0p53c0 : Rows :=
  [(59,[99]), (63,[89]), (69,[79]), (75,[73]), (90,[]), (97,[1491]), (101,[936]), (103,[797]),
   (107,[621]), (109,[563]), (113,[477]), (127,[327]), (133,[293]), (138,[272]), (140,[264]),
   (151,[233]), (162,[211]), (169,[200]), (174,[193]), (185,[181]), (0,[])]

def rows0p59c0 : Rows :=
  [(61,[115]), (67,[98]), (72,[89]), (76,[84]), (110,[]), (113,[4948]), (127,[865]), (131,[719]),
   (137,[581]), (139,[548]), (149,[435]), (151,[419]), (157,[379]), (163,[348]), (167,[331]),
   (174,[307]), (179,[293]), (183,[283]), (192,[264]), (195,[258]), (199,[251]), (212,[233]), (0,[])]

def rows0p61c0 : Rows :=
  [(67,[104]), (75,[89]), (80,[83]), (117,[]), (127,[1648]), (131,[1187]), (137,[854]), (139,[785]),
   (149,[572]), (151,[544]), (157,[479]), (163,[431]), (167,[406]), (173,[374]), (179,[349]),
   (182,[338]), (191,[311]), (198,[294]), (200,[290]), (211,[270]), (224,[251]), (233,[241]),
   (2588,[]), (2591,[2252870]), (2593,[1349125]), (2599,[613306]), (2603,[450229]), (2609,[322209]),
   (2617,[233976]), (2621,[205912]), (2623,[194287]), (2627,[174615]), (2633,[151668]),
   (2641,[129157]), (2647,[116281]), (2657,[99799]), (2659,[97060]), (2663,[92020]), (2669,[85394]),
   (2671,[83398]), (2677,[77949]), (2683,[73188]), (2687,[70335]), (2689,[68993]), (2693,[66463]),
   (2699,[63010]), (2701,[61940]), (2707,[58947]), (2711,[57114]), (2713,[56241]), (2719,[53783]),
   (2729,[50152]), (2731,[49487]), (2741,[46421]), (2747,[44767]), (2749,[44243]), (2753,[43233]),
   (2759,[41806]), (2767,[40053]), (2771,[39234]), (2773,[38838]), (2777,[38071]), (2789,[35952]),
   (2791,[35623])]

def rows0p61c1 : Rows :=
  [(2797,[34675]), (2801,[34072]), (2803,[33779]), (2809,[32932]), (2813,[32393]), (2819,[31619]),
   (2831,[30185]), (2833,[29960]), (2837,[29520]), (2839,[29305]), (2843,[28886]), (2851,[28086]),
   (2857,[27517]), (2861,[27152]), (2867,[26624]), (2869,[26453]), (2879,[25633]), (2881,[25475]),
   (2887,[25016]), (2897,[24290]), (2903,[23877]), (2909,[23479]), (2911,[23349]), (2917,[22971]),
   (2921,[22726]), (2923,[22606]), (2927,[22369]), (2929,[22253]), (2939,[21693]), (2941,[21585]),
   (2953,[20960]), (2957,[20761]), (2963,[20470]), (2969,[20189]), (2971,[20097]), (2983,[19565]),
   (2987,[19394]), (2993,[19145]), (2999,[18904]), (3001,[18825]), (3007,[18592]), (3011,[18441]),
   (3013,[18366]), (3019,[18147]), (3023,[18003]), (3037,[17523]), (3041,[17391]), (3043,[17326]),
   (3049,[17134]), (3053,[17009]), (3061,[16765]), (3067,[16587]), (3071,[16471]), (3077,[16301]),
   (3079,[16245]), (3083,[16135]), (3089,[15973]), (3097,[15762]), (3103,[15609]), (3109,[15459]),
   (3119,[15216]), (3121,[15169]), (3127,[15029]), (3131,[14937])]

def rows0p61c2 : Rows :=
  [(3137,[14802]), (3139,[14758]), (3149,[14541]), (3151,[14498]), (3161,[14291]), (3163,[14250]),
   (3167,[14169]), (3169,[14129]), (3173,[14051]), (3181,[13896]), (3187,[13783]), (3191,[13708]),
   (3193,[13672]), (3197,[13599]), (3203,[13491]), (3209,[13386]), (3217,[13249]), (3221,[13181]),
   (3229,[13049]), (3233,[12984]), (3239,[12888]), (3247,[12763]), (3251,[12702]), (3253,[12671]),
   (3257,[12611]), (3259,[12581]), (3271,[12406]), (3277,[12320]), (3281,[12264]), (3287,[12181]),
   (3293,[12099]), (3299,[12019]), (3301,[11993]), (3307,[11914]), (3313,[11837]), (3317,[11786]),
   (3319,[11761]), (3323,[11711]), (3329,[11637]), (3331,[11613]), (3337,[11541]), (3343,[11469]),
   (3347,[11423]), (3349,[11399]), (3359,[11285]), (3361,[11263]), (3371,[11152]), (3373,[11130]),
   (3379,[11065]), (3383,[11022]), (3389,[10959]), (3391,[10938]), (3397,[10877]), (3401,[10836]),
   (3403,[10815]), (3407,[10775]), (3413,[10716]), (3427,[10580]), (3431,[10542]), (3433,[10523]),
   (3439,[10467]), (3449,[10376]), (3457,[10304]), (3461,[10269])]

def rows0p61c3 : Rows :=
  [(3463,[10251]), (3467,[10216]), (3469,[10199]), (3473,[10165]), (3481,[10097]), (3491,[10014]),
   (3499,[9948]), (3503,[9916]), (3511,[9853]), (3517,[9806]), (3527,[9729]), (3529,[9714]),
   (3533,[9684]), (3539,[9639]), (3541,[9624]), (3547,[9580]), (3551,[9551]), (3558,[9501]),
   (3559,[9494]), (3569,[9423]), (3571,[9409]), (3581,[9341]), (3583,[9327]), (3587,[9300]),
   (3589,[9287]), (3593,[9260]), (3600,[9214]), (3607,[9168]), (3611,[9143]), (3613,[9130]),
   (3617,[9104]), (3623,[9067]), (3629,[9029]), (3631,[9017]), (3637,[8980]), (3643,[8944]),
   (3649,[8908]), (3659,[8849]), (3668,[8797]), (3671,[8779]), (3674,[8762]), (3677,[8745]),
   (3683,[8711]), (3691,[8667]), (3697,[8634]), (3701,[8612]), (3710,[8564]), (3714,[8543]),
   (3719,[8517]), (3722,[8501]), (3727,[8475]), (3733,[8444]), (3737,[8424]), (3739,[8414]),
   (3743,[8393]), (3749,[8363]), (3761,[8304]), (3763,[8295]), (3767,[8275]), (3769,[8266]),
   (3780,[8213]), (3781,[8208]), (3791,[8162]), (3793,[8152])]

def rows0p61c4 : Rows :=
  [(3797,[8134]), (3799,[8125]), (3804,[8102]), (3811,[8071]), (3821,[8026]), (3823,[8017]),
   (3827,[8000]), (3834,[7969]), (3841,[7939]), (3847,[7914]), (3851,[7897]), (3854,[7884]),
   (3860,[7859]), (3864,[7843]), (3870,[7818]), (3877,[7790]), (3881,[7774]), (3889,[7742]),
   (3893,[7726]), (3902,[7691]), (3907,[7671]), (3912,[7652]), (3917,[7633]), (3920,[7622]),
   (3924,[7607]), (3930,[7584]), (3932,[7577]), (3939,[7551]), (3944,[7533]), (3947,[7522]),
   (3953,[7500]), (3959,[7479]), (3961,[7472]), (3970,[7440]), (3973,[7429]), (3978,[7412]),
   (3983,[7394]), (3989,[7374]), (4001,[7333]), (4003,[7327]), (4007,[7313]), (4009,[7307]),
   (4013,[7293]), (4022,[7264]), (4027,[7248]), (4032,[7231]), (4034,[7225]), (4049,[7177]),
   (4051,[7171]), (4057,[7152]), (4064,[7131]), (4073,[7103]), (4080,[7082]), (4087,[7061]),
   (4093,[7043]), (4097,[7031]), (4101,[7020]), (4111,[6990]), (4117,[6973]), (4127,[6945]),
   (4132,[6931]), (4137,[6917]), (4139,[6911]), (4142,[6903])]

def rows0p61c5 : Rows :=
  [(4153,[6872]), (4158,[6859]), (4162,[6848]), (4164,[6842]), (4171,[6824]), (4178,[6805]),
   (4182,[6794]), (4183,[6792]), (4187,[6781]), (4192,[6768]), (4203,[6740]), (4211,[6719]),
   (4217,[6704]), (4219,[6699]), (4223,[6689]), (4229,[6674]), (4231,[6669]), (4237,[6654]),
   (4242,[6642]), (4244,[6637]), (4249,[6625]), (4254,[6613]), (4259,[6601]), (4262,[6593]),
   (4267,[6581]), (4271,[6572]), (4274,[6565]), (4284,[6541]), (4289,[6530]), (4297,[6511]),
   (4310,[6482]), (4314,[6473]), (4323,[6452]), (4327,[6444]), (4332,[6433]), (4337,[6422]),
   (4343,[6408]), (4352,[6389]), (4359,[6374]), (4365,[6361]), (4369,[6353]), (4373,[6344]),
   (4380,[6330]), (4388,[6313]), (4394,[6301]), (4399,[6290]), (4409,[6270]), (4423,[6242]),
   (4427,[6234]), (4429,[6230]), (4442,[6204]), (4449,[6191]), (4451,[6187]), (4455,[6179]),
   (4458,[6173]), (4463,[6164]), (4470,[6151]), (4474,[6143]), (4486,[6121]), (4490,[6113]),
   (4493,[6108]), (4508,[6080]), (4515,[6067]), (4519,[6060])]

def rows0p61c6 : Rows :=
  [(4523,[6053]), (4532,[6037]), (4547,[6011]), (4549,[6007]), (4559,[5990]), (4563,[5983]),
   (4571,[5969]), (4574,[5964]), (4577,[5959]), (4580,[5954]), (4584,[5947]), (4592,[5934]),
   (4598,[5924]), (4602,[5917]), (4605,[5912]), (4607,[5909]), (4624,[5881]), (4633,[5867]),
   (4639,[5857]), (4643,[5851]), (4650,[5840]), (4654,[5833]), (4658,[5827]), (4662,[5821]),
   (4667,[5813]), (4675,[5801]), (4681,[5791]), (4689,[5779]), (4693,[5773]), (4709,[5749]),
   (4717,[5737]), (4722,[5730]), (4726,[5724]), (4731,[5717]), (4733,[5714]), (4747,[5693]),
   (4754,[5683]), (4763,[5671]), (4771,[5659]), (4777,[5651]), (4784,[5641]), (4790,[5633]),
   (4794,[5627]), (4801,[5618]), (4816,[5597]), (4821,[5591]), (4834,[5573]), (4842,[5563]),
   (4843,[5561]), (4852,[5549]), (4857,[5543]), (4860,[5539]), (4866,[5531]), (4869,[5527]),
   (4874,[5521]), (4880,[5513]), (4885,[5507]), (4890,[5501]), (4893,[5497]), (4897,[5492]),
   (4904,[5483]), (4909,[5477]), (4913,[5472]), (4922,[5461])]

def rows0p61c7 : Rows :=
  [(4931,[5450]), (4936,[5443]), (4938,[5441]), (4946,[5431]), (4956,[5419]), (4958,[5417]),
   (4973,[5399]), (4982,[5389]), (4988,[5382]), (4997,[5371]), (5004,[5363]), (5013,[5353]),
   (5018,[5347]), (5025,[5339]), (5030,[5333]), (5039,[5323]), (5041,[5321]), (5052,[5309]),
   (5057,[5303]), (5063,[5297]), (5072,[5287]), (5078,[5281]), (5085,[5273]), (5091,[5267]),
   (5106,[5251]), (5108,[5249]), (5119,[5237]), (5123,[5233]), (5129,[5227]), (5146,[5209]),
   (5148,[5207]), (5158,[5197]), (5172,[5183]), (0,[])]

def rows0p71c0 : Rows :=
  [(75,[113]), (80,[103]), (84,[97]), (162,[]), (163,[29466]), (167,[5610]), (173,[2615]),
   (179,[1744]), (181,[1577]), (191,[1088]), (193,[1028]), (197,[928]), (199,[887]), (211,[709]),
   (223,[601]), (227,[574]), (229,[562]), (235,[529]), (239,[510]), (241,[501]), (251,[463]),
   (257,[444]), (265,[422]), (270,[410]), (274,[401]), (279,[391]), (283,[383]), (289,[373]),
   (296,[362]), (315,[337]), (320,[331]), (0,[])]

def rows0p73c0 : Rows :=
  [(79,[110]), (83,[103]), (172,[]), (173,[638175]), (179,[5207]), (181,[3956]), (191,[1859]),
   (193,[1691]), (197,[1439]), (199,[1341]), (211,[973]), (223,[781]), (227,[736]), (229,[716]),
   (233,[679]), (239,[633]), (241,[620]), (251,[563]), (258,[530]), (263,[511]), (269,[489]),
   (272,[480]), (277,[465]), (283,[449]), (290,[433]), (295,[422]), (308,[398]), (312,[391]),
   (313,[390]), (317,[384]), (325,[373]), (334,[361]), (342,[353]), (0,[])]

def rows0p79c0 : Rows :=
  [(211,[125]), (223,[3988]), (227,[3041]), (229,[2726]), (233,[2268]), (239,[1827]), (241,[1719]),
   (251,[1341]), (257,[1194]), (263,[1080]), (269,[990]), (271,[964]), (277,[896]), (281,[856]),
   (284,[830]), (289,[790]), (293,[762]), (308,[677]), (311,[663]), (313,[654]), (318,[633]),
   (323,[614]), (331,[587]), (337,[569]), (347,[543]), (353,[529]), (362,[510]), (367,[500]),
   (374,[488]), (379,[480]), (387,[467]), (390,[463]), (391,[462]), (400,[450]), (405,[443]),
   (409,[439]), (426,[421]), (0,[])]

def rows0p83c0 : Rows :=
  [(89,[113]), (98,[101]), (242,[]), (251,[7047]), (257,[4276]), (263,[3108]), (269,[2465]),
   (271,[2310]), (277,[1953]), (281,[1776]), (283,[1701]), (289,[1514]), (293,[1413]), (307,[1160]),
   (311,[1106]), (313,[1082]), (317,[1037]), (323,[978]), (331,[912]), (338,[863]), (347,[809]),
   (349,[799]), (354,[774]), (359,[751]), (361,[742]), (368,[714]), (374,[693]), (380,[673]),
   (384,[661]), (389,[647]), (391,[641]), (400,[619]), (402,[614]), (411,[594]), (419,[578]),
   (423,[571]), (431,[557]), (434,[552]), (437,[547]), (441,[541]), (449,[529]), (465,[509]),
   (470,[503]), (479,[493]), (0,[])]

def rows0p89c0 : Rows :=
  [(99,[109]), (101,[107]), (301,[]), (307,[17309]), (311,[10073]), (313,[8359]), (317,[6267]),
   (323,[4594]), (331,[3426]), (337,[2896]), (347,[2325]), (349,[2239]), (353,[2089]), (359,[1902]),
   (361,[1848]), (367,[1706]), (373,[1588]), (379,[1488]), (383,[1430]), (389,[1352]), (391,[1329]),
   (397,[1264]), (401,[1225]), (409,[1157]), (419,[1084]), (421,[1071]), (431,[1011]), (433,[1000]),
   (437,[980]), (439,[970]), (443,[951]), (450,[920]), (458,[889]), (461,[878]), (465,[863]),
   (467,[857]), (479,[819]), (487,[797]), (494,[779]), (501,[762]), (503,[757]), (509,[744]),
   (521,[720]), (524,[714]), (527,[709]), (530,[703]), (542,[683]), (548,[674]), (553,[667]),
   (557,[661]), (563,[653]), (570,[643]), (572,[641]), (580,[631]), (591,[619]), (596,[613]),
   (602,[607]), (0,[])]

def rows0p97c0 : Rows :=
  [(106,[113]), (110,[109]), (418,[]), (419,[235097]), (421,[64472]), (431,[14237]), (433,[12363]),
   (437,[9815]), (439,[8909]), (443,[7537]), (449,[6148]), (457,[4965]), (461,[4539]), (463,[4355]),
   (467,[4032]), (479,[3318]), (487,[2981]), (491,[2840]), (493,[2775]), (499,[2600]), (503,[2497]),
   (509,[2359]), (521,[2133]), (523,[2100]), (527,[2038]), (529,[2009]), (541,[1853]), (547,[1786]),
   (551,[1745]), (557,[1688]), (563,[1635]), (569,[1587]), (571,[1571]), (577,[1528]), (587,[1462]),
   (589,[1450]), (593,[1426]), (600,[1387]), (601,[1382]), (607,[1351]), (613,[1323]), (617,[1304]),
   (620,[1291]), (630,[1250]), (632,[1242]), (641,[1209]), (643,[1202]), (647,[1188]), (654,[1165]),
   (660,[1147]), (662,[1141]), (668,[1123]), (673,[1109]), (677,[1099]), (684,[1081]), (691,[1064]),
   (697,[1050]), (702,[1039]), (703,[1037]), (710,[1022]), (714,[1014]), (719,[1004]), (730,[983]),
   (733,[978])]

def rows0p97c1 : Rows :=
  [(739,[967]), (747,[954]), (751,[947]), (757,[938]), (763,[929]), (770,[919]), (775,[912]),
   (783,[901]), (789,[893]), (797,[883]), (799,[881]), (814,[863]), (818,[859]), (823,[853]),
   (835,[841]), (0,[])]

def rows0p101c0 : Rows :=
  [(504,[125]), (509,[51855]), (521,[15557]), (523,[13971]), (527,[11626]), (529,[10736]),
   (541,[7415]), (547,[6450]), (551,[5944]), (557,[5328]), (563,[4837]), (569,[4437]), (571,[4319]),
   (577,[4006]), (587,[3583]), (589,[3511]), (593,[3376]), (599,[3194]), (601,[3139]), (607,[2985]),
   (613,[2849]), (617,[2766]), (619,[2726]), (629,[2548]), (631,[2516]), (641,[2369]), (643,[2342]),
   (647,[2291]), (653,[2219]), (659,[2153]), (661,[2132]), (667,[2072]), (673,[2016]), (677,[1981]),
   (683,[1931]), (691,[1870]), (697,[1828]), (701,[1801]), (703,[1788]), (709,[1750]), (713,[1726]),
   (719,[1692]), (727,[1650]), (731,[1629]), (733,[1620]), (739,[1591]), (743,[1573]), (751,[1538]),
   (757,[1514]), (762,[1494]), (771,[1461]), (773,[1454]), (779,[1433]), (788,[1403]), (798,[1373]),
   (799,[1370]), (812,[1333]), (817,[1320]), (822,[1307]), (823,[1305]), (828,[1292]), (829,[1290]),
   (842,[1260]), (852,[1238])]

def rows0p101c1 : Rows :=
  [(855,[1232]), (859,[1223]), (864,[1213]), (877,[1189]), (881,[1181]), (887,[1171]), (894,[1159]),
   (899,[1151]), (901,[1147]), (912,[1130]), (920,[1118]), (930,[1103]), (937,[1094]), (942,[1087]),
   (946,[1082]), (953,[1073]), (961,[1063]), (971,[1051]), (981,[1039]), (983,[1037]), (998,[1021]),
   (1006,[1013]), (1010,[1009]), (0,[])]

def rows0p103c0 : Rows :=
  [(557,[125]), (563,[61441]), (569,[28647]), (571,[24371]), (577,[16906]), (587,[11295]),
   (589,[10606]), (593,[9462]), (599,[8163]), (601,[7811]), (607,[6925]), (613,[6232]), (617,[5848]),
   (619,[5675]), (629,[4956]), (631,[4835]), (641,[4321]), (643,[4232]), (647,[4068]), (653,[3846]),
   (659,[3651]), (661,[3591]), (667,[3424]), (673,[3275]), (677,[3184]), (683,[3058]), (691,[2908]),
   (697,[2806]), (701,[2743]), (703,[2713]), (709,[2628]), (713,[2574]), (719,[2499]), (727,[2407]),
   (731,[2365]), (733,[2344]), (739,[2285]), (743,[2247]), (751,[2177]), (757,[2129]), (762,[2090]),
   (769,[2039]), (773,[2012]), (780,[1966]), (787,[1923]), (797,[1866]), (799,[1855]), (809,[1803]),
   (812,[1789]), (817,[1765]), (822,[1742]), (824,[1733]), (827,[1720]), (829,[1711]), (839,[1670]),
   (842,[1659]), (852,[1621]), (854,[1614]), (857,[1603]), (860,[1593]), (863,[1583]), (877,[1538]),
   (882,[1523]), (884,[1517])]

def rows0p103c1 : Rows :=
  [(889,[1502]), (893,[1491]), (900,[1472]), (905,[1459]), (907,[1454]), (912,[1441]), (919,[1424]),
   (929,[1400]), (937,[1383]), (941,[1374]), (943,[1370]), (947,[1361]), (953,[1349]), (961,[1334]),
   (967,[1322]), (975,[1307]), (977,[1304]), (984,[1292]), (989,[1283]), (991,[1280]), (1004,[1259]),
   (1010,[1249]), (1015,[1242]), (1022,[1232]), (1031,[1219]), (1035,[1213]), (1039,[1208]),
   (1050,[1193]), (1053,[1189]), (1068,[1171]), (1074,[1164]), (1083,[1153]), (1088,[1148]),
   (1096,[1139]), (1105,[1129]), (1111,[1123]), (0,[])]

def rows0p107c0 : Rows :=
  [(698,[125]), (701,[211058]), (703,[113906]), (709,[48155]), (713,[34908]), (719,[24812]),
   (727,[18003]), (731,[15862]), (733,[14978]), (739,[12854]), (743,[11757]), (751,[10066]),
   (757,[9103]), (761,[8563]), (769,[7669]), (773,[7294]), (779,[6801]), (787,[6248]), (797,[5684]),
   (799,[5585]), (809,[5142]), (811,[5063]), (817,[4841]), (821,[4706]), (823,[4641]), (827,[4518]),
   (829,[4460]), (839,[4192]), (841,[4143]), (851,[3916]), (853,[3875]), (857,[3795]), (859,[3756]),
   (863,[3681]), (877,[3447]), (881,[3387]), (883,[3358]), (887,[3301]), (893,[3221]), (899,[3145]),
   (901,[3121]), (907,[3051]), (911,[3007]), (919,[2923]), (929,[2827]), (937,[2755]), (941,[2721]),
   (943,[2705]), (947,[2672]), (953,[2626]), (961,[2567]), (967,[2525]), (972,[2492]), (977,[2460]),
   (983,[2422]), (989,[2387]), (991,[2375]), (997,[2341]), (1003,[2309]), (1007,[2288]),
   (1010,[2273]), (1013,[2258]), (1019,[2229]), (1022,[2214])]

def rows0p107c1 : Rows :=
  [(1031,[2173]), (1033,[2165]), (1037,[2147]), (1039,[2139]), (1051,[2090]), (1062,[2047]),
   (1064,[2040]), (1069,[2022]), (1074,[2004]), (1081,[1980]), (1087,[1961]), (1092,[1945]),
   (1095,[1935]), (1097,[1929]), (1103,[1911]), (1109,[1893]), (1118,[1867]), (1123,[1854]),
   (1131,[1832]), (1139,[1812]), (1148,[1789]), (1153,[1777]), (1159,[1763]), (1163,[1754]),
   (1172,[1734]), (1182,[1712]), (1188,[1700]), (1189,[1698]), (1197,[1682]), (1203,[1670]),
   (1207,[1663]), (1214,[1649]), (1217,[1644]), (1221,[1637]), (1223,[1633]), (1230,[1621]),
   (1231,[1619]), (1237,[1609]), (1241,[1602]), (1248,[1591]), (1253,[1583]), (1260,[1572]),
   (1272,[1553]), (1275,[1549]), (1279,[1543]), (1283,[1537]), (1293,[1523]), (1297,[1518]),
   (1302,[1511]), (1309,[1501]), (1320,[1487]), (1323,[1483]), (1333,[1471]), (1343,[1459]),
   (1350,[1451]), (1360,[1439]), (1366,[1433]), (1369,[1430]), (1375,[1423]), (1386,[1411]),
   (1388,[1409]), (0,[])]

def table0 : Table :=
  [(3,[38,39,41,42,44,45,47,48,51,54,57],rows0p3c0),
   (5,[45,46,48,50,51,53,56,58,61],rows0p5c0),
   (7,[51,54,55,56,58,61,62,63,65],rows0p7c0),
   (11,[55,56,57,58,62,66,68],[rows0p11c0,rows0p11c1].flatten),
   (13,[57,59,60,61,62,65],rows0p13c0),
   (17,[60,63,66,68],rows0p17c0),
   (19,[59,63,65],[rows0p19c0,rows0p19c1].flatten),
   (23,[63,66],[rows0p23c0,rows0p23c1].flatten),
   (29,[61,65,66],[rows0p29c0,rows0p29c1].flatten),
   (31,[62],rows0p31c0),
   (37,[63,65,66],[rows0p37c0,rows0p37c1].flatten),
   (41,[62,63,65],[rows0p41c0,rows0p41c1,rows0p41c2,rows0p41c3,rows0p41c4,rows0p41c5,rows0p41c6,rows0p41c7,rows0p41c8,rows0p41c9,rows0p41c10,rows0p41c11,rows0p41c12,rows0p41c13,rows0p41c14,rows0p41c15,rows0p41c16,rows0p41c17,rows0p41c18,rows0p41c19,rows0p41c20,rows0p41c21,rows0p41c22,rows0p41c23,rows0p41c24,rows0p41c25,rows0p41c26,rows0p41c27,rows0p41c28,rows0p41c29].flatten),
   (43,[62,63,66],[(49,[89]), (56,[73]), (60,[67]), (123,[139]), (0,[139])]),
   (47,[],rows0p47c0),
   (53,[62],rows0p53c0),
   (59,[62],rows0p59c0),
   (61,[],[rows0p61c0,rows0p61c1,rows0p61c2,rows0p61c3,rows0p61c4,rows0p61c5,rows0p61c6,rows0p61c7].flatten),
   (67,[63,65],[(167,[111,991]), (0,[])]),
   (71,[],rows0p71c0),
   (73,[],rows0p73c0),
   (79,[65],rows0p79c0),
   (83,[],rows0p83c0),
   (89,[],rows0p89c0),
   (97,[],[rows0p97c0,rows0p97c1].flatten),
   (101,[65],[rows0p101c0,rows0p101c1].flatten),
   (103,[65],[rows0p103c0,rows0p103c1].flatten),
   (107,[65],[rows0p107c0,rows0p107c1].flatten),
   (109,[63],[(1167,[2482]), (0,[])]),
   (113,[63],[(0,[1066])]),
   (127,[],[(0,[])]),
   (131,[],[(0,[])]),
   (137,[],[(0,[])]),
   (139,[],[(0,[])]),
   (149,[],[(0,[])]),
   (151,[],[(0,[])]),
   (157,[],[(0,[])]),
   (163,[],[(0,[])]),
   (167,[],[(0,[])]),
   (173,[],[(0,[])]),
   (179,[],[(0,[])]),
   (181,[],[(0,[])]),
   (191,[],[(0,[])]),
   (193,[],[(0,[])]),
   (197,[],[(0,[])]),
   (199,[],[(0,[])]),
   (211,[],[(0,[])]),
   (223,[],[(0,[])]),
   (227,[],[(0,[])]),
   (229,[],[(0,[])]),
   (233,[],[(0,[])]),
   (239,[],[(0,[])]),
   (241,[],[(0,[])]),
   (251,[],[(0,[])]),
   (257,[],[(0,[])]),
   (263,[],[(0,[])]),
   (269,[],[(0,[])]),
   (271,[],[(0,[])]),
   (277,[],[(0,[])]),
   (281,[],[(0,[])]),
   (283,[],[(0,[])]),
   (289,[],[(0,[])]),
   (293,[],[(0,[])]),
   (307,[],[(0,[])]),
   (311,[],[(0,[])]),
   (313,[],[(0,[])]),
   (317,[],[(0,[])]),
   (323,[],[(0,[])]),
   (331,[],[(0,[])]),
   (337,[],[(0,[])]),
   (347,[],[(0,[])]),
   (349,[],[(0,[])]),
   (353,[],[(0,[])]),
   (359,[],[(0,[])]),
   (361,[],[(0,[])]),
   (367,[],[(0,[])]),
   (373,[],[(0,[])]),
   (379,[],[(0,[])]),
   (383,[],[(0,[])]),
   (389,[],[(0,[])]),
   (391,[],[(0,[])]),
   (397,[],[(0,[])]),
   (0,[],[(0,[])])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked0 : certify ⟨false,true,true⟩ table0 = true := by decide +kernel

def rows1p3c0 : Rows :=
  [(5,[7,13,22,23,40,63]), (7,[12,14,19,24,40,61]), (11,[16,22,26,45,69]), (13,[21,32,43,120,882]),
   (17,[20,29,37,82,192]), (19,[24,36,49,162]), (23,[31,56,91]), (29,[45,115,487]), (31,[50,154]),
   (37,[69,741]), (41,[84]), (43,[93]), (48,[115]), (53,[159]), (59,[230]), (61,[264]), (67,[430]),
   (71,[671]), (73,[903]), (79,[12797]), (174,[171]), (0,[])]

def rows1p5c0 : Rows :=
  [(7,[13,21,33,72]), (11,[13,17,24,29,53,249]), (13,[17,24,37,51,192]), (17,[22,27,44,114,520]),
   (19,[33,61,360]), (23,[36,48,137]), (29,[31,55,86]), (31,[63,107]), (37,[42,94,241]),
   (41,[47,126,645]), (43,[50,147,2278]), (48,[56,207]), (53,[66,409]), (60,[76,1831]), (63,[79]),
   (70,[90]), (72,[97]), (73,[101]), (85,[113]), (89,[136]), (97,[156]), (101,[166]), (103,[172]),
   (109,[184]), (115,[202]), (127,[253]), (131,[269]), (139,[296]), (149,[359]), (151,[370]),
   (158,[409]), (163,[452]), (167,[485]), (173,[539]), (179,[602]), (181,[625]), (191,[763]),
   (193,[796]), (197,[869]), (199,[909]), (211,[1228]), (223,[1787]), (227,[2080]), (229,[2260]),
   (233,[2720]), (239,[3843]), (241,[4433]), (251,[16429]), (0,[])]

def rows1p7c0 : Rows :=
  [(11,[15,17,20,30,57,436]), (13,[20,23,29,52,243]), (17,[26,43,63,699]), (19,[32,59,104]),
   (23,[46,131,1392]), (30,[38,80,177]), (31,[41,98]), (39,[54,199]), (42,[63,416]), (43,[68,777]),
   (48,[79]), (53,[98]), (60,[122]), (62,[131]), (67,[162]), (71,[188]), (73,[203]), (79,[257]),
   (83,[305]), (89,[405]), (97,[648]), (101,[879]), (103,[1057]), (107,[1709]), (109,[2409]),
   (113,[10770]), (276,[]), (0,[])]

def rows1p11c0 : Rows :=
  [(13,[18,22,35,80,217]), (17,[24,29,38,96]), (19,[28,36,51,230]), (23,[39,56,97]),
   (29,[43,62,115,704]), (31,[73,155]), (37,[64,119,782]), (41,[77,173]), (43,[85,216]),
   (47,[103,375]), (53,[137,3423]), (71,[187]), (95,[474]), (128,[]), (191,[]), (329,[]), (1059,[]),
   (0,[])]

def rows1p13c0 : Rows :=
  [(17,[22,34,48,76,189]), (19,[26,44,68,143]), (23,[35,76,178]), (29,[52,236]), (31,[59,484]),
   (37,[87]), (42,[62,113]), (43,[130]), (47,[175]), (53,[302]), (59,[117,711]), (61,[1167]),
   (127,[73,154]), (1264,[162]), (0,[])]

def rows1p17c0 : Rows :=
  [(19,[33,73,172]), (23,[49,213]), (30,[37,90,283]), (31,[41,112]), (39,[53,270]), (42,[62,898]),
   (44,[67,307936]), (47,[78]), (53,[96]), (60,[118]), (61,[127]), (67,[156]), (71,[180]),
   (73,[194]), (79,[243]), (83,[285]), (89,[371]), (97,[565]), (101,[733]), (103,[853]),
   (107,[1233]), (109,[1561]), (113,[3141]), (511,[]), (0,[])]

def rows1p19c0 : Rows :=
  [(23,[29,38,101]), (29,[41,61,949]), (31,[45,70]), (37,[60,112]), (41,[72,160]), (43,[79,195]),
   (47,[94,318]), (53,[122,1300]), (59,[160]), (61,[175]), (67,[237]), (71,[295]), (73,[333]),
   (79,[510]), (83,[738]), (89,[1820]), (163,[]), (483,[]), (0,[])]

def rows1p23c0 : Rows :=
  [(29,[59,870]), (31,[69]), (37,[108]), (41,[70,152]), (43,[76,184]), (47,[90,288]), (53,[116,915]),
   (104,[70,149]), (497,[154]), (0,[])]

def rows1p29c0 : Rows :=
  [(32,[43,144]), (37,[57,557]), (42,[68]), (44,[73]), (47,[86]), (53,[110]), (60,[139]), (61,[151]),
   (67,[194]), (71,[233]), (73,[256]), (79,[349]), (83,[443]), (89,[689]), (97,[1885]), (101,[7949]),
   (446,[134]), (0,[])]

def rows1p31c0 : Rows :=
  [(37,[51,86,263]), (41,[59,111,826]), (43,[63,127,9996]), (47,[73,170]), (53,[89,289]),
   (59,[108,643]), (61,[115,993]), (69,[139]), (71,[158]), (73,[168]), (79,[205]), (83,[234]),
   (89,[289]), (97,[395]), (101,[471]), (103,[517]), (107,[637]), (109,[715]), (113,[929]),
   (127,[9401]), (4022,[]), (0,[])]

def rows1p37c0 : Rows :=
  [(41,[45,166]), (46,[48,204]), (50,[53,342]), (56,[62,1831]), (59,[70]), (64,[73]), (70,[83]),
   (75,[89]), (79,[102]), (84,[109]), (92,[120]), (97,[136]), (103,[144]), (107,[156]), (109,[161]),
   (114,[170]), (129,[204]), (133,[215]), (137,[232]), (139,[238]), (149,[269]), (151,[275]),
   (159,[296]), (164,[318]), (167,[334]), (173,[359]), (179,[386]), (181,[395]), (191,[447]),
   (193,[458]), (197,[481]), (199,[493]), (211,[575]), (223,[673]), (227,[711]), (229,[731]),
   (233,[774]), (239,[844]), (241,[870]), (251,[1016]), (257,[1122]), (263,[1246]), (269,[1393]),
   (271,[1449]), (277,[1638]), (281,[1788]), (283,[1872]), (289,[2170]), (293,[2417]), (307,[3871]),
   (311,[4618]), (313,[5101]), (317,[6417]), (323,[10269]), (331,[43929]), (0,[])]

def rows1p41c0 : Rows :=
  [(43,[65]), (48,[75]), (54,[92]), (59,[113]), (62,[120]), (67,[147]), (71,[168]), (73,[179]),
   (79,[221]), (83,[255]), (89,[322]), (97,[101,459]), (101,[106,565]), (103,[108,633]),
   (107,[112,821]), (109,[115,955]), (113,[1382]), (127,[135]), (138,[140]), (139,[150]),
   (149,[161]), (153,[164]), (158,[171]), (163,[178]), (173,[183]), (179,[198]), (189,[200]),
   (198,[213]), (201,[223]), (211,[238]), (224,[254]), (229,[259]), (233,[267]), (239,[275]),
   (242,[278]), (251,[291]), (261,[300]), (264,[308]), (269,[316]), (273,[319]), (279,[328]),
   (283,[333]), (290,[345]), (294,[350]), (308,[371]), (312,[377]), (314,[380]), (319,[386]),
   (324,[394]), (332,[407]), (338,[416]), (347,[431]), (350,[434]), (354,[441]), (363,[450]),
   (369,[463]), (376,[472]), (381,[482]), (384,[489]), (389,[498]), (391,[502]), (402,[512]),
   (414,[532]), (419,[549])]

def rows1p41c1 : Rows :=
  [(423,[552]), (431,[570]), (434,[573]), (440,[581]), (443,[591]), (451,[602]), (458,[617]),
   (463,[624]), (469,[635]), (479,[657]), (488,[673]), (492,[680]), (496,[684]), (499,[696]),
   (505,[704]), (510,[716]), (522,[740]), (526,[744]), (529,[752]), (543,[781]), (548,[793]),
   (554,[802]), (557,[815]), (563,[827]), (573,[841]), (577,[858]), (587,[881]), (589,[885]),
   (594,[894]), (600,[908]), (603,[913]), (607,[926]), (613,[941]), (618,[950]), (621,[955]),
   (630,[979]), (632,[984]), (641,[1008]), (645,[1013]), (649,[1023]), (653,[1038]), (661,[1054]),
   (669,[1074]), (673,[1090]), (677,[1101]), (684,[1117]), (691,[1138]), (698,[1155]), (702,[1166]),
   (706,[1171]), (709,[1188]), (713,[1199]), (719,[1216]), (727,[1239]), (733,[1251]), (739,[1275]),
   (743,[1287]), (753,[1311]), (757,[1329]), (761,[1342]), (769,[1367]), (773,[1380]), (780,[1399]),
   (787,[1425])]

def rows1p41c2 : Rows :=
  [(797,[1458]), (800,[1465]), (809,[1499]), (812,[1506]), (818,[1527]), (821,[1541]), (823,[1548]),
   (828,[1562]), (829,[1569]), (839,[1605]), (842,[1613]), (852,[1650]), (854,[1658]), (858,[1673]),
   (859,[1680]), (863,[1696]), (877,[1751]), (881,[1767]), (883,[1775]), (889,[1791]), (893,[1816]),
   (899,[1841]), (901,[1849]), (907,[1875]), (912,[1892]), (919,[1927]), (929,[1971]), (937,[2008]),
   (941,[2026]), (943,[2035]), (947,[2054]), (953,[2083]), (962,[2121]), (967,[2151]), (971,[2171]),
   (977,[2201]), (983,[2232]), (989,[2263]), (991,[2273]), (997,[2305]), (1003,[2338]),
   (1007,[2359]), (1009,[2370]), (1014,[2393]), (1020,[2426]), (1021,[2438]), (1031,[2496]),
   (1035,[2507]), (1037,[2531]), (1039,[2543]), (1049,[2604]), (1051,[2616]), (1061,[2679]),
   (1063,[2692]), (1070,[2731]), (1073,[2757]), (1081,[2810]), (1087,[2851]), (1091,[2879]),
   (1093,[2893]), (1097,[2921]), (1103,[2964]), (1109,[3008]), (1117,[3068])]

def rows1p41c3 : Rows :=
  [(1121,[3098]), (1123,[3113]), (1129,[3160]), (1139,[3239]), (1147,[3305]), (1151,[3338]),
   (1153,[3355]), (1159,[3407]), (1163,[3442]), (1171,[3513]), (1181,[3604]), (1187,[3661]),
   (1189,[3680]), (1193,[3718]), (1201,[3797]), (1207,[3858]), (1213,[3920]), (1217,[3962]),
   (1219,[3983]), (1223,[4026]), (1229,[4092]), (1231,[4114]), (1237,[4182]), (1241,[4228]),
   (1247,[4299]), (1249,[4322]), (1259,[4445]), (1271,[4598]), (1273,[4624]), (1277,[4677]),
   (1279,[4704]), (1283,[4759]), (1289,[4843]), (1291,[4871]), (1297,[4957]), (1301,[5016]),
   (1303,[5046]), (1307,[5107]), (1319,[5295]), (1321,[5327]), (1327,[5426]), (1333,[5528]),
   (1343,[5704]), (1349,[5814]), (1357,[5966]), (1361,[6044]), (1363,[6083]), (1367,[6164]),
   (1369,[6205]), (1373,[6288]), (1381,[6459]), (1387,[6592]), (1399,[6872]), (1403,[6970]),
   (1409,[7121]), (1411,[7172]), (1423,[7493]), (1427,[7605]), (1429,[7663]), (1433,[7779]),
   (1439,[7959]), (1447,[8210]), (1451,[8341]), (1453,[8407])]

def rows1p41c4 : Rows :=
  [(1457,[8543]), (1459,[8612]), (1471,[9048]), (1481,[9439]), (1483,[9521]), (1487,[9689]),
   (1489,[9774]), (1493,[9949]), (1499,[10222]), (1501,[10315]), (1511,[10807]), (1513,[10910]),
   (1517,[11121]), (1523,[11452]), (1531,[11920]), (1537,[12293]), (1541,[12554]), (1543,[12688]),
   (1549,[13105]), (1553,[13397]), (1559,[13857]), (1567,[14515]), (1571,[14866]), (1577,[15421]),
   (1579,[15614]), (1583,[16014]), (1591,[16872]), (1597,[17572]), (1601,[18068]), (1607,[18863]),
   (1609,[19142]), (1613,[19724]), (1619,[20660]), (1621,[20990]), (1627,[22042]), (1633,[23196]),
   (1637,[24030]), (1643,[25390]), (1649,[26902]), (1657,[29201]), (1663,[31183]), (1667,[32651]),
   (1669,[33436]), (1679,[37963]), (1681,[39012]), (1691,[45214]), (1693,[46688]), (1697,[49932]),
   (1699,[51723]), (1709,[62927]), (1711,[65755]), (1717,[75950]), (1721,[84648]), (1723,[89770]),
   (1733,[128331]), (1739,[172338]), (1741,[194465]), (1747,[315386]), (1751,[536528]),
   (1753,[824652]), (0,[])]

def rows1p43c0 : Rows :=
  [(47,[155]), (53,[247]), (59,[466]), (61,[627]), (67,[6967]), (161,[142]), (0,[])]

def rows1p47c0 : Rows :=
  [(53,[72,169]), (59,[84,249]), (61,[88,289]), (67,[102,502]), (71,[112,862]), (73,[117,1286]),
   (80,[133]), (83,[145]), (89,[165]), (97,[196]), (103,[213]), (108,[241]), (109,[252]),
   (113,[275]), (127,[376]), (131,[413]), (137,[479]), (139,[505]), (149,[668]), (151,[710]),
   (157,[865]), (163,[1084]), (167,[1289]), (173,[1759]), (179,[2662]), (181,[3184]), (191,[38152]),
   (0,[])]

def rows1p53c0 : Rows :=
  [(59,[70,158]), (61,[73,174]), (67,[82,234]), (71,[88,291]), (73,[92,327]), (79,[102,496]),
   (83,[109,709]), (89,[119,1657]), (97,[135]), (103,[143]), (107,[155]), (110,[159]), (114,[168]),
   (130,[202]), (134,[212]), (138,[229]), (140,[234]), (150,[265]), (152,[271]), (157,[291]),
   (164,[313]), (167,[328]), (173,[352]), (179,[378]), (181,[387]), (191,[436]), (193,[446]),
   (198,[468]), (200,[480]), (211,[556]), (223,[648]), (227,[684]), (229,[702]), (233,[741]),
   (239,[805]), (241,[829]), (251,[960]), (257,[1054]), (263,[1163]), (269,[1291]), (271,[1338]),
   (277,[1498]), (281,[1623]), (283,[1692]), (289,[1931]), (293,[2125]), (307,[3172]), (311,[3656]),
   (313,[3953]), (317,[4700]), (323,[6481]), (331,[12552]), (337,[38422]), (0,[])]

def rows1p59c0 : Rows :=
  [(62,[131]), (67,[71,163]), (71,[76,189]), (73,[204]), (79,[85,260]), (83,[90,309]), (89,[97,412]),
   (97,[107,665]), (101,[113,912]), (103,[115,1104]), (107,[120,1835]), (109,[123,2669]),
   (113,[128,19019]), (128,[147]), (134,[152]), (138,[161]), (141,[163]), (149,[178]), (157,[181]),
   (163,[198]), (171,[204]), (178,[214]), (181,[223]), (196,[242]), (199,[252]), (211,[275]),
   (228,[296]), (230,[307]), (234,[315]), (241,[326]), (252,[349]), (257,[360]), (263,[372]),
   (270,[385]), (271,[389]), (280,[401]), (285,[410]), (290,[427]), (293,[436]), (311,[468]),
   (314,[482]), (317,[492]), (323,[506]), (331,[526]), (338,[542]), (347,[568]), (350,[574]),
   (353,[585]), (360,[601]), (362,[607]), (368,[624]), (373,[642]), (379,[660]), (383,[672]),
   (390,[691]), (391,[697]), (397,[717]), (401,[730]), (410,[757]), (420,[792]), (423,[799]),
   (431,[836]), (434,[844]), (437,[859])]

def rows1p59c1 : Rows :=
  [(441,[867]), (443,[883]), (449,[907]), (457,[940]), (461,[957]), (463,[966]), (468,[983]),
   (479,[1038]), (487,[1077]), (492,[1097]), (493,[1107]), (499,[1137]), (503,[1158]), (509,[1191]),
   (523,[1259]), (527,[1294]), (529,[1306]), (541,[1382]), (547,[1422]), (551,[1450]), (557,[1492]),
   (563,[1536]), (569,[1581]), (571,[1597]), (577,[1645]), (587,[1729]), (589,[1746]), (593,[1782]),
   (599,[1837]), (601,[1856]), (607,[1915]), (613,[1976]), (617,[2018]), (619,[2039]), (629,[2152]),
   (631,[2176]), (641,[2299]), (643,[2325]), (647,[2378]), (653,[2462]), (659,[2549]), (661,[2579]),
   (667,[2673]), (673,[2772]), (677,[2841]), (683,[2950]), (691,[3105]), (697,[3230]), (701,[3318]),
   (703,[3363]), (709,[3505]), (713,[3605]), (719,[3764]), (727,[3994]), (731,[4118]), (733,[4182]),
   (739,[4385]), (743,[4530]), (751,[4844]), (757,[5105]), (761,[5292]), (769,[5705]), (773,[5933]),
   (779,[6305])]

def rows1p59c2 : Rows :=
  [(787,[6870]), (797,[7714]), (799,[7906]), (809,[9006]), (811,[9260]), (817,[10107]),
   (821,[10755]), (823,[11108]), (827,[11883]), (829,[12310]), (839,[14954]), (841,[15615]),
   (851,[19967]), (853,[21128]), (857,[23887]), (859,[25543]), (863,[29622]), (877,[65443]),
   (881,[98921]), (883,[132610]), (887,[409924]), (0,[])]

def rows1p61c0 : Rows :=
  [(67,[150]), (71,[73,172]), (73,[184]), (79,[228]), (83,[265]), (89,[338]), (97,[101,492]),
   (101,[106,615]), (103,[108,697]), (107,[113,931]), (109,[115,1107]), (113,[1723]), (127,[136]),
   (137,[141]), (139,[150]), (149,[162]), (152,[165]), (157,[172]), (164,[179]), (172,[184]),
   (173,[192]), (188,[199]), (197,[214]), (200,[224]), (211,[240]), (223,[256]), (227,[261]),
   (232,[264]), (233,[269]), (241,[277]), (260,[294]), (264,[311]), (271,[319]), (281,[331]),
   (287,[339]), (289,[348]), (296,[354]), (309,[375]), (312,[381]), (316,[384]), (317,[390]),
   (324,[399]), (335,[411]), (343,[421]), (347,[436]), (350,[440]), (354,[446]), (359,[456]),
   (361,[459]), (372,[469]), (377,[479]), (380,[489]), (384,[495]), (390,[506]), (397,[509]),
   (401,[526]), (409,[540]), (421,[558]), (434,[579]), (438,[590]), (441,[594]), (445,[601]),
   (449,[612]), (457,[627])]

def rows1p61c1 : Rows :=
  [(463,[635]), (470,[647]), (480,[670]), (489,[686]), (492,[694]), (494,[698]), (500,[710]),
   (503,[718]), (509,[730]), (521,[755]), (523,[760]), (527,[768]), (529,[772]), (541,[798]),
   (549,[811]), (551,[820]), (559,[834]), (564,[847]), (569,[861]), (575,[866]), (577,[879]),
   (588,[903]), (590,[908]), (593,[917]), (600,[932]), (602,[937]), (607,[951]), (613,[966]),
   (617,[976]), (619,[981]), (629,[1007]), (631,[1012]), (641,[1038]), (645,[1043]), (649,[1054]),
   (654,[1070]), (659,[1086]), (661,[1091]), (667,[1108]), (674,[1125]), (677,[1136]), (684,[1153]),
   (692,[1176]), (699,[1193]), (701,[1205]), (703,[1211]), (709,[1229]), (714,[1241]), (722,[1260]),
   (728,[1284]), (732,[1297]), (734,[1303]), (740,[1322]), (745,[1335]), (751,[1361]), (758,[1381]),
   (762,[1395]), (769,[1422]), (773,[1435]), (779,[1456]), (787,[1485]), (797,[1521]), (799,[1528]),
   (809,[1565])]

def rows1p61c2 : Rows :=
  [(812,[1573]), (817,[1595]), (821,[1611]), (823,[1618]), (827,[1634]), (829,[1642]), (841,[1681]),
   (851,[1730]), (853,[1739]), (857,[1755]), (860,[1764]), (863,[1781]), (877,[1842]), (881,[1859]),
   (883,[1868]), (887,[1886]), (894,[1914]), (899,[1941]), (902,[1951]), (908,[1979]), (911,[1998]),
   (919,[2037]), (929,[2087]), (937,[2128]), (941,[2149]), (943,[2159]), (947,[2180]), (953,[2212]),
   (961,[2256]), (967,[2289]), (972,[2312]), (977,[2346]), (983,[2381]), (989,[2417]), (992,[2429]),
   (997,[2465]), (1003,[2502]), (1007,[2527]), (1009,[2540]), (1013,[2565]), (1019,[2604]),
   (1021,[2617]), (1031,[2684]), (1033,[2698]), (1037,[2725]), (1039,[2739]), (1049,[2810]),
   (1051,[2824]), (1061,[2897]), (1063,[2912]), (1069,[2958]), (1073,[2989]), (1081,[3052]),
   (1087,[3100]), (1091,[3133]), (1093,[3149]), (1097,[3183]), (1103,[3234]), (1109,[3286]),
   (1117,[3357]), (1121,[3394]), (1123,[3412]), (1129,[3468]), (1139,[3564])]

def rows1p61c3 : Rows :=
  [(1147,[3644]), (1151,[3685]), (1153,[3705]), (1159,[3768]), (1163,[3810]), (1171,[3898]),
   (1181,[4011]), (1187,[4081]), (1189,[4105]), (1193,[4153]), (1201,[4251]), (1207,[4327]),
   (1213,[4405]), (1217,[4459]), (1219,[4486]), (1223,[4540]), (1229,[4624]), (1231,[4653]),
   (1237,[4739]), (1241,[4799]), (1247,[4890]), (1249,[4921]), (1259,[5080]), (1271,[5281]),
   (1273,[5315]), (1277,[5386]), (1279,[5422]), (1283,[5494]), (1289,[5606]), (1291,[5644]),
   (1297,[5760]), (1301,[5840]), (1303,[5881]), (1307,[5963]), (1319,[6221]), (1321,[6266]),
   (1327,[6403]), (1333,[6545]), (1343,[6794]), (1349,[6950]), (1357,[7168]), (1361,[7281]),
   (1363,[7338]), (1367,[7456]), (1369,[7516]), (1373,[7638]), (1381,[7892]), (1387,[8092]),
   (1399,[8518]), (1403,[8669]), (1409,[8903]), (1411,[8983]), (1423,[9493]), (1427,[9674]),
   (1429,[9766]), (1433,[9956]), (1439,[10253]), (1447,[10673]), (1451,[10895]), (1453,[11009]),
   (1457,[11242]), (1459,[11363]), (1471,[12133]), (1481,[12849])]

def rows1p61c4 : Rows :=
  [(1483,[13001]), (1487,[13314]), (1489,[13476]), (1493,[13811]), (1499,[14342]), (1501,[14527]),
   (1511,[15521]), (1513,[15735]), (1517,[16178]), (1523,[16887]), (1531,[17925]), (1537,[18783]),
   (1541,[19399]), (1543,[19720]), (1549,[20747]), (1553,[21488]), (1559,[22696]), (1567,[24517]),
   (1571,[25534]), (1577,[27216]), (1579,[27824]), (1583,[29120]), (1591,[32086]), (1597,[34715]),
   (1601,[36708]), (1607,[40142]), (1609,[41428]), (1613,[44252]), (1619,[49257]), (1621,[51177]),
   (1627,[57917]), (1633,[66626]), (1637,[73999]), (1643,[88621]), (1649,[110245]), (1657,[162745]),
   (1663,[251988]), (1667,[395820]), (1669,[553104]), (0,[])]

def rows1p71c0 : Rows :=
  [(73,[130]), (80,[151]), (83,[166]), (89,[192]), (97,[235]), (101,[260]), (103,[273]), (107,[304]),
   (109,[320]), (113,[358]), (127,[550]), (131,[633]), (137,[803]), (139,[877]), (149,[1516]),
   (151,[1751]), (157,[3133]), (163,[11623]), (241,[]), (441,[]), (1622,[]), (0,[])]

def rows1p73c0 : Rows :=
  [(80,[143]), (83,[156]), (89,[179]), (98,[216]), (101,[237]), (103,[248]), (107,[273]),
   (109,[286]), (113,[315]), (127,[456]), (131,[512]), (137,[618]), (139,[661]), (149,[971]),
   (151,[1062]), (157,[1451]), (163,[2194]), (167,[3230]), (173,[9714]), (284,[]), (702,[]), (0,[])]

def rows1p83c0 : Rows :=
  [(92,[139]), (97,[160]), (101,[171]), (103,[177]), (107,[189]), (109,[196]), (113,[209]),
   (128,[263]), (131,[281]), (137,[311]), (139,[321]), (149,[381]), (151,[394]), (157,[438]),
   (163,[488]), (167,[526]), (173,[590]), (179,[667]), (181,[695]), (191,[870]), (193,[913]),
   (197,[1010]), (199,[1065]), (211,[1530]), (223,[2505]), (227,[3121]), (229,[3546]), (233,[4824]),
   (239,[10006]), (241,[15302]), (3225,[]), (0,[])]

def rows1p89c0 : Rows :=
  [(100,[142]), (101,[150]), (103,[155]), (107,[164]), (110,[169]), (113,[179]), (128,[218]),
   (131,[230]), (137,[249]), (139,[256]), (149,[292]), (152,[300]), (158,[325]), (163,[352]),
   (167,[371]), (174,[403]), (179,[437]), (182,[449]), (191,[516]), (194,[531]), (197,[563]),
   (199,[579]), (211,[694]), (223,[844]), (227,[904]), (229,[937]), (233,[1008]), (239,[1130]),
   (241,[1176]), (251,[1460]), (257,[1689]), (263,[1986]), (269,[2388]), (271,[2555]), (277,[3209]),
   (281,[3840]), (283,[4250]), (289,[6167]), (293,[8692]), (0,[])]

def rows1p97c0 : Rows :=
  [(103,[132]), (110,[143]), (114,[154]), (131,[182]), (140,[203]), (149,[231]), (152,[236]),
   (159,[251]), (163,[267]), (167,[278]), (176,[295]), (180,[313]), (182,[319]), (191,[352]),
   (193,[359]), (198,[373]), (199,[380]), (211,[427]), (224,[479]), (227,[498]), (229,[508]),
   (233,[528]), (239,[560]), (241,[571]), (252,[631]), (257,[670]), (263,[713]), (269,[759]),
   (271,[775]), (277,[826]), (282,[863]), (283,[882]), (289,[943]), (293,[987]), (307,[1166]),
   (311,[1226]), (313,[1258]), (317,[1325]), (323,[1436]), (331,[1609]), (337,[1762]), (347,[2074]),
   (349,[2147]), (353,[2308]), (359,[2591]), (361,[2698]), (367,[3074]), (373,[3551]), (379,[4180]),
   (383,[4723]), (389,[5830]), (391,[6314]), (397,[8346]), (401,[10555]), (409,[21707]), (0,[])]

def rows1p131c0 : Rows :=
  [(144,[]), (156,[]), (169,[]), (187,[]), (202,[]), (234,[]), (254,[]), (279,[]), (301,[]),
   (333,[]), (375,[]), (417,[]), (462,[]), (518,[]), (587,[]), (677,[]), (807,[]), (975,[]),
   (1235,[]), (1671,[]), (2578,[]), (5537,[]), (0,[])]

def rows1p137c0 : Rows :=
  [(163,[]), (191,[]), (221,[]), (259,[]), (315,[]), (391,[]), (512,[]), (727,[]), (1207,[]),
   (3480,[]), (0,[])]

def table1 : Table :=
  [(3,[57,60,62,63,65,66,69,71,72,75,77,78,80],rows1p3c0),
   (5,[66,68,70,71,73,76,78,80,83],rows1p5c0),
   (7,[68,70,72,75,76,77,79],rows1p7c0),
   (11,[67,69,73,74],rows1p11c0),
   (13,[70,72,73,74],rows1p13c0),
   (17,[67,68,69,71],rows1p17c0),
   (19,[65,67,70],rows1p19c0),
   (23,[66,68,69,70],rows1p23c0),
   (29,[65,66,68,69],rows1p29c0),
   (31,[68],rows1p31c0),
   (37,[65,66],rows1p37c0),
   (41,[65],[rows1p41c0,rows1p41c1,rows1p41c2,rows1p41c3,rows1p41c4].flatten),
   (43,[66,67],rows1p43c0),
   (47,[67],rows1p47c0),
   (53,[],rows1p53c0),
   (59,[],[rows1p59c0,rows1p59c1,rows1p59c2].flatten),
   (61,[],[rows1p61c0,rows1p61c1,rows1p61c2,rows1p61c3,rows1p61c4].flatten),
   (67,[65,66],[(157,[138]), (0,[])]),
   (71,[],rows1p71c0),
   (73,[],rows1p73c0),
   (79,[65,66],[(234,[135]), (0,[])]),
   (83,[],rows1p83c0),
   (89,[],rows1p89c0),
   (97,[],rows1p97c0),
   (101,[65],[(278,[]), (0,[])]),
   (103,[65,66],[(714,[132]), (0,[])]),
   (107,[65,66],[(727,[128]), (0,[])]),
   (109,[65,66],[(1136,[131]), (0,[])]),
   (113,[65,66],[(0,[144])]),
   (127,[65],[(0,[])]),
   (131,[],rows1p131c0),
   (137,[],rows1p137c0),
   (139,[65],[(0,[])]),
   (149,[65],[(0,[])]),
   (151,[],[(204,[]), (306,[]), (498,[]), (1271,[]), (0,[])]),
   (157,[],[(222,[]), (340,[]), (709,[]), (0,[])]),
   (163,[],[(246,[]), (455,[]), (2048,[]), (0,[])]),
   (167,[],[(268,[]), (539,[]), (203305,[]), (0,[])]),
   (173,[],[(288,[]), (727,[]), (0,[])]),
   (179,[],[(334,[]), (1522,[]), (0,[])]),
   (181,[65],[(0,[])]),
   (191,[65],[(0,[])]),
   (193,[65],[(0,[])]),
   (197,[],[(501,[]), (0,[])]),
   (199,[],[(591,[]), (0,[])]),
   (211,[65],[(0,[])]),
   (223,[65],[(0,[])]),
   (227,[65],[(0,[])]),
   (229,[65],[(0,[])]),
   (233,[],[(1573,[]), (0,[])]),
   (239,[65],[(0,[])]),
   (241,[65],[(0,[])]),
   (251,[],[(0,[])]),
   (257,[],[(0,[])]),
   (263,[],[(0,[])]),
   (269,[],[(0,[])]),
   (271,[],[(0,[])]),
   (277,[],[(0,[])]),
   (281,[],[(0,[])]),
   (283,[],[(0,[])]),
   (289,[],[(0,[])]),
   (293,[],[(0,[])]),
   (307,[],[(0,[])]),
   (311,[],[(0,[])]),
   (313,[],[(0,[])]),
   (317,[],[(0,[])]),
   (323,[],[(0,[])]),
   (331,[],[(0,[])]),
   (337,[],[(0,[])]),
   (347,[],[(0,[])]),
   (349,[],[(0,[])]),
   (353,[],[(0,[])]),
   (359,[],[(0,[])]),
   (361,[],[(0,[])]),
   (367,[],[(0,[])]),
   (373,[],[(0,[])]),
   (379,[],[(0,[])]),
   (383,[],[(0,[])]),
   (389,[],[(0,[])]),
   (391,[],[(0,[])]),
   (397,[],[(0,[])]),
   (0,[],[(0,[])])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked1 : certify ⟨true,false,true⟩ table1 = true := by decide +kernel

def rows2p3c0 : Rows :=
  [(5,[7,11,13,17,22,25,34,54,123,127]), (7,[11,14,19,29,42,55,133]),
   (11,[13,18,23,39,51,119,343,347]), (13,[19,31,38,67,108,109]), (17,[20,27,33,56,83,1564]),
   (19,[23,40,79,146]), (23,[44,60,208]), (29,[37,68,116]), (31,[40,79,152]), (37,[50,129,554]),
   (41,[57,188]), (43,[60,235]), (48,[68,415]), (53,[81,7085]), (59,[95]), (61,[101]), (69,[117]),
   (71,[130]), (73,[136]), (80,[158]), (83,[175]), (90,[203]), (97,[248]), (101,[275]), (103,[290]),
   (107,[324]), (109,[342]), (113,[384]), (127,[607]), (131,[708]), (137,[922]), (139,[1018]),
   (149,[1966]), (151,[2372]), (157,[5772,5776]), (0,[])]

def rows2p5c0 : Rows :=
  [(7,[11,13,17,22,29,35,56,134,407,411]), (11,[13,18,24,41,76,413]), (13,[20,23,32,51,72,338]),
   (17,[21,29,35,60,61,193]), (19,[24,43,88,11441]), (23,[30,47,66,287]), (29,[40,78,143]),
   (31,[43,92,200]), (37,[55,166,4539,4555]), (41,[64,279]), (43,[69,395]), (48,[79,1461]),
   (54,[97]), (61,[118]), (67,[154]), (71,[176]), (73,[188]), (79,[233]), (83,[270]), (89,[343]),
   (97,[495]), (101,[617]), (103,[697]), (107,[925]), (109,[1094]), (113,[1672]), (269,[]), (0,[])]

def rows2p7c0 : Rows :=
  [(11,[13,19,31,38,68,286]), (13,[19,29,46,63,222]), (17,[19,31,51,134,586]),
   (19,[30,49,70,71,423]), (23,[40,81,159]), (31,[34,60,96,232]), (38,[45,103,281]),
   (42,[50,138,887]), (46,[53,162,13174]), (47,[59,232]), (54,[69,490]), (61,[79,4482]), (68,[93]),
   (71,[101]), (73,[105]), (83,[117]), (92,[140]), (97,[160]), (101,[171]), (103,[177]), (107,[189]),
   (109,[195]), (113,[208]), (127,[259]), (131,[276]), (137,[304]), (139,[314]), (149,[369]),
   (151,[381]), (158,[421]), (164,[467]), (167,[501]), (173,[558]), (179,[625]), (181,[649]),
   (191,[797]), (193,[833]), (197,[911]), (199,[955]), (211,[1307]), (223,[1949]), (227,[2298]),
   (229,[2518]), (233,[3095]), (239,[4616]), (241,[5484]), (251,[52511,52526]), (0,[])]

def rows2p11c0 : Rows :=
  [(13,[21,29,47,67,367]), (17,[19,31,52,149,1632,1634]), (19,[24,37,71,620]), (23,[30,52,160]),
   (29,[32,41,90]), (32,[44,110,376]), (37,[41,57,233]), (41,[46,66,539]), (43,[48,72,1245]),
   (48,[53,83]), (53,[60,102]), (59,[68,126]), (61,[71,135]), (67,[79,167]), (71,[84,193]),
   (73,[87,208]), (79,[95,263]), (83,[101,312]), (89,[110,414]), (97,[122,659]), (101,[128,893]),
   (103,[131,1072]), (107,[138,1723]), (109,[141,2418]), (113,[148,10256]), (127,[172]), (131,[180]),
   (137,[191]), (139,[195]), (152,[215]), (157,[232]), (165,[245]), (168,[254]), (173,[268]),
   (179,[282]), (181,[287]), (192,[313]), (194,[318]), (197,[329]), (199,[335]), (211,[370]),
   (223,[408]), (229,[422]), (234,[443]), (239,[465]), (242,[472]), (253,[512]), (257,[537]),
   (263,[564]), (269,[592]), (271,[602]), (278,[632]), (282,[653]), (283,[664]), (289,[698]),
   (293,[721]), (307,[812]), (311,[840]), (313,[855]), (317,[885]), (323,[933]), (331,[1002]),
   (337,[1059]), (347,[1164])]

def rows2p11c1 : Rows :=
  [(349,[1186]), (353,[1234]), (359,[1310]), (361,[1336]), (367,[1422]), (373,[1516]), (379,[1619]),
   (383,[1694]), (389,[1817]), (391,[1862]), (397,[2005]), (401,[2111]), (409,[2351]), (419,[2722]),
   (421,[2808]), (431,[3319]), (433,[3440]), (437,[3708]), (439,[3856]), (443,[4186]), (449,[4787]),
   (457,[5876]), (461,[6609]), (463,[7043]), (467,[8090]), (479,[14226]), (487,[27617]),
   (491,[51063]), (493,[87938]), (0,[])]

def rows2p13c0 : Rows :=
  [(17,[23,45,64,110]), (19,[33,59,96,251]), (23,[45,111,394]), (29,[47,70,977]), (31,[53,82]),
   (37,[71,136]), (41,[86,205]), (43,[95,262]), (47,[116,509]), (86,[76,157]), (245,[173]), (0,[])]

def rows2p17c0 : Rows :=
  [(19,[34,44,63,380]), (23,[46,68,126]), (29,[36,74,150,205507,210644,210647]), (31,[39,87,215]),
   (39,[48,150]), (43,[55,238]), (47,[66,775]), (53,[78]), (61,[91]), (67,[110]), (72,[121]),
   (74,[127]), (79,[146]), (83,[159]), (90,[182]), (97,[219]), (101,[239]), (103,[251]), (107,[275]),
   (109,[289]), (113,[318]), (127,[456]), (131,[511]), (137,[614]), (139,[656]), (149,[951]),
   (151,[1037]), (157,[1397]), (163,[2060]), (167,[2932]), (173,[7300]), (0,[])]

def rows2p19c0 : Rows :=
  [(23,[43,105]), (29,[34,65,638]), (31,[75]), (38,[44,119,647]), (43,[49,168]), (47,[58,329]),
   (55,[67,1296]), (60,[77]), (62,[80]), (70,[91]), (72,[98]), (73,[102]), (85,[113]), (89,[134]),
   (98,[153]), (102,[163]), (104,[168]), (107,[179]), (111,[185]), (113,[196]), (129,[242]),
   (132,[257]), (137,[280]), (139,[289]), (149,[334]), (151,[345]), (157,[377]), (163,[413]),
   (167,[439]), (173,[483]), (180,[532]), (181,[549]), (191,[652]), (193,[675]), (197,[726]),
   (199,[754]), (211,[957]), (223,[1262]), (227,[1400]), (229,[1478]), (233,[1660]), (239,[2017]),
   (241,[2167]), (251,[3354]), (257,[4850]), (263,[8444]), (269,[28933]), (271,[134528,134538]),
   (0,[])]

def rows2p23c0 : Rows :=
  [(29,[46,135]), (31,[51,186]), (37,[68,1618,1619]), (59,[51,82,195]), (112,[85,217]), (665,[225]),
   (0,[])]

def rows2p29c0 : Rows :=
  [(31,[53,87,227]), (37,[72,150]), (41,[88,237]), (43,[97,316]), (47,[118,760]), (53,[162]),
   (59,[230]), (61,[262]), (67,[414]), (71,[621]), (73,[807]), (79,[4170]), (227,[145]), (0,[])]

def rows2p31c0 : Rows :=
  [(37,[84,214]), (41,[106,450]), (43,[120,856]), (47,[155]), (53,[239]), (59,[425]), (61,[549]),
   (67,[2373]), (155,[146]), (0,[])]

def rows2p37c0 : Rows :=
  [(48,[84,218]), (70,[150]), (92,[482]), (144,[]), (275,[]), (1788,[]), (0,[])]

def rows2p41c0 : Rows :=
  [(43,[120]), (47,[154]), (53,[238]), (59,[421]), (61,[541]), (67,[2232]), (75,[]), (86,[]),
   (101,[]), (112,[]), (135,[]), (150,[]), (171,[]), (198,[]), (238,[]), (278,[]), (336,[]),
   (431,[]), (581,[]), (885,[]), (1816,[]), (0,[])]

def rows2p43c0 : Rows :=
  [(47,[78,184]), (53,[95,318]), (59,[115,755]), (61,[123,1257]), (67,[148]), (71,[169]), (73,[180]),
   (79,[220]), (83,[253]), (89,[316]), (97,[442]), (101,[536]), (103,[595]), (107,[754]),
   (109,[862]), (113,[1186]), (4255,[136]), (0,[])]

def rows2p47c0 : Rows :=
  [(55,[115]), (59,[147]), (61,[159]), (67,[205]), (71,[246]), (73,[271]), (79,[372]), (83,[476]),
   (89,[760]), (97,[2395]), (101,[46328,46331]), (241,[]), (0,[])]

def rows2p53c0 : Rows :=
  [(59,[220]), (61,[249]), (67,[384]), (71,[557]), (73,[702]), (79,[2352]), (119,[]), (212,[]),
   (684,[]), (0,[])]

def rows2p59c0 : Rows :=
  [(61,[458]), (67,[1275]), (78,[]), (90,[]), (113,[]), (152,[]), (198,[]), (275,[]), (410,[]),
   (799,[]), (9260,[]), (0,[])]

def rows2p61c0 : Rows :=
  [(67,[129]), (71,[145]), (73,[153]), (80,[181]), (84,[203]), (90,[242]), (97,[309]), (101,[352]),
   (103,[377]), (107,[435]), (109,[470]), (113,[552]), (127,[1164]), (131,[1602]), (137,[3367]),
   (139,[5148]), (165,[]), (192,[]), (222,[]), (261,[]), (319,[]), (411,[]), (561,[]), (861,[]),
   (1842,[]), (0,[])]

def rows2p71c0 : Rows :=
  [(73,[84,232]), (79,[91,303]), (83,[97,369]), (89,[105,519]), (97,[116,974]), (101,[122,1587]),
   (103,[125,2255]), (107,[130,10994]), (111,[133]), (119,[139]), (128,[161]), (134,[167]),
   (137,[177]), (139,[180]), (149,[197]), (156,[201]), (163,[212]), (168,[230]), (177,[241]),
   (180,[253]), (183,[257]), (192,[277]), (193,[282]), (198,[290]), (204,[295]), (211,[321]),
   (224,[350]), (227,[360]), (229,[365]), (234,[375]), (241,[391]), (253,[423]), (257,[441]),
   (263,[458]), (269,[477]), (272,[483]), (277,[502]), (282,[515]), (283,[522]), (290,[543]),
   (294,[557]), (307,[610]), (311,[625]), (314,[634]), (317,[650]), (323,[676]), (331,[711]),
   (337,[739]), (348,[789]), (350,[799]), (353,[821]), (359,[853]), (363,[865]), (367,[900]),
   (373,[937]), (379,[975]), (383,[1002]), (389,[1044]), (391,[1058]), (397,[1103]), (401,[1134]),
   (409,[1200]), (419,[1290]), (421,[1309])]

def rows2p71c1 : Rows :=
  [(431,[1410]), (433,[1432]), (437,[1476]), (439,[1499]), (443,[1547]), (449,[1622]), (457,[1731]),
   (461,[1789]), (463,[1820]), (467,[1883]), (479,[2093]), (487,[2254]), (491,[2341]), (493,[2387]),
   (499,[2534]), (503,[2640]), (509,[2813]), (521,[3221]), (523,[3299]), (527,[3464]), (529,[3552]),
   (541,[4170]), (547,[4553]), (551,[4844]), (557,[5348]), (563,[5954]), (569,[6697]), (571,[6983]),
   (577,[7995]), (587,[10450]), (589,[11118]), (593,[12732]), (599,[16198]), (601,[17791]),
   (607,[25099]), (613,[42026]), (617,[75355]), (619,[124081]), (0,[])]

def rows2p73c0 : Rows :=
  [(80,[95]), (83,[100]), (91,[109]), (100,[121]), (102,[128]), (106,[131]), (107,[137]),
   (113,[140]), (127,[171]), (131,[178]), (137,[190]), (140,[193]), (153,[213]), (158,[230]),
   (166,[243]), (169,[251]), (174,[265]), (179,[279]), (182,[284]), (191,[309]), (193,[315]),
   (198,[325]), (201,[331]), (211,[365]), (224,[402]), (228,[415]), (231,[422]), (233,[435]),
   (240,[457]), (241,[464]), (251,[502]), (257,[527]), (263,[552]), (270,[579]), (271,[588]),
   (277,[617]), (281,[637]), (283,[648]), (289,[680]), (293,[702]), (308,[787]), (311,[814]),
   (313,[828]), (317,[856]), (323,[901]), (331,[966]), (337,[1018]), (347,[1115]), (349,[1135]),
   (353,[1178]), (359,[1248]), (361,[1272]), (367,[1349]), (373,[1433]), (379,[1525]), (383,[1592]),
   (389,[1700]), (391,[1739]), (397,[1863]), (401,[1954]), (409,[2159]), (419,[2467]), (421,[2538]),
   (431,[2948])]

def rows2p73c1 : Rows :=
  [(433,[3043]), (437,[3251]), (439,[3364]), (443,[3613]), (449,[4052]), (457,[4806]), (461,[5285]),
   (463,[5559]), (467,[6192]), (479,[9243]), (487,[13495]), (491,[17399]), (493,[20300]),
   (499,[39970]), (503,[108961]), (0,[])]

def rows2p83c0 : Rows :=
  [(90,[133]), (99,[151]), (101,[160]), (103,[165]), (108,[176]), (112,[181]), (113,[192]),
   (127,[236]), (131,[250]), (138,[272]), (139,[280]), (150,[323]), (151,[333]), (157,[363]),
   (163,[396]), (167,[420]), (173,[459]), (179,[504]), (181,[520]), (191,[610]), (193,[631]),
   (197,[675]), (199,[699]), (211,[871]), (223,[1115]), (227,[1222]), (229,[1281]), (233,[1416]),
   (239,[1667]), (241,[1768]), (251,[2487]), (257,[3225]), (263,[4499]), (269,[7226]), (271,[8988]),
   (277,[31058]), (0,[])]

def rows2p89c0 : Rows :=
  [(97,[171]), (103,[184]), (108,[204]), (111,[212]), (113,[227]), (127,[290]), (131,[311]),
   (137,[347]), (139,[359]), (149,[433]), (151,[451]), (157,[508]), (163,[575]), (167,[627]),
   (173,[719]), (179,[834]), (181,[878]), (191,[1172]), (193,[1250]), (197,[1436]), (199,[1548]),
   (211,[2747]), (223,[8897]), (227,[29043]), (1008,[]), (0,[])]

def rows2p97c0 : Rows :=
  [(101,[221]), (103,[230]), (108,[251]), (109,[262]), (113,[285]), (127,[392]), (131,[432]),
   (137,[504]), (139,[531]), (149,[710]), (151,[757]), (157,[933]), (163,[1189]), (167,[1436]),
   (173,[2031]), (179,[3314]), (181,[4148]), (359,[]), (3074,[]), (0,[])]

def rows2p101c0 : Rows :=
  [(103,[253]), (107,[278]), (109,[292]), (113,[322]), (127,[465]), (131,[522]), (137,[630]),
   (139,[674]), (149,[989]), (151,[1083]), (157,[1481]), (163,[2248]), (167,[3328]), (173,[10372]),
   (0,[])]

def rows2p131c0 : Rows :=
  [(143,[142]), (151,[154]), (160,[163]), (165,[169]), (171,[174]), (173,[180]), (182,[187]),
   (201,[199]), (212,[]), (226,[234]), (228,[239]), (237,[241]), (242,[252]), (253,[265]),
   (260,[272]), (264,[279]), (271,[286]), (287,[295]), (291,[308]), (296,[313]), (308,[329]),
   (313,[333]), (322,[340]), (324,[347]), (333,[356]), (340,[363]), (350,[375]), (353,[382]),
   (360,[389]), (365,[391]), (369,[398]), (376,[405]), (384,[412]), (394,[424]), (399,[433]),
   (401,[438]), (409,[448]), (419,[460]), (421,[462]), (434,[474]), (441,[481]), (444,[488]),
   (451,[496]), (459,[506]), (469,[510]), (485,[532]), (490,[542]), (493,[547]), (503,[557]),
   (509,[570]), (522,[585]), (523,[587]), (527,[592]), (531,[595]), (542,[610]), (547,[618]),
   (555,[623]), (557,[630]), (564,[638]), (569,[646]), (574,[648]), (578,[656]), (589,[669]),
   (597,[677])]

def rows2p131c1 : Rows :=
  [(603,[685]), (608,[695]), (617,[703]), (620,[711]), (630,[724]), (633,[727]), (642,[740]),
   (648,[743]), (653,[756]), (662,[764]), (669,[775]), (675,[783]), (683,[788]), (691,[807]),
   (697,[815]), (702,[821]), (705,[824]), (713,[832]), (722,[846]), (728,[857]), (731,[862]),
   (741,[865]), (744,[879]), (752,[890]), (757,[898]), (762,[904]), (771,[915]), (778,[921]),
   (783,[930]), (788,[941]), (800,[955]), (811,[973]), (820,[984]), (821,[990]), (825,[993]),
   (829,[999]), (840,[1016]), (841,[1019]), (852,[1034]), (854,[1037]), (860,[1043]), (869,[1052]),
   (877,[1072]), (882,[1078]), (886,[1081]), (889,[1087]), (893,[1096]), (901,[1105]), (908,[1117]),
   (914,[1124]), (920,[1136]), (929,[1151]), (941,[1163]), (948,[1173]), (953,[1188]), (961,[1200]),
   (968,[1210]), (971,[1216]), (978,[1226]), (983,[1235]), (990,[1244]), (991,[1248]), (997,[1257]),
   (1005,[1267])]

def rows2p131c2 : Rows :=
  [(1009,[1273]), (1016,[1283]), (1021,[1292]), (1035,[1312]), (1040,[1321]), (1050,[1341]),
   (1053,[1344]), (1061,[1360]), (1064,[1364]), (1073,[1374]), (1084,[1393]), (1090,[1403]),
   (1091,[1410]), (1098,[1413]), (1104,[1430]), (1112,[1440]), (1118,[1454]), (1126,[1461]),
   (1132,[1474]), (1139,[1491]), (1150,[1505]), (1151,[1512]), (1153,[1515]), (1161,[1526]),
   (1165,[1533]), (1172,[1546]), (1182,[1564]), (1188,[1574]), (1189,[1578]), (1196,[1585]),
   (1201,[1599]), (1208,[1610]), (1213,[1620]), (1219,[1628]), (1225,[1638]), (1233,[1649]),
   (1238,[1664]), (1245,[1671]), (1251,[1682]), (1261,[1704]), (1274,[1726]), (1278,[1737]),
   (1279,[1740]), (1284,[1748]), (1290,[1759]), (1294,[1763]), (1298,[1774]), (1301,[1781]),
   (1303,[1785]), (1311,[1792]), (1319,[1815]), (1322,[1819]), (1327,[1830]), (1333,[1842]),
   (1345,[1861]), (1349,[1872]), (1357,[1888]), (1363,[1895]), (1367,[1907]), (1369,[1911]),
   (1373,[1919]), (1385,[1934]), (1388,[1946]), (1400,[1970])]

def rows2p131c3 : Rows :=
  [(1403,[1978]), (1410,[1990]), (1412,[1994]), (1424,[2018]), (1427,[2026]), (1430,[2030]),
   (1433,[2038]), (1440,[2050]), (1448,[2066]), (1451,[2074]), (1453,[2079]), (1457,[2087]),
   (1462,[2091]), (1471,[2116]), (1481,[2136]), (1483,[2140]), (1488,[2149]), (1491,[2153]),
   (1498,[2161]), (1501,[2174]), (1511,[2199]), (1514,[2203]), (1517,[2212]), (1523,[2225]),
   (1531,[2242]), (1537,[2255]), (1542,[2263]), (1543,[2268]), (1551,[2281]), (1553,[2289]),
   (1561,[2302]), (1568,[2320]), (1572,[2329]), (1579,[2342]), (1583,[2355]), (1592,[2373]),
   (1598,[2386]), (1602,[2395]), (1607,[2408]), (1610,[2413]), (1613,[2422]), (1619,[2435]),
   (1621,[2440]), (1629,[2454]), (1635,[2467]), (1637,[2476]), (1643,[2490]), (1650,[2504]),
   (1660,[2522]), (1663,[2536]), (1668,[2546]), (1669,[2550]), (1681,[2574]), (1691,[2602]),
   (1693,[2607]), (1697,[2616]), (1699,[2621]), (1709,[2645]), (1713,[2649]), (1718,[2664]),
   (1722,[2674]), (1724,[2678]), (1734,[2703]), (1739,[2717])]

def rows2p131c4 : Rows :=
  [(1743,[2722]), (1748,[2737]), (1751,[2747]), (1753,[2751]), (1759,[2766]), (1763,[2776]),
   (1771,[2791]), (1777,[2811]), (1784,[2826]), (1787,[2836]), (1789,[2841]), (1803,[2871]),
   (1813,[2897]), (1818,[2912]), (1820,[2917]), (1823,[2928]), (1832,[2943]), (1844,[2980]),
   (1847,[2990]), (1850,[2995]), (1853,[3006]), (1864,[3027]), (1869,[3043]), (1873,[3053]),
   (1877,[3069]), (1879,[3075]), (1889,[3102]), (1891,[3107]), (1901,[3134]), (1907,[3150]),
   (1910,[3156]), (1913,[3167]), (1920,[3183]), (1921,[3189]), (1928,[3205]), (1931,[3216]),
   (1935,[3222]), (1943,[3250]), (1950,[3267]), (1952,[3272]), (1958,[3289]), (1961,[3300]),
   (1973,[3335]), (1981,[3352]), (1988,[3375]), (1994,[3392]), (1998,[3404]), (2000,[3409]),
   (2004,[3421]), (2012,[3444]), (2017,[3462]), (2023,[3474]), (2029,[3492]), (2033,[3509]),
   (2039,[3527]), (2048,[3551]), (2053,[3569]), (2059,[3588]), (2065,[3600]), (2070,[3618]),
   (2072,[3624]), (2077,[3642]), (2082,[3655]), (2084,[3661])]

def rows2p131c5 : Rows :=
  [(2088,[3673]), (2089,[3680]), (2099,[3711]), (2111,[3748]), (2114,[3755]), (2117,[3767]),
   (2130,[3805]), (2133,[3812]), (2137,[3831]), (2141,[3844]), (2143,[3850]), (2148,[3863]),
   (2154,[3883]), (2160,[3902]), (2161,[3909]), (2174,[3948]), (2180,[3968]), (2185,[3981]),
   (2203,[4041]), (2207,[4062]), (2210,[4068]), (2214,[4082]), (2221,[4109]), (2227,[4130]),
   (2233,[4144]), (2238,[4164]), (2240,[4171]), (2243,[4185]), (2251,[4213]), (2257,[4234]),
   (2263,[4255]), (2267,[4269]), (2270,[4277]), (2274,[4291]), (2279,[4312]), (2281,[4319]),
   (2287,[4341]), (2291,[4355]), (2294,[4363]), (2297,[4377]), (2309,[4421]), (2311,[4428]),
   (2325,[4472]), (2332,[4495]), (2333,[4510]), (2341,[4532]), (2348,[4562]), (2351,[4577]),
   (2357,[4600]), (2365,[4623]), (2369,[4646]), (2371,[4654]), (2377,[4677]), (2382,[4692]),
   (2383,[4700]), (2389,[4723]), (2394,[4739]), (2400,[4763]), (2408,[4794]), (2411,[4810]),
   (2413,[4818]), (2418,[4834]), (2419,[4842]), (2423,[4858])]

def rows2p131c6 : Rows :=
  [(2437,[4915]), (2441,[4931]), (2447,[4955]), (2449,[4964]), (2459,[5005]), (2461,[5013]),
   (2467,[5038]), (2474,[5063]), (2477,[5080]), (2481,[5088]), (2491,[5131]), (2501,[5182]),
   (2503,[5190]), (2507,[5208]), (2521,[5268]), (2532,[5312]), (2533,[5321]), (2538,[5339]),
   (2539,[5347]), (2544,[5365]), (2549,[5392]), (2552,[5401]), (2557,[5428]), (2567,[5473]),
   (2573,[5500]), (2579,[5528]), (2581,[5537]), (2591,[5583]), (2593,[5593]), (2599,[5621]),
   (2603,[5639]), (2609,[5667]), (2618,[5705]), (2621,[5724]), (2623,[5734]), (2629,[5753]),
   (2633,[5782]), (2642,[5821]), (2647,[5850]), (2657,[5899]), (2659,[5909]), (2663,[5928]),
   (2669,[5958]), (2671,[5968]), (2677,[5998]), (2683,[6028]), (2687,[6049]), (2690,[6059]),
   (2694,[6079]), (2699,[6110]), (2701,[6120]), (2708,[6151]), (2711,[6171]), (2713,[6182]),
   (2719,[6213]), (2729,[6265]), (2731,[6276]), (2742,[6329]), (2748,[6361]), (2749,[6372]),
   (2753,[6393]), (2759,[6426]), (2767,[6469]), (2771,[6491])]

def rows2p131c7 : Rows :=
  [(2774,[6502]), (2777,[6524]), (2789,[6591]), (2791,[6602]), (2797,[6636]), (2801,[6658]),
   (2803,[6669]), (2809,[6703]), (2813,[6726]), (2819,[6761]), (2831,[6830]), (2833,[6842]),
   (2837,[6865]), (2839,[6877]), (2843,[6900]), (2851,[6947]), (2857,[6983]), (2861,[7007]),
   (2869,[7043]), (2879,[7116]), (2881,[7128]), (2887,[7165]), (2897,[7227]), (2904,[7264]),
   (2909,[7302]), (2911,[7315]), (2918,[7353]), (2921,[7378]), (2923,[7391]), (2927,[7416]),
   (2929,[7429]), (2939,[7494]), (2942,[7507]), (2953,[7585]), (2957,[7612]), (2964,[7652]),
   (2969,[7692]), (2972,[7705]), (2983,[7787]), (2987,[7814]), (2993,[7855]), (2999,[7896]),
   (3001,[7910]), (3007,[7952]), (3011,[7980]), (3013,[7994]), (3019,[8036]), (3023,[8065]),
   (3037,[8165]), (3041,[8194]), (3043,[8209]), (3049,[8252]), (3053,[8282]), (3061,[8341]),
   (3067,[8386]), (3071,[8415]), (3077,[8461]), (3079,[8476]), (3083,[8506]), (3089,[8552]),
   (3097,[8614]), (3103,[8660]), (3109,[8707]), (3119,[8786])]

def rows2p131c8 : Rows :=
  [(3121,[8802]), (3127,[8849]), (3131,[8882]), (3137,[8930]), (3139,[8946]), (3149,[9028]),
   (3151,[9044]), (3161,[9127]), (3163,[9144]), (3167,[9177]), (3169,[9194]), (3174,[9228]),
   (3181,[9296]), (3187,[9347]), (3191,[9382]), (3193,[9399]), (3197,[9434]), (3203,[9486]),
   (3209,[9539]), (3217,[9610]), (3221,[9646]), (3229,[9718]), (3233,[9754]), (3239,[9809]),
   (3247,[9882]), (3251,[9919]), (3253,[9938]), (3257,[9975]), (3259,[9994]), (3271,[10108]),
   (3277,[10165]), (3281,[10204]), (3287,[10262]), (3293,[10321]), (3300,[10380]), (3301,[10400]),
   (3307,[10459]), (3313,[10520]), (3317,[10560]), (3319,[10580]), (3323,[10621]), (3329,[10683]),
   (3331,[10703]), (3337,[10765]), (3343,[10828]), (3347,[10870]), (3349,[10891]), (3359,[10998]),
   (3361,[11019]), (3371,[11127]), (3373,[11149]), (3380,[11215]), (3383,[11259]), (3389,[11326]),
   (3391,[11348]), (3397,[11415]), (3401,[11461]), (3403,[11483]), (3407,[11529]), (3413,[11598]),
   (3427,[11761]), (3431,[11808]), (3433,[11832]), (3439,[11903])]

def rows2p131c9 : Rows :=
  [(3449,[12024]), (3457,[12122]), (3461,[12171]), (3463,[12196]), (3467,[12246]), (3469,[12271]),
   (3473,[12321]), (3481,[12422]), (3491,[12550]), (3499,[12654]), (3503,[12706]), (3511,[12812]),
   (3517,[12892]), (3527,[13028]), (3529,[13055]), (3533,[13110]), (3539,[13193]), (3541,[13221]),
   (3547,[13305]), (3551,[13361]), (3557,[13446]), (3559,[13475]), (3569,[13619]), (3571,[13649]),
   (3581,[13796]), (3583,[13825]), (3587,[13885]), (3589,[13915]), (3593,[13975]), (3599,[14067]),
   (3607,[14189]), (3611,[14252]), (3613,[14283]), (3617,[14345]), (3623,[14440]), (3629,[14536]),
   (3631,[14568]), (3637,[14665]), (3643,[14763]), (3649,[14862]), (3659,[15029]), (3667,[15165]),
   (3671,[15233]), (3673,[15268]), (3677,[15337]), (3683,[15442]), (3691,[15584]), (3697,[15691]),
   (3701,[15763]), (3709,[15909]), (3713,[15983]), (3719,[16095]), (3721,[16132]), (3727,[16246]),
   (3733,[16360]), (3737,[16437]), (3739,[16476]), (3743,[16554]), (3749,[16672]), (3761,[16912]),
   (3763,[16952]), (3767,[17034]), (3769,[17075]), (3779,[17282])]

def rows2p131c10 : Rows :=
  [(3781,[17323]), (3791,[17535]), (3793,[17578]), (3797,[17664]), (3799,[17708]), (3803,[17795]),
   (3811,[17971]), (3821,[18196]), (3823,[18241]), (3827,[18332]), (3833,[18471]), (3841,[18658]),
   (3847,[18800]), (3851,[18896]), (3853,[18944]), (3859,[19090]), (3863,[19188]), (3869,[19337]),
   (3877,[19539]), (3881,[19641]), (3889,[19847]), (3893,[19952]), (3901,[20163]), (3907,[20325]),
   (3911,[20433]), (3917,[20598]), (3919,[20653]), (3923,[20765]), (3929,[20934]), (3931,[20991]),
   (3937,[21163]), (3943,[21337]), (3947,[21455]), (3953,[21633]), (3959,[21814]), (3961,[21875]),
   (3967,[22059]), (3973,[22246]), (3977,[22372]), (3979,[22435]), (3989,[22756]), (4001,[23152]),
   (4003,[23219]), (4007,[23355]), (4009,[23423]), (4013,[23560]), (4019,[23768]), (4021,[23838]),
   (4027,[24050]), (4031,[24194]), (4033,[24266]), (4049,[24856]), (4051,[24932]), (4057,[25161]),
   (4061,[25315]), (4063,[25393]), (4073,[25789]), (4079,[26031]), (4087,[26360]), (4091,[26527]),
   (4093,[26611]), (4097,[26781]), (4099,[26867]), (4111,[27391])]

def rows2p131c11 : Rows :=
  [(4117,[27659]), (4127,[28116]), (4129,[28209]), (4133,[28397]), (4139,[28683]), (4141,[28779]),
   (4153,[29368]), (4157,[29569]), (4159,[29671]), (4163,[29875]), (4171,[30292]), (4177,[30611]),
   (4181,[30827]), (4183,[30936]), (4187,[31156]), (4189,[31267]), (4201,[31948]), (4211,[32535]),
   (4217,[32896]), (4219,[33018]), (4223,[33265]), (4229,[33641]), (4231,[33767]), (4237,[34153]),
   (4241,[34415]), (4243,[34547]), (4247,[34813]), (4253,[35220]), (4259,[35636]), (4261,[35776]),
   (4267,[36204]), (4271,[36493]), (4273,[36640]), (4283,[37388]), (4289,[37850]), (4297,[38482]),
   (4307,[39298]), (4309,[39465]), (4313,[39803]), (4321,[40494]), (4327,[41027]), (4331,[41390]),
   (4337,[41944]), (4339,[42131]), (4343,[42511]), (4349,[43093]), (4351,[43290]), (4357,[43891]),
   (4363,[44507]), (4369,[45139]), (4373,[45569]), (4379,[46229]), (4387,[47136]), (4391,[47601]),
   (4393,[47837]), (4397,[48316]), (4399,[48558]), (4409,[49804]), (4421,[51379]), (4423,[51650]),
   (4427,[52200]), (4429,[52480]), (4439,[53918]), (4441,[54214])]

def rows2p131c12 : Rows :=
  [(4447,[55122]), (4451,[55742]), (4453,[56057]), (4457,[56697]), (4463,[57683]), (4469,[58701]),
   (4471,[59048]), (4481,[60840]), (4483,[61210]), (4489,[62348]), (4493,[63128]), (4507,[66007]),
   (4513,[67316]), (4517,[68217]), (4519,[68676]), (4523,[69611]), (4531,[71554]), (4541,[74130]),
   (4547,[75761]), (4549,[76320]), (4553,[77461]), (4559,[79234]), (4561,[79842]), (4567,[81720]),
   (4573,[83683]), (4577,[85043]), (4579,[85738]), (4583,[87162]), (4591,[90147]), (4597,[92517]),
   (4601,[94163]), (4603,[95008]), (4607,[96740]), (4619,[102318]), (4621,[103308]), (4633,[109654]),
   (4637,[111938]), (4639,[113114]), (4643,[115540]), (4649,[119371]), (4651,[120703]),
   (4657,[124876]), (4661,[127815]), (4663,[129335]), (4673,[137491]), (4679,[142878]),
   (4681,[144766]), (4687,[150730]), (4691,[154977]), (4699,[164207]), (4703,[169233]),
   (4709,[177360]), (4717,[189455]), (4721,[196125]), (4723,[199634]), (4727,[207035]),
   (4729,[210940]), (4733,[219198]), (4747,[253848]), (4751,[265808]), (4757,[285976]),
   (4759,[293384]), (4769,[336908]), (4777,[382084])]

def rows2p131c13 : Rows :=
  [(4783,[424667]), (4787,[458675]), (4789,[477781]), (4793,[521145]), (4799,[603077]),
   (4801,[636371]), (4811,[878167]), (4813,[950195]), (4817,[1136375]), (4819,[1259625]),
   (4831,[3587366]), (0,[])]

def rows2p137c0 : Rows :=
  [(143,[151]), (152,[163]), (157,[172]), (163,[179]), (172,[184]), (173,[191]), (188,[199]),
   (198,[214]), (201,[224]), (212,[239]), (224,[254]), (229,[259]), (234,[267]), (240,[275]),
   (243,[278]), (252,[291]), (262,[299]), (265,[307]), (270,[315]), (274,[318]), (280,[326]),
   (284,[332]), (291,[343]), (293,[348]), (309,[368]), (314,[374]), (320,[383]), (326,[391]),
   (334,[403]), (341,[412]), (349,[427]), (353,[436]), (361,[445]), (368,[458]), (380,[467]),
   (385,[483]), (389,[492]), (392,[495]), (399,[505]), (406,[512]), (410,[525]), (422,[541]),
   (431,[561]), (435,[565]), (439,[571]), (445,[582]), (449,[592]), (457,[606]), (462,[613]),
   (464,[617]), (469,[624]), (479,[645]), (487,[660]), (493,[667]), (499,[682]), (503,[689]),
   (510,[701]), (522,[723]), (524,[727]), (528,[735]), (530,[739]), (544,[762]), (549,[774]),
   (553,[782])]

def rows2p137c1 : Rows :=
  [(557,[794]), (563,[807]), (569,[819]), (572,[823]), (578,[836]), (587,[857]), (589,[861]),
   (596,[870]), (599,[882]), (603,[887]), (607,[900]), (615,[913]), (619,[922]), (630,[949]),
   (634,[954]), (643,[977]), (647,[990]), (653,[1005]), (659,[1019]), (663,[1024]), (667,[1038]),
   (676,[1053]), (677,[1062]), (684,[1077]), (693,[1097]), (698,[1112]), (701,[1122]), (703,[1128]),
   (710,[1143]), (714,[1153]), (719,[1169]), (727,[1190]), (732,[1201]), (735,[1207]), (741,[1223]),
   (743,[1234]), (751,[1256]), (758,[1273]), (762,[1284]), (772,[1307]), (773,[1319]), (781,[1336]),
   (787,[1360]), (799,[1390]), (809,[1427]), (812,[1433]), (817,[1452]), (822,[1464]), (826,[1471]),
   (827,[1484]), (829,[1490]), (841,[1523]), (852,[1562]), (853,[1569]), (859,[1583]), (863,[1603]),
   (878,[1652]), (881,[1666]), (884,[1674]), (887,[1688]), (893,[1710]), (899,[1732]), (901,[1739]),
   (907,[1762])]

def rows2p137c2 : Rows :=
  [(912,[1777]), (919,[1807]), (929,[1846]), (937,[1878]), (942,[1894]), (944,[1902]), (947,[1919]),
   (954,[1943]), (961,[1977]), (967,[2002]), (971,[2020]), (977,[2046]), (983,[2072]), (991,[2099]),
   (997,[2135]), (1005,[2163]), (1007,[2182]), (1011,[2191]), (1013,[2210]), (1019,[2239]),
   (1021,[2248]), (1033,[2297]), (1037,[2327]), (1039,[2337]), (1049,[2388]), (1052,[2399]),
   (1062,[2451]), (1063,[2462]), (1070,[2494]), (1073,[2516]), (1082,[2561]), (1087,[2594]),
   (1091,[2617]), (1093,[2629]), (1097,[2652]), (1103,[2687]), (1109,[2723]), (1117,[2772]),
   (1121,[2796]), (1123,[2809]), (1129,[2847]), (1139,[2911]), (1147,[2964]), (1151,[2990]),
   (1153,[3004]), (1159,[3045]), (1163,[3073]), (1171,[3129]), (1181,[3201]), (1187,[3246]),
   (1190,[3261]), (1193,[3291]), (1201,[3352]), (1207,[3399]), (1213,[3447]), (1217,[3480]),
   (1219,[3496]), (1223,[3529]), (1229,[3580]), (1231,[3597]), (1237,[3648]), (1241,[3683]),
   (1247,[3736]), (1249,[3754])]

def rows2p137c3 : Rows :=
  [(1259,[3846]), (1271,[3960]), (1273,[3979]), (1277,[4019]), (1279,[4039]), (1283,[4079]),
   (1289,[4140]), (1291,[4160]), (1297,[4223]), (1301,[4266]), (1303,[4287]), (1307,[4331]),
   (1319,[4465]), (1321,[4488]), (1327,[4558]), (1333,[4630]), (1343,[4752]), (1349,[4828]),
   (1357,[4932]), (1361,[4985]), (1363,[5012]), (1367,[5067]), (1369,[5094]), (1373,[5150]),
   (1381,[5264]), (1387,[5352]), (1399,[5535]), (1403,[5598]), (1409,[5694]), (1411,[5727]),
   (1423,[5930]), (1427,[6000]), (1429,[6035]), (1433,[6107]), (1439,[6217]), (1447,[6369]),
   (1451,[6447]), (1453,[6487]), (1457,[6567]), (1459,[6608]), (1471,[6861]), (1481,[7084]),
   (1483,[7130]), (1487,[7223]), (1489,[7270]), (1493,[7367]), (1499,[7515]), (1501,[7565]),
   (1511,[7826]), (1513,[7880]), (1517,[7989]), (1523,[8158]), (1531,[8393]), (1537,[8576]),
   (1541,[8702]), (1543,[8766]), (1549,[8963]), (1553,[9098]), (1559,[9307]), (1567,[9600]),
   (1571,[9751]), (1577,[9987]), (1579,[10067]), (1583,[10232])]

def rows2p137c4 : Rows :=
  [(1591,[10575]), (1597,[10845]), (1601,[11032]), (1607,[11323]), (1609,[11423]), (1613,[11627]),
   (1619,[11946]), (1621,[12056]), (1627,[12395]), (1633,[12751]), (1637,[12999]), (1643,[13386]),
   (1649,[13795]), (1657,[14374]), (1663,[14838]), (1667,[15162]), (1669,[15329]), (1679,[16214]),
   (1681,[16402]), (1691,[17405]), (1693,[17619]), (1697,[18061]), (1699,[18290]), (1709,[19517]),
   (1711,[19781]), (1717,[20612]), (1721,[21203]), (1723,[21510]), (1733,[23177]), (1739,[24296]),
   (1741,[24692]), (1747,[25954]), (1751,[26864]), (1753,[27342]), (1759,[28876]), (1763,[29991]),
   (1769,[31824]), (1777,[34624]), (1783,[37049]), (1787,[38853]), (1789,[39819]), (1801,[46739]),
   (1811,[54543]), (1817,[60556]), (1819,[62855]), (1823,[68003]), (1829,[77467]), (1831,[81218]),
   (1843,[114127]), (1847,[131770]), (1849,[142770]), (1853,[171271]), (1861,[283886]),
   (1867,[556039]), (1871,[1526311]), (1873,[11712942,11712947]), (0,[])]

def rows2p151c0 : Rows :=
  [(158,[195]), (167,[204]), (174,[220]), (181,[229]), (191,[249]), (195,[252]), (198,[259]),
   (202,[263]), (213,[284]), (223,[306]), (228,[313]), (231,[317]), (235,[325]), (243,[337]),
   (253,[361]), (259,[373]), (264,[386]), (269,[399]), (273,[403]), (277,[417]), (283,[426]),
   (290,[444]), (294,[454]), (308,[488]), (311,[498]), (315,[503]), (319,[513]), (327,[529]),
   (332,[551]), (337,[568]), (347,[597]), (350,[602]), (353,[614]), (361,[633]), (367,[658]),
   (374,[677]), (379,[697]), (383,[711]), (389,[732]), (392,[739]), (397,[760]), (401,[775]),
   (409,[805]), (420,[845]), (421,[853]), (431,[895]), (433,[903]), (438,[921]), (440,[930]),
   (444,[948]), (449,[976]), (457,[1014]), (461,[1034]), (463,[1044]), (467,[1064]), (480,[1129]),
   (488,[1174]), (491,[1197]), (493,[1209]), (499,[1246]), (503,[1271]), (510,[1310]), (521,[1392]),
   (523,[1406])]

def rows2p151c1 : Rows :=
  [(527,[1435]), (529,[1450]), (541,[1544]), (547,[1593]), (551,[1627]), (558,[1681]), (563,[1736]),
   (569,[1794]), (571,[1814]), (577,[1876]), (587,[1986]), (589,[2009]), (593,[2056]), (599,[2129]),
   (601,[2155]), (607,[2234]), (613,[2317]), (617,[2375]), (619,[2404]), (629,[2562]), (631,[2595]),
   (641,[2772]), (643,[2810]), (647,[2888]), (653,[3011]), (659,[3142]), (661,[3188]), (667,[3332]),
   (673,[3487]), (677,[3596]), (683,[3772]), (691,[4028]), (697,[4240]), (701,[4392]), (703,[4472]),
   (709,[4725]), (713,[4908]), (719,[5205]), (727,[5654]), (731,[5905]), (733,[6037]), (739,[6468]),
   (743,[6787]), (751,[7515]), (757,[8160]), (761,[8648]), (769,[9803]), (773,[10492]),
   (779,[11712]), (787,[13816]), (797,[17700]), (799,[18738]), (809,[26348]), (811,[28640]),
   (817,[38619]), (821,[50120]), (823,[58814]), (827,[89711]), (829,[121356]), (0,[])]

def rows2p157c0 : Rows :=
  [(167,[215]), (173,[232]), (182,[243]), (192,[266]), (193,[269]), (198,[277]), (199,[281]),
   (211,[306]), (225,[331]), (229,[340]), (235,[354]), (241,[367]), (251,[396]), (259,[411]),
   (264,[427]), (271,[443]), (277,[465]), (281,[476]), (284,[482]), (290,[499]), (295,[511]),
   (307,[555]), (311,[569]), (313,[575]), (318,[589]), (323,[610]), (331,[639]), (338,[661]),
   (347,[701]), (349,[709]), (353,[725]), (360,[751]), (361,[760]), (369,[787]), (373,[815]),
   (380,[844]), (385,[863]), (389,[894]), (391,[905]), (397,[938]), (401,[960]), (409,[1007]),
   (419,[1070]), (421,[1083]), (431,[1151]), (433,[1165]), (437,[1194]), (439,[1209]), (443,[1240]),
   (449,[1288]), (457,[1356]), (461,[1391]), (463,[1410]), (467,[1447]), (479,[1568]), (487,[1657]),
   (491,[1704]), (493,[1728]), (499,[1804]), (503,[1857]), (509,[1941]), (521,[2127]), (523,[2161]),
   (527,[2230])]

def rows2p157c1 : Rows :=
  [(529,[2266]), (541,[2503]), (547,[2636]), (551,[2731]), (557,[2885]), (563,[3052]), (569,[3237]),
   (571,[3302]), (577,[3512]), (587,[3916]), (589,[4007]), (593,[4199]), (599,[4518]), (601,[4633]),
   (607,[5014]), (613,[5452]), (617,[5784]), (619,[5964]), (629,[7037]), (631,[7295]), (641,[8892]),
   (643,[9291]), (647,[10197]), (653,[11915]), (659,[14277]), (661,[15273]), (667,[19259]),
   (673,[25895]), (677,[33471]), (683,[58972]), (691,[12451096,12451173]), (0,[])]

def rows2p163c0 : Rows :=
  [(169,[234]), (175,[246]), (181,[258]), (193,[283]), (201,[296]), (211,[329]), (223,[359]),
   (228,[369]), (230,[374]), (234,[385]), (241,[402]), (251,[436]), (257,[455]), (264,[474]),
   (270,[493]), (271,[500]), (277,[521]), (282,[535]), (284,[542]), (290,[565]), (294,[580]),
   (307,[637]), (311,[654]), (313,[663]), (317,[681]), (323,[709]), (331,[749]), (338,[780]),
   (347,[836]), (349,[847]), (353,[871]), (359,[908]), (362,[921]), (367,[961]), (373,[1003]),
   (379,[1047]), (383,[1078]), (389,[1127]), (391,[1144]), (397,[1196]), (401,[1233]), (409,[1311]),
   (419,[1419]), (421,[1442]), (431,[1566]), (433,[1593]), (437,[1648]), (439,[1676]), (443,[1736]),
   (449,[1831]), (457,[1971]), (461,[2048]), (463,[2087]), (467,[2171]), (479,[2455]), (487,[2679]),
   (491,[2804]), (493,[2871]), (499,[3085]), (503,[3244]), (509,[3509]), (521,[4168]), (523,[4299]),
   (527,[4583])]

def rows2p163c1 : Rows :=
  [(529,[4738]), (541,[5905]), (547,[6703]), (551,[7354]), (557,[8581]), (563,[10256]),
   (569,[12679]), (571,[13747]), (577,[18306]), (587,[39602]), (589,[51292]), (593,[123428]), (0,[])]

def rows2p167c0 : Rows :=
  [(173,[255]), (179,[268]), (182,[272]), (195,[295]), (197,[310]), (199,[315]), (211,[345]),
   (223,[378]), (227,[390]), (229,[396]), (233,[408]), (240,[426]), (242,[433]), (251,[466]),
   (258,[487]), (266,[509]), (271,[531]), (278,[563]), (282,[580]), (283,[588]), (289,[615]),
   (294,[633]), (307,[702]), (311,[723]), (313,[734]), (317,[756]), (323,[791]), (331,[840]),
   (337,[879]), (347,[950]), (349,[965]), (353,[996]), (359,[1045]), (361,[1062]), (367,[1116]),
   (373,[1173]), (379,[1234]), (383,[1277]), (389,[1346]), (391,[1370]), (397,[1446]), (401,[1500]),
   (409,[1618]), (419,[1785]), (421,[1822]), (431,[2024]), (433,[2068]), (437,[2162]), (439,[2212]),
   (443,[2317]), (449,[2490]), (457,[2756]), (461,[2907]), (463,[2988]), (467,[3161]), (479,[3802]),
   (487,[4369]), (491,[4711]), (493,[4901]), (499,[5562]), (503,[6100]), (509,[7110]), (521,[10455]),
   (523,[11319])]

def rows2p167c1 : Rows :=
  [(527,[13529]), (529,[14974]), (541,[39869]), (547,[203305]), (0,[])]

def rows2p173c0 : Rows :=
  [(181,[283]), (191,[314]), (194,[320]), (199,[331]), (211,[372]), (225,[410]), (228,[424]),
   (229,[431]), (233,[445]), (241,[467]), (252,[515]), (258,[541]), (263,[568]), (269,[596]),
   (271,[606]), (277,[637]), (281,[658]), (283,[669]), (289,[703]), (293,[727]), (307,[819]),
   (311,[848]), (314,[863]), (317,[894]), (323,[943]), (331,[1014]), (337,[1072]), (347,[1179]),
   (349,[1203]), (353,[1251]), (359,[1329]), (361,[1357]), (367,[1445]), (373,[1542]), (379,[1650]),
   (383,[1728]), (389,[1856]), (391,[1902]), (397,[2052]), (401,[2162]), (409,[2416]), (419,[2809]),
   (421,[2901]), (431,[3448]), (433,[3580]), (437,[3871]), (439,[4033]), (443,[4395]), (449,[5062]),
   (457,[6296]), (461,[7145]), (463,[7654]), (467,[8908]), (479,[16964]), (487,[40220]),
   (491,[121400]), (493,[39359450,39361170]), (0,[])]

def rows2p179c0 : Rows :=
  [(181,[305]), (191,[334]), (194,[341]), (198,[353]), (199,[359]), (211,[400]), (223,[445]),
   (227,[461]), (231,[469]), (233,[486]), (240,[513]), (241,[522]), (252,[571]), (257,[603]),
   (263,[637]), (269,[673]), (271,[685]), (277,[725]), (281,[753]), (283,[767]), (289,[812]),
   (293,[844]), (307,[971]), (311,[1012]), (313,[1033]), (317,[1078]), (323,[1150]), (331,[1257]),
   (337,[1348]), (347,[1522]), (349,[1561]), (353,[1643]), (359,[1781]), (361,[1831]), (367,[1995]),
   (373,[2185]), (379,[2406]), (383,[2576]), (389,[2871]), (391,[2983]), (397,[3369]), (401,[3678]),
   (409,[4475]), (419,[6043]), (421,[6484]), (431,[10051]), (433,[11255]), (437,[14738]),
   (439,[17392]), (443,[26977]), (449,[140721]), (0,[])]

def rows2p197c0 : Rows :=
  [(199,[439]), (211,[501]), (223,[574]), (227,[601]), (229,[615]), (233,[644]), (239,[692]),
   (241,[709]), (251,[802]), (257,[866]), (263,[937]), (269,[1017]), (271,[1046]), (277,[1141]),
   (281,[1211]), (283,[1249]), (289,[1374]), (293,[1468]), (307,[1898]), (311,[2061]), (313,[2151]),
   (317,[2353]), (323,[2726]), (331,[3417]), (337,[4178]), (347,[6470]), (349,[7237]), (353,[9436]),
   (359,[16942]), (361,[22873]), (0,[])]

def rows2p199c0 : Rows :=
  [(212,[514]), (223,[591]), (228,[620]), (229,[635]), (233,[666]), (239,[717]), (241,[735]),
   (251,[836]), (257,[905]), (263,[984]), (269,[1072]), (271,[1105]), (277,[1210]), (281,[1290]),
   (283,[1333]), (289,[1476]), (293,[1585]), (307,[2099]), (311,[2299]), (313,[2412]), (317,[2669]),
   (323,[3159]), (331,[4125]), (337,[5289]), (347,[9588]), (349,[11373]), (353,[17943]),
   (359,[113844]), (0,[])]

def rows2p233c0 : Rows :=
  [(239,[1492]), (241,[1573]), (251,[2117]), (257,[2629]), (263,[3418]), (269,[4792]), (271,[5508]),
   (277,[9758]), (281,[19365]), (283,[37373]), (0,[])]

def table2 : Table :=
  [(3,[83,84,86,87,89,90,92,93,95,96,98,102,104],rows2p3c0),
   (5,[83,85,86,88,90,91,93,95,98],rows2p5c0),
   (7,[79,82,83,84,86,89,90,91],rows2p7c0),
   (11,[77,78,79,84],[rows2p11c0,rows2p11c1].flatten),
   (13,[73,74,75,77],rows2p13c0),
   (17,[71,73,74,77],rows2p17c0),
   (19,[70,72,73,74,76],rows2p19c0),
   (23,[69,70,71,72,74],rows2p23c0),
   (29,[68,69],rows2p29c0),
   (31,[68,69],rows2p31c0),
   (37,[68,69,70],rows2p37c0),
   (41,[68,70],rows2p41c0),
   (43,[66,67],rows2p43c0),
   (47,[67,69],rows2p47c0),
   (53,[67],rows2p53c0),
   (59,[67],rows2p59c0),
   (61,[68],rows2p61c0),
   (67,[65,66,67],[(164,[76,182]), (0,[])]),
   (71,[],[rows2p71c0,rows2p71c1].flatten),
   (73,[67],[rows2p73c0,rows2p73c1].flatten),
   (79,[65,66,67],[(230,[112,747]), (0,[])]),
   (83,[],rows2p83c0),
   (89,[],rows2p89c0),
   (97,[],rows2p97c0),
   (101,[65],rows2p101c0),
   (103,[65,66],[(693,[294]), (0,[])]),
   (107,[65,66],[(712,[347]), (0,[])]),
   (109,[65,66],[(916,[417]), (0,[])]),
   (113,[65,66],[(7123,[888]), (0,[])]),
   (127,[65],[(0,[])]),
   (131,[],[rows2p131c0,rows2p131c1,rows2p131c2,rows2p131c3,rows2p131c4,rows2p131c5,rows2p131c6,rows2p131c7,rows2p131c8,rows2p131c9,rows2p131c10,rows2p131c11,rows2p131c12,rows2p131c13].flatten),
   (137,[],[rows2p137c0,rows2p137c1,rows2p137c2,rows2p137c3,rows2p137c4].flatten),
   (139,[65],[(0,[])]),
   (149,[65],[(0,[])]),
   (151,[],[rows2p151c0,rows2p151c1].flatten),
   (157,[],[rows2p157c0,rows2p157c1].flatten),
   (163,[],[rows2p163c0,rows2p163c1].flatten),
   (167,[],[rows2p167c0,rows2p167c1].flatten),
   (173,[],rows2p173c0),
   (179,[],rows2p179c0),
   (181,[65],[(0,[])]),
   (191,[65],[(0,[])]),
   (193,[65],[(0,[])]),
   (197,[],rows2p197c0),
   (199,[],rows2p199c0),
   (211,[65],[(0,[])]),
   (223,[65],[(0,[])]),
   (227,[65],[(0,[])]),
   (229,[65],[(0,[])]),
   (233,[],rows2p233c0),
   (239,[65],[(0,[])]),
   (241,[65],[(0,[])]),
   (251,[65],[(0,[])]),
   (257,[],[(0,[])]),
   (263,[],[(0,[])]),
   (269,[],[(0,[])]),
   (271,[],[(0,[])]),
   (277,[],[(0,[])]),
   (281,[],[(0,[])]),
   (283,[],[(0,[])]),
   (289,[],[(0,[])]),
   (293,[],[(0,[])]),
   (307,[],[(0,[])]),
   (311,[],[(0,[])]),
   (313,[],[(0,[])]),
   (317,[],[(0,[])]),
   (323,[],[(0,[])]),
   (331,[],[(0,[])]),
   (337,[],[(0,[])]),
   (347,[],[(0,[])]),
   (349,[],[(0,[])]),
   (353,[],[(0,[])]),
   (359,[],[(0,[])]),
   (361,[],[(0,[])]),
   (367,[],[(0,[])]),
   (373,[],[(0,[])]),
   (379,[],[(0,[])]),
   (383,[],[(0,[])]),
   (389,[],[(0,[])]),
   (391,[],[(0,[])]),
   (397,[],[(0,[])]),
   (0,[],[(0,[])])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked2 : certify ⟨true,true,false⟩ table2 = true := by decide +kernel

def rows3p3c0 : Rows :=
  [(5,[7,11,14,19,27,38,46,86,148]), (7,[12,15,20,30,35,56,78,368]), (11,[14,19,28,41,76,411]),
   (13,[17,21,28,42,79,138]), (17,[22,25,36,45,94,202]), (19,[30,36,63,98]), (23,[41,54,150,1065]),
   (29,[37,67,111]), (31,[59,91]), (37,[62,245]), (41,[54,152,1592]), (43,[50,131,594]),
   (47,[105,282]), (53,[171]), (59,[130]), (63,[114]), (67,[103]), (75,[89]), (79,[84]), (161,[163]),
   (163,[17567]), (167,[4969]), (173,[2466]), (179,[1677]), (181,[1522]), (191,[1061]), (193,[1004]),
   (197,[909]), (199,[869]), (211,[698]), (223,[593]), (227,[566]), (229,[554]), (233,[532]),
   (239,[504]), (241,[495]), (251,[458]), (257,[439]), (263,[423]), (272,[401]), (277,[391]),
   (281,[383]), (283,[380]), (290,[368]), (294,[361]), (312,[338]), (318,[331]), (0,[])]

def rows3p5c0 : Rows :=
  [(7,[11,13,17,20,26,30,44,81,135]), (11,[14,17,21,24,34,53,75,357]), (13,[19,24,41,76,422]),
   (17,[22,25,35,59,88,3115]), (19,[29,45,60,184]), (23,[40,74,469]), (29,[46,98,225]),
   (31,[41,81,154]), (37,[58,88]), (41,[72,451]), (43,[66,305]), (47,[59,194]), (53,[134]),
   (59,[107]), (61,[101]), (70,[83,13161]), (73,[79,1566]), (121,[168]), (127,[2829]), (131,[1699]),
   (137,[1091]), (139,[981]), (149,[669]), (151,[632]), (157,[546]), (163,[485]), (167,[453]),
   (173,[414]), (179,[383]), (181,[375]), (191,[338]), (193,[332]), (198,[318]), (200,[313]),
   (211,[290]), (223,[270]), (228,[263]), (232,[258]), (238,[251]), (247,[241]), (0,[])]

def rows3p7c0 : Rows :=
  [(11,[15,19,28,41,77,135]), (13,[17,21,28,42,56,151]), (17,[22,25,30,47,103]), (19,[25,37,66,296]),
   (23,[43,88,184]), (29,[39,51,73,614]), (31,[46,64,275]), (37,[48,118]), (41,[43,91]),
   (44,[79,2407]), (47,[71,564]), (53,[61,246]), (93,[83,173]), (252,[159]), (257,[13721]),
   (263,[6224]), (269,[4089]), (271,[3680]), (277,[2850]), (281,[2489]), (283,[2344]), (289,[2002]),
   (293,[1831]), (307,[1427]), (311,[1347]), (313,[1311]), (317,[1246]), (323,[1161]), (331,[1069]),
   (337,[1011]), (347,[931]), (349,[917]), (353,[891]), (359,[855]), (361,[844]), (367,[813]),
   (374,[780]), (379,[760]), (383,[744]), (390,[719]), (391,[716]), (398,[693]), (401,[684]),
   (409,[662]), (422,[631]), (433,[608]), (437,[600]), (441,[593]), (443,[589]), (450,[577]),
   (459,[563]), (463,[557]), (467,[551]), (484,[530]), (489,[524]), (491,[521]), (502,[509]), (0,[])]

def rows3p11c0 : Rows :=
  [(13,[19,25,37,66,110,317]), (17,[23,42,56,184]), (19,[28,34,43,94,223]), (23,[31,53,80,161]),
   (29,[48,69,604]), (31,[43,60,273]), (39,[43,102,295]), (57,[56,90,218]), (98,[84,193]), (114,[]),
   (127,[1170]), (131,[917]), (137,[705]), (139,[657]), (149,[500]), (151,[479]), (158,[421]),
   (163,[389]), (167,[368]), (174,[339]), (180,[318]), (181,[315]), (191,[289]), (193,[284]),
   (199,[272]), (212,[251]), (227,[233]), (495,[]), (499,[77697]), (503,[34828]), (509,[19226]),
   (521,[10308]), (523,[9587]), (527,[8421]), (529,[7944]), (541,[5966]), (547,[5325]), (551,[4975]),
   (557,[4536]), (563,[4175]), (569,[3874]), (571,[3784]), (577,[3541]), (587,[3207]), (589,[3149]),
   (593,[3040]), (599,[2892]), (601,[2846]), (607,[2719]), (613,[2605]), (617,[2536]), (619,[2503]),
   (629,[2352]), (631,[2325]), (642,[2187]), (643,[2175]), (647,[2131]), (653,[2069]), (659,[2011]),
   (661,[1992]), (667,[1940]), (673,[1891]), (678,[1853]), (683,[1816])]

def rows3p11c1 : Rows :=
  [(691,[1762]), (697,[1724]), (701,[1701]), (704,[1683]), (710,[1650]), (713,[1634]), (719,[1603]),
   (728,[1560]), (731,[1547]), (733,[1538]), (739,[1512]), (743,[1496]), (752,[1461]), (758,[1439]),
   (761,[1428]), (769,[1401]), (773,[1387]), (779,[1369]), (787,[1345]), (800,[1308]), (809,[1285]),
   (811,[1280]), (819,[1260]), (824,[1249]), (827,[1242]), (829,[1238]), (840,[1214]), (843,[1208]),
   (852,[1190]), (853,[1188]), (862,[1171]), (866,[1163]), (880,[1139]), (886,[1129]), (890,[1123]),
   (893,[1118]), (899,[1109]), (903,[1103]), (907,[1097]), (911,[1091]), (924,[1073]), (931,[1064]),
   (941,[1051]), (951,[1039]), (956,[1033]), (966,[1021]), (968,[1019]), (973,[1014]), (977,[1009]),
   (983,[1003]), (989,[997]), (0,[])]

def rows3p13c0 : Rows :=
  [(17,[20,28,45,63,300]), (19,[29,47,117]), (23,[33,60,264]), (29,[40,84,185]), (31,[71,134]),
   (37,[52,81]), (41,[46,67,592]), (43,[62,364]), (49,[53,184]), (53,[144,3346]), (59,[114,472]),
   (61,[377]), (67,[246]), (71,[205]), (74,[184]), (79,[159]), (85,[139]), (90,[128]), (99,[113]),
   (102,[110]), (104,[107]), (403,[353]), (0,[])]

def rows3p17c0 : Rows :=
  [(19,[27,43,98,265]), (23,[31,54,85,194]), (29,[50,75]), (31,[45,65,502]), (37,[49,147,9492]),
   (41,[43,107,393]), (43,[96,277]), (47,[81,182]), (53,[68,128]), (59,[103]), (61,[98]), (68,[84]),
   (72,[79]), (151,[167]), (177,[]), (179,[18707]), (181,[8759]), (191,[2506]), (193,[2210]),
   (197,[1798]), (199,[1648]), (211,[1125]), (223,[876]), (227,[820]), (229,[795]), (233,[751]),
   (239,[695]), (241,[678]), (251,[610]), (257,[578]), (263,[550]), (269,[525]), (273,[511]),
   (278,[494]), (283,[479]), (289,[463]), (294,[451]), (308,[421]), (315,[409]), (320,[401]),
   (326,[392]), (332,[383]), (340,[373]), (351,[361]), (353,[359]), (0,[])]

def rows3p19c0 : Rows :=
  [(23,[42,58,267]), (29,[39,84]), (31,[72,2353]), (37,[52,191]), (41,[46,130]), (43,[114]),
   (48,[90]), (55,[73]), (59,[67,958]), (108,[117,653]), (271,[141]), (277,[13962]), (281,[8165]),
   (283,[6786]), (289,[4545]), (293,[3748]), (307,[2375]), (311,[2161]), (313,[2070]), (317,[1912]),
   (323,[1721]), (331,[1525]), (337,[1410]), (347,[1259]), (349,[1234]), (353,[1187]), (359,[1124]),
   (361,[1105]), (367,[1052]), (373,[1006]), (379,[965]), (383,[940]), (390,[901]), (391,[895]),
   (397,[865]), (402,[843]), (409,[814]), (420,[773]), (421,[770]), (431,[739]), (433,[733]),
   (438,[719]), (440,[714]), (444,[703]), (449,[691]), (457,[673]), (463,[661]), (467,[653]),
   (479,[631]), (487,[617]), (493,[608]), (499,[599]), (503,[593]), (515,[577]), (522,[569]),
   (527,[563]), (532,[557]), (542,[547]), (0,[])]

def rows3p23c0 : Rows :=
  [(29,[50,160]), (31,[45,121]), (37,[75]), (41,[63,551]), (43,[59,348]), (47,[53,211]), (53,[142]),
   (60,[109]), (62,[103]), (68,[90]), (72,[84]), (76,[79]), (186,[163]), (0,[])]

def rows3p29c0 : Rows :=
  [(31,[42,105,396]), (37,[69,136,2763]), (41,[101,357]), (43,[91,259]), (47,[77,174]),
   (53,[65,124,1057]), (59,[101,361]), (61,[95,302]), (67,[84,212]), (71,[78,180]), (73,[169]),
   (80,[141]), (83,[132,2878]), (89,[120,883]), (97,[108,491]), (101,[103,411]), (103,[381]),
   (107,[336]), (109,[318]), (113,[288]), (127,[226]), (132,[211]), (137,[200]), (140,[194]),
   (149,[179]), (153,[173]), (158,[167]), (0,[])]

def rows3p31c0 : Rows :=
  [(45,[47,71,145]), (47,[128,1479]), (53,[339]), (59,[209]), (61,[188]), (69,[139]),
   (71,[132,2615]), (73,[125,1328]), (79,[111,569]), (83,[104,426]), (89,[318]), (98,[241]),
   (101,[225]), (104,[211]), (107,[200]), (109,[193]), (113,[182]), (129,[152]), (131,[149]),
   (140,[139]), (0,[])]

def rows3p37c0 : Rows :=
  [(41,[103,394]), (43,[93,278]), (47,[79,183]), (53,[66,128]), (59,[103]), (61,[98]), (69,[83]),
   (72,[79]), (160,[179]), (0,[225])]

def rows3p41c0 : Rows :=
  [(43,[75,165]), (49,[114]), (53,[97]), (60,[80]), (65,[73]), (69,[]), (71,[2810]), (73,[1377]),
   (79,[578]), (83,[431]), (89,[321]), (98,[242]), (101,[226]), (104,[212]), (107,[201]),
   (109,[194]), (113,[183]), (130,[151]), (131,[150]), (140,[139]), (0,[])]

def rows3p43c0 : Rows :=
  [(64,[68,138]), (67,[1658]), (71,[709]), (73,[561]), (79,[359]), (83,[296]), (89,[239]),
   (97,[196]), (101,[182]), (104,[173]), (108,[163]), (111,[157]), (114,[151]), (127,[133,9222]),
   (131,[2912]), (137,[1491]), (139,[1292]), (149,[801]), (151,[749]), (157,[631]), (163,[550]),
   (167,[510]), (173,[461]), (179,[424]), (181,[413]), (191,[369]), (193,[362]), (197,[349]),
   (201,[337]), (211,[312]), (223,[289]), (227,[283]), (231,[277]), (235,[271]), (241,[264]), (0,[])]

def rows3p47c0 : Rows :=
  [(53,[167]), (59,[128]), (62,[116]), (67,[102]), (74,[89]), (79,[83]), (101,[]), (103,[6061]),
   (107,[1931]), (109,[1460]), (113,[998]), (127,[511]), (131,[456]), (137,[396]), (139,[380]),
   (150,[317]), (151,[313]), (157,[290]), (163,[272]), (169,[257]), (176,[242]), (181,[233]),
   (197,[211]), (0,[])]

def rows3p53c0 : Rows :=
  [(59,[98]), (63,[89]), (69,[79]), (74,[73]), (81,[]), (83,[6171]), (89,[1056]), (97,[541]),
   (101,[445]), (103,[411]), (107,[358]), (109,[338]), (114,[298]), (127,[236]), (131,[223]),
   (141,[199]), (152,[181]), (158,[173]), (163,[167]), (0,[])]

def rows3p59c0 : Rows :=
  [(61,[193]), (67,[151]), (71,[135,50353]), (73,[128,2567]), (79,[113,719]), (83,[106,504]),
   (89,[97,361]), (97,[272]), (101,[245]), (103,[234]), (108,[212]), (111,[201]), (113,[195]),
   (127,[164]), (131,[158]), (138,[149]), (0,[])]

def rows3p61c0 : Rows :=
  [(137,[139]), (142,[]), (149,[3590]), (151,[2734]), (157,[1628]), (163,[1183]), (167,[1010]),
   (173,[837]), (179,[721]), (181,[691]), (191,[577]), (193,[560]), (197,[529]), (199,[515]),
   (211,[449]), (223,[403]), (227,[391]), (229,[385]), (233,[374]), (239,[360]), (242,[353]),
   (253,[332]), (258,[324]), (265,[313]), (270,[307]), (282,[293]), (285,[289]), (0,[])]

def rows3p67c0 : Rows :=
  [(71,[512]), (73,[430]), (79,[300]), (83,[254]), (89,[212]), (98,[174]), (102,[163]), (104,[158]),
   (107,[152]), (114,[139]), (3831,[1853]), (0,[])]

def rows3p71c0 : Rows :=
  [(76,[89]), (81,[83]), (108,[]), (109,[13209]), (113,[2552]), (127,[743]), (131,[632]),
   (137,[523]), (139,[496]), (149,[401]), (151,[388]), (157,[353]), (164,[323]), (167,[312]),
   (173,[293]), (179,[277]), (181,[272]), (192,[251]), (198,[241]), (199,[240]), (212,[223]),
   (622,[]), (629,[57138]), (631,[44411]), (641,[21219]), (643,[19246]), (647,[16252]),
   (653,[13215]), (659,[11167]), (661,[10624]), (667,[9287]), (673,[8265]), (677,[7708]),
   (683,[7010]), (691,[6268]), (697,[5815]), (701,[5552]), (703,[5430]), (709,[5098]), (713,[4901]),
   (719,[4636]), (727,[4330]), (731,[4194]), (733,[4129]), (739,[3949]), (743,[3839]), (751,[3639]),
   (757,[3505]), (761,[3422]), (769,[3269]), (773,[3199]), (779,[3101]), (787,[2980]), (797,[2845]),
   (799,[2820]), (809,[2703]), (811,[2681]), (817,[2617]), (821,[2577]), (823,[2558]), (828,[2511]),
   (829,[2501]), (839,[2415]), (841,[2398])]

def rows3p71c1 : Rows :=
  [(852,[2313]), (854,[2299]), (857,[2277]), (859,[2263]), (863,[2236]), (877,[2147]), (882,[2118]),
   (883,[2112]), (887,[2090]), (893,[2057]), (900,[2021]), (902,[2011]), (907,[1987]), (912,[1963]),
   (919,[1932]), (929,[1889]), (938,[1853]), (943,[1834]), (947,[1819]), (955,[1790]), (961,[1769]),
   (967,[1749]), (972,[1733]), (977,[1718]), (983,[1699]), (989,[1682]), (993,[1670]), (997,[1659]),
   (1003,[1643]), (1009,[1627]), (1014,[1614]), (1019,[1602]), (1021,[1597]), (1031,[1573]),
   (1033,[1568]), (1037,[1559]), (1039,[1555]), (1050,[1531]), (1053,[1524]), (1064,[1502]),
   (1070,[1490]), (1073,[1484]), (1086,[1460]), (1087,[1458]), (1091,[1451]), (1093,[1448]),
   (1098,[1439]), (1104,[1429]), (1115,[1411]), (1120,[1403]), (1122,[1400]), (1130,[1387]),
   (1140,[1373]), (1147,[1363]), (1151,[1357]), (1157,[1349]), (1161,[1343]), (1169,[1333]),
   (1173,[1328]), (1189,[1308]), (1193,[1303]), (1203,[1291]), (1210,[1283]), (1214,[1279])]

def rows3p71c2 : Rows :=
  [(1219,[1273]), (1232,[1259]), (1242,[1249]), (0,[])]

def rows3p73c0 : Rows :=
  [(79,[83]), (228,[193]), (505,[]), (509,[70829]), (521,[16917]), (523,[15058]), (527,[12369]),
   (529,[11366]), (541,[7711]), (547,[6673]), (551,[6132]), (557,[5479]), (563,[4961]), (569,[4541]),
   (571,[4418]), (577,[4090]), (587,[3651]), (589,[3576]), (593,[3436]), (599,[3248]), (601,[3191]),
   (607,[3032]), (613,[2891]), (617,[2806]), (619,[2765]), (629,[2582]), (631,[2549]), (641,[2399]),
   (643,[2371]), (647,[2318]), (653,[2245]), (659,[2177]), (661,[2155]), (667,[2094]), (673,[2037]),
   (677,[2002]), (683,[1951]), (691,[1889]), (697,[1845]), (701,[1818]), (703,[1805]), (709,[1766]),
   (713,[1742]), (720,[1702]), (727,[1664]), (731,[1643]), (733,[1633]), (739,[1604]), (743,[1586]),
   (751,[1551]), (757,[1526]), (763,[1502]), (771,[1472]), (774,[1461]), (780,[1440]), (789,[1411]),
   (798,[1383]), (801,[1374]), (809,[1351]), (812,[1343]), (818,[1327]), (821,[1319]), (825,[1309]),
   (827,[1304])]

def rows3p73c1 : Rows :=
  [(829,[1299]), (840,[1273]), (846,[1259]), (851,[1248]), (854,[1242]), (859,[1231]), (863,[1223]),
   (878,[1194]), (881,[1189]), (885,[1182]), (891,[1171]), (895,[1164]), (902,[1153]), (910,[1140]),
   (917,[1129]), (921,[1123]), (930,[1110]), (939,[1097]), (942,[1093]), (944,[1091]), (947,[1087]),
   (957,[1074]), (961,[1069]), (967,[1061]), (976,[1051]), (977,[1050]), (986,[1039]), (992,[1033]),
   (1003,[1021]), (1011,[1013]), (0,[])]

def rows3p83c0 : Rows :=
  [(89,[132]), (100,[114]), (104,[109]), (279,[]), (281,[53655]), (283,[22977]), (289,[8611]),
   (293,[6138]), (307,[3153]), (311,[2788]), (313,[2638]), (317,[2386]), (323,[2096]), (331,[1813]),
   (337,[1653]), (347,[1450]), (349,[1416]), (353,[1354]), (359,[1273]), (361,[1248]), (367,[1182]),
   (373,[1124]), (379,[1073]), (383,[1042]), (389,[1000]), (391,[988]), (397,[951]), (401,[929]),
   (409,[889]), (420,[841]), (423,[830]), (431,[800]), (435,[787]), (437,[781]), (439,[774]),
   (443,[762]), (449,[745]), (459,[719]), (461,[714]), (463,[709]), (468,[698]), (480,[673]),
   (487,[660]), (491,[653]), (494,[647]), (504,[631]), (512,[619]), (525,[601]), (531,[593]),
   (545,[577]), (550,[571]), (552,[569]), (558,[563]), (0,[])]

def rows3p89c0 : Rows :=
  [(97,[108]), (101,[103]), (228,[]), (229,[282953]), (233,[12898]), (239,[5436]), (241,[4582]),
   (251,[2620]), (257,[2111]), (263,[1780]), (269,[1549]), (271,[1486]), (277,[1329]), (281,[1245]),
   (283,[1207]), (289,[1110]), (293,[1055]), (307,[907]), (312,[866]), (313,[859]), (317,[830]),
   (323,[792]), (331,[748]), (337,[719]), (347,[677]), (349,[670]), (353,[656]), (360,[633]),
   (361,[630]), (369,[607]), (374,[594]), (381,[577]), (383,[572]), (390,[557]), (393,[551]),
   (398,[542]), (405,[529]), (409,[523]), (422,[503]), (431,[491]), (434,[487]), (440,[480]),
   (451,[467]), (457,[461]), (0,[])]

def rows3p97c0 : Rows :=
  [(101,[331]), (103,[311]), (107,[280]), (109,[268]), (114,[242]), (127,[199]), (135,[182]),
   (137,[179]), (140,[174]), (153,[157]), (189,[]), (191,[22960]), (193,[10313]), (197,[4985]),
   (199,[3986]), (211,[1877]), (223,[1274]), (227,[1158]), (229,[1109]), (233,[1025]), (239,[924]),
   (241,[895]), (251,[781]), (257,[728]), (263,[684]), (269,[647]), (271,[636]), (277,[605]),
   (281,[587]), (283,[578]), (290,[551]), (293,[541]), (307,[499]), (311,[489]), (315,[479]),
   (320,[468]), (323,[462]), (333,[443]), (339,[433]), (348,[419]), (355,[409]), (361,[401]),
   (370,[391]), (377,[383]), (0,[])]

def rows3p101c0 : Rows :=
  [(103,[277]), (107,[252]), (109,[242]), (113,[224]), (128,[182]), (133,[173]), (137,[167]),
   (139,[164]), (150,[151]), (175,[]), (179,[10635]), (181,[6462]), (191,[2275]), (193,[2028]),
   (197,[1675]), (199,[1545]), (211,[1076]), (223,[846]), (227,[793]), (229,[770]), (233,[728]),
   (239,[676]), (241,[660]), (251,[596]), (257,[564]), (265,[530]), (270,[511]), (272,[504]),
   (277,[487]), (284,[467]), (291,[449]), (294,[443]), (311,[409]), (316,[401]), (318,[397]),
   (323,[390]), (331,[379]), (340,[368]), (348,[359]), (354,[353]), (0,[])]

def rows3p107c0 : Rows :=
  [(109,[213]), (113,[200]), (127,[167]), (133,[158]), (138,[151]), (140,[149]), (0,[])]

def rows3p131c0 : Rows :=
  [(4837,[]), (4841,[6730876]), (4843,[4276750]), (4847,[2474523]), (4853,[1517368]),
   (4859,[1094901]), (4861,[1002056]), (4867,[799104]), (4871,[704214]), (4877,[597929]),
   (4883,[519687]), (4889,[459683]), (4891,[442673]), (4897,[398508]), (4903,[362436]),
   (4909,[332420]), (4913,[315061]), (4919,[292217]), (4931,[255327]), (4933,[250080]),
   (4937,[240219]), (4943,[226830]), (4951,[211180]), (4957,[200818]), (4967,[185682]),
   (4969,[182931]), (4973,[177673]), (4981,[168037]), (4987,[161486]), (4993,[155441]),
   (4997,[151664]), (4999,[149845]), (5003,[146340]), (5009,[141389]), (5011,[139815]),
   (5017,[135302]), (5021,[132458]), (5023,[131082]), (5029,[127126]), (5039,[121057]),
   (5041,[119914]), (5051,[114524]), (5053,[113506]), (5059,[110562]), (5063,[108686]),
   (5069,[105995]), (5077,[102615]), (5081,[101009]), (5087,[98696]), (5099,[94389]), (5101,[93709]),
   (5107,[91730]), (5111,[90459]), (5113,[89838]), (5119,[88026]), (5123,[86860]), (5129,[85172]),
   (5141,[81995]), (5143,[81490]), (5147,[80499]), (5149,[80014]), (5153,[79060]), (5167,[75907]),
   (5171,[75054])]

def rows3p131c1 : Rows :=
  [(5177,[73813]), (5179,[73409]), (5183,[72615]), (5189,[71458]), (5191,[71081]), (5197,[69976]),
   (5207,[68213]), (5209,[67871]), (5219,[66219]), (5221,[65899]), (5227,[64958]), (5231,[64347]),
   (5233,[64046]), (5237,[63453]), (5249,[61744]), (5251,[61469]), (5261,[60131]), (5263,[59871]),
   (5267,[59359]), (5273,[58608]), (5279,[57877]), (5281,[57638]), (5287,[56933]), (5293,[56247]),
   (5297,[55799]), (5303,[55142]), (5309,[54502]), (5311,[54292]), (5321,[53269]), (5323,[53070]),
   (5329,[52481]), (5333,[52096]), (5339,[51531]), (5347,[50798]), (5351,[50440]), (5353,[50263]),
   (5359,[49740]), (5363,[49398]), (5371,[48730]), (5377,[48242]), (5381,[47922]), (5387,[47452]),
   (5389,[47297]), (5393,[46992]), (5399,[46541]), (5407,[45955]), (5413,[45527]), (5417,[45246]),
   (5419,[45107]), (5429,[44426]), (5431,[44293]), (5437,[43898]), (5441,[43639]), (5443,[43511]),
   (5449,[43131]), (5459,[42515]), (5461,[42394]), (5471,[41801]), (5477,[41454]), (5479,[41340]),
   (5483,[41114]), (5491,[40670]), (5497,[40344]), (5501,[40130])]

def rows3p131c2 : Rows :=
  [(5503,[40024]), (5507,[39814]), (5513,[39503]), (5519,[39198]), (5521,[39097]), (5527,[38799]),
   (5531,[38603]), (5539,[38218]), (5543,[38029]), (5549,[37749]), (5557,[37383]), (5561,[37203]),
   (5563,[37114]), (5567,[36937]), (5569,[36849]), (5573,[36675]), (5581,[36332]), (5587,[36080]),
   (5591,[35914]), (5597,[35669]), (5609,[35189]), (5611,[35111]), (5617,[34878]), (5623,[34648]),
   (5627,[34497]), (5633,[34273]), (5639,[34053]), (5641,[33980]), (5647,[33764]), (5651,[33622]),
   (5653,[33551]), (5657,[33411]), (5659,[33342]), (5669,[32999]), (5671,[32931]), (5683,[32533]),
   (5689,[32337]), (5693,[32209]), (5699,[32018]), (5701,[31955]), (5711,[31645]), (5713,[31584]),
   (5717,[31462]), (5723,[31282]), (5729,[31104]), (5737,[30870]), (5741,[30755]), (5743,[30697]),
   (5749,[30527]), (5766,[30057]), (5767,[30030]), (5771,[29922]), (5773,[29868]), (5777,[29762]),
   (5779,[29709]), (5783,[29603]), (5791,[29396]), (5801,[29141]), (5807,[28990]), (5809,[28941]),
   (5813,[28842]), (5821,[28646]), (5827,[28502]), (5833,[28359])]

def rows3p131c3 : Rows :=
  [(5839,[28218]), (5843,[28125]), (5849,[27987]), (5851,[27942]), (5857,[27806]), (5861,[27716]),
   (5867,[27583]), (5869,[27538]), (5879,[27320]), (5881,[27277]), (5891,[27064]), (5893,[27022]),
   (5897,[26939]), (5899,[26897]), (5903,[26814]), (5909,[26691]), (5911,[26650]), (5917,[26529]),
   (5921,[26449]), (5923,[26409]), (5927,[26330]), (5933,[26212]), (5939,[26096]), (5947,[25942]),
   (5953,[25829]), (5959,[25717]), (5963,[25642]), (5969,[25532]), (5977,[25387]), (5981,[25315]),
   (5983,[25279]), (5987,[25208]), (5989,[25173]), (6001,[24963]), (6007,[24860]), (6011,[24791]),
   (6023,[24589]), (6029,[24490]), (6031,[24457]), (6037,[24359]), (6043,[24262]), (6047,[24197]),
   (6049,[24166]), (6053,[24102]), (6059,[24007]), (6067,[23883]), (6073,[23790]), (6077,[23729]),
   (6079,[23698]), (6089,[23548]), (6091,[23518]), (6101,[23370]), (6103,[23341]), (6107,[23282]),
   (6109,[23253]), (6113,[23196]), (6119,[23110]), (6121,[23081]), (6131,[22940]), (6133,[22912]),
   (6137,[22857]), (6143,[22774]), (6151,[22665]), (6157,[22583])]

def rows3p131c4 : Rows :=
  [(6161,[22530]), (6163,[22503]), (6169,[22424]), (6173,[22371]), (6179,[22292]), (6187,[22189]),
   (6191,[22138]), (6197,[22061]), (6199,[22036]), (6203,[21986]), (6211,[21886]), (6217,[21812]),
   (6221,[21763]), (6229,[21665]), (6233,[21617]), (6240,[21533]), (6241,[21521]), (6247,[21450]),
   (6257,[21333]), (6263,[21264]), (6269,[21195]), (6271,[21172]), (6277,[21104]), (6283,[21037]),
   (6287,[20992]), (6289,[20970]), (6299,[20859]), (6301,[20837]), (6311,[20729]), (6313,[20707]),
   (6317,[20664]), (6319,[20643]), (6323,[20600]), (6329,[20537]), (6337,[20453]), (6341,[20412]),
   (6343,[20391]), (6353,[20288]), (6359,[20227]), (6361,[20207]), (6367,[20147]), (6371,[20107]),
   (6373,[20087]), (6379,[20028]), (6389,[19930]), (6397,[19852]), (6401,[19814]), (6403,[19795]),
   (6407,[19757]), (6421,[19625]), (6427,[19569]), (6431,[19532]), (6437,[19477]), (6439,[19459]),
   (6443,[19422]), (6449,[19368]), (6451,[19350]), (6463,[19243]), (6467,[19207]), (6469,[19190]),
   (6473,[19155]), (6481,[19085]), (6492,[18990]), (6493,[18982])]

def rows3p131c5 : Rows :=
  [(6497,[18948]), (6499,[18931]), (6509,[18846]), (6511,[18829]), (6521,[18746]), (6527,[18697]),
   (6529,[18681]), (6533,[18648]), (6541,[18583]), (6547,[18535]), (6551,[18503]), (6553,[18487]),
   (6557,[18455]), (6563,[18408]), (6570,[18353]), (6571,[18345]), (6577,[18299]), (6582,[18260]),
   (6583,[18252]), (6593,[18176]), (6599,[18130]), (6608,[18063]), (6613,[18026]), (6619,[17981]),
   (6623,[17952]), (6631,[17893]), (6638,[17842]), (6641,[17821]), (6647,[17778]), (6649,[17764]),
   (6653,[17735]), (6659,[17693]), (6662,[17671]), (6668,[17629]), (6673,[17594]), (6679,[17553]),
   (6683,[17525]), (6689,[17484]), (6691,[17471]), (6697,[17430]), (6701,[17403]), (6703,[17389]),
   (6707,[17362]), (6710,[17342]), (6719,[17283]), (6731,[17204]), (6733,[17191]), (6737,[17165]),
   (6740,[17145]), (6750,[17081]), (6751,[17074]), (6757,[17036]), (6761,[17011]), (6763,[16998]),
   (6767,[16973]), (6779,[16898]), (6781,[16886]), (6791,[16824]), (6793,[16812]), (6803,[16751]),
   (6817,[16666]), (6822,[16637]), (6823,[16631]), (6827,[16607])]

def rows3p131c6 : Rows :=
  [(6829,[16595]), (6833,[16572]), (6842,[16519]), (6847,[16490]), (6857,[16432]), (6859,[16421]),
   (6863,[16398]), (6869,[16364]), (6871,[16352]), (6883,[16285]), (6887,[16262]), (6889,[16251]),
   (6893,[16229]), (6899,[16196]), (6901,[16185]), (6907,[16152]), (6911,[16130]), (6913,[16119]),
   (6917,[16098]), (6931,[16022]), (6943,[15959]), (6947,[15937]), (6949,[15927]), (6954,[15901]),
   (6959,[15875]), (6961,[15864]), (6967,[15833]), (6971,[15813]), (6974,[15797]), (6977,[15782]),
   (6983,[15751]), (6989,[15721]), (6991,[15711]), (6997,[15680]), (7003,[15650]), (7009,[15620]),
   (7013,[15601]), (7019,[15571]), (7027,[15532]), (7031,[15512]), (7037,[15483]), (7039,[15474]),
   (7043,[15454]), (7058,[15383]), (7062,[15364]), (7069,[15331]), (7079,[15284]), (7081,[15274]),
   (7087,[15247]), (7093,[15219]), (7097,[15201]), (7100,[15187]), (7103,[15173]), (7109,[15146]),
   (7121,[15092]), (7123,[15083]), (7127,[15065]), (7129,[15056]), (7141,[15003]), (7151,[14959]),
   (7153,[14950]), (7157,[14932]), (7159,[14924]), (7169,[14880])]

def rows3p131c7 : Rows :=
  [(7171,[14872]), (7177,[14846]), (7181,[14829]), (7187,[14804]), (7194,[14774]), (7199,[14753]),
   (7201,[14744]), (7207,[14719]), (7211,[14703]), (7214,[14690]), (7219,[14670]), (7223,[14653]),
   (7229,[14628]), (7237,[14596]), (7243,[14571]), (7248,[14551]), (7254,[14527]), (7263,[14491]),
   (7278,[14432]), (7280,[14424]), (7283,[14412]), (7289,[14389]), (7291,[14381]), (7298,[14354]),
   (7305,[14327]), (7307,[14319]), (7309,[14312]), (7313,[14296]), (7321,[14266]), (7327,[14243]),
   (7331,[14228]), (7333,[14220]), (7339,[14198]), (7349,[14161]), (7351,[14153]), (7362,[14113]),
   (7363,[14109]), (7367,[14094]), (7369,[14087]), (7373,[14072]), (7379,[14051]), (7388,[14018]),
   (7393,[14000]), (7409,[13943]), (7411,[13936]), (7417,[13915]), (7421,[13901]), (7429,[13873]),
   (7433,[13859]), (7439,[13838]), (7453,[13790]), (7458,[13773]), (7461,[13763]), (7463,[13756]),
   (7471,[13729]), (7477,[13709]), (7481,[13695]), (7488,[13672]), (7489,[13668]), (7494,[13652]),
   (7499,[13635]), (7507,[13609]), (7518,[13573]), (7519,[13570])]

def rows3p131c8 : Rows :=
  [(7524,[13553]), (7529,[13537]), (7531,[13531]), (7537,[13511]), (7542,[13495]), (7544,[13489]),
   (7547,[13479]), (7549,[13473]), (7559,[13441]), (7563,[13429]), (7572,[13400]), (7573,[13397]),
   (7578,[13382]), (7584,[13363]), (7591,[13341]), (7598,[13320]), (7603,[13304]), (7607,[13292]),
   (7614,[13271]), (7620,[13253]), (7621,[13250]), (7627,[13231]), (7633,[13213]), (7640,[13193]),
   (7643,[13184]), (7650,[13163]), (7661,[13130]), (7664,[13122]), (7670,[13104]), (7673,[13095]),
   (7682,[13069]), (7688,[13052]), (7691,[13043]), (7698,[13023]), (7699,[13020]), (7703,[13009]),
   (7717,[12969]), (7724,[12949]), (7727,[12941]), (7730,[12933]), (7739,[12907]), (7742,[12899]),
   (7750,[12877]), (7752,[12871]), (7753,[12869]), (7758,[12855]), (7759,[12852]), (7769,[12825]),
   (7774,[12811]), (7781,[12792]), (7783,[12787]), (7789,[12771]), (7794,[12757]), (7801,[12739]),
   (7807,[12723]), (7812,[12709]), (7819,[12691]), (7823,[12680]), (7831,[12659]), (7837,[12644]),
   (7842,[12631]), (7849,[12613]), (7853,[12602]), (7859,[12587])]

def rows3p131c9 : Rows :=
  [(7868,[12564]), (7872,[12554]), (7874,[12549]), (7877,[12541]), (7880,[12533]), (7885,[12521]),
   (7897,[12491]), (7901,[12481]), (7909,[12461]), (7913,[12451]), (7920,[12434]), (7921,[12431]),
   (7928,[12414]), (7933,[12402]), (7937,[12392]), (7942,[12380]), (7949,[12363]), (7954,[12351]),
   (7957,[12343]), (7963,[12329]), (7967,[12319]), (7979,[12291]), (7982,[12284]), (7995,[12253]),
   (8000,[12241]), (8006,[12227]), (8010,[12218]), (8013,[12211]), (8019,[12197]), (8027,[12179]),
   (8034,[12163]), (8039,[12151]), (8052,[12122]), (8053,[12119]), (8061,[12101]), (8069,[12083]),
   (8080,[12059]), (8082,[12054]), (8084,[12050]), (8087,[12043]), (8089,[12039]), (8093,[12030]),
   (8101,[12012]), (8111,[11990]), (8120,[11971]), (8125,[11960]), (8133,[11943]), (8137,[11934]),
   (8145,[11917]), (8147,[11912]), (8151,[11904]), (8153,[11900]), (8159,[11887]), (8162,[11881]),
   (8168,[11868]), (8171,[11862]), (8181,[11841]), (8190,[11822]), (8191,[11820]), (8202,[11797]),
   (8208,[11784]), (8210,[11780]), (8213,[11774]), (8219,[11762])]

def rows3p131c10 : Rows :=
  [(8225,[11750]), (8228,[11743]), (8234,[11731]), (8238,[11723]), (8246,[11707]), (8249,[11701]),
   (8255,[11689]), (8259,[11681]), (8268,[11663]), (8270,[11659]), (8273,[11653]), (8280,[11639]),
   (8288,[11623]), (8291,[11617]), (8294,[11612]), (8298,[11604]), (8301,[11598]), (8303,[11594]),
   (8314,[11573]), (8317,[11567]), (8325,[11551]), (8332,[11538]), (8341,[11521]), (8347,[11509]),
   (8353,[11498]), (8357,[11490]), (8364,[11477]), (8369,[11468]), (8379,[11449]), (8382,[11443]),
   (8383,[11442]), (8393,[11423]), (8399,[11412]), (8406,[11399]), (8414,[11384]), (8418,[11377]),
   (8421,[11371]), (8428,[11359]), (8429,[11357]), (8431,[11353]), (8444,[11330]), (8449,[11321]),
   (8454,[11312]), (8461,[11299]), (8468,[11287]), (8471,[11282]), (8476,[11273]), (8479,[11267]),
   (8485,[11257]), (8498,[11234]), (8502,[11227]), (8510,[11213]), (8516,[11203]), (8523,[11191]),
   (8527,[11184]), (8531,[11177]), (8540,[11161]), (8545,[11153]), (8558,[11131]), (8565,[11119]),
   (8576,[11101]), (8580,[11094]), (8584,[11087]), (8594,[11071])]

def rows3p131c11 : Rows :=
  [(8601,[11059]), (8612,[11041]), (8623,[11023]), (8631,[11010]), (8635,[11003]), (8641,[10994]),
   (8649,[10981]), (8654,[10973]), (8664,[10957]), (8669,[10949]), (8680,[10931]), (8686,[10922]),
   (8694,[10909]), (8701,[10898]), (8707,[10889]), (8714,[10878]), (8717,[10873]), (8721,[10867]),
   (8732,[10850]), (8737,[10842]), (8744,[10831]), (8749,[10824]), (8753,[10817]), (8760,[10807]),
   (8765,[10799]), (8775,[10784]), (8777,[10781]), (8783,[10772]), (8793,[10757]), (8804,[10741]),
   (8809,[10733]), (8824,[10711]), (8833,[10698]), (8837,[10692]), (8840,[10687]), (8846,[10679]),
   (8852,[10670]), (8857,[10663]), (8861,[10657]), (8865,[10651]), (8870,[10644]), (8873,[10640]),
   (8882,[10627]), (8891,[10614]), (8894,[10610]), (8903,[10597]), (8913,[10583]), (8920,[10573]),
   (8924,[10567]), (8928,[10562]), (8930,[10559]), (8934,[10553]), (8943,[10541]), (8950,[10531]),
   (8951,[10530]), (8963,[10513]), (8972,[10501]), (8980,[10490]), (8989,[10477]), (8994,[10471]),
   (9000,[10463]), (9002,[10460]), (9007,[10453]), (9011,[10448])]

def rows3p131c12 : Rows :=
  [(9016,[10441]), (9022,[10433]), (9031,[10421]), (9044,[10404]), (9047,[10400]), (9049,[10397]),
   (9063,[10379]), (9070,[10369]), (9075,[10363]), (9079,[10358]), (9086,[10349]), (9090,[10343]),
   (9095,[10337]), (9103,[10327]), (9109,[10319]), (9131,[10291]), (9140,[10279]), (9145,[10273]),
   (9155,[10261]), (9161,[10253]), (9169,[10243]), (9174,[10237]), (9180,[10229]), (9185,[10223]),
   (9190,[10217]), (9195,[10211]), (9198,[10207]), (9203,[10201]), (9209,[10194]), (9213,[10189]),
   (9222,[10178]), (9229,[10169]), (9244,[10151]), (9254,[10139]), (9259,[10133]), (9267,[10123]),
   (9272,[10117]), (9277,[10112]), (9284,[10103]), (9287,[10100]), (9293,[10093]), (9303,[10081]),
   (9313,[10069]), (9320,[10061]), (9323,[10057]), (9339,[10039]), (9341,[10037]), (9344,[10033]),
   (9349,[10027]), (9356,[10019]), (9367,[10007]), (9372,[10001]), (9381,[9991]), (9391,[9979]),
   (9397,[9973]), (9409,[9959]), (9415,[9953]), (9423,[9944]), (9434,[9931]), (9442,[9923]),
   (9462,[9901]), (9463,[9899]), (9474,[9887]), (9480,[9881])]

def rows3p131c13 : Rows :=
  [(9489,[9871]), (9491,[9869]), (9500,[9859]), (9511,[9847]), (9519,[9839]), (9524,[9834]),
   (9540,[9817]), (9547,[9809]), (9553,[9803]), (9557,[9799]), (9564,[9791]), (9574,[9781]),
   (9581,[9774]), (9587,[9767]), (9593,[9761]), (9605,[9749]), (9614,[9739]), (9620,[9733]),
   (9626,[9727]), (9632,[9721]), (9646,[9707]), (9650,[9703]), (9664,[9689]), (9674,[9679]), (0,[])]

def rows3p137c0 : Rows :=
  [(139,[949]), (149,[654]), (151,[619]), (157,[536]), (164,[468]), (167,[446]), (174,[403]),
   (179,[379]), (181,[370]), (192,[331]), (195,[323]), (197,[317]), (199,[312]), (213,[283]),
   (226,[263]), (231,[257]), (236,[251]), (245,[241]), (1873,[]), (1877,[951852]), (1879,[618524]),
   (1889,[225751]), (1891,[200454]), (1901,[128764]), (1907,[106172]), (1909,[100329]),
   (1913,[90409]), (1919,[78785]), (1921,[75560]), (1927,[67327]), (1931,[62789]), (1933,[60749]),
   (1943,[52302]), (1949,[48305]), (1951,[47109]), (1957,[43867]), (1961,[41951]), (1973,[37127]),
   (1979,[35126]), (1987,[32787]), (1993,[31237]), (1997,[30287]), (1999,[29835]), (2003,[28973]),
   (2011,[27398]), (2017,[26333]), (2021,[25670]), (2027,[24741]), (2029,[24448]), (2033,[23882]),
   (2039,[23085]), (2047,[22108]), (2053,[21433]), (2059,[20801]), (2063,[20401]), (2069,[19833]),
   (2071,[19652]), (2077,[19128]), (2081,[18796]), (2083,[18634]), (2087,[18321]), (2089,[18168]),
   (2099,[17446]), (2111,[16660])]

def rows3p137c1 : Rows :=
  [(2113,[16536]), (2117,[16296]), (2129,[15619]), (2131,[15512]), (2137,[15202]), (2141,[15003]),
   (2143,[14905]), (2147,[14715]), (2153,[14439]), (2159,[14176]), (2161,[14090]), (2173,[13601]),
   (2179,[13371]), (2183,[13222]), (2200,[12632]), (2201,[12599]), (2203,[12534]), (2207,[12406]),
   (2209,[12343]), (2213,[12220]), (2221,[11982]), (2227,[11810]), (2231,[11699]), (2237,[11537]),
   (2239,[11484]), (2243,[11380]), (2251,[11179]), (2257,[11033]), (2263,[10892]), (2267,[10801]),
   (2269,[10756]), (2273,[10667]), (2279,[10537]), (2281,[10494]), (2287,[10369]), (2291,[10288]),
   (2293,[10248]), (2297,[10168]), (2309,[9940]), (2311,[9903]), (2323,[9689]), (2329,[9586]),
   (2333,[9519]), (2339,[9420]), (2341,[9388]), (2347,[9293]), (2351,[9231]), (2357,[9139]),
   (2363,[9050]), (2369,[8964]), (2371,[8935]), (2377,[8851]), (2381,[8796]), (2383,[8769]),
   (2389,[8689]), (2393,[8636]), (2399,[8559]), (2407,[8459]), (2411,[8410]), (2413,[8385]),
   (2417,[8338]), (2419,[8314]), (2423,[8267]), (2437,[8108])]

def rows3p137c2 : Rows :=
  [(2441,[8064]), (2447,[7999]), (2450,[7968]), (2459,[7874]), (2461,[7854]), (2467,[7793]),
   (2473,[7734]), (2477,[7695]), (2479,[7676]), (2489,[7582]), (2491,[7563]), (2501,[7472]),
   (2503,[7455]), (2507,[7419]), (2521,[7300]), (2531,[7217]), (2533,[7201]), (2537,[7169]),
   (2539,[7153]), (2543,[7121]), (2549,[7075]), (2551,[7059]), (2557,[7014]), (2568,[6932]),
   (2573,[6896]), (2579,[6854]), (2581,[6839]), (2591,[6770]), (2593,[6757]), (2600,[6710]),
   (2603,[6690]), (2609,[6650]), (2617,[6599]), (2621,[6574]), (2623,[6561]), (2627,[6536]),
   (2633,[6499]), (2641,[6451]), (2648,[6410]), (2657,[6358]), (2659,[6346]), (2663,[6324]),
   (2669,[6290]), (2671,[6279]), (2678,[6241]), (2683,[6214]), (2687,[6192]), (2689,[6182]),
   (2693,[6161]), (2700,[6125]), (2701,[6119]), (2707,[6089]), (2711,[6069]), (2713,[6059]),
   (2719,[6029]), (2729,[5980]), (2731,[5971]), (2741,[5924]), (2747,[5896]), (2750,[5882]),
   (2753,[5868]), (2759,[5841]), (2768,[5801]), (2772,[5784])]

def rows3p137c3 : Rows :=
  [(2773,[5780]), (2780,[5749]), (2789,[5711]), (2791,[5703]), (2798,[5674]), (2801,[5662]),
   (2803,[5653]), (2809,[5629]), (2813,[5613]), (2819,[5590]), (2831,[5543]), (2834,[5531]),
   (2837,[5520]), (2839,[5513]), (2843,[5498]), (2853,[5461]), (2857,[5446]), (2861,[5431]),
   (2867,[5410]), (2870,[5399]), (2880,[5364]), (2881,[5361]), (2887,[5340]), (2898,[5303]),
   (2904,[5283]), (2909,[5267]), (2913,[5253]), (2918,[5237]), (2921,[5228]), (2923,[5221]),
   (2927,[5209]), (2930,[5199]), (2939,[5171]), (2945,[5153]), (2954,[5125]), (2958,[5113]),
   (2967,[5087]), (2969,[5081]), (2973,[5069]), (2983,[5040]), (2987,[5029]), (2993,[5012]),
   (2999,[4995]), (3002,[4987]), (3007,[4973]), (3013,[4957]), (3020,[4938]), (3027,[4919]),
   (3038,[4891]), (3041,[4883]), (3043,[4878]), (3049,[4862]), (3055,[4847]), (3061,[4832]),
   (3067,[4817]), (3073,[4803]), (3077,[4793]), (3079,[4788]), (3083,[4778]), (3091,[4759]),
   (3102,[4733]), (3104,[4729]), (3109,[4717]), (3120,[4692])]

def rows3p137c4 : Rows :=
  [(3122,[4688]), (3128,[4674]), (3133,[4663]), (3138,[4652]), (3139,[4650]), (3152,[4622]),
   (3161,[4602]), (3163,[4598]), (3170,[4583]), (3173,[4577]), (3181,[4561]), (3187,[4548]),
   (3195,[4532]), (3199,[4524]), (3204,[4514]), (3215,[4493]), (3217,[4489]), (3221,[4481]),
   (3230,[4464]), (3233,[4458]), (3242,[4441]), (3248,[4430]), (3251,[4424]), (3259,[4409]),
   (3271,[4388]), (3279,[4373]), (3281,[4370]), (3288,[4357]), (3293,[4349]), (3299,[4338]),
   (3303,[4331]), (3309,[4321]), (3314,[4313]), (3317,[4307]), (3323,[4297]), (3331,[4284]),
   (3338,[4273]), (3345,[4261]), (3350,[4253]), (3360,[4237]), (3364,[4231]), (3371,[4220]),
   (3373,[4217]), (3383,[4201]), (3391,[4189]), (3399,[4177]), (3403,[4171]), (3408,[4163]),
   (3415,[4153]), (3428,[4134]), (3431,[4129]), (3439,[4118]), (3452,[4099]), (3458,[4091]),
   (3461,[4087]), (3466,[4080]), (3471,[4073]), (3478,[4063]), (3482,[4058]), (3500,[4034]),
   (3505,[4027]), (3511,[4019]), (3519,[4009]), (3534,[3989])]

def rows3p137c5 : Rows :=
  [(3542,[3979]), (3547,[3973]), (3552,[3967]), (3558,[3959]), (3563,[3953]), (3571,[3943]),
   (3581,[3931]), (3583,[3929]), (3588,[3923]), (3591,[3919]), (3593,[3917]), (3601,[3907]),
   (3613,[3893]), (3617,[3889]), (3624,[3881]), (3634,[3869]), (3639,[3863]), (3643,[3859]),
   (3650,[3851]), (3659,[3841]), (3672,[3827]), (3676,[3823]), (3677,[3822]), (3687,[3811]),
   (3694,[3803]), (3698,[3799]), (3704,[3793]), (3715,[3781]), (3727,[3769]), (3733,[3763]),
   (3747,[3749]), (0,[])]

def rows3p149c0 : Rows :=
  [(151,[455]), (157,[409]), (163,[373]), (167,[354]), (175,[323]), (180,[307]), (185,[294]),
   (192,[278]), (195,[272]), (200,[263]), (214,[242]), (225,[229]), (0,[])]

def rows3p151c0 : Rows :=
  [(834,[]), (839,[164323]), (841,[112234]), (851,[43795]), (853,[39094]), (857,[32224]),
   (859,[29638]), (863,[25564]), (877,[17375]), (881,[15945]), (883,[15319]), (887,[14211]),
   (893,[12833]), (899,[11713]), (901,[11385]), (907,[10509]), (911,[10002]), (919,[9132]),
   (929,[8251]), (937,[7671]), (941,[7414]), (943,[7292]), (947,[7062]), (953,[6746]), (961,[6372]),
   (967,[6121]), (971,[5966]), (977,[5749]), (983,[5550]), (989,[5367]), (991,[5309]), (997,[5143]),
   (1003,[4990]), (1007,[4893]), (1009,[4847]), (1013,[4757]), (1019,[4629]), (1021,[4588]),
   (1031,[4397]), (1033,[4361]), (1037,[4291]), (1039,[4257]), (1049,[4098]), (1051,[4067]),
   (1061,[3925]), (1063,[3898]), (1069,[3819]), (1073,[3769]), (1081,[3674]), (1087,[3606]),
   (1091,[3563]), (1093,[3542]), (1097,[3500]), (1103,[3441]), (1109,[3384]), (1117,[3312]),
   (1121,[3277]), (1123,[3260]), (1129,[3210]), (1139,[3132]), (1147,[3074]), (1151,[3045]),
   (1154,[3024]), (1159,[2991])]

def rows3p151c1 : Rows :=
  [(1163,[2964]), (1171,[2914]), (1181,[2854]), (1187,[2819]), (1189,[2808]), (1194,[2781]),
   (1201,[2743]), (1207,[2713]), (1213,[2683]), (1217,[2663]), (1220,[2649]), (1223,[2635]),
   (1230,[2603]), (1231,[2599]), (1237,[2573]), (1242,[2551]), (1249,[2522]), (1260,[2479]),
   (1271,[2437]), (1274,[2426]), (1277,[2415]), (1279,[2408]), (1283,[2394]), (1289,[2374]),
   (1292,[2363]), (1297,[2347]), (1301,[2334]), (1304,[2324]), (1308,[2312]), (1320,[2275]),
   (1322,[2269]), (1328,[2252]), (1333,[2238]), (1343,[2210]), (1353,[2183]), (1357,[2173]),
   (1361,[2163]), (1365,[2153]), (1367,[2148]), (1369,[2143]), (1374,[2131]), (1381,[2114]),
   (1387,[2100]), (1400,[2071]), (1404,[2063]), (1411,[2048]), (1424,[2021]), (1429,[2011]),
   (1433,[2003]), (1441,[1988]), (1449,[1973]), (1455,[1962]), (1457,[1958]), (1461,[1951]),
   (1471,[1933]), (1483,[1913]), (1490,[1901]), (1496,[1892]), (1504,[1879]), (1512,[1867]),
   (1516,[1861]), (1521,[1853]), (1524,[1849]), (1536,[1831])]

def rows3p151c2 : Rows :=
  [(1538,[1829]), (1542,[1823]), (1545,[1819]), (1550,[1812]), (1558,[1801]), (1567,[1789]),
   (1572,[1783]), (1583,[1769]), (1591,[1759]), (1597,[1752]), (1601,[1747]), (1608,[1739]),
   (1613,[1733]), (1621,[1724]), (1627,[1717]), (1634,[1709]), (1643,[1699]), (1649,[1693]),
   (1661,[1681]), (1672,[1669]), (0,[])]

def rows3p157c0 : Rows :=
  [(163,[331]), (168,[313]), (174,[294]), (179,[281]), (183,[271]), (193,[252]), (200,[241]),
   (211,[227]), (691,[]), (697,[81144]), (701,[48838]), (703,[40788]), (709,[27393]), (713,[22530]),
   (719,[17843]), (727,[14028]), (731,[12693]), (733,[12121]), (739,[10691]), (743,[9921]),
   (751,[8689]), (757,[7962]), (761,[7546]), (769,[6843]), (773,[6542]), (779,[6143]), (787,[5689]),
   (797,[5217]), (799,[5133]), (809,[4756]), (811,[4689]), (817,[4498]), (821,[4381]), (823,[4325]),
   (827,[4218]), (829,[4167]), (839,[3932]), (841,[3889]), (851,[3689]), (853,[3652]), (857,[3580]),
   (859,[3546]), (863,[3480]), (877,[3270]), (881,[3215]), (883,[3189]), (887,[3138]), (893,[3065]),
   (899,[2997]), (901,[2975]), (907,[2911]), (911,[2871]), (919,[2794]), (929,[2706]), (937,[2641]),
   (941,[2609]), (943,[2594]), (948,[2557]), (953,[2521]), (961,[2467]), (967,[2429]), (971,[2404]),
   (977,[2368]), (983,[2333])]

def rows3p157c1 : Rows :=
  [(989,[2300]), (991,[2289]), (997,[2258]), (1003,[2228]), (1007,[2209]), (1012,[2185]),
   (1013,[2180]), (1019,[2153]), (1021,[2144]), (1031,[2101]), (1034,[2089]), (1037,[2077]),
   (1039,[2069]), (1049,[2030]), (1051,[2023]), (1061,[1987]), (1063,[1980]), (1069,[1960]),
   (1074,[1943]), (1081,[1920]), (1087,[1902]), (1091,[1890]), (1094,[1881]), (1097,[1872]),
   (1103,[1855]), (1111,[1833]), (1117,[1817]), (1123,[1801]), (1130,[1783]), (1140,[1759]),
   (1147,[1742]), (1151,[1733]), (1155,[1724]), (1161,[1711]), (1166,[1700]), (1175,[1682]),
   (1181,[1669]), (1187,[1658]), (1191,[1650]), (1194,[1644]), (1203,[1627]), (1207,[1620]),
   (1213,[1609]), (1218,[1601]), (1220,[1597]), (1223,[1592]), (1231,[1579]), (1238,[1567]),
   (1243,[1559]), (1247,[1553]), (1250,[1549]), (1262,[1531]), (1271,[1518]), (1274,[1513]),
   (1283,[1501]), (1289,[1493]), (1292,[1489]), (1298,[1481]), (1305,[1472]), (1315,[1459]),
   (1320,[1453]), (1322,[1451]), (1332,[1439]), (1337,[1433])]

def rows3p157c2 : Rows :=
  [(1346,[1423]), (1357,[1411]), (1364,[1403]), (1368,[1399]), (1380,[1387]), (0,[])]

def rows3p163c0 : Rows :=
  [(595,[]), (599,[114882]), (601,[70261]), (607,[32681]), (613,[21438]), (617,[17491]),
   (619,[16029]), (629,[11370]), (631,[10756]), (641,[8504]), (643,[8169]), (647,[7576]),
   (653,[6843]), (659,[6249]), (661,[6075]), (667,[5613]), (673,[5223]), (677,[4995]), (683,[4692]),
   (691,[4347]), (697,[4124]), (701,[3990]), (703,[3927]), (709,[3750]), (713,[3642]), (719,[3494]),
   (727,[3317]), (731,[3236]), (733,[3198]), (739,[3089]), (743,[3021]), (751,[2896]), (757,[2810]),
   (761,[2757]), (769,[2657]), (773,[2610]), (779,[2544]), (787,[2463]), (797,[2370]), (799,[2352]),
   (809,[2270]), (811,[2254]), (817,[2209]), (821,[2181]), (823,[2167]), (827,[2139]), (830,[2120]),
   (839,[2063]), (841,[2051]), (851,[1994]), (853,[1983]), (857,[1962]), (859,[1952]), (863,[1931]),
   (877,[1865]), (881,[1847]), (884,[1834]), (887,[1821]), (894,[1792]), (900,[1769]), (901,[1765]),
   (907,[1742]), (912,[1724]), (919,[1700])]

def rows3p163c1 : Rows :=
  [(929,[1667]), (938,[1638]), (941,[1629]), (944,[1621]), (948,[1609]), (954,[1592]), (961,[1573]),
   (968,[1554]), (972,[1544]), (977,[1532]), (983,[1517]), (990,[1501]), (991,[1499]), (998,[1483]),
   (1003,[1472]), (1009,[1459]), (1013,[1451]), (1019,[1439]), (1022,[1433]), (1033,[1412]),
   (1038,[1403]), (1040,[1399]), (1050,[1381]), (1055,[1373]), (1061,[1363]), (1064,[1358]),
   (1069,[1350]), (1073,[1343]), (1083,[1328]), (1088,[1321]), (1097,[1308]), (1104,[1298]),
   (1109,[1291]), (1118,[1279]), (1122,[1274]), (1124,[1271]), (1134,[1259]), (1142,[1249]),
   (1149,[1241]), (1152,[1237]), (1157,[1231]), (1159,[1229]), (1164,[1224]), (1174,[1213]),
   (1185,[1201]), (1193,[1193]), (0,[])]

def rows3p167c0 : Rows :=
  [(174,[264]), (180,[252]), (186,[241]), (191,[233]), (194,[229]), (198,[223]), (209,[211]),
   (548,[]), (551,[120770]), (557,[36068]), (563,[21386]), (569,[15292]), (571,[13983]),
   (577,[11156]), (587,[8402]), (589,[8014]), (593,[7343]), (599,[6536]), (601,[6308]), (607,[5717]),
   (613,[5237]), (617,[4963]), (619,[4838]), (629,[4305]), (631,[4214]), (641,[3818]), (643,[3748]),
   (647,[3618]), (653,[3442]), (659,[3285]), (661,[3236]), (667,[3100]), (673,[2977]), (677,[2902]),
   (683,[2797]), (691,[2671]), (697,[2585]), (701,[2531]), (703,[2506]), (709,[2432]), (713,[2387]),
   (720,[2312]), (727,[2242]), (731,[2205]), (733,[2187]), (739,[2136]), (743,[2103]), (751,[2042]),
   (757,[1999]), (762,[1965]), (769,[1920]), (773,[1895]), (780,[1855]), (788,[1811]), (797,[1765]),
   (799,[1755]), (809,[1709]), (811,[1700]), (818,[1670]), (821,[1658]), (823,[1650]), (827,[1634]),
   (830,[1623]), (840,[1586])]

def rows3p167c1 : Rows :=
  [(842,[1579]), (852,[1545]), (853,[1541]), (858,[1525]), (860,[1519]), (866,[1501]), (880,[1460]),
   (881,[1458]), (883,[1452]), (888,[1439]), (894,[1423]), (899,[1411]), (902,[1404]), (909,[1387]),
   (911,[1382]), (919,[1364]), (929,[1343]), (937,[1327]), (941,[1319]), (947,[1307]), (955,[1292]),
   (962,[1280]), (967,[1271]), (974,[1259]), (980,[1249]), (985,[1241]), (991,[1232]), (999,[1219]),
   (1003,[1214]), (1007,[1208]), (1012,[1201]), (1017,[1194]), (1020,[1190]), (1022,[1187]),
   (1034,[1171]), (1040,[1163]), (1050,[1151]), (1053,[1148]), (1069,[1129]), (1075,[1123]),
   (1088,[1109]), (1093,[1104]), (0,[])]

def rows3p173c0 : Rows :=
  [(179,[241]), (183,[234]), (200,[211]), (493,[]), (499,[41293]), (503,[24963]), (509,[15783]),
   (521,[9228]), (523,[8646]), (527,[7686]), (529,[7287]), (541,[5588]), (547,[5022]), (551,[4709]),
   (557,[4314]), (563,[3986]), (569,[3711]), (571,[3628]), (577,[3404]), (587,[3094]), (589,[3040]),
   (593,[2938]), (599,[2800]), (601,[2757]), (607,[2638]), (613,[2531]), (617,[2465]), (619,[2433]),
   (629,[2291]), (631,[2265]), (641,[2145]), (643,[2123]), (647,[2081]), (653,[2021]), (659,[1966]),
   (661,[1948]), (667,[1898]), (673,[1851]), (677,[1822]), (683,[1780]), (691,[1728]), (697,[1691]),
   (701,[1668]), (703,[1657]), (709,[1625]), (713,[1604]), (719,[1575]), (727,[1538]), (731,[1520]),
   (733,[1511]), (739,[1487]), (743,[1471]), (751,[1440]), (759,[1412]), (761,[1405]), (770,[1375]),
   (774,[1363]), (780,[1345]), (788,[1322]), (797,[1297]), (799,[1292]), (812,[1259]), (817,[1247]),
   (821,[1238])]

def rows3p173c1 : Rows :=
  [(824,[1231]), (828,[1223]), (829,[1220]), (842,[1193]), (853,[1172]), (858,[1163]), (860,[1159]),
   (863,[1153]), (877,[1129]), (881,[1123]), (884,[1118]), (890,[1109]), (893,[1104]), (900,[1093]),
   (901,[1092]), (908,[1082]), (914,[1073]), (922,[1063]), (931,[1051]), (940,[1040]), (942,[1037]),
   (945,[1034]), (947,[1031]), (956,[1021]), (963,[1013]), (968,[1007]), (972,[1003]), (978,[997]),
   (984,[991]), (0,[])]

def rows3p179c0 : Rows :=
  [(450,[]), (457,[31621]), (461,[19806]), (463,[16722]), (467,[12790]), (479,[7604]), (487,[6038]),
   (491,[5487]), (493,[5250]), (499,[4657]), (503,[4337]), (509,[3939]), (521,[3345]), (523,[3265]),
   (527,[3118]), (529,[3050]), (541,[2706]), (547,[2566]), (551,[2481]), (557,[2367]), (563,[2265]),
   (569,[2173]), (571,[2144]), (577,[2064]), (587,[1946]), (589,[1924]), (593,[1883]), (599,[1825]),
   (601,[1807]), (607,[1755]), (614,[1699]), (618,[1669]), (619,[1662]), (629,[1594]), (631,[1581]),
   (641,[1522]), (643,[1511]), (647,[1489]), (653,[1458]), (659,[1429]), (663,[1411]), (668,[1389]),
   (673,[1368]), (677,[1352]), (683,[1328]), (691,[1299]), (697,[1278]), (703,[1259]), (710,[1237]),
   (714,[1225]), (720,[1208]), (727,[1189]), (733,[1173]), (741,[1153]), (743,[1148]), (751,[1130]),
   (760,[1110]), (763,[1103]), (769,[1091]), (774,[1081]), (780,[1070]), (790,[1052]), (797,[1039]),
   (801,[1033])]

def rows3p179c1 : Rows :=
  [(809,[1020]), (813,[1013]), (817,[1007]), (824,[997]), (828,[991]), (829,[990]), (842,[972]),
   (856,[954]), (861,[947]), (865,[943]), (877,[929]), (886,[919]), (893,[912]), (903,[901]), (0,[])]

def rows3p197c0 : Rows :=
  [(366,[]), (367,[837086]), (373,[22385]), (379,[11523]), (383,[8762]), (389,[6489]), (391,[5982]),
   (397,[4865]), (401,[4338]), (409,[3584]), (419,[2968]), (421,[2871]), (431,[2481]), (433,[2417]),
   (437,[2300]), (439,[2247]), (443,[2148]), (449,[2018]), (457,[1871]), (461,[1807]), (463,[1777]),
   (467,[1721]), (479,[1576]), (487,[1496]), (491,[1459]), (493,[1442]), (499,[1393]), (503,[1363]),
   (509,[1321]), (522,[1241]), (523,[1235]), (527,[1214]), (529,[1203]), (542,[1141]), (547,[1119]),
   (551,[1103]), (558,[1076]), (565,[1051]), (569,[1038]), (571,[1031]), (578,[1009]), (587,[983]),
   (589,[977]), (595,[961]), (600,[948]), (602,[943]), (608,[929]), (616,[911]), (618,[907]),
   (620,[902]), (629,[884]), (632,[878]), (642,[859]), (643,[858]), (647,[851]), (654,[839]),
   (660,[829]), (661,[828]), (668,[817]), (673,[810]), (680,[800]), (689,[788]), (696,[779]),
   (700,[774])]

def rows3p197c1 : Rows :=
  [(704,[769]), (711,[761]), (714,[757]), (720,[751]), (727,[743]), (731,[739]), (0,[])]

def rows3p199c0 : Rows :=
  [(360,[]), (361,[153392]), (367,[19441]), (373,[10535]), (379,[7297]), (383,[6083]), (389,[4893]),
   (391,[4599]), (397,[3909]), (401,[3561]), (409,[3037]), (419,[2582]), (421,[2509]), (431,[2206]),
   (433,[2155]), (437,[2062]), (439,[2018]), (443,[1938]), (449,[1832]), (457,[1710]), (461,[1657]),
   (463,[1631]), (467,[1584]), (479,[1460]), (487,[1391]), (491,[1359]), (493,[1344]), (499,[1302]),
   (503,[1275]), (509,[1238]), (521,[1173]), (523,[1163]), (528,[1139]), (530,[1130]), (541,[1083]),
   (549,[1052]), (552,[1041]), (558,[1021]), (563,[1004]), (570,[983]), (572,[977]), (577,[963]),
   (590,[929]), (594,[919]), (599,[907]), (601,[903]), (608,[887]), (613,[877]), (620,[863]),
   (632,[841]), (642,[824]), (643,[822]), (650,[811]), (658,[799]), (659,[797]), (666,[787]),
   (672,[779]), (676,[774]), (680,[769]), (686,[761]), (694,[751]), (701,[743]), (705,[739]),
   (710,[734])]

def rows3p199c1 : Rows :=
  [(716,[727]), (0,[])]

def rows3p233c0 : Rows :=
  [(285,[]), (289,[21818]), (293,[10800]), (307,[4052]), (311,[3469]), (313,[3240]), (317,[2868]),
   (323,[2458]), (331,[2079]), (337,[1871]), (347,[1614]), (349,[1573]), (353,[1497]), (359,[1398]),
   (361,[1369]), (367,[1289]), (373,[1221]), (379,[1161]), (383,[1125]), (389,[1076]), (391,[1061]),
   (397,[1020]), (401,[994]), (409,[949]), (419,[899]), (421,[890]), (433,[841]), (438,[823]),
   (439,[819]), (445,[799]), (451,[780]), (457,[763]), (461,[752]), (464,[744]), (468,[734]),
   (479,[709]), (487,[692]), (491,[684]), (494,[678]), (500,[667]), (503,[662]), (512,[647]),
   (522,[632]), (524,[629]), (531,[619]), (545,[601]), (547,[599]), (552,[593]), (557,[587]),
   (566,[577]), (572,[571]), (0,[])]

def rows3p269c0 : Rows :=
  [(271,[2589]), (277,[2149]), (281,[1937]), (283,[1848]), (289,[1629]), (293,[1513]), (307,[1226]),
   (311,[1167]), (313,[1140]), (317,[1090]), (323,[1025]), (331,[952]), (337,[906]), (347,[841]),
   (349,[830]), (354,[803]), (360,[774]), (361,[769]), (367,[743]), (373,[720]), (379,[699]),
   (383,[685]), (389,[667]), (391,[661]), (397,[645]), (402,[632]), (410,[613]), (419,[594]),
   (421,[590]), (431,[572]), (436,[563]), (440,[557]), (443,[552]), (450,[541]), (459,[529]),
   (463,[524]), (475,[509]), (480,[503]), (490,[493]), (0,[])]

def rows3p277c0 : Rows :=
  [(281,[1606]), (283,[1544]), (289,[1388]), (293,[1303]), (307,[1085]), (311,[1038]), (313,[1016]),
   (317,[976]), (323,[924]), (331,[864]), (337,[826]), (347,[772]), (349,[762]), (353,[744]),
   (359,[719]), (361,[711]), (368,[685]), (373,[668]), (380,[647]), (385,[633]), (390,[620]),
   (391,[618]), (398,[601]), (401,[594]), (409,[577]), (420,[557]), (423,[552]), (437,[530]),
   (439,[527]), (443,[521]), (452,[509]), (457,[503]), (465,[494]), (467,[491]), (0,[])]

def rows3p281c0 : Rows :=
  [(283,[1431]), (289,[1296]), (293,[1222]), (307,[1028]), (311,[986]), (313,[966]), (317,[930]),
   (323,[882]), (331,[828]), (338,[787]), (347,[743]), (349,[734]), (353,[717]), (359,[693]),
   (361,[686]), (368,[662]), (374,[643]), (379,[629]), (383,[618]), (390,[601]), (391,[599]),
   (401,[577]), (411,[557]), (420,[541]), (428,[529]), (432,[523]), (433,[521]), (442,[509]),
   (446,[504]), (450,[499]), (460,[487]), (467,[479]), (0,[])]

def rows3p289c0 : Rows :=
  [(293,[1092]), (307,[934]), (311,[899]), (313,[883]), (317,[852]), (323,[812]), (331,[766]),
   (337,[736]), (347,[692]), (349,[684]), (353,[670]), (359,[649]), (361,[643]), (369,[619]),
   (373,[608]), (379,[593]), (385,[578]), (389,[570]), (392,[563]), (398,[551]), (403,[542]),
   (410,[530]), (423,[510]), (431,[499]), (435,[493]), (437,[491]), (440,[487]), (447,[479]),
   (458,[467]), (462,[463]), (0,[])]

def rows3p293c0 : Rows :=
  [(307,[895]), (311,[862]), (313,[848]), (317,[820]), (323,[782]), (331,[739]), (337,[711]),
   (348,[667]), (349,[663]), (353,[649]), (359,[630]), (362,[621]), (367,[607]), (373,[591]),
   (381,[572]), (385,[563]), (391,[551]), (403,[529]), (415,[509]), (419,[503]), (422,[499]),
   (431,[487]), (437,[480]), (448,[467]), (452,[463]), (0,[])]

def rows3p313c0 : Rows :=
  [(318,[691]), (323,[669]), (332,[633]), (338,[613]), (350,[577]), (353,[569]), (360,[552]),
   (362,[547]), (370,[530]), (373,[524]), (381,[509]), (384,[503]), (390,[493]), (391,[492]),
   (399,[480]), (408,[467]), (411,[463]), (423,[449]), (432,[439]), (434,[437]), (0,[])]

def rows3p317c0 : Rows :=
  [(324,[647]), (331,[621]), (337,[601]), (347,[572]), (350,[564]), (355,[551]), (359,[542]),
   (365,[529]), (368,[523]), (375,[509]), (380,[500]), (384,[493]), (393,[479]), (402,[467]),
   (409,[457]), (421,[443]), (431,[433]), (0,[])]

def rows3p331c0 : Rows :=
  [(339,[551]), (348,[529]), (349,[527]), (357,[509]), (360,[503]), (362,[500]), (369,[487]),
   (373,[480]), (381,[467]), (384,[463]), (394,[449]), (399,[443]), (402,[439]), (409,[431]),
   (419,[421]), (0,[])]

def rows3p337c0 : Rows :=
  [(350,[510]), (353,[504]), (359,[492]), (362,[487]), (373,[468]), (380,[457]), (386,[449]),
   (390,[444]), (394,[439]), (399,[433]), (409,[421]), (0,[])]

def rows3p349c0 : Rows :=
  [(353,[479]), (360,[467]), (362,[464]), (371,[450]), (375,[444]), (380,[437]), (383,[433]),
   (393,[421]), (404,[409]), (0,[])]

def rows3p353c0 : Rows :=
  [(359,[461]), (362,[457]), (367,[449]), (374,[439]), (380,[431]), (388,[421]), (390,[419]),
   (399,[409]), (0,[])]

def rows3p359c0 : Rows :=
  [(364,[444]), (367,[440]), (373,[431]), (381,[421]), (383,[419]), (391,[409]), (399,[401]), (0,[])]

def table3 : Table :=
  [(3,[83,84,86,87,89,90,93,96,98,99,102,105,108,111,113,114,116,117,119],rows3p3c0),
   (5,[83,85,86,88,90,91,93,95,96,98,101,103,105,106,108,110,111],rows3p5c0),
   (7,[82,83,84,86,89,90,91,93,96,97,98,103,105],rows3p7c0),
   (11,[77,78,79,80,84,85,88,89,91,95],[rows3p11c0,rows3p11c1].flatten),
   (13,[74,75,77,78,83,85,86,87,88],rows3p13c0),
   (17,[73,74,77,80,83,85],rows3p17c0),
   (19,[72,73,74,76,78],rows3p19c0),
   (23,[70,71,72,74,76,78],rows3p23c0),
   (29,[69,74,75],rows3p29c0),
   (31,[69,72,73,74,75],rows3p31c0),
   (37,[68,69,70,73],rows3p37c0),
   (41,[68,70,72,73],rows3p41c0),
   (43,[67,70,71,72],rows3p43c0),
   (47,[67,69,71],rows3p47c0),
   (53,[67,69],rows3p53c0),
   (59,[67,70],rows3p59c0),
   (61,[68,69],rows3p61c0),
   (67,[66,67,69],rows3p67c0),
   (71,[68],[rows3p71c0,rows3p71c1,rows3p71c2].flatten),
   (73,[67,68],[rows3p73c0,rows3p73c1].flatten),
   (79,[66,67,68],[(225,[163]), (0,[])]),
   (83,[67],rows3p83c0),
   (89,[67],rows3p89c0),
   (97,[],rows3p97c0),
   (101,[],rows3p101c0),
   (103,[66,67],[(600,[239]), (0,[])]),
   (107,[66],rows3p107c0),
   (109,[66,67],[(833,[193]), (0,[])]),
   (113,[66,67],[(10135,[151]), (0,[])]),
   (127,[66],[(0,[])]),
   (131,[66],[rows3p131c0,rows3p131c1,rows3p131c2,rows3p131c3,rows3p131c4,rows3p131c5,rows3p131c6,rows3p131c7,rows3p131c8,rows3p131c9,rows3p131c10,rows3p131c11,rows3p131c12,rows3p131c13].flatten),
   (137,[],[rows3p137c0,rows3p137c1,rows3p137c2,rows3p137c3,rows3p137c4,rows3p137c5].flatten),
   (139,[65,66],[(0,[1570])]),
   (149,[65],rows3p149c0),
   (151,[66],[rows3p151c0,rows3p151c1,rows3p151c2].flatten),
   (157,[],[rows3p157c0,rows3p157c1,rows3p157c2].flatten),
   (163,[66],[rows3p163c0,rows3p163c1].flatten),
   (167,[],[rows3p167c0,rows3p167c1].flatten),
   (173,[],[rows3p173c0,rows3p173c1].flatten),
   (179,[66],[rows3p179c0,rows3p179c1].flatten),
   (181,[65,66],[(0,[438])]),
   (191,[65],[(0,[])]),
   (193,[65],[(0,[])]),
   (197,[],[rows3p197c0,rows3p197c1].flatten),
   (199,[],[rows3p199c0,rows3p199c1].flatten),
   (211,[65],[(0,[])]),
   (223,[65],[(0,[])]),
   (227,[65],[(0,[])]),
   (229,[65],[(0,[])]),
   (233,[],rows3p233c0),
   (239,[65],[(0,[])]),
   (241,[65],[(0,[])]),
   (251,[65],[(0,[])]),
   (257,[65],[(0,[])]),
   (263,[65],[(0,[])]),
   (269,[],rows3p269c0),
   (271,[65],[(0,[])]),
   (277,[],rows3p277c0),
   (281,[],rows3p281c0),
   (283,[65],[(0,[])]),
   (289,[],rows3p289c0),
   (293,[],rows3p293c0),
   (307,[65],[(0,[])]),
   (311,[65],[(0,[])]),
   (313,[],rows3p313c0),
   (317,[],rows3p317c0),
   (323,[65],[(0,[])]),
   (331,[],rows3p331c0),
   (337,[],rows3p337c0),
   (347,[65],[(0,[])]),
   (349,[],rows3p349c0),
   (353,[],rows3p353c0),
   (359,[],rows3p359c0),
   (361,[65],[(0,[])]),
   (367,[65],[(0,[])]),
   (373,[],[(383,[401]), (393,[391]), (0,[])]),
   (379,[65],[(0,[])]),
   (383,[],[(0,[])]),
   (389,[],[(0,[])]),
   (391,[],[(0,[])]),
   (397,[],[(0,[])]),
   (0,[],[(0,[])])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem checked3 : certify ⟨true,true,true⟩ table3 = true := by decide +kernel

lemma mass_large {p : ℕ} (hp : 3 ≤ p) (d : Bool) : 3 ≤ mass p d := by
  cases d
  · exact hp
  · exact (by decide : 3 ≤ 3*3).trans (Nat.mul_le_mul hp hp)

end A224Box

open A224Box

theorem OMA.solution : OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p q r e f g k hp hq hr hp3 hpq hqr _ he hf hg hrep hefg hk _ hs
  dsimp only
  intro h
  let d : Powers := ⟨e == 2, f == 2, g == 2⟩
  obtain ⟨ep,cp⟩ := simplifyFactor p e hp3 he hefg.1
  obtain ⟨fq,cq⟩ := simplifyFactor q f (by omega) hf hefg.2.1
  obtain ⟨gr,cr⟩ := simplifyFactor r g (by omega) hg hefg.2.2
  rw [cp,cq,cr,ep,fq,gr] at h
  let A := (p+1)*(q+1)*(r+1)
  have hD : 8*(p+1)*(q+1)*(r+1) = 8*A := by dsimp [A]; ring
  have hC : (p+1)*cnt p (e == 2)*((q+1)*cnt q (f == 2))*((r+1)*cnt r (g == 2)) =
      A*countAll d p q r := by dsimp [A,d,countAll]; ring
  rw [hD,hC] at h
  have heq := cancelEq A (countAll d p q r) (volume d p q r) k (by dsimp [A]; positivity) h
  have hn : 1 < volume d p q r := (by decide : 1 < 3*3*3).trans_le
    (Nat.mul_le_mul (Nat.mul_le_mul (mass_large hp3 _) (mass_large (by omega : 3 ≤ q) _))
      (mass_large (by omega : 3 ≤ r) _))
  have casesD : d = ⟨false,true,true⟩ ∨ d = ⟨true,false,true⟩ ∨ d = ⟨true,true,false⟩ ∨
      d = ⟨true,true,true⟩ := by
    rcases (by omega : e = 1 ∨ e = 2) with rfl | rfl <;>
      rcases (by omega : f = 1 ∨ f = 2) with rfl | rfl <;>
      rcases (by omega : g = 1 ∨ g = 2) with rfl | rfl <;> 
        first | exact (hrep (by decide)).elim | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
  rcases casesD with h | h | h | h
  · have hncheck := certify_false hp hq hr hp3 hpq hqr hk hs hn heq table0
    rw [h,checked0] at hncheck
    contradiction
  · have hncheck := certify_false hp hq hr hp3 hpq hqr hk hs hn heq table1
    rw [h,checked1] at hncheck
    contradiction
  · have hncheck := certify_false hp hq hr hp3 hpq hqr hk hs hn heq table2
    rw [h,checked2] at hncheck
    contradiction
  · have hncheck := certify_false hp hq hr hp3 hpq hqr hk hs hn heq table3
    rw [h,checked3] at hncheck
    contradiction
