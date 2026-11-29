import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H1_R2

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H1.R2.H1`

We prove the 37-pair transversal step for left gaps `l ≤ 3` in the blue-endpoint case
of `W(3, 15) ≤ 218`. For each allowed pair `(l, r)`, any 3-AP-free red set `F ∪ X` with
`F = {108 - l, 108, 120, 120 + r}` and `X ⊆ {0..216} \ [108 - l, 120 + r]` hitting every
15-AP in `{0..217}` missed by `F` corresponds to a 2-coloring of `{0..217}` with `c 217 = false`,
`F` red, and `{108 - l..120 + r} \ F` blue.

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315R1H2R1H1R2H1

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

private lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false

private lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb

private lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this

private def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true

private lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))

private lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)

private lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]

private lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)

private lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)

private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))

private def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

private lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))

private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)

private def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]

private lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private def rootR (l r : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 (108 - l))
    (Nat.lor (Nat.shiftLeft 1 108)
      (Nat.lor (Nat.shiftLeft 1 120) (Nat.shiftLeft 1 (120 + r))))

private def rootB (l r : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft 1 217)
    (Nat.lor (Nat.shiftLeft (low (l - 1)) (109 - l))
      (Nat.lor (Nat.shiftLeft (low 11) 109)
        (Nat.shiftLeft (low (r - 1)) 121)))

private lemma bit_shl_one {p x : Nat} (hx : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp hx
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega

private lemma bit_shl_low {k s x : Nat} (hx : Bit (Nat.shiftLeft (low k) s) x) : s ≤ x ∧ x < s + k := by
  obtain ⟨hle, hb⟩ := bit_up.mp hx
  have hlt := bit_low.mp hb
  omega

private lemma closed_to_case (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl3 : l ≤ 3) (hr15 : r ≤ 15)
    (hclosed : ClosedState 218 (rootR l r, rootB l r)) :
    let F : Finset Nat := {108 - l, 108, 120, 120 + r}
    ∀ X : Finset Nat, (∀ x ∈ X, x < 217 ∧ (x < 108 - l ∨ 120 + r < x)) →
      (∀ a d : Nat, 0 < d → a + 14 * d ≤ 217 →
        (∀ t : Fin 15, a + t.val * d ∉ F) → ∃ t : Fin 15, a + t.val * d ∈ X) →
      ∃ x ∈ F ∪ X, ∃ y ∈ F ∪ X, ∃ z ∈ F ∪ X, x < y ∧ x + z = 2 * y := by
  intro F X hX hhit
  by_contra hno
  let c : Nat → Bool := fun x => decide (x ∈ F ∪ X)
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have h0 : a + 0 * d ∈ F ∪ X := by
        simpa [c] using hap ⟨0, by decide⟩ (by decide)
      have h1 : a + 1 * d ∈ F ∪ X := by
        simpa [c] using hap ⟨1, by decide⟩ (by decide)
      have h2 : a + 2 * d ∈ F ∪ X := by
        simpa [c] using hap ⟨2, by decide⟩ (by decide)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
      exact hno ⟨a, h0, a + d, h1, a + 2 * d, h2, by omega, by omega⟩
    | false =>
      have hbd14 : a + 14 * d ≤ 217 := by
        change a + 14 * d < 218 at hbd
        omega
      have hmissF : ∀ t : Fin 15, a + t.val * d ∉ F := by
        intro t htF
        have hct : c (a + t.val * d) = false := hap t (by change t.val ≤ 14; omega)
        have hnot : a + t.val * d ∉ F ∪ X := by simpa [c] using hct
        exact hnot (Finset.mem_union_left X htF)
      obtain ⟨t, htX⟩ := hhit a d hd hbd14 hmissF
      have hct : c (a + t.val * d) = false := hap t (by change t.val ≤ 14; omega)
      have hnot : a + t.val * d ∉ F ∪ X := by simpa [c] using hct
      exact hnot (Finset.mem_union_right F htX)
  apply hclosed c hn
  · intro x hx hrx
    have hbit : Bit (rootR l r) x := by simpa [AtBit] using hrx
    dsimp only [rootR] at hbit
    have hxF : x ∈ F := by
      rcases bit_or.mp hbit with h1 | h2
      · rw [bit_shl_one h1]; simp [F]
      · rcases bit_or.mp h2 with h2 | h3
        · rw [bit_shl_one h2]; simp [F]
        · rcases bit_or.mp h3 with h3 | h4
          · rw [bit_shl_one h3]; simp [F]
          · rw [bit_shl_one h4]; simp [F]
    simpa [c] using Finset.mem_union_left X hxF
  · intro x hx hbx
    have hbit : Bit (rootB l r) x := by simpa [AtBit] using hbx
    dsimp only [rootB] at hbit
    have hnotFX : x ∉ F ∪ X := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hxF | hxX
      · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hxF
        rcases bit_or.mp hbit with h217 | hrest
        · have := bit_shl_one h217; omega
        · rcases bit_or.mp hrest with hL | hrest
          · have := bit_shl_low hL; omega
          · rcases bit_or.mp hrest with hM | hR
            · have := bit_shl_low hM; omega
            · have := bit_shl_low hR; omega
      · obtain ⟨hxlt, hxout⟩ := hX x hxX
        rcases bit_or.mp hbit with h217 | hrest
        · have := bit_shl_one h217; omega
        · rcases bit_or.mp hrest with hL | hrest
          · have := bit_shl_low hL; omega
          · rcases bit_or.mp hrest with hM | hR
            · have := bit_shl_low hM; omega
            · have := bit_shl_low hR; omega
    simpa [c] using hnotFX

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

set_option maxHeartbeats 64000000 in
private lemma closed_all (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl3 : l ≤ 3) (hr15 : r ≤ 15)
    (hallow : let u := min l r; let v := max l r;
      (v ≤ 11 ∧ (u ≤ 7 ∨ v ≤ 9)) ∨ (v = 13 ∧ 2 ≤ u ∧ u ≤ 5) ∨ (14 ≤ v ∧ u = 1)) :
    ClosedState 218 (rootR l r, rootB l r) := by
  rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 14 ∨ r = 15 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 90
   (br 138
    (chk 9 3 3 3 5 21 0x0284a50672866614aa12e519a69b488a6aa0cf426d19619f426e022e6565367b1d044d047b4bd92ad07120e8b23d8a50814ab928513404899f8fe6746cb13688c8ae4ad3f61a04aca431119e29b2b1169fc85861864dcfd2b46e5ea511b92ac4fa40422c3ecbd0e89ae51a14f26e7e51a370127f134ae3a12f9fa9295a3646b251d56aa44a5162da7d2b51fac9074065e5888b4bc97c951f08b548fe5bc1c8e96f3d4649b2b64211b5195e50a953d2c43165252ad7074746187d2927129d8a48c8d2957305057c9c8d5c98a0af93c864a9ec4656051a5f4d95a928f92b22d4546b1408f82cad1ab91ff190b94695f0147408726d194194e6962a3a1751d509733d9aa7c2ac5d888696487f4f84bcfd6226d2f4d4a093721067904692ea7c4855993936b19e81c4f72b11b0ba40a8c9b95a7c1fd5e4da36b13e8113b6ca69264cac2c6561a66aa0d841f67b110cf9593eb94681bc871c47b2eb248d27d5a951072973f4952b4bd16284839465865ec520e95ae445a269a256c310749d2b4f92b1115213e41aa47f61a94b13e883961a5a5ec525e449170110e4a95eb946861c063a1468d4bc4f94146ae45068aaca5ec9116b74755b1708b2949f26e7e0a127e430746d051425d4669a415412944588da4ea53f92746d364fd2ec320a949074169a8c9369f3e9050ce9f93e57cd44f90128545208d23e9fd190d29b9e8c956850e564ae2289ae5010d240cf49b2b63ab3 (by decide +kernel))
    (br 142
     (br 139
      (chk 6 4 2 3 5 15 0x05196e28d56a095e2de7e284852254a1c485598a340d332cd330104497268cfe03132b45454a4e541819661674107b52c0da28995b251732b1fe0d1a5a3f394d5432c606939039995f19 (by decide +kernel))
      (br 104
       (chk 8 4 3 2 5 16 0x00971c47b4f94e234a7224a9559372b46425e91a4e8122c46a962ac9b2868b97cfc206ab1b16e55866aac9f21ca34091b89388409f4a315251976ea529271523892714e91cbd035124e3ad064b0107d97a76a0856712719395b28693db656257759b89fdd63ea6a7a2dd435949fa3693d454192c144495222cea5093a20c8b468ba22d4626d014645ed3646a028c9ec8c952439749c93a45a8d4a1395064a495373f47ca314b4e5414067e8f9128b5bc0ca5845aac3fa3e56ade7e11a45aac2853d2ae7e9bade3713 (by decide +kernel))
       (chk 9 4 3 3 5 18 0x12b0999aa529987527c99294cd50e570326b37052a248d81a0a0a6c860b2714bcbaa481a3535958a9565353fc9ac0c4f847aa47b27d274d60649ca34d4a988caeaab91421373f599354e4b71329b50c4696ea1a2427d1ab98189f0991d8fa53962a19370341440cb34c986021d0d96994089b9aca38894e5591a8911a55ae6573d13faa8999e93624ea1a6a8122c4c91a2354a1167e91d3c28d324696e204e28916e6182d9651a13a8dd6c8748c23cb765cfd333d0852653d46cda4e9169fa6e0613544936f72865b94a5c95650d9e8b27c27e9999cf64233c41a64b72942068f1173f678995295597d3c408813e8c33891a5290a891961c53252a6d5226b6b133414dd3f0c32ad02143274ccf4529864ca6d670113d9f8226033f5b8405867f59816e50a5f555b67f731732b54c4c49e7a4d8b70afbdd4348eba9b49e0649ca193691c0d1302ccfe5f27e7e9993693c46562962e67a539376f4e5412969f9664bd3d26cb3a8c0426c9bb2f2b38a7b119a91f48d270b37bcfd1b0cba8a6529ed233d23a0c0cb1103445869b236888b14472f2b0da9fcbc5ca231354c942e5278889b1729f23eb7818aac44ff48e428984ba4a99116b922552093d0ca94cb2d66ad14b5c851d2d522675122caf8896627cb32948148c0baa34f69e2dca58fa2c5292e91847cbea6a475d2b68a47d4b19f239ebdc27c5654ac6060bea33dd334bc32ef7a996fa2a7619699bde969ba7a97da499a067bc8e6a514b32be2719 (by decide +kernel))
      )
     )
     (br 130
      (br 104
       (chk 8 4 2 2 4 17 0x03e8fe91d0d3525e4b8eb2720622e7e93895a8e46534a38da34494a21fc85409423a8852540b6a6bdcf641d1651b142066a4a9167f0e63a90a20c81254ff271c4ba20e91b1459a7e3f9169b0a31fc971ceb24d90191c9cfa1031b41cff12b26dee39a372325d1a9f24a1ec8dc959a24b514d45d081598da8d8ba4491e7b1354ad9a3ea7cfe2da978d285535354a41a4668f77b36c953628c9726c6f29c668fe9594d3e94e9f4be4e16d8da3e80cd51aa509fa6a91a348f12b46a94b33393f224449c4584369c67ea6a351625295a468d08d388f63aa6d2e1c48923645a3546102cd27e0d51259cf490d344f92b2524a469131f93aac9f9424493d1768246d1f1fca3137032268394a8b4684963693c8d074fc9f94a8b4f53eb7 (by decide +kernel))
       (br 144
        (chk 7 3 2 2 5 14 0x0294b130c83a3e52a6cb70e2559369524e9f885284a50a12b93f872048966861acc9f4e92a41c81266bb010cd508694e9395294d52d473e90319a4ea823d92b3f0fa50d341f5924cacc8fa3693a5e069b6a4e4f9f461b0956a54d96d504b727e4f92a658b295f3fa5a83278396d27e7bd0d472827ba8f2795c94679560eacf2ad1612ec312eab29423d2325cfa5293b4ad3a9f2564e223252266ab9 (by decide +kernel))
        (chk 9 4 3 3 5 18 0x022691d1491972f71237b90757d2c8f8cf264ab57c9c3d857b1527559373f09ea6caf9f88d0cf3567c6c9ca6a92a4e1c59e27e8b17d25558c0c95629d01dab2b6cfd8a33d1b9e8444bb3d2948d1c57214a9b99e25ccf12dbc9192320d3c4fd8a508511b6da0bb6f145733d26e4a4fd5b26cae852d2d3fa7a7a4dc8e0204ba35724f51f48d4219e3b4acd48d88b47d1111f2553daca227b9f929092bdcf73f918b6cfd3983b1446c8b3e81d693591f542578e24aa6c27f1baca4a097b4c7e6a536222e54b2795a7ca08a19e93d929290cd2947d30e9f25a493f47d294945b5459f87ba5cac9183ecf5114a5256494a44d867fa1829a029f29e4056d4953d1ecab27a9f5067ea2c7ca5cac1fe7a1a4991733d928a525438a7cab264c30fe4ad66571b9a81ee72a2ae4408af25c7f83c944c9864b93e559033d253410b94f63e14f408fe5392cd44a8594d4a5b6935254a11eea3a865f9280fa8127d9e559334112ec32867b2b9384acfa5293226543251639fa3701059648da52d2446cfa954dacc2563648c2866b1b123afcfd279e91127451e3691cd49ba23275c93da193f1376194e27aa6cfd354fc6c4fc9d4fc8d8a5b5294d4a116624e7d50cb70fa8567cf446825e568d1c51618c8d1c53e52ae426e7e4483ea7e7a94b163e14d4e9336f1724ccf44eedeafcacaea3e9194b4f29e9f94e5063f4315f20c649024c93eb3a788fb3ea61f4a125c9da6a862d31b4ec2fcae7e4e54b272da1239592347ca67b0fa8322d3e44586c5076142459567a52adc7ba364ac7b9f82859b852be7d27646056cfac99fd849959831ded2e1f49d52a6e4b03 (by decide +kernel))
       )
      )
      (br 154
       (chk 8 3 3 2 5 17 0x027b1b1492663f03091a969fbee2e81a3e48d9a0cd3da471b9eb148b9369e93d2e4d14fe3f2125666895a04992548fa823da9e9fcf44a853d033f629a417b50d4262a833d4ad036d03da6d2b4a85154d4153d2b4089b53d414ad32cd19a618ba95a94b981c942363e97a4e274b9918344c9b68d12dd2f26d4aa0a753d2e64b010da2e67a4e87b2241467b2c95244d14b9a680ab6d3dd021a48152a7445eda9da9e7dd352f1f697cf64b1912a0a7bdcbb4d2541ed2bb090226d2b38b34a502a64f21a699ab992895c956126c29e4dc959a46cfd8a0b2e152aaae055104f99e9536a9b6109f1752a4ad1ab99e899d7440b16322073d3dca32a51311 (by decide +kernel))
       (br 146
        (br 136
         (chk 8 3 2 2 4 18 0x1632b46194a5bc5c28d9e5694a4cacc26d193e95a2e9729f0cd13252972b31564fc5cb19fa6629f3f136528b91c4997ba7a58d760614acd132f718d3eac64e6d132559624f8e2528186974da2c569564cacca5a184fab4a55b9652944cd3e2956695d34132cd4f89959ab64f2107bac70345e325b83dddc9f05d3e87b4ae9ac329a4cb34e22069f2ad2b62a045c8e230d3327cb128c9da7e91bdcfa1541626191647c194ea0a568b9f4c527e14e99a7e7d506c7452943dcba41d4129d434ee4295ae69a0b328cae4fc85133dd5aa9192336ca348b115e992cc7b204569c4b29569b0e32ba18991735d5489f334c9628ab3249f0dacd1f64e95 (by decide +kernel))
         (chk 9 5 3 2 5 19 0x014b0345ca933480a0e0fb0759883a767d548588fe7d46d21819078ba5e16d45d1b549f54a40d394854709392f0744d662549948d4381a5ecd294a9b2b244bc9dbdc7b688a92bc9b316568b812e5d296daa94f49b31441ade7e2b44e99a19ad14f6da56adc9f8b18fd0c9b27641eaaa4a86a295a2049f5967b1913e48d469e89f66b16060b15494b3f52457a5652d5b1725f192c71b4f5f62bc7bcac57c5cd12931f4be27291a22acba12e5d33483cf41a5174a8fa80a740d4812eaa5921369d2a517152146a927cba7d58880cf49d4c8b93a8bc8b70fa9f9ed2781b24b0a655b410e6344c94e8a57b86f27cb7151548c3628a35ba044f83919c812a506598f62a2a905d54b0c7b3e82e99d422a572a5127242bda6ca559825c8f3ec84a329552c909f20419d7b4d91e4f8c351aa4fab183826e5e9da94b10a1bde8a1867d588692427d116a152c0e3249d3f02158a9e9bdb41ee761a3699b8d19fa963613a458812cc8322d5f4b1173f145a599a27592286a1242a75291b29d625be7f038b89496223253a5699936a590a369f18a15ea52c63252d2724f47958c956c5df74d (by decide +kernel))
        )
        (br 140
         (chk 4 4 0 2 3 6 0x08128a57c8d0704dcbe814f94711 (by decide +kernel))
         (chk 7 3 3 2 5 16 0x0954ac27e3f0344c48e069fc1c94851a7c8d9564091264a56571111740d9252962226a0b24b19e844edad1095176ea0c2c956d244ad5552502c512b6286795a59a471f818b34ac93a87234860e484d12352b89cf652295272cc5849b6493f21121235933d8088d2268f93ead3145692913e589332b818b990840e8695a645953e690a34cc9f46caf25c7f186568d4a8c54088159cf622cd (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 98
    (br 130
     (br 104
      (br 85
       (chk 6 3 2 2 4 12 0x047c6c4fd234b62695b1c9fa362ea2ca30175171f44e7e1b4a391a5a9523e6689f8e31f7c851a36cd91895c6c38c4cf68d22629d1312b9f9a696c7d161063b91e6951a9444d2334a3e22d4a89 (by decide +kernel))
       (br 83
        (chk 5 2 2 2 3 7 0x01551b22c8d2545ba44968f74dd1b49e4a4b436c947b48e9aa5 (by decide +kernel))
        (chk 6 4 2 2 4 10 0x022ca3256948a4cb52992c6c4a5171311b3f87f47d3e1fc6b20d4a1028f912914d86522683a35592447912d4492292a954614b3f27f1f44c4dc8fa354a44c6d16b7 (by decide +kernel))
       )
      )
      (br 129
       (br 143
        (chk 6 3 1 0 4 8 0x04dd3f24652a9c9fa9e2349d0e3232954f3509d53a46246a75bcf41f48b4f9434dd3d48d4e1365109db0a929ebe56f25 (by decide +kernel))
        (chk 6 3 3 3 4 9 0x0d327c8b4fc4dcfe4f8c35c8d31ed4f1b14f4f54f2324e4da6ea7a220f6a54452353816e4661cfc524fa4ea95721424e93b91cfcf92956f25 (by decide +kernel))
       )
       (chk 9 4 3 3 5 18 0x004696d5e359363da942d2456976d033aac8f1eeef2d52896aacaf2367e1273f115bca729ba949fa2a97b26ba8b11145a4637a5a5e52f4dd4a64c940f6c98a91a22caf2347f26e671927b52a9d41276919164e8368c6081b694d3d4dcb99f94a4d9128b0f749c8d3f9168d93aa78f8b7c6c9b57d2f53c40493579722ac9136cfc4fd278fa364da949ea365189b24ec627f01a7c8e4a091e15964d8f652abc9693f294b914a3e9565cc5537aea2c2bcab22d1283d043ea6e1233e94a5092681579572513a28d7222c9d528fec3115478e248e4a06d3d9fc735083ea048d29516a795a7c294fa55846a4ea6b4caf2954e518a528c7d225862bd3f12f4e55741055cfd1693b0c13b2b9393d57916a78988d2944f906077b1a94c9ae92f50c4fd519a96d94a7b4f5581067f5293a4f9133f5ba2c1ec9d27e4e5794645a9c5b94e55d063e4a53d27289a9e93a9e463f4b79265794e29ece9d11355a9a1029d5b847d5653a74d38115e5194e50db4699161029d57946619f43d9fa958773ea8e499a61163cd75ee1024f984773f55e0ee7ece49b5189da72fd9385594e45d849f0fa4acee792053aa592be483a469fa2a11b2b4951611a4a9257b89549c1c49a9f232229187d92cad5e32c6b20c4a9ec88a2c8d5387b25a97a228b07b83a469d8409ec9f95c9496a4a97c4c8a91544535458a322cfd92ae41951615f23c9395a2cce3da9d4a48d151160f69fcad134be2a91a544565648e4a938a6cac7b5385b89a942952748d3f1c47b95a3556c7 (by decide +kernel))
      )
     )
     (br 100
      (chk 9 4 2 3 5 20 0x022b1b41d2324aa29741fd865391e4584c4d27f23d4aa32825194f1315651916f711623d0748cd61f4188bac322d0e88892906af2ac87116c3898c322def3f20288897c55113693b351519595e46aea8f899a9c892b42e91a56a8ca2abe7a0fb3d7b81574f37a2ca70a529cf32b1a7232bd2712595a662b4a92364ea314ba79462964b2f0a1ccc5d45a7a469259788b11aa7495471f8aa62224938a0c7d2b4fe7b1112b57a7e2832f45c545395aa0a4e9fcc43f5524e9275a5399e8a58f2478faaf0388fa33459573f49d5b258989b28d334c4348fa3ca6226c7f24d5252d274cd5a275460f2af26c871fca352c960ef90b72acad2962a1229d22c45a942945f45ab64a968d31560e2f95494e5293f56a2c96a6b1b0ab29c8d224a569880cfc369f34f45a0f4b43845aa4408f922492c551695889204f94c5a6ab1162628b1154c516ad23c9e22cfb33a4ea7052c95151f48d4592644a5a23e8b2eabe5e0fba48879290680a948911b312725691229b2b5053347d2f8a856a92a55b527215459289d2b662f912242819cac860ba7723c8720d4a918fd7c894a2d1b328228ff2d23e0e0a28724c8f1fd5aa951849d2bb6ce4938459525d48d5a83c944795e4c5172d89c5c5186a0fb2d529f28a86f1f4da28d1b4ac959f28892d3ed25899bc446562224ea2b3d7ca2c12b7cc953a4488b96c5d5611b59dfe8aa4a4f6232b23e95838a362a1173d496264ebe47c9460da7c8fe7128e571753a542372b47d4645c4e44e54ef74e94f46c7e6a2b4a708da0f8b48c7b3fa8c539469547e4b03 (by decide +kernel))
      (br 136
       (br 84
        (chk 7 2 3 3 4 15 0x02ab3f295233e4ad41c20d3e55c7c7c90e3f5254b4ad15a44b4c7ea0c449067d4f8419f27d23699a3e7da56fd4d413e7d2266e1f717419174aeb32d14d20d2d4f8fe8fc954a112c31fa96a7c8f47d56a32365443f836a0e7e2669bbe5351073f4f89d9366d22d4a27e4d9b52355d3445ab64a14b252ad534d65af71f207b9f4d32d224fd52a5445d3f96841e332d9288cc5d2b24b2d5588b4fc51a258713 (by decide +kernel))
        (chk 9 4 3 2 5 18 0x09fa2c4b6e222cab5c8e292a8c99a6e5c94a2064acd20e22c43bee7e4dcaf11246ae471958b99290227f334652b27f1349556044cb48b370dab912d4a51651c4c489725590325528a5091a96263d9472b53b1c3e95a34d1b4b5370a796d84da5355b2c629b61accb5150a7a569f8a8a2d8537048a347d968897ee16ea5951859096a7e0e558da52db59a9289327eab04de5a92a8aa5639259fa2e2614a8cbf51519b2540c5c4088b24491a9cad2de7a27c4dc949ea5692ae4ad08192a8a41a959a272999069ba473d1fa4491a41d239e964a549547032264f44294645bf5560ab89bf4f7578fa585371f645895bed414cd9a29cfa2ae8b3d07d4cd3f157459ec551a1547d1c55a1f64a2243ec89b0d1555454b0a8a56c954af9042a7e2e7c919baa4a2db2b2db1f022a94a7a6c651a25253d3495d6e5a4dc52c944f94a0a59bd36328d4b5ee3e4912e4a509b4ad373edf23d8b74891f2452b4dd4b611725854b256688d53c7d92b9984fcaeb68913e31d565c95f3f1332ae51abf1f4ad3f152768fa669f86944be67b3518e8d92216d467b92b47c7d27a498fa1a65b250fe49bec449269588951c5c8b8937da4a71578f73e52b2351b538fd2353522e929f61f4fb468fb4947d498690c28d1bc91225162247d41abc9b15e4891aa75289f1ec8da1c9a92d19b35348f91b5253a86d2469593f3d2e8894692528c478ee5b21d4a612268fa4604ccd33d7ba14af7c896abd338b8af4f52d4ce566f0da5291aa70a7becf70fd7ca823da2a46c7cee23e7b91af99ea363e6262b29ec54f913dbc8e33f9592d44a2d5695 (by decide +kernel))
       )
       (br 124
        (br 154
         (chk 5 2 2 2 5 8 0x08b11a4e9372754a2752a51a9ca914656d4d95a5e15d97a353f8f8b084492b61b69a44ad667b15 (by decide +kernel))
         (br 138
          (br 82
           (chk 7 2 3 2 5 17 0x012948d4349d334ec4cebb61a59372504faf34b7ecac57a571f0bda8a2537f5a69e9d9375d92a572f1494a5272bee63f65692c4c4da3e89895d85254a6da23e650ba4fcac97a6c897ea8ca492bb08516c2af2ea344bd163f95e07d1764a2f94e89a2caf28cf244d12ad (by decide +kernel))
           (chk 7 3 3 3 4 14 0x12548d1f09b48e4a8fcbc2b32f21cba3e91aad24a8fa5693a9c929128fabc27a6f3ec7d20cba1f51a53a543e82ea54308fa891f68fa355e2351f4bc8345a8c4ad4344d1f565fa08a6d9e86d4f4792568928e9a124712148985a9ed151a56aac439125392554a261124b1749f51b0c38942459462668711aa38f8af28c44a2e26b7 (by decide +kernel))
          )
          (chk 9 3 2 3 5 17 0x0141254de94cf440893569421749d3dc8728d522bd273e81bdee9b24c9528c2d8f269ada0fa691e4814e942af07d3cab54a50547294a323d3d61899a46692b4a10f21265b1bd3a5094b4b13a52a8d6f251562bca79582f5f4a597856ad74b50d374bd3b13d4588b55953410aba4f2f4fc8b55b4424f2f3dd565295ea728eaba4e1ee93d7d3f9eb0e62272ab2dca329656a6e97a4f3d948a708b6195e519a23e8fd276561e52724ca356906a527e9394614a9d959274fc93a7f6d5167a2952323cf724d5aab15e13a8b9f93d51e4eb792c4c4f8a794a728988b15b2940c4fd2965898ccc4695a4f93a8b0f24090646a9e0689ade7a4e5274fca3252519170327293a7e81906539272b53f89a949ea26b7928f71ee8b15e45cfd571f0d14092ba494622c45abd2b14d3c93938aae624fc69a672b15697827f6b4593f55db63ea59375b4b6a934d95ce5fa1f653a547b22c1428134efb2f28c4f92a3b9061ecd35b4833f43c9029d578a7bf5271f4872754e0faa91847927546a514b4591e4f94e23ca151b0c1fa8b20e9651845d2c3ca8d3a50adc4e88fa5ed12594d127a5a5e9da7aacb38fda28a2a9e4fbf4af5b69651c9f9394549e9b2b22625f3f49e623e86d1fc8709e3da565390e7952ab64b17 (by decide +kernel))
         )
        )
        (br 154
         (chk 9 3 3 3 5 19 0x14947d314ac7dcf4cd13ec3152aaa3e95cb45192a52d3f4bc9fa4645b3429ea5d256129f2fada725268ea57d8ab8f855a6e5353fb692329e93d354ba4bec52a467f92b2b23ecd9485853f4d48d3f928adc6d3f98c5c26d2b4dd1f5193166895dad1f9e87b99a8109b7b946a6a5666a94930a528d36b730c48cb74fd3e61cf64b03087156f72b2b6cfd3a15e4d956f728c9ccb54a34531468a32bc558ab26d4657c8d3122e5e2b3234bc2be469510e978ab3d8a352e4698a344bcda5785594e57cbc68a8d3a4a82ecbc7f2bc68a8c9546a962f0113a819ee92aba2035d13e688af29d1aa313a2755e8dcbca49fea1bde464bc2be5e9dc045291a579f658c52972d329dfe3fcfb2be774b0d15bdff1b1177f94e2969f0325e81a36a18a52c6c357436e55fe2ae9ef7a695314aa33dcc326ebe90e3dc7b946a52269a91a368a1123ed0152a8c28f4f52cbc52bdd45968b914f489035b95657973239e87ba34a6894dd6ba9ed2c3dd3d68c6ca693a5354753e9629aa57b8a72e67b0398c644b692234a58087fd34858ca6213e52d352dac827c894acbb4d15613169a24418d638bed3e53a0213efb1c51f45a3546124508d2389124d94995a34814a8a331c8ca6253a948115e58c99cfcafa68a596c065e26669a7d3f11a15e9fa353e61bee7b15 (by decide +kernel))
         (br 160
          (chk 7 3 2 2 4 14 0x01e4910fd4b556952a44aa5b072563460e48d079e99a7e857697492dd138aa04236ff41e7a08948c95335f68f89598c5c5696e45a631322e0a38ba7e45adda26392b0796931048a8c511ee4683cb6022144495a96bec9f9730722c7d94e45aac3ecf256a0e5b841d3d314050747d46107579165d4a91f97c5e2a8d (by decide +kernel))
          (br 70
           (chk 7 3 2 2 5 13 0x0292a785f22d466692f8c86d31dfe5153b1360e13f1a9a6032d0c722e5e958f226771809463ed67a4c550322e8995e558147495b62e292a589bed1f22629e99c5d3fb6c1c15b4d3fd4a32e0f19968913352b2461acc77fc6422d4e22d6e618f7031f71316e61c1e7a3ed314ac989071f71720e53a472b2ca8d2f1f683a571320e12507baa562b29 (by decide +kernel))
           (br 64
            (chk 8 4 2 2 5 14 0x0ab334b70ab7ec7c2ae373d13e5095e464a155845e56ab668d31e52a7b24a46453c0caf9ec8d1324a4962e1ecfa3888ba27254f56e1bd1354c1c97a265092a116a929c7d0fd928fb2f077228fa83a553e2ac97a7ea927d136196f150579265225ea5a56acc5c0ef174ac97a571fa4ca44389398f4d2be5f1944dfa22e95a067d95f4b41c4892383a3627e06cd27e63a0f2f44c9190e4f89b2071b45c46e02ab202af6693320ec749caf978d10f64191e4fc0d3f4adef4d92831caf4fd2faec944a89521d2fb8bf424e99a7e4727c874bc9b7ed6424a4f22c87979493cd362aa5 (by decide +kernel))
            (br 82
             (br 138
              (chk 7 4 2 2 5 14 0x0a31f64d171519a411546c30ce7ea3eb8cbc51887244893d891224176ba224a7a69a65ec71124892b26c199375d978892444a4b641915469f061d34d222d2530c9f3e8fe449060af479264d946080d34ba69459dc195163792b4d9f4899786b0b67d23d2920c898991722c559124da3f2f43aa427df61f4ba0c75165e7727c9b7e8fd494a71423cb124ad4e489ec4962e9f93695cbc53a7e5295 (by decide +kernel))
              (chk 9 4 2 3 5 16 0x012f47d3715fb6a03778ba2651d2f49d1314e56b1e62fd1a257952918a97d828ca9b092a49247390f69795e4fab62e8f827c9d8b85bb44c3269535b11747d2b5793e3da543da5e1ee8b23d87138386d524a92544aa7e51ab71f22e56c4d3146dfb2d04d4ae5a14f4dd2b225fb3926e112a34bccda494e2eeadd2ccd5255995a6230d2f2bc4d83cb62e146c329d2b4cc8b85199a97a7e925489f1fda21575380cb6361b49bd74a32a43fca7a5a5e28e6f1706924602d114f46d37b792746e5f490ffa5cac95bdc31cc322ca73c91722e1ad494588f1f54e44b1e5e46d394ac3487f8fe213c912489154625a3ea4e8da8d2f4ad52fd8cd344aa0612a9f53ca795a5a535390a58ce77a4bf4ad24e7e93e5395f2f0bb986a6a5f497ecad318b83d95695d24ff12b7ec6c12a8b29dfb038f92f0a3a5a5ea7d34ad14b5198eff08b3c86995f1726e53b1e5e20d4621c45d468354bf63206396d8ba8d3f4beb62a52b2d838a9a469c87b48d5b2d4ae272919a4acf74fe0e0368fb8983b1c98818d2d2f3354f4c4d3170835199a545313c969464a348866e254303ae90712f1ecc336a441b48329dee518830daab669a43699a516893f27e8b946691164ad233584d9bc7f22dee26d0e5748f16c9f1fd47070de4191651c0d524bd033369213b2b1223c9462b74b4de9e4de57172925481ccad175192bb4c642b49ba96a31e4958b92b26ca92567e3347b8fc0c8b9478cbec4c4b3a5645344a9255461bd2326c9528d9b072567d8b1ab669a7efd8b8fb1a3455452b83cbc83a3695c4e5325 (by decide +kernel))
             )
             (chk 6 3 2 2 5 11 0x0334dc459ac1446d54a1c549162460e3ea8ccd1fa950a299b491f7254c62e48d318ca26ab12d0fdac9b552c315a334ad819a2b7 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
    (br 86
     (br 138
      (br 91
       (chk 6 3 2 2 4 15 0x028292d2d17130c94453b45822511648ba8b2e6824453e444b952a3b211214f90e4c63a10f4946c5c42a2e8dac42228b64acc2e91a89a4a2968fabd234cd96f9 (by decide +kernel))
       (chk 9 4 3 3 5 21 0x1210de97be4255114bd1d9593d4951f908908f32b48c9ea431f4bdf29f1252145d9091112547d273fc853e7cac492a828e943116fd12b2712b11474ea1337fa2ca705b9891648a2643d051d4451a22c91235f20defd48c98c9d1d13d658358de592f8e2539414aa34224929d53b9090e4a91a2367b1114e4452392a5ef94f819c848729c6d112950894647d496423694e4a9227b06216c894a94e8d44c2bcc24494f2f14e8992198c742868706d214bd164488b48be54a12e539ec495f24aa564969aa496d254cb122ab9fc9c3ed4d428198b6614a94e3eb4c3e94e45c95524b68d21c4adf6538fa69a431958b1c58a5e4bc22cf697a5496a2297cfd4112b588e35d639652c52f5742ad064228b41549592b211655b6caca0c4c504a3acc7c26e5aa57c8a31164b6669fbe424e9f851175165195ef90fe5195f17ac95290c7c95a2e5798e3d87b30c1c959f2153593f48da0c4e922553f2c521090d3712a096254a5f4508758a5e428909ed16214a488b279e5f225c794aa964a1e4851b4516da9517163a367a0877f91a8b2669d8f68388d2ef3b50c3a91b41ae88b4f4879fa4e41d3f97b1c2ef297dcac59d5949ca9a0a5f170acbfd4749d2fb2a2f2198b2415dacd24894f51b1f21f25d8fa268b24294941a2c9447e83174c5928e8c70fe26a3e8b1f517127a491210e48c958ef94754a1079f8244a12cc9492c5c96a564e3c9fca324e9726c3ec651b588b14facc1469392a90a7e2214b4bd17172629e92f4f6828892a9f4692f29697aac43a5ec7043a5efd257194592e9f116a303c9ec498669fac91a95098c749547d2f69a33215289712e8d2448f21c8c8aa8da7c7d89724da646a5562b9 (by decide +kernel))
      )
      (br 142
       (br 82
        (chk 8 3 3 3 5 18 0x12522c28dfa46ae4b4a4e9593b4ac3dd3f36c962298891a5e6d1fa46cac3dd4e575234acdb197f8368248c2f717452d373f9fa979b6ba8b28c16da59fe7e5195697c9626c714b516324fe62115464653169a3613222946948699573f4a416e63a1d168d95669d44db250d35a4db197ec5c4f877458454c5461ef3b1ad434c54b1ee988f27b2768ba1ca36386d31ca322d9a13f9294e8b47c9b5bc0c898614c585081a573f2bd1fa19ee49d764a0afd760693a365195f258b9122b725224929168b9127f095a2d1736c652763acc266268ba6644d33aa88b2ba819378b8a19153753a673129622e7f4bd131aca37e94e99c952763be45b5727f81a65f5b98f1729cb9988b789c843f83f96f254ad2766a428f92e22c2e67e9ba66a2cbc95c851b335fe19b0325df211a5bcfc4c67eff46e2623546d1 (by decide +kernel))
        (br 146
         (chk 8 2 3 3 5 16 0x03f41ed27116b925ccb81a7c26243b2c4face0619703103639a28bcc47ea7a89accde196b32bd26136599263dd530391a6431c63bdcb33353d4f827f0331dee31d9b5d4c89954c44264da1e49b22c21c6d9f9d60640d668885595f3f46e26b704e8dad3918751f44fe7ab49b4b38882d33d4a4db035ba260ee938b85c91f0308f3fb1c972dc21c9924ca73692e478cb24c8cbdca325d6625c9923d8e650ea5bc5ebab103d94e7ba66c74f49b24c54936cb4c9174fd235589b31ca98884da9649a2e7f5889eb1e4e27a89a2c266060ca9945b2d272bd6ef9 (by decide +kernel))
         (chk 8 5 2 2 5 16 0x0ab3e431d435ad328b9a25c8a19728d26c9f32dfe1275150e0626644a2d1b40d6f312668b9a31923e6884990e2fcc481acd113e45650e95a5e7fb2c445373c90ec71419f95e63c4d321fe26606cb2564adfe88a6ec726ed12228c8f2379fe44556b90f965a421fca963838d754155c4c1270398912548b940e4248626b73a889a32c7222b30993f96ef958d54196751419f916ba40d139091f44d525b838cfd0331d66485622cc819ff2b1ff1368899222bc9544acaa5b966594845b966d19e86516ea90ff91b45172cc63a2e59ac6334520655445e14da548b790a2622cc740e2e8c9171969f196b77c82cb1c17d8e9f2dca93e51a4ad652272114ef9282b345c819668bc656285 (by decide +kernel))
        )
       )
       (br 126
        (chk 8 3 2 3 5 19 0x08cb2c98adca931c6393f2553e5bc44a09a253863c9d3f92892b1e2e4f62219aacc5c8fc453e0cb89c9413f65c4e4b650d1928ca449156ef922e0fa9fc952b2825052d3fd17136386d45c8907f2268b92be56e22f2524a89a37412552959893a56c728a4acf4b388a644a84667b034453e053cb557134dd2946427b3f4668b113e58e504892a48b45cf95b89ecfd728d054c4eaa4ce8a22ea0c4d2f1f28b9d65a516524a67a23e99cf50a0f70329294acd410aea0aa52f099a7c5c13f1cd41cac4d3d3e8f297946f992b249484f8639a699ca52795d241a6979b42cd9a639466995e452969b9f695a7e521e49bcbca3324b77cc94b98ba62166c94a495253312e42ca3353f4925653258d8c95242ceca52d3f325f3252247d9133189899913969f36188896a8a4507912536a9253cbca363ca632a5 (by decide +kernel))
        (br 146
         (br 124
          (chk 8 3 3 2 5 18 0x02ac8b1173da2608789a2ea5459fc9f823d07a5a427b25aa329d4a1623c9ed322067b4cca74f82aa5b1144d3f29557272a40726f28c9321c639471740d1354913a18b0acb212ad2f44d3f52d1f4b64e0f653d0ca917db0a5b274f4a49369ee54fa13b310166434d174fa389541bcb21650e388872aa56da1d4851f4a3162a591f13d2f1bd365252d939e54ac9156b6889a2ea53f9471263f94ab3938994db441e54e9f93f40d114c84bc0d9249849bdc8b4ccaf87f4dc8b7ba7e4bc444fc8b649114c93e91c0c3dd3fafa0eaf4d8852543e9d44584b914313e9221f4913fa64b6a4c9f54b2c1e4d183a2e0b148db531153506431f1264f9162c6da98cfe0614fa59a30740e664f44d956c99381fd974b2ac558ff278987912217cf2cb5791349d4ab7 (by decide +kernel))
          (br 136
           (chk 9 4 3 3 5 17 0x013f3db34a69f54519a519144d922498972cc7b3286525c732283ca7c32accfab10c725ca3b39037b87f2de267504d87934cfe4bac60629e3f91f274fd8e1649b0fa992956631d170971e5624cb349fa4e5cbdd3e96834e7f8110a22d452d2667a1f452b344f513a9b1c3364e9e9a699a7f2b18e26e55cfd9a69c5f326d15e5b9a60a566a7a7b0a54d86d25cfe47ac46693f58ade061d49f91eb1091d0c48b4c8a992ac246f74fcf6184b121c44d16698f6912648aa5638452953d0933dc975894a034e3430cd52a6c53ca5639265595f191032ae7eb7598a345c52a7e5cbdc5b936cd4f53f5d069a5ca326c7baf8589fc8f24cda19664926559733f41d1624e7b41d3f11e5390a51ac49fa64872ad8e34c1fc992ab2c2664e42b342a99a3aae53e34c99334b1103b1a5a9f95e699164cc1d6e0da612e4872641a68b6498e5c9ec9b07b3fa06479265b936b11a64d86d5b9729f528715947ba149f09b2dc9fb0a86a559c843d82db2d621e4a748c97649322acc9334af389031fd3f47c36966991924bac4909d46493e30a94af4d8659926693369136a54fc265962659a6d9386f5ca544387d03fb1ca0cfe264aa4361658b3154185a082259909f5925c810f418393259c84915b8b9133213dd3ea9 (by decide +kernel))
           (chk 9 5 3 3 5 19 0x1032ac3f8866995689b1c89adc23e3ba6ca325e464991e07d136cd2e6464b927030a09f6464989348c9b95c1d170cd4b9a7214f83e9f72307ba3a4681c5c3fc4c05f491ee47074858e49c2e8f640c791951b4890a7f2469f0fe8725c89a420fef76592e9311b91a6d6641c9720f471434b93e55c8c1fcc2b30fe4f8d35ca069326d2a14e0ee854f90e4989f4d83fa7c3fa4c875991f035bac45986d2ce2e8da0e16663956425852a12e688639ec9332ea27f1a29b0588f697c1d8ed30c7a993e9787565aa427e06b79485f18f072cc45936499664ba0ed11132449521e0e226cb4b92940d663eaa4a39265b82ac1d3f25da266c8682990c21273f91ec77da268d8518f669c5d1b24e6996ea1abb3b27721818b74d86122e9098f0307f30c4d1b5983f9663db1d2a1e4245234ed8f1907b1fc9c979223f8391e4f6d326c4fa42b70f65188549a423cae411ec73eac428479c493e27c29cf27b28d8e2369094c3f9ee6994ec758866a7d2113b2994e47936b15bc0c24e9f5c9210b0d2d3136a43172de2695e4fc658efba688f9ef0344ca5a3e48e0e2ce275146ca793e27c2bd4f488fa7b4bcb1153369e58f1910722cda4aa3668a329b22e8192345d2b83a5ed3045cdb03668d341d6257a26b794a9425f17529523d89b1234d926af28c22a5c1bc7f0f67d4b8428fad31fd1e242732cc7b4cb1c4bd2309996c853f24d2b69897dbc9393891a8e2e950712b83928c9724e4da7f2f24ea5d04879898b44c874bcfaa98393749c49d62a51ed0709728c8ba9879274975886f1e49d3da475f043aa2b1528f6a195222ca921c9b37d3c5b9364984e9fc855895226459255432a50e46e464bcfc4d90a4e92a4b859d059a90c7e06c9 (by decide +kernel))
          )
         )
         (chk 8 4 2 3 5 16 0x02660ea6a9481b247fa07412c49f8f2578b5c1c68c4d3145c52caf8ba9e1eda3431a289d44fe243074d87922d132bd6f291273a95128c9f49c9b528cb065be663234849495e9b4c890a2c7cabd275b94f0fa4aa6ca32cd924854925cfb588a55142944cdf3314588b57adc295f3271f24ca5264a562e8d9272568bb25410fe59ac4459a2b789cb456d1349d214292a226909168da143ed132c88991365b6a559207f2be4e4d89bbe5293ca55322526509d4fd239396e8da15633d04ca263ca6e7524e899f6a50a1b1df659d9450d27116b327e7e90a0745b089b116998fa5893f4526464899184934da567b11 (by decide +kernel))
        )
       )
      )
     )
     (br 138
      (br 74
       (chk 8 4 3 2 5 17 0x02bc55b1c4f83f916cf5998e5589f7e8b0abd1b0511a444f92348b55aa43e9164d9fa2a47f27c8d2243d8d246d849a8ba9128d27e925d17995a4e448f6808a7ca66229f350d3319793efd20eb693f254458ea504ace35d4f5564d9464b5115385d0d297c94792248d1b51152b249a87d3f60a3a87d31229f5997a5610197cd50545cd2448a34fbf45b4fa9a9357ec443ec954a1168b9247901dccb45a567dcd6ba3e9a4b392b4166a9ec454146ae41f6538c27cd24446c2a4c965a2cccf20c7b34cfa4d8611249b469722352d1a646936888a4d3d41429f60ab1 (by decide +kernel))
       (br 82
        (br 92
         (chk 8 4 2 2 5 15 0x012ea912e9f908ac9ed0e13e8ca565393c8b978bbc94fb58d345891641c9727e95b4ca990c446390521c36a15250391a64242a4a8b11311698349624fc851b4acb38c84faab6d0691d60f4d008a8d2ba690e45a152513e4ad175190f11549f499a4e95a5e12b466bac6952809f69a196629281dcfb594ac8925705a4bf44056da6a22142210acd3e5f3110e51c05fa4fcd45651116621cc3a79123f667319f9113f4b6cc656333014c52b8b8549a7734ad1190853c897ecc443947014852b4466b1d1fa3690a135328fa35a2c851b432a3f2f43830e62a9898a4a6ac7829358887d588f28d (by decide +kernel))
         (br 62
          (br 103
           (chk 5 2 2 1 4 9 0x0187252324b85892e4fa5f255495f2b127a489f2c52b8ca022c64ab3 (by decide +kernel))
           (chk 7 5 2 2 5 16 0x15724a7ccb416db0be64ad320a8984d91a83c147ec4e92524a393f6126d4f09b1fc799084593e548d72183d345b6c729243119292722c8d23aa907922d331fe2efd153258082eaa34be560a3b189f2f4ed2b20f2790d3632c303fa6c8f92a3221442c6434d27b0a9a94c958eb122640546458ba23c30a4c7b1f28b92abc26c831371b3f91610a43a84a6a5694a4725464184672da2d8eb3 (by decide +kernel))
          )
          (br 68
           (br 126
            (chk 4 5 1 3 0 9 0x014e45b1cb7204b3464f911363a6664a636d (by decide +kernel))
            (chk 6 3 1 3 4 16 0x0080dd426cbe6a6489a96e54c044858695a5f19083b0e32187352a53b4fd1b809936da697420e1ec658e4f88cdb49264a348111af9135534a90d2858086998c7511 (by decide +kernel))
           )
           (chk 7 3 2 2 5 13 0x024ac72cd213f425eab6488f6192d22caf214a963845b0d664d845d52174b32be434d92851cd428d864396f1711329ea34790ec7152619065d4952132c041e48f699224949b3f493c4c9f4b83f68f132352f1e505458754743e48d2ea3b134bc4595646a1c1b4fe23cea4090e1b4674750a5746546ac4469fb056384652590a2c8113e8eacc59936b12bc8d67869a7c1fe36b33e4ab26d6ea1 (by decide +kernel))
          )
         )
        )
        (br 88
         (chk 3 2 2 2 4 5 0x0a730c2bf4995a26b9 (by decide +kernel))
         (chk 7 3 3 3 5 12 0x09f0ab95a0e3eb1cb718e45b0c22c8f49cb72de2be56a0a03354fae444cb331e023ea4a8c85b913010fb194687d16ef91f25b9d45b4aa8ea044148722e53aad8e27c81102a72a58645c9f5ba35421668945c4be0295aa431d451dd5e224b72a53d809228d648a34f44ad5263c750515d5260a8e84fd164b95f3d9a89fcc443ac335445524fc972848b10e97a329f63935585498ba3572fd (by decide +kernel))
        )
       )
      )
      (br 130
       (br 104
        (br 74
         (chk 5 2 2 2 4 9 0x04fca513d24b2d515a646a4f2312b69c84112fd24a51975560bb273f53e3a94a3f48f1751ab9 (by decide +kernel))
         (chk 9 5 3 2 5 20 0x044eb650a3412e51cbe425452f4de369389bc75291364fda7210fe969225192f4d49e5656c8923c8349e0e34d0707ba147b1dc8f174d250d342969faa6d349ec2a4a9a49ea32d099a8c764a4fc972144de5a95a52929fc96a7f2789a9446c894f90647d254d92147c9b23c5fe3eb3a0689a424f51d2367e8924e26c8b4fe3e2464af920693a3652d3f1469b46d1b231464b51f48d1b074c91f44c8da0651a35422769ba4f2125a92a7f1b44c28e469ba2622e3e93936f915d8f94d4fd1b9691394a3492a6e52d066986122480a4b7d2351647d252768151c748d883698835190714f1f235169f52adc23a909213e94ed34d44fe572723446a4f1352b1c93a4a958919b542488a322c8da3e915b85b92e36a644b891a84711ed8f2b09fa64fd27e96927276396f131a64494645c7d1a0ee9728c8b14e3b91346b1c46d1651adc4891b4fd171f52aac4d6e24089f94f1b27c4f92e48c7d321fac747c8b093975ee4ba7c04597e7e8f975563f83f8f25d1027d4fa459a50c9b2ac1225d23620a0d253f8ce379564586f4dd4c1f5164952b1f50a08393b3d222965d26c850ca8925a913fb0c92be456d3b2adf31f027f53a1c84a9c4c7bc7c47d4f96c6ca31b4fe06a7f28d367b0775ba3e4ac92a57031122ec6cfe638929fe4e136692051f225471d092b347d429272363d1a45d1f4fe0fe834ac7d51a7d4ab30a3349260b3a0c7c2464e7ea6a92a7c970f6504baab6692b47c91c6c7b11b4759e8b0931ce5645a0e4ba3e9f12b5151f698791cd2b3da4e4491f4592b48c66c7d1305f4993e47a3f2722d2eab46889214958a68932b47c5d699f4a691f2dd272ea4b1d14342a4f3523e8ea354ab9 (by decide +kernel))
        )
        (br 74
         (chk 9 5 3 3 5 19 0x02431f1faf926a90a4f232570713e9d1b14e45d3f41a49b37907256782054e3f87c9263dc9c7f3e85d1fd16cf3f5425584d9f46f22d4a2bc8b4cacc4be46106b320e9f24c53aae4e265fa13e5f2ad1a0fa2572555b4d2724afd11692c0444c8b95a0e8d52b1c48d210e2175174911b47d2f69a4f259682464ad34e8f92667a12f2746c338e24b53d48e4e8da9c994fd3622c8fa5c8891153a9e40e4a7f10196a7a8da4b3514e5b5659283fbe67b2707f244971eca9c6cfa15d3245a6d66c925a528da0cf959f20db254e5033e49348e7b2723657a6c3f90243b4c69a154e0feb30e69b2bc19e4a49c4198dee49c7f4445b57b2c33cfe2aa3c137033dc7323d927b11e59a464948f48caac70fe638c64384993e1fcdb25123578fe3565892b1d1f3db4c18dee9e93d51541938f95b50769a14fa0c91264f9667f9387b4d84f9eda7252153a28339444516723da268fa228da9d1a0f93e8da469fc7c91aaf2469f9256982a8fa3dc8d1146b1d32b105064e699bcba4585d1a53d0b31ecb627cba552940f72549921494a7ada92cad4ad33e8499f4d322d3a09ac7d1b52a2c3d89f24c9ba953934c95fa2223d833c92af25c79a09f5350f74fd038f8ab47e228da2d1ab9 (by decide +kernel))
         (br 92
          (br 144
           (br 102
            (chk 5 2 1 2 5 13 0x01c53509f95d0413a579464192eb11bcab0fa4ea7e4e9a96f25 (by decide +kernel))
            (chk 6 3 2 2 4 11 0x0939a65bc954314e4942575da3895d74a78fa2da67d14d618b6b4e571d05d29c57d346f186499c43b92637add664ac75139349ee44a951f1863a9267120e52a3eb7459251063e8a738a83272dd3e9d (by decide +kernel))
           )
           (chk 8 3 2 2 5 15 0x03eabc8b27f11088a34cdb894b271114b9122931f52bf46193d46d114594e12727444fd4fa9213a8b2c49f2dca78f82829dc2a4c93c4422d3a42ade4a0b727e4a9d234a791888c9492c7d3748c3f64a8fd254b0309f25cfa378670d27150449916b71bcfd4e94105d229263788b1bd6e9d08fa573d4e895b0d1f2ebf6e22ac3d9869d13f47c8b81adc92bf6ba24a58b36920a4bf5164ea4e3152acca4845cfd3914f2327a52c75134692b2944693e52c451d097d254a42c95fa18653a346687d30ca746dc5252964ec71666793e5799a2367a13ecd4f64a22c336829f1376793eb313933ca72bd661695867aada753e528a5a3c963650c2d29fa34756794a8b1423a8fd2dc714e8cf4fd1a22c8d5288b1cd4e9f19a4fd3a4f89f2754ab38f89f13f4e53a47d9a9ec964735 (by decide +kernel))
          )
          (br 128
           (chk 7 4 2 2 5 13 0x0a54ec9b28452a7e50adc9d936af1865b912990a1b0d4a5194e559a6294895ba2c4845d9287d0fe5ba364da2d224483364b2726cc30a393adc4f8fb3f4e8a696ea1c9493b0c2ee9b2dd2750e4b3f14f4952acc112b74f892a47275056627c89618c927c45b0d4b350ab9383dc8d1330d1d1214749fcb54fa59572724693cd54ac716e529868d (by decide +kernel))
           (br 68
            (chk 6 3 2 2 5 14 0x02729a94e4caccab2dd2113ac313e4d52d599565b8cb539133e587490214fd67a2655932b33241667f89b0c2acbab71865794e558813e5323e6731d4e827d5ecb30c4acf98ea751b3d (by decide +kernel))
            (br 158
             (br 80
              (chk 6 3 2 1 5 12 0x09f30c7cb1c27d667cadc0fe1ec7f49d022eacd9e1066f3f49b61840c94cb30d6e0fa40d972530d629d089d7cfd7ca6a29c81b2d6225a9fc8c2a323539165467f1312307638a733d6e41d868d (by decide +kernel))
              (chk 5 4 2 1 5 9 0x01227e9021fc8326d622ccd32bc8140d962cd2b27d86585929d (by decide +kernel))
             )
             (br 70
              (chk 5 3 1 2 4 9 0x052a0eaf28cc70c747d1b57a2c1b4855898e8da9cb729e4fa26c3 (by decide +kernel))
              (br 164
               (chk 7 3 2 3 5 14 0x04e6568da3e3ea84205363f93e0bf96c7959a6d6238890aa61c4bab30819287f1855e9f143409257e936ab23e50c4fa3681a6e4ab150b349694ea1a5615ec931cc327dfa30c812c4a346d363e54f04985e0ea7a8e9da56c722c30a7da61664fc0cab25caf079578c28b12522cfe4db3ca71354acfe7e956c7053bf53726e3683a26c3206678fe57add42a5 (by decide +kernel))
               (chk 9 4 3 3 5 19 0x02ac49d5653599035b9362ac8326cb740d32cd13f47d271bc958f6475164194e3293746d2b48d1d37b3c995984c94e4dc0c26e071d4d4811a648be49f5b83e52b41d664f9bd211362cc4b33ca78d94735122a79361469183add869d09f4e827d4166a44298991448119e619c64e30cfe14499205617e837b3c9748d369d5992126c812464c8cb48cd34f92b52df223e7764a755e13964be4499b43f93649acc9f0b64da048190331c931b4a0a7ea209d24d66818814fe164e0f2b327d390f651d745984fac620e7f1124e0693a366d27e57a05361665195f2726c9f90b35623f46993ec3186088d754d20b0e060f64cd85660c3b0a64b1184b08fdaece420ca58e6d044c77c8d74824fca9a7295a8e31e46d349c9f95e59abe8f8c2fdb096d9495d3f6f2f924e22c820f73b5b44d93f41d394beb6d350c4ed3695a972761858c735b51d2763c8481529f420551928c35b9559a8474851753592acc9b22c22e5689a6a40cf72067ba143dcc64d8ee1de06970b64ba7c678867ea2e4ac311393a6a0a75453724eba9ca26fd4d52128ea8c9c4bdfaa7aae4ac704dc0d865793eb75292541c4d52152b1c658409f6ba10291cad2103b408c33592a7c11658c9b1fe4b534084ae5293aa3250939fc94a4e4a7b52824e523e84994c4d9f503254facc638fd48535458a5475230ee47656b311f9aa469f24e52c849b92aac40cb5a463e88b511668d92381a6c498fb27127a3c864a127aaa56c726d034cac59a272b32c41741bce23fa049b598b32bc8f07d16c935994b409fc7b1f2909022ccf93ea6d623dc6f32d561bd1d2456f250ab40a9c16ef92c45d928418fa48c9566c30408f63f956619372559a2d3aa1 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
       )
       (br 102
        (br 88
         (chk 7 4 2 3 4 13 0x1494846395f4d29aa4d4419251c1c9345e9a15427c932ce563de14578af4fc86232713e36a42288b31ecaa9b2063e932899f68b85763a94929a1c0cfb2caa6c1d2120e5993e8da2e2d70745d1ba6a3b2712359a42535292c323819f69b92a84a2a2e174819f62146d1e4ab65535079291710a2bc979088f24cab258892545e3a20e8e8da40c3cacc6d29c948dc5d6e5853d4751ab9 (by decide +kernel))
         (br 92
          (br 70
           (chk 5 2 2 2 5 10 0x04f44f52b47d3e55a2f1109f9430325d166393e68c74156459ac898da2e4f63a13e971ee2335 (by decide +kernel))
           (chk 6 3 2 3 4 12 0x0518b355a149f20620680a268b1e5172246f5ba745788b1b4d15b86891636a253e559d40ba935787ea54712cc5d5589ac945506f1f64e7ea553e116a35b9272dc4acd4eb11 (by decide +kernel))
          )
          (br 91
           (chk 8 3 2 3 5 16 0x13126a2763a26aaa94af946d2115b4ca86999271d98c0c8193eff098c8df210b3d90c1c45846be44750b3d20683131371b5169aa371709bd55354c88ecfe06918ab4fd038b844a451722c26d234c94b038f9fe10a90a5a939468da64a3a528e9fe8da5aa5898459224cca5210a32268b528a54ccb60ed113d45c9f3451a22459d563a02ed35278eb450323a12d34d3539215a32113ea69fa49d31147338ec5d4b01055915924fa521dc8b2cd4123a7127d3a2064791b19c6d3588b4fcfe23e91c0c9f94a6a22d018eb454a88836c0c4545d1d14148e0683b453325 (by decide +kernel))
           (br 89
            (br 136
             (chk 6 3 1 2 4 10 0x081136559c41f5367e87ca82958f649a2e6a49c49e5638cd445a7e3e9024fa6e4a952865193e9a936a5 (by decide +kernel))
             (chk 8 3 3 3 5 15 0x125225350fe4d9270fe4da7d4383822a54508ca4ac95fa89925274494b22563d9372550a7c898e8913448950422e72494954f9131728245ca12253e38c0e6a8126a112688e29aa153a47d0744d174abe445d35448451f64a11449541939bc26e3e8da268b0e2494df3514645a6b174ab2441d13969558e88ec5d398094d4a5031a5134748bad251902a9929899ec2d889c755350cae4a44c90a068ea3e95b4447cb7011f2344f6959014ae3b1711d0652e9ee067ba2725a184acc5034051d534224915854d969018eb448ea2e53cab4ae864ac964e08ba84953f88e93e949fc9592c0e6a1ec8b0f68e848d1b379ee4a4fc0c8e8a1204792564b014d91b44d011394d52a808cb1701c8db5d2568123a4ad4f8b95e8dcd48e85f95ca54220446cf7294ac95faa5 (by decide +kernel))
            )
            (br 87
             (chk 8 3 3 2 5 17 0x00993265a9ea24a11f29092150a943ee4e4e491a42999492752a5431c8b4ed3d449422352b1c490846a77317c8f94852b94a652a25afb254a152c4ca084ed334198bf4254a57ea431b1414f445a86271d095a56827dcd453e3e9190763883a469f92e8d9589b90a6aa0c44252fd4854a256fd4b539247351464fa25211f27141d2a1ec932349f1264fc8ca11237c891a6652a0a551d2cb3598c5c4f81f26c909027d4c8ca20e9f33c45d074a6563da42995084852b48e22cf2229741d2a107a69fd1d4d43fbf493a6a13f1746dfa9552c942763a1f692b1c48492a9a81478fd44c5c3d9069f529454a88ea72a52551b01 (by decide +kernel))
             (chk 6 4 3 2 5 11 0x049d0149535444e29ea544aa6c4a83ac4d174048ba22957e8f91319ac5ca7a7f11388fd1c4214da81095c75137ea95422472b1c53125694a629505f4f5294a92d508e31306d17c61508b31d4451ac7 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 74
         (chk 7 4 3 3 5 13 0x03d8652532b52a822a4a544835a77314b5491a2312894cd0626c747c15252c0d9e31e264d5418bacc52c9f52a7b1b4448fa2697840eea659895929e4fc0492a924fc5c0c2a33b90e3d91245c6e6a2e25793f1b2962932f529124f95f174688ba27614dd394ad552cf35113a2a349991646cf622b9 (by decide +kernel))
         (br 126
          (br 82
           (chk 9 5 3 2 5 19 0x00771a93e4320ca70baa9b1c7f2dc3d8aec766219eb324cc78ca02650a49751620c6b4f85f33c7f1bc9f599f45752b1b47d8c8a291663dc44ceba614db192bb2512baecc63aa4ae48906398613eb33ec5e4a54662f91120b6549165994e69ae4c7a79fe0a9a791232b1cb71258e853ca3259aae62e29b1d4b5494a53526aa6a53318d88ec5ca92765a62e54a9ab9206b311ea793e4494f3f952c78ca1c8b9865788b5998e22e57a3f351f6a5916c78084a58657d253729263acc831025995e5484eb0cc747caf94859d8643c5d1f7cc9496a6626e818ec04fa1531d47d193e48ba664ce32266627da3e87448236599f48a4ad53194cca5a7299c5c9da569985469e8bccd3b1fea7cac8ba569991737ae895a2c6546d531d1fe93a664cc23e4aa4d2c9f8b84f8fc658dcd422f19b39514cd3995a4e9ba6b1122222e6aa4c7d72a31358ba364f88b92e8d97751d85498fa3a0814d62e651f4518874fd439a94f9b853d7385999371d1179ba671b8084ce9e22d3329e3693881952658fae4c798d64639720b947ccb3546c0faa322e9e26a8b2a539535455c993172bc1966a475351f69ec78084d5731b474f909ac058e8da3e7c9966247c29ca3a595e0fa5c942c72beb634c63a845a63ab995c5e4a1865192e7d494a934c35a6619525535731733c2de49dd4fa5456f153653294d1954e5452992b1c536924094eaf8ccbc6496e12747a6e9d9664dc53d2d3b8eb1cb78c939474bbc648c8af4bd8e54c94fa045c5ee71d08b4e68b6111d6396654c64459527d8ba9948cc758f3118598a229ca8b2b12f6392b9fa368fc95495c8b8a4a6d16611d8e9ca0542475311f680a04c9525122bc9fabec32c2c713b22ec216d8695a8498a25f313 (by decide +kernel))
           (chk 9 4 3 3 5 18 0x11325c4d6362262e28d2746e26b711f89a0628e2e256a71753544e36b31a29891d23ab747d9e23b01464328de3ea656644a22146638fb257caa413489156023e8b30e240c95220e2174fb2554b2413ea32cca92052f09fd85f3136195e23a89a2ec32068bb24b7132b3809550818ea268b91d4a552518a08f2c957893204a359c94fa1038e95289a2eb72cc67be49eb240ab1b9ea3a814485d4d44c52597853c0d0e1e4ab51c7492a6b171523e9255392f1309e409263f89ac6e7a204679378fa2e990811f62e49e3e9f5181fe4e2067e8fc9626b36881c90294b0c8badc44ca34a53d92ace329d16e1865796e16f134bcab25408c30dab7146f93a832d135b953254d41c8ab7c9d41f29ee04aa2021c54689d5445ca944c974bca3618c32ad8e1974b44d6f258ea041bcb71fe268b8c329689adc51ace3a2368ea8c61a1e6a9942a84a2889a6a8daa6620a34bd531d47c5bc5c9fc4d3d8085494f350a967a9a9595198c75174f4539525163a51c4c196eaa591b9e8b2c9d1b22e2628c0cb4144c4d52b70719591d4f55644c98c7552c76880a2654a5113a90aa98c8652bc23f3598935448f6870c79a912488f67ca8c42c4d422327caa463912d13ea343691225f256783792e95c94894f82dd0e51a2e8b13f67956a931d0a5353f33ca91569f96d4f68a9a976222a43692e8ca56854c4a2913112024fe2e8d84b91267934344c38da9e6393f311334ba2e45a3e57c065e0cf4fda24397133c89caa671b9e91f88cd51ab9 (by decide +kernel))
          )
          (br 104
           (chk 8 5 2 3 5 17 0x00b3a796e16e59c967f4b11616654a664dd3c33c7f2748e4a083236a28c9734f9892724e5d25d239584eae4b722d258fa8d2108f548f64d8fe408ba87a6927546468a322c9d1fd212dc6a08b40d275998e5bc845996e8723e5b89719d1b678be458fe4ea8d3206596a6451a5a8f8abd351997dd4a18fe0cf51a7f2f47c7b22eeb352e9555354549c3f98f27d2321c9b9789d51d464b012622e85b96725a585ba4b1f2348326ea5a4b1751a5ef90b6458458fe69cc56e22d312658e1a634c8b358bab908b4fe024c45dada5653b1c22cd652d871b9793516f550bba65659f8adb4cc74cc8b46e9a9c85baaaadccd39a5cc445937374ae42ff143234f9619265982247754a4c9facca715244932ab0ba4ca2d8e0fe7cb0c43b1d2e2348fc05461fd1f0ab8fa8d6e30a1067f22d6eff8d8b32de4b13 (by decide +kernel))
           (br 92
            (chk 9 4 3 2 5 16 0x040c69a232b44c29e858198f0129e546561873b22d1f4ad4381881ce55599c642369a6163295c5c146931ee56458c72393a257111568b6989d91703445135b84592479275314694d045adcef0308b468fa3da7c45d1f81acc635d08b5b88cbfc22e33010aea2e33136383da8693a7719043ce70b3147c98a9e464d314e45d3ebb25819252344dcd34ce3240e4a26269c0eb28712581a6e8fac418e4b2f117138b9272cc88b4c98a36566d0ba872c322e623e82df75a5cae3225e2ecfe020a3448ee3f2349708f4ad0a2e9f44385b3ba2e0647d2b8893f52c2ab732267e95b0e262ef0350d134443dca381a2297d3ca1a6e89a5f19226a5a5f2b9288cd1452e0697a27254ae2ea922e999695464a9b85198846c0d3331e0222d1747c5bc051bac82b74f69d2d3f4cc27e8745c052b46e5e45d3747d33274618c28dc0d0111b27607252068b51a233507fdccee44a86214892e25b94f4d808aea8647a2ea94e6260c353662a934e5721 (by decide +kernel))
            (br 128
             (chk 7 4 3 3 5 12 0x009b59c952153c464d69b9378d98599a4e29a4d93247ccc5154d7ba973b153318184b889549164f966f70c24ca4aa39a97304aa184d2853633ca31fd129916e3ea864dd3642c311611652cf6c2a2457a474f3f822e895995e51d2e4e44d43143a687f5995e96a6b4b4ce321748723ca30894647e6b549454b5354cca929d56c7 (by decide +kernel))
             (chk 8 4 3 2 5 17 0x0c747c3ca3e5bc0c5bc4c1fe8ba5697a42d326c8d6195e137035983bc0c9b5ba261335bc0c26ca27cb0c2870345cfe46a6ec71f24592163c4c61a469b90689aa513310f79a899cdc9bac6563e852e6ec329c61cac5eca6d2c8b53b1dfe4cc6d20453c99add9e832c45356252cd618f2b3d9365b916a7818a5986508fad3087a5946c703d916a7a594641c0e2e15da5a869ba7697b1c5a5314ad4563c5cb789c642ce567ba6a21cb1037a4d3b5991ec709b549023cb0cb781a26979352ef438b8c32a4d30b33f952938574ff5108245a56d3252a961c0c959531306d204699eea929aa7b0e07192323793e9ca6c9fa9e939334fd459baa22063254c444fd665494d0a330cb13fd74378b64392e51aa6064db3cfa09bda539a5d3d2b11e4f87f49d6610ab36785994e4fbdc4bac5861bcb14d89dc649b5bc0d2f44d4325 (by decide +kernel))
            )
           )
          )
         )
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 130
   (br 101
    (chk 9 4 2 3 5 19 0x00ee4e8a3c6e0eb725c21e5bad686cf11b10fa1a4ecf28621e919034367c84995a90f46d2523691ad592097a6e4a57c1c43d352be7a4ea5b2319e48e0f2146d6295276838cf2c4c39589d96eb529e4e25cc30bb2c52661cae1e1464b97657ad457a76958b0ab2b55767a9ac3cc3919350c34ed6b078dc348d9161e4519a72390a56237210c995a46af30c91a3648d5e0fa41a472751ac60e9f08ecad1b4dd2349d254a4975a84ecad214952946c4b8ee94c8c4693a4ca4a42a9d862468785192f1d43e8608d50d2ef72764eb567842b0d3e2d4535358d9438e84f932cd30c9d4754190a245a94e928d34c843936811dd2521e9951d3a2149d4953f23071224a714f2523a92a2d3acf5b84d9234cadd7627c5193a3b87d4349d2352a12a4ec9d3ecf09e8f640a6c991369528c9faf8a7947252349529c999a88da38a79eccf07fa793a9f93c8d630307d49d0324a95c1d62c712b6795661a362d691a764c84ba467d2653f2734e0e1fc6f05aa74f648d4e2d46f22d433fb3c8daa251da61ed414964e9f135a7b0e061332b46d434ecc3092a567b1253da469d67a760d23ca4a9d6189d29d6213d42a4a91ac491a55267f052ef2a7cf53550e462d4999dc9e1e27c93a0e555274961e102a730e369d16286a4243c8b4ea656eb3 (by decide +kernel))
    (br 91
     (br 105
      (chk 7 3 2 2 5 11 0x0264175123691f46a3a26a8ec6d2347d4ad111222d3b210d114e41a3532236c323a9087b8fa2c3d96691c94409324491a93a9d3a485272469ca8294a434905f20c99a194f1f11e9fa3e47e464fc954b0313a23490883a591a4b494a363691a95a2282a52369188b494f69d59a1b07 (by decide +kernel))
      (br 89
       (br 141
        (chk 6 3 2 3 4 9 0x09f4344087f50c744cac4a710a47d3f13e8fc0d0f48b343d912335164c94e9d08b28e3a9693ea50fe27f5b1fc1ee7e87a9d0a1eca72653ac3 (by decide +kernel))
        (chk 7 4 2 2 5 14 0x02868ea430f24e2844cb0c33ac433a4b1d09b58912cd16333a949293d6194e4ca761f230654293e5185893e851ed2213e6194e5b1ed421122ec746d0b633a1444a8c3da454a4c816c7b9da9725224081679ed3b929bc142851fe4a44b0c44a9c994e824d32852944fd2792a746f13d50d414fe4b1f4d90d1392694e27f1743e4a9d05fa1e651bd3a9923a92a94419812f27392c7d1703 (by decide +kernel))
       )
       (br 129
        (br 69
         (chk 7 3 2 2 5 13 0x02ba3e8e8c34753a475324dc38a453e10e8d274855384e91aa71dc8f50cf73f0539ed37137ad93637b0c9ea7e36505474ed43276422d49d8e89f475418fa244891a624912351f538a491b430815391e8ec953acf13947cb52246f3d937618c34953e204898e91b13e2e8c3494e51d47d1aa5 (by decide +kernel))
         (chk 8 3 3 3 5 18 0x01ff1b4fa148f21c8d29c10aa72dc8c8da24539ec9da72928855388d22e7f495420ca468ee7b5893293051448831ec65244890da7505541a7213d4e8d495425888d0895a91a6d4caec44a4647d2523e92d44f61ee7648cbf47e36a310a236850aa8d5a8cd929228f89ec6d1f2868da723894e4c93e61a3a21ccd4689f264a720c872868d4751f5acfcda0b527842bfcb51793e37d6c9327ea747cf6236b51d49947427a344c91a619b48127d129b24a09992b0c7b3b93e1214ecf64fc9448d0c4f9874d3684793642b0d4320c3a89926cda44aec3b8898da8e3a29b3548d292833947433a371f46a94529123d94e11e438f6449b5862472513f36b0c9949821e7e6d2948920440a9d369d (by decide +kernel))
        )
        (chk 8 3 3 2 5 19 0x09291745a533f27e528fe13a23b692354b174850745c3c474a12667e41c89458d111a45bfec620ed1a194a4d53d22f431350e645a24a5689354b62eff5588d13d2e91a852249a90a990891dcfe96a949b10f41d350ff2ea25320852ea0c6525a9a9844b4ba0de5d8e8ca892354a8b09ecfd071dc7f56d3258c34a713f4d48d3893d44a758629b1724247e1a045a36dead9632d50e2f0751c6c14dac9277b559769f986039c6ca1a7aa4922afbdc3c4887fa7ec52d4a73da3a27f1b5150f1dc9350d2d41d1a10637a3532bb09fc6d0f41d1a448551b5323bb0c4c94a49a148d95ea36884d61eab4fc244b52853f10f9aa352d68aec51926b108d2152d28da2c38bc8c9d92741a7a45d35224a57f891a7e2475b3fc6c09e9fd6d3b8dc1d869f (by decide +kernel))
       )
      )
     )
     (br 131
      (chk 8 4 3 2 5 17 0x0409175ab244d91ab12fc9d87b27c6f2d4994d9213464e087b3c9d294f68b927492c457d3f928854596a4ca6c4c9414ed4b54e4b279589b1fd17139435294fd2b5aa4a49d328bb2636b322e4c98e4585096a2851b4326c4aa952511a4dc8d9e294ff16a499322852a92cac2428ba652a2568692c8d62bb25694828cbb96b450d918a4cae2e18f2d21f1b4a6a218f2543414ac72cebe4f9163794987cac4fa1aa89671b0528b64bc3d664fc8d360a54d97649c84123506c2a52151ad110f4fd1ba4ace864b52905d459464d93a5284594647afd3f1b22e5da5290a7a9cc8c4d93a5189f22ce32b62b0c458979fea791e3793f20d2510b2346da263a94bb619921f49957966d3 (by decide +kernel))
      (br 141
       (chk 9 3 2 3 5 18 0x02553653843c0d0d45c91a7d46b52fcaf1764696a6993a3250a5198a24a5acac5266aa188d4d4c587c5c6297e87a2e44c3441932d1a68d124b3553d272d4c51ff4326a62c5e46ab0689e65a40d1e4d4852fc7d3253222c7123c8d286995a84194ed143d035091750d2b1424caec50a9c64a2e7fa8695ad40ba4da65fe176b53f8d1538d31fc7d3789928d3f5b4487b0ff4d942435324fad42352526a2fa6542bb09d2866a6490a3fd35225a211e42943034fa9e7e09f977351dd3251c0c10b354c946d11352154e5a8b551a7c3fd574391b0c23d562ac9564844a3d2d24292a143fa8c368ff969213446d264292ff9693b353f88523ca34bc428dad14d87f45d1a8b2960929f53626d1e4e5474ba88479b5a63fc8f4fe6a4e53526c8f9bc0c459a634d354ac9b25653936ff3dd372350a4d4d351a7d860da45a5a4eb0c4493e9b2ac8189f4bd179a87d226421239793e3fbdcab68a8d8a1434d4894b5163e92d4aa648d5da948ba065f827d6166cd5439192a9f81ed2d4ca55765284d54a91c0d86b111718e6a1fc6f5f895123939ee9f6488798cbf5589f21eab34536698c92ec18d563453e27c6f2c6072727621ef295ada9a923819ee9b27691a3ed34c87bb2517518529621746f1ed3a7f0bf21c693f9ee9b04fbdd364ea6586b3 (by decide +kernel))
       (chk 8 4 3 3 5 17 0x0434cf1866789ad6ccf90a5253e3b0323aff19e55c9c25abb325fe14ac32d53e59853bdd3749e072308bacccf879462553511727cbf4dd163ca8c57466c867612ab5a6a4e9ec27546a58bac45a9765393e529621654593a48d0ca7a87350b538a829ea971f1229acac23b5b7b93a95c9d46cf81851847a743690a29cb31c53b179a8479a2a8cfd214dc0c4d696b593d9583467b2b4cc3d86166c930ccd13e6d3442167a30cda2c59a186714ecd4a7a3a66986688c37b977432723dc9d30c19eb14e9873527e068ba8e4614a4eb0c4aa7604e9b54e4a541485394d47d5293e9961c0da725121434973454687a2e13d4cc3d179593550d21344345437b94387b0c9a8c5077528ff4f936c37ba9693a8e4631c52a46a188b24a9f4cb0c5594ec52924a83449fadb0d325fbfda72f (by decide +kernel))
      )
     )
    )
   )
   (br 103
    (br 91
     (chk 8 3 3 3 5 15 0x014e3b9132f8694a235a30f009987a1c939fa5a51a35a2bb12d2764e324455051d13250ac42accea5122cd242589329d87acc23ab150816e76852454a0a14287b409126f29d3a4c899091c96764ca74a1235260d1ada347508d295518b9333b0f614a5b29d029d5192112121cda99284a32c5762b29aa831f4eca0c84535414c5320fe8352941908452766a3d91b1723e09aa314e9d40931344714c841a2ea34854a13b51a0c9ca9d1b2914e4e93b13a809074329e4213b47ce2a090a7ea4a6903a91f2520e964e68256dfe995f91f2968f94b9d975471d45c0c08b59d0c4f5359f8b12749959c8e1e7f81322c8e2858e89d8ccfc16c811b53a33c8c4748f4ea532108d4083bcfd3225290a3ab52648f4eac606cb (by decide +kernel))
     (br 126
      (br 142
       (chk 6 4 3 1 4 14 0x0a72eca3146879fe579f41a51643d1729ca34ec4594e9dc0c9f619962fc1b5163da6a51c0d6657a745991ac905d94e4491f034384f8308f2b347d170351a5ea5 (by decide +kernel))
       (chk 7 4 2 2 5 14 0x1251325289d264c92eca59d8a32fccd8c85997652c94a78fc0d350e655aa208b4c9354aabd9a5fa960cd45a649d25451932204992940cd474b4ee824f82054b175469d334953dace0628c794b47f0f255a5e5390351a7422e5e3f9032ad3551a958626a57a5419ec64595e15efb96a6529099a772d4948fa97294d433a352aa55dc5c47d19458d140d7665815653ccd2d8ba329d2069aa9586ff (by decide +kernel))
      )
      (br 131
       (chk 8 5 3 2 5 16 0x005d23e90a647b5f8596195e5dca45a95ec9094a630352d3b4b4a5cae2e7f864a825fcc52112b3ee42545458bca4ff09596b412c5762ed668bc8e867f0448b485519ee878a1a8c7ba1e81a1ac32a2cb5a88ba474319a3ca5a45ca1a972368a8c57d1545d2320c4a9c652a125a3ca950d5d8cb20d0d20445d0348c73435769515b4eccb81917869428aa8d620b53990649c5d2312abb434cb57a34918bb3243d932b14a98613eb10b14a99b291239693aa59092b4cc42932618a32429930ebf23598a386a6cada7665936274b124c55d45536063f8b15352d28e96b313a4c84eca5214b5624355e12aaf0feb35ab2c4cc4fa14b1265669b91a5727 (by decide +kernel))
       (chk 9 4 2 2 5 17 0x007d4f63e2d4c32ee465d44ec5ac7cbe49a7452a76f713a3e838d3d1f20cba8b23ea8aee3b0305dc7e064d6320ba3fc0d378ebfc4d4c981c34a692b30e6a1877f4ac5f95e284831f57661963433f8b3938187355f96a529630320625562bb49d1e0b526a99668fa8b0b123ca59aa829d5181772b4a89b688bb2bd670f3ec7ba7b030b113b352ee06a39184a88b47c5c23ca317671a18274e34b9a827e815a94b4d274cd24652d518ba8e3226aa38fc0ca6c565209aa74a15f8995996a648f71a231a8d4a2653529576165272333554563030934d95d4d527818b18b9a30f8ec9443d3b4ad2909b11a4d61a68aae1f2309fa42af4b53386bec9a94e469294c464a352111a61849abeb7357dc5d274c9234352b51cbc2bd332ee6a8a8b14d4aca829acac4e8ab2bcb54cd1a3254d9393330e6b0d1434d5920fe37a55620c33fac53a4cace1e434235624b8275873f598955dcd4a313f5a87f48563278182749f81ac6321624c899ae84ee147d24cb322cb599a770d16a274b59993b274a745810a7f1f5629d24c995988b49c498b34ca7459ac6430f27c1ee4524e992863491aaca469d29ca35a89d2656622d760494853f9073f4e94e4cacc9a8b23ea7d63038e84f5022472107bc95031916b2709faa291c664a93932b14e83dca35a9631927d1a3e92b03456524e42ecb128e3a081b5a3ab52c6330309958485589165ac85fecb (by decide +kernel))
      )
     )
    )
    (br 139
     (br 97
      (br 151
       (chk 7 3 2 2 5 14 0x0bf27e25b5ba6862d6e82a4a865f963334ac4496f52864a24a51519acc447cfe36fb01168d5bcc49fbed2b1ecd614252a568b112a94993f4c4a69515254d98c6ca6cad4e2928ca86a0cfca714e45a834d998b74ad338ac3c2a32b7e835aa54323c8ad7e0ec7 (by decide +kernel))
       (br 131
        (chk 7 3 2 2 5 16 0x09193b1b22cbb0295f644942c72871b4cc8b7f81c51a5293a4390a3e93c890472a4fa99b1d3e16a5254a92bed3347a8c8d9764298e09d3a9c42a6ee9994a832121a96976519494cc2951e4093a5198e4cca49fc3463cb51a0a3a4a4a7d0bb4c90a4ea0d52b118d8da669f97722ca3408399469f648949fa4a47154a868b13b1f6668d8f6a34c85b9cd62bf (by decide +kernel))
        (chk 9 5 3 3 5 20 0x02b23d91611a7f22d464dc8f589315fc0c142bf26a9bac4a59d9154d5319193748e970f04cafc932ec8ea2ab148449a965dc8e1f431424e90a529294c826f33aca071d16a5388d5498a5093b314547da964eca52d18a14e855486d21532508f640d492853a40d6627f3750d492ce97354387fd341334d2948f3451b312745354a534a74cdff2d1930d1437fa6653ab69bc74a8859a4a66a5a8729137b79f62972b48d332ca91a67437f8a52253f35519432ca0a34ea04a5a4a8729159a7842d66629ba871d13f9ba8e43e8735908a92748110a4e8851c55250d3b0fe81cfd334dd031d10a3ea5ac925253442d0e6296903598f6990fba1a6ead8bfa938327f5b988f640c7b59cd57e14b494345b8a123d0d0e6a742847a947b518854e89d3fa0422a834693a26b0d454a5429151f5464b54d29d32a90a75250a528fe5253a81acd631b085548bb4d45dcfd2d21e8b4c8b7265422d4bb31d1e1ed2323d3a1f743464f2274a10a73f91d04d54e9650a761e96adc54a6a3fa6418e409fc675287d8aa5a4ea3d6204fbee6a4d4b7a0a747d4b64213f368f6589667f09d2648f27e36fb0a91fc998d92609322c9d9f9b4b35b85acfd1f035f8504fa4dcb547a947b13f232fc4646746d51a6a5a9a852c0c811ed3afb51c940c51510a7b5387f0fe7b214c710aa75281861e5f1fd6629641a6b1b2dca59f6a750c53d3229e7e7b2664a5f71513229c46ca7878ff4b2ad0ab3438a1152508a4ccdff152742a479499161fcff4cc811f69f3e880cd480a046147a954610d3f93e41aa4a1092a1532b308551943151ed7efd (by decide +kernel))
       )
      )
      (br 100
       (chk 9 3 3 3 5 19 0x044a7c99a96a194b1d2c49891d999339a91da1c3c4b51d5289d963492669d92b438a89da9e56aa6a952454d0c96a56622dc630835b8c66b22a94a76a888f9297e810a8ced2bc1951ad8389124193e669f2a2a1a560e9aa8c2fcaf29c9f54ce62548aafcb52be8610a4c9faa9912979cc8d8ee44a4e10c731dd272c4894beb657d0c8f55847aacb10daad156a5224938fe47a7c224a52a5fa4bca956a4a4fabc97a4a9f9124fc1d260ab8da54a752caf2368694d42a6ab14192f2b629ec6236871b0857e895a6e58d254352e361750d25487150c6a68fea7863a1a5e9da9617d0e49c1c4f8af20e7ea369256e5ea088798aa29aa242c53e63a96117498d9499389f235315488adc52a3f66aa551bec93812b154c44c92b2d7f95e3149522a9bded254a5274f9299aa8e361274f9529a9628699a13ec59694f1b127a1a4aad2dd57230b54392a588c52fcb12644f8bfa094e33ab48e866a7e764696244add2624aa0a3aad0ad66a7c2a2ad98afd43292a19352351d20c43a9e6213f311a512b7458b12dcc51f69dd143eca51acb13fa3e7fd445453e23456a549f2f84aab54a448892963a79013e313cab4b525535529314d57144a2ca6a86a8a52536624a8ff539122c4bf9a89daa48952ca5163352fe3b1b51c0c2b6862a299ab499958a6c94acc753109542933358d8a916b439269d943a093efd17e58a8224aa1c74b11fd0e50d264ed3ead053c3f4b4593b4fa8c1fd464c95a7e93129cde4fc6e060fda0a764f95198a530329a10e912669f7eaa31b2364c9464f86f27d5f2b8391b1314d6369fa5a459569113248926449464f9352453127d158d8cd91a142661e246932649f819128dab56eb3 (by decide +kernel))
       (chk 8 4 2 3 5 17 0x05247d8d9f656a82a3206c71354c881893a5a55fa11a7da4c7b20d2383846a54832eea925641a66fd0c6448a98f67f4ac6d46bb0a326576b524628e23666a589990c8d18d4b5195b29264a5ab617647cb6925f8bb2fe633506728d8a133b2ca4995fd0c4cd4b28d2b54a6a2fe51afe871d8d89f1294d4ea4cafc2365623489264a5999152948914c9951aedfaab1319494a8e93b4c66aa1894a864e9320f7294d48d45b3454516bf263210f62fe6246e4652a8e0628d2d13511b6f3588d53931ad8a38ea871b558ad0a991a062467ea36a724c8b66a344a444b351a98a4222507a0a649091681a9447d2181a971d0a6a36a541d0644a8d76b71f655a462dc124994191e3e8a54552abb8d86397efb2dc930509ed2aa89294b5525baee0eb1 (by decide +kernel))
      )
     )
     (br 142
      (br 127
       (chk 9 4 2 3 5 21 0x0d30a5a6596459122dccb61cf434ccb97bdc45a1c246b743aec9190a176474cac41531b0592a5367b96d29ca951ab5922a3314e4a71e49923c53bf4549238da8d8615198a46a727c91a8c4c4539333f7ba4648d46c3659761768fad4a924c3d94a8b2968ca7a8fa9c8da86a35b8c291e499764da648720ca1a1e9997c4d986975f88dc8ca550c9758c0c508998a33f4295369f8e29954cbc40e9f3950c1594ccc5ee14f3150d471b6184ca06b728cab03691291a1497a3651a65433f586a965903099cac6cada5d7e2a43f552a55d897a8699a368558cd4544fd818a948d56a1881a6652a8d3f09f4094d29d4658c6c4fe972f50d8608d9899291956a3055cc53f24d52f72c5961232ac8951aa4b15dcac2752d34cbb9189f9f858894d3d862c5773f51c2a69f3104c8f644b0cb19fcf45b8fa1574f5694ad308561ab698cd63629f7b4d4a7a969f9972317b5969e5fccc53eb652e6e2dd96d32972b9789894691a7ec32ec2ad32b505a93b7b57e620a9ad51669c6e7e2d49d91adc4d9035bab48da6e51856a2d764dd6a53c91cdd535ba96732114252a5e958a1256a92946187981a9dfa11a8b2c499a865f1394bd4a5191a58956a75689fac596c7035a64107317ea741e5322647946a9c08b4c9132f35aa58613238aa48f1ec1071b4caad7e2640f2ab8da35761522eaa64d49d26ed325e5e9931d4a5a88108d91669a6434d532f3583fb4d0e50d1f81a342ad2150e361072147da622d2181a956ed1 (by decide +kernel))
       (br 123
        (chk 8 3 3 2 5 16 0x09d91f2629321ca78195691ab48684ba7f0d2ce662acb38789395a06cb13312b49aa59626622d263dab4ab69cbc147b4c9e1a24ea8a769f2fd4f819339ac6c2735d27e4fd3153d3baeb4c81262a9282b4cd6062469b038a63234d956a922e1e4d44c5254dd530f4365e4cc4cd3197c342f94e0a59a93e54cee4b03135978aba732527e072351857e7e536770f25ea8a7225d314bd3999c3487a6a4c53f999632108e2db0f54acc15258d7cde232b513aa7125a592ea92c49b9fc0d96193312d6a3acc4bc9b2329490966295536d2629da72a3898aa4b186d44559534be620999e9350391898a4685598a92cd0352cd636c3 (by decide +kernel))
        (br 129
         (chk 9 4 3 2 5 18 0x02cc2cd3e2ce362d59610142a64a71368d2a56e264cb126a1ab49dad44d8892354e2b526b70d392916aba36a18b547c8b5baa6968712e9193b48d594fa4e5b852d16b748e3ea3048c3ed74932cab64a0fa429529f2359624a91a7c94aa33b50d358d8852356eb10a9a14ad50c9f32a93126a39d8930811656636a156ebf0bb23d4daf85d94a8ca6a2955259c949887b51ab6fd9d84ba8ca529c51a97259596b5453365869af7314e4b10caa9e965897f6b0649123d94e62588b14854a2a5673b8d89f152a3026a772ecb10b1b9185aa6a992be4fb2c4bae6234b528497388a7aa28523c2dca93bad49d2725b91e57d354ccf64a3f48f1423d8b6852748d5384bada8cad4a765a1c09da5bf5191fd662649d2148d5396b1dc4094f1b529e4af93d9aa9622c9724c9f26dfa2cc3aa6c4da7e362149747857d323ad6c7f24c3a83690e654c8e29d5b8b723c995aafca988110249adc992144e90a4b9333513a3e9324baa64a1fc8125ca9538992464c9fc8f65ac67e10e2c69a4ea9c2a4e210f4b53bf4a7aa6458f64789894efd23cf22dc992a44ccd562035a2cda4bdad7e4d5512a44cb16b79ec9448cb4a82a8c954d58a42cb8784ae36a72cd3d17645ae627f679c9fa1674b48d4f4d6361fc5aa5c8f29c9f11e4593e2ca7596870b713ed34d6364799721054a471b5384c9fc8f65ac68ec3 (by decide +kernel))
         (chk 8 5 3 3 5 18 0x02d4a915f50d359293f5bacc528ad86a862ad354cc9ac8d3b59c6c91a769a93312691956a92b25d97891c343eacd62cb04b2948d1973d9893d15699daca504d2ed0f1b91953234429322b23f9766d226a62851a87125bd94a8a92eb12369984ee9e6d45533ca92ebf091c6ccb2250a2becb48cb792857ef769237314ccf67e058b2ebf3316e65c8c4c843a9ea71b0b7419973b276a89512dab8cf4bf566362fd3a232852656252cd566284a9133929334c899a9d3b2a67e59a749987ea768ddec5d9fa3427aa797a4b2327e2a646b726ea56884cd349d2cc5a94e17c89549535993a2acb52da9baa57f1b32c265664bac4a6a7e162a78da672f16e214b5274b18d8b2cc65f238685394354d3d9dadc2a73fb6a6e53d5353c6c153239e8549173d4c962cb9095f5342a50697bf58ec3 (by decide +kernel))
        )
       )
      )
      (br 127
       (br 88
        (chk 7 4 3 3 5 16 0x0c7464c3233031769a9871b1574d5961424d92b358d95a284bb2b56e26b1b94a860bb654a4ad8c93550e5b2309b07d5191e94aa49f256365b92d31cbb56a948c863a7f1997a5c4c827df71b4fd3312350d514cc934a865a655261cb65615a999329513a61a52a92de4263c1c2490a3e84aa6cb710aa990828df623587074bc8ca5ea1b2d8e2363715 (by decide +kernel))
        (br 100
         (br 129
          (chk 6 4 2 2 4 12 0x014614a51b0e925aa860a5b6dae3e99ca54143c132539b4a1d24a9a6853a8c8b5686d2b57e14ead2fd2a2875d48cb787a3f31 (by decide +kernel))
          (chk 7 4 2 2 5 14 0x009521d165388b7d87ecf5871512a978a198a4fcf4ad7d89927c7d699871b13627b234c52f6591561c3c4c4429fa4daacc30f2cb1963fa8c1ac53a8cc3a685260e52a8c52b0e5230cab2965aa925a94a56369189e93d5355261cc61f2b2762b516117434f5079993f14969a7e4fc1df641d2f618ab4ed538fa5622a9cab61ec7 (by decide +kernel))
         )
         (br 82
          (chk 8 3 3 2 5 16 0x008b69adc81a0eb52ec81b1c4f9523f48da028ab44838fd265524f9ad8656887c8c91aac2931b455a24fb4d6e30d6a1350129d8f2f06186d56c650747d8e5d92950543819e45b4a4a6296a674d54a820824ccb4fd2ae267498da3e41a7e6a29ac32d48b1496189b5dc6d1f50461cd6064ec95a767dd244cd2da4c551f4058ea3091a5ea1854d349d9894d4d53296c6c8da06a36189aa56a35058a6389f206c756bdc5b854899506a640546c31a6b73153a1492eda662d752946cfa0fa2edd4990aaa0ca7586369fa47350d32e93341968629a6795b45d984992dc1f663b4d5324c9f48e0e979076296f4156c847e897a863dab6822a60e242ad4e50f7d8a350ca9818b6aa2a313383a36ad26499bf44844cb4d23839fb4108dcb5467ecd57695 (by decide +kernel))
          (chk 9 4 3 3 5 19 0x061cc42dda24aa07234b440d6f1f15b1522a3dcbb52c314bb98c6e56456420f74d455a240c9f28c9797e22aa31c4fa2369fbf52d095a8c8332e9a4553f7e9f4ea0b248d03659ac4b4fa2ca8d1aa90793694d3f4fa4b4519ee7d3a840a2a83a8d1aa11fa9f91a408fd4fc818da7291a0e40d469d15281a7eb50cac1ca36353a9e8eb2161897d2c872d46690e408a95ad1f0be815a91b4dcbf61a830309140e9a2ad6a40d1a13f1b40d9ad109ec8d41237074e99a3a95b215bca43ee3213e40b149511e99916bb29cd18d8fb16350d8f0f46d96033a671b5da34817e81ee3690a741b5524a53a4589d29c9e9eea92fe36519fa81123359ee34444aa47b2ec4a55231a9e361434d4e45d8ca358613f4ea2c2363287a862ec9f53d3c2746d3f4ea1faa1a729d9485493e45a8d2f46b0c8193f410449a6a92ac810d640cbc98afe3646e3e90844c6d9ad15bcd411abb0a9a6cac2252a2a48b468953352b3d97f358d9313441238daee6aa9878262951ecbf8da5e4f997355064211a95a0654a0214e7928cbf20ca97e8bf1472b26291c0d3f94a5a15253bdc50a8c2865f1ee62bf9ac6c4c52308b25e5e7b97f3568880c8c46e6af725cbf54c3c2a4a34e93641d393e8cb4be8217f1b1062ab1b5597e5192e9d9ac85861a24fc8d3f2520fe6b4bcc306da9a5297a3494b35a253d3d52d559098720cbf10a4c4a797a425f99ad19ac6c283076990191c7c9a898c8da248d1b90c3c152539473129a9eaaaa1ca5358d89aa833148e3e4d4cd2753b46c20d964da37231973190c0d6e99 (by decide +kernel))
         )
        )
       )
       (chk 9 5 3 3 5 16 0x09324ac33dcfb4a52d0b74b44b64a5ad7c19a7d93a667ba7c4f926af838b1c1d39126494ff4315aa92bf2715ab78785b94329f4d5064b0f9f84a962ad15ab78aacc4aa5234e4a27c59a652530e5a136b315e93a5a2a09b59897aad533129b2513f54b0e1f2b0994946194e598cb809b453a3406d54cf47f4c91a950b792a56cd87cd4948ad3354d9296e29a5ba77314e54129a5b953254f869c969e494cd24b35276a3dfc92a6b3f29a9299a43d3e360675b98643cc44feca081a0d8d3f5b953252ca9fcd61e4c5454a53509aa6ca366abb258fc0c3fa5e0ab54a9b2f0ad28e4e9f8d827b27659fe7e1d4ab24ca957830e933f4c49f0ad3d90e335594f94d9fc6d1f81825d5612a7b0794b922ab53859a9c939983fa4c9b25d86cb8787b2b49f14d5895a57bec629a6a6ccc23687a695e4fad4549464ba5a6993ec38391b4bc9728caf0793f95e518af43e5e1476383d7ca68b32bd3f9e92f40e8b270b3ac95f2d4c8a923466a3f0328c0ce57a359651956b509329c9b28c9f81a5e14e38a348926e1ec310f4be361970f9f95e2465a995b95911b4beb26692b8927e43e5e206a321c8d4f4b16592b6121eb4a8a4f51a589474d0cd28c7f8d8a9334959fa5a57a666b0d (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 86
   (br 127
    (br 98
     (chk 5 2 2 1 3 8 0x034cde4393e81b241a69f2ad1396a94226a748d56f9 (by decide +kernel))
     (chk 6 2 2 2 4 11 0x065a064990332d362944ccc513116296624fc84325164ca7b0369a5608bb2817e624ba8d6ac9548a348c9b0a526e73034ac55b2cb52a6331d0933f8ab29632cd (by decide +kernel))
    )
    (chk 8 4 3 2 5 16 0x028ca91273ec4aaaa54cee1a9313b8689dc36068d91b7da7c28e1a5485158a93c34a9658a58d827aabcfe8b0d69cbc2d4a78690d2a93e0f63ad15a69e88b02ba5e53a2c9fa2c346d2958aab0599564fc4459cf59a314b396c8c519961673334d032425491381ced2640c9ec453e9583894e9ba769f8d93314586b4d1b4ae5e14a5acc52b9190d047cce2695a1ad355c742d8a33248b81821ac51fd434592ac9265961478ec0d2526c9fa1e4747f64b2d26244a323462a3a49952a1b265e2bcbf598a8a5e9ec74136a563c94c591892c8c316668e9324a8c528c4d9171129493136499664cc8e4a24d4f034f824485999264688fa4295ccd8acb04aa9c999ea5b23099cc5116282768b9ca6688b152786a3b13062ccd2b24d961469ea233b49e2691c9556f9 (by decide +kernel))
   )
   (br 98
    (br 127
     (chk 7 4 2 2 5 13 0x01364d53d5152d55c8d333e53b4ac2634d9aa0a24698cd498a54a95590512b255472d6489b0c39083ed35414ae5a9aa8d4b1b14d1ed86558d35153d8f8146c74fd573d2952d89c4410e82a54f95388f2052d20ca35488912f9088954ad489a9c44d4ef9558894c48ca630308589be586cb (by decide +kernel))
     (br 124
      (br 85
       (chk 7 3 2 2 4 13 0x12b27495933658a91334ad3b54b2c4ea8e4b0d11246933254a94ec4dc961b1f12b9990661c3c30c9e9972f99a9e24e069b0a9f0d4f666a92964a494ac99a46913338fc448684c52142a7247cf4896582672744c3429e3f3d8885f9536b44541274a592c4c0c69f8f63348d899473d4962323 (by decide +kernel))
       (chk 7 5 3 2 5 12 0x00a343aa4a72bc21d46a513b25654a8e1a91822c9b9994b2548e2213a4588f50c941774588f4d87d51cee4aa929e069f13a1b4f643491c9422c8748e4a7154891a772552840d434ce43250fa4957f0713d2757f130bf89a670d5188993b266a1a2c9b92a6a49e1aa929622c30a72a65e2ea4c47d2053590a1a1d48b52d1309e972848392aa586cb (by decide +kernel))
      )
      (br 130
       (chk 7 3 3 3 5 13 0x01cca365cbc9f34d030a751c8c28c52c948da5e9fc1c4e9224d87b2248d245470d4587b2e4a329c5392e53d4a5fc953f81a4605f1bc97529ec4494225d4e3e92552a46a36892312541c83a967641ca58d883a6e92a9646a34fb0c4b811ab94a9869765845a3495888975188d8d88d96d4fe5b0d08b519972b4491f121479464e8f32512520292d349d90c6cc35284f94a63a8e46ab (by decide +kernel))
       (chk 8 3 2 3 5 17 0x04d489a8c4f8acd6d2b96c1c5494a14e57c3453aa65e81853ccc3d93597bec224a551c6c86a0f034f854cf51f1164b9521cc832fc9544c352d25a4fc978695313295560ab9ec8503918712244087b9ec0c3291a3dc348ca873509aa151b2250e1334ed2f44cdecb4b8891c4839126321a90a5a42a1d16a926a1a48986a422242463b20d0a6954a6c10f2f86a4648c3fa1d5241c5f9ec8720f2f4591aa30fe4390a13f18d0246d352e40ca3918813da9c5a9529d9024592224aa943881485354347da764ee4683912a92349fa36a7428710614d4ba892447d2352351a7c22d134283b9752e918f613d549165d1b49f8f70d44d122a47b2250210a2e4fb4ec9b4b92f3d9130d48d1346aac4865e3f87d2353e1f48924b033da958711 (by decide +kernel))
      )
     )
    )
    (br 134
     (br 124
      (chk 7 3 3 3 5 13 0x013acf13a4ac1c8e92a5b495a3c94ab1329989b0af4c9c55629d3b09b9accc4da564996699c952a13299ac51a09792926cf0b199a7a0bc711dc98cad32ab54b2c58832d2a4eac65e28d114bd3e12565a549d55b4c15293ac5261334ab2c267459395246c45561526993aab92c4c19c7d9994e558f649e261fc9b22d135194712554cee0ec3 (by decide +kernel))
      (br 130
       (chk 8 4 3 3 5 17 0x013d4bd474464eb52bd3526a4c9224594ec901f4ff376793646ac4b90b55194e27e4b91a935889d08f9a89ea6b1b49546b52e4958ca41ac59e25d370308da6e9789521e92cd656b526d9e21c9594623c8328d6acf5889293b072352649d7253b2c15b46c4acacf62572549c9c4ad1b4952a498959ec934ecd428e4ab1678929ed4b067a8e4a83cac5396a68c6d3e29e68c6d36b3093936970a35a926cf9589397e4d91a8909aa148912aa323d6a28e4a4db3e3647c24d9654d478d98d3f53c257915a93253c9c9b59aac40d1b41d6210a65c9d722254527d3d2233f52c92cdc444a381a5e4fa0f3b2d622e769e852d53b4a936d5666a9793f1b5a91d26c41c9928d3e52c9359c9c49c93a7a4dc6d3b658b59a5324492227d469fa5f354eb0c2772529d621468b1624e96725558a31129d41d86d3 (by decide +kernel))
       (br 136
        (chk 8 3 2 2 5 16 0x04b9673507b41c97589164c94e24c8b25d520fe4fd1d66264a727e4b9673508b4b966a955a545491b49cb34f89d9a454a3a7124e89558a914c8e916a2a8e5eb52661369a8854d4eeb12e5f68189b59896c1d2f2ad270c95589b589721564b9363eaa48b65ccca32cc1ec71598939fd355894617ea79169dc95354f553031365181a65a9ed94b14bd52938ab2bcbf2c66b1b4a89f2329ac0c49d3d4b89de6432a3c7799b2c4766a8c8952664e8305c92a44aa48349d1911938a3e66ab0a99d84aaa51908e360bea92c422cd32f3291b3da8c8e84fccc4fc9e069b88eaa5191ed274d636b35ab3c4090a388a9465351024286d389952e0d23190e7d214511c5362153e2049b1dc8b41d462a53509ea8a6a7149d3226a711f583468a3264a926d124943e9024c9124694727206476365fcd493c649d97e9b1163ea324dcbcf6c3 (by decide +kernel))
        (chk 8 5 3 3 5 14 0x02c519a3ccd3526a9ba664c6762aa4797d332a27d06f95a7b59a6ad432ea928c9b4e9032aca3a8cb35a817c9d54d1c9b998712b7334de6b1b09d54a6a5748cccd35659272f1354cd3b390abab6a7aac5f936a32ce361625a97f3524e0626a51a5f6995c944d49b67966989124e440a733d1d44e66719102819169b6589f51893a72979947d1c48927298a7e53e5f354c9314fc4d53144d3269946bf0a324d02589669b9291926d5951c535525654d9b8cf27e761ee7a4d831da5592d2719a93598c6caaab69ea9a51a7653d3d26d4d4c6361949b1164da25332f1463d9024fcbf26d3217d63255ab0c4c830e622d31b448ab9ccd53a27699b3cab07d49cab95a7b4d1865995629a4cda559938264ab95a7b695666b1b19613d9fa623db2d860f644a2c9f1dd4695cbd6ac9 (by decide +kernel))
       )
      )
     )
     (br 102
      (br 101
       (chk 5 5 1 2 2 8 0x005ac7d56b340c5563a96a6a2264c8f6c755912ff1112cd3344d56f9 (by decide +kernel))
       (chk 7 4 2 2 5 16 0x01354444a50547542bf222b96799252852972ff539190b92051e4c9235894b254984fca513250a6b23929f2b14dc0c67bec3fe369287f8ff2566b1b4fa2207192a6288a032344d19639117caac26d018e92726c0f6a192cd453a6a4daac449a24da7d238291d415921371f1ec0e30367c94b94662246d2b50c9ca5a9492595c1511256a5095a153ef912a4b87f4cd3ec9092c8e3624a41b3d233dac60eb3 (by decide +kernel))
      )
      (br 90
       (br 142
        (br 146
         (chk 7 3 2 3 5 14 0x0a6aca26c97658e24cb0c88a464c888ccc9b4151349efab317e0a548ebf5d0b25894aa7902a5c652714a43aa5860df7d14665a7f5f48d1913d2e92ea0c9d9f032469d96f146bf4f51953d315060648d318784ca36519412869e9ec0c9ec3d2320691c659e0b31ec9b4ed867188cd45a5419aa4682a5f2b (by decide +kernel))
         (chk 8 4 2 3 5 18 0x02773187b0c9fbfccf4ac8fa5630d5228ebe4dc0c3f93367a5643d56b314f2fe764da4649c9b9ea262ea2aacf9ea9e227759d932479754ec71b6aa66256c29587312029186930c42a94c998932a990864aac54b3c5894aa1081aa55127d9e11556b9028d52cf2adfe64cc6561433d2ac144819676f2a4bf44cc5379ac6c49ca9678ff648658ab9eaa5055c8226370f26c549372b15554c0e634d0cf548c359a562a69b190cb808a948c54cc6422aec347c2ae7b2346e6a4d63228c5cc8c9b416572f05458655cf62633c30e6691aa422e6691937032a61966655cd63311 (by decide +kernel))
        )
        (chk 9 5 2 3 5 16 0x04c451a9432e66a28a54cc17502529474581c64a4a8e11e66978d19d8296daa995c1c57d35c08b3b6a6252c3c46d07618850e241a656641d034d52b5182a5330f55a332308b65a76918b19a54127c7b49d6653d3b1621ee9a9ea83430a19ecb1a2c6436c9e064f45355d45946599974349e422aca549c9b264a68b9556caa9157a682a67e999f53d4de321b47193c0ca694d4eeaea0aca1ec9929a71a187193c858613e2aebf43d4f4dd874d2966b1107d9091a58847c9d352353e4054a5c85d0fe388f67d2a29aa35a227c6794a3da8c9b47c46c9aa8d2367c9422d9f11818cf13543d9e6303dd0d9e4d9074ac844d52125d9e3d91b49e4a9ba3f036581a47d9e9ed2b11b80a569f24e5249ea4a4e94b4349d358d941103434d4a581941494a2925389eca5141c994252a4251e4b270f614359294958dcd6564ad2591b3d664ad1b06728e573d48c892364d91b0123613d319369565a4652c942e91ab95591b4bccf14f8da7f2541c50d494dd274d63620e7b91acc9a852aee9dc6d239288dc853f4ec8d83a7c37ada5b4852966a143354ed414fd3d93c0d8705 (by decide +kernel))
       )
       (br 130
        (chk 9 4 3 3 5 19 0x08d850cba7d48c815992522d5e07127d471b68b3c222a7a2c9f29d2307d9ea6566c92228d9164ca021271b5972b040ace6b1b48d42ab0fa919238894e24a3d8f949966539fc2567d20d9eaf65832e4a7d41d1e1274309192c9cd34283a9f5234cac41a475938d333c9748ca3a46b35894624a69cacb348d5623d3eb91a659893045a049f8da8ca094f47516297274d49b24e4fa6b1b4752392acc49c1c49b40926919f53559abd9e09924aa0cd49b8dafc1c566cb34d56146539fc80b4d921a72510a24c59a06cf090c9d6681b2cd348e4a7d10a05868eb395a3681c9d4348c59a473592a844fa6562136b307159a849f0e22c60e2847126e06206a1a36bf4589ac0c49c999ac6c8ec8d662765f9c5074fc942b693ced2350e4250c65cd49b59c058624eb31bc45a4a494e212a7d1be4ecf0851c483a372759b0c1c54647a7d729d1861a6479664ac9f51ac49b06d4d94288946ab1461f48559956cf1111664da648b2149f3691d4dc4e53f69c8d4b50df204127d373b10f4dc6e422147ca8690c9d429ab0e4a48d250fe4d8369a47d42b3c9190620ca39381dd1648a4e1b52e43d1b1dcfe9927e4dd2fa88fea1a422888da46831dcba8525aa392b0c3e566af68892c84a341c64859a64a361825e9b63a4293a65572318616661d0e4255c6e0224f2522cd32ac486065989da563fd1659c85a62ae4e2ad2a49d1b1fd2548da2a3166156b393916236959fcd324e699f5a28ea1572a5044b2d2346c58c1d42055b2d5ea19e9410cb95b3ca712aa527cab5c93d61a0240c46d3214d96a52a583b0da28d (by decide +kernel))
        (br 92
         (chk 6 3 2 1 5 9 0x07747d2527e81c64538c35064295c6c2a516045c6dfea9559a68f25e8d95695845a333348d3b15298a768cc0c2155293c8586a3 (by decide +kernel))
         (chk 7 5 2 2 5 13 0x0056d37a0cd450487a0689a1586a98d91b2a4a3978c71324d5871b50cc454a2619114a651b09f20a8d869594f26c8f28d2b6784cb0c8f11ecf09b61c3d1350c944d44cd529d916996184cb0c30d53218d91b1361dca726e6a51b0e4b0109aa247b61889a464d88b26e064dcab9a9034fb0d46958ab5991e20691cd52b23d9f19 (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 86
   (br 129
    (br 146
     (chk 9 4 3 3 5 17 0x04d966a189b2cede08ba79be6651b244d9661fd469f9435da9493a964785da6cc549e7e1166f274b15fa4c49a2207344526bf938870de8b11f43a8ca717bb7a4d922ec932eab31764abf5270a745926c50f24598a93a8d4b1718a5f8f612688afca5325162fc7f598c921462a74a51e44ec9d464844ea8d112949f8f2459464a87f25c8b28c5a2a4fd49ca31e53ac924252a229e946c714628d8a54937284a9458f2bf9da7c9983f91d3c8bb11d635f12628649a2c9d214a98ed2c3f9321324599633afc4e7e139af8f3754fc9d143459224e952174b11578ea64a529763276bf291324f5494cebe05137a2c7fa594b5309957d53214a5baa7e4ed063e283214e42eebf43058aeebf3f01e59236db4a545843c74b12152648d2e2e26c939381bc9bb191e9f8fe485175f054edb4b4c517170f26896242a966e22e931524c44d4c8871438b93294a9b31388a1cc499368898c620d7c1fc976b54cf252c194e23c871194bb6d8e8a5cfd3745c3f9bc39a829fa731f48a2d7eb702f3e932378673fa7e1fd3f4f89f28d522ba7927d3d629394fd1d22e4995f4767f4b4f56f23 (by decide +kernel))
     (chk 8 4 2 2 5 15 0x05549f2942ab91b694610a915b87d4f91a4c92a09da262648a5651d249552ce4234b713ea5a4ca46550a4ca523fd47227534a42ee26599473b5294729ca54fcc432d4d4ed212c5114292a4c88527d114a53b7e82e9a2919e4891312ea2c8d2622224ea3e98a24a24694e9f62cf432c9f08b8ba96b70ff27d168b94e45d6f6516e4f843a46a7bacf50a26d3350d3b2669329c65a66539113aa7c3fc8f99a7e117334a53f8fa62324a742adeaa1431328c52d2914e5bc4e875512652c44d165dade8660cb317d3b7e822d0ebb24d1a4d953235235391751cc453c9faaa4668cad4b1d (by decide +kernel))
    )
    (br 125
     (chk 9 4 3 2 5 17 0x0222a324c42ac49902561eab4bd92589322552691a6c20f234ed47b2c9c3e95606d2149b3eb2622948144fa548cb4491b1149d3ec52722769bcf52a22e9f93f3953a8e254ab27ea5a7e624c4236269c94642d7c2273fac866cf5564fa96c55565e1272b4ec62cbe6625e314954be7e57cf64609f978ab2349f9cb149593c3445d5603d92b5909b9fceab12aecaaad452786cb428ca6a533f2532d123b0a3686939363153d14324eb33313b2acaca1c5c50cafacc8c49a2f276489328c5192a3cccc9da6691a521f5614a552cb49d3e0f28d2da7114e4a8f29b21a0e2932548d44eda919548693638a44ac92648a472755c5496a529ca6e9f8bb28e2e4da5e08aa1c6f8b8f697a2c48d0743a5e9b0bf4cd169309348d2f45e62a30f62a526af6488892249afc9fa672f0aac526d564dc06b9da5b4b548fea327651a4c4ec9bc1cbd3f2c69fc8c145164ecfa41e6297ccd3e4bc6481e49d2e8ff6b3253ea32648b8979d8514fd9222e3aa753f4f89f26c919789f57a4c4ca26999316489d2453f49aae4f2510793936888c525258922245565192a1fd235d912285293c8bb96d0e2a27f1722c9328c3dd2c4995691a6c1d4873f850c33c5d0e7f48cf2c51423c9469f11362a5b2f0f2af1261e52d4f95697c9e4aa5 (by decide +kernel))
     (br 137
      (br 85
       (chk 9 5 3 3 5 20 0x0159229c4892664894e4feca85254992344889131cda49d0a4ca9454d3b459125193a224a23c8388a3aa914794a87731d2754c9d06f44a2cd12aa39a64ea469574fc5b9ff3329d0a116429268952cc42575549d3f2665964f61a0c442448f4fd27022913334fca7aaacafd428c9068946ca479e4a108b1466289629321969502d98b149146cf419c551ec8b274e20fd4b917653c86f478638df3144852ebb314688fa5e47c5d3f18ea708a8b2350a235654a8978f68b1bc7ea2e938cbb155f49e5f313a95d4cc45adeab0d08baa93a6881cd3345933557e91a22cc7022d926594f557e8a71928b5bccc8d13f31e63174285da243c8da42adca308b43a34d128644d554b1d097295637e9229782a94a7922491a091d244449226390aa5538a52449568842a824899c79468565ff3321a449268eced2b11249cfc449225191b410b28eb414fcaac76669ea769491b43252224c99eac258491236832f45c544e49d1d63e97a7e4fd2f276464cd3b324910bb31e9717024ce75758d3d3799299cbc475933f0919c8ea3ca95fa06d4390a4999c64a66c1a46792749ca2e4c65e8b11649a7a91a233f0f28f047904da3ca958a244991dc9323c97a661c49924c9d215392967e8b5b853a6673222a196e86a731f2fc931435053d39cbc8f4fc5f96e9fa22912964f25 (by decide +kernel))
       (br 91
        (br 93
         (chk 7 4 2 2 5 12 0x022c474913f50e94ccd4114750d3f4cc798ea1a990539b48d22d0e28479235214c62e94b144e5224c91214343a53314cd178ea94a09a21bc24e66978de8b3450e50d2f94c541e47fa991e45d261c49f9947907133952479423c89123c8b8bd7c661ec7112fa9a1c47d2fa9a648f10e4591f173783c95e9f9073d8e6910a9438e29924e4725 (by decide +kernel))
         (chk 6 3 1 2 5 12 0x01fc9d24c399224e852b449d879ec990cd37955264a54a5154ce1e8b0792aa35a1eba122a721a90a2d1d2344591b298789490e49a2e661171d4c89fa5e8b92894c55252655ecb (by decide +kernel))
        )
        (chk 8 5 3 3 5 16 0x0a91e4a349ccd25e9fa7243bf422eb3151554f44f9d86f4bc674fd2610a549273b5989bbfd2f24d47330f63fcc64990e2be6321d46a7143147878f91e5f93a3167e07b8ea8d2797852d339dd1c32e772f09d97d2f3f49d2628c974bcaf4fe472524a4aa4e12b0d5b431d2798c944e64b1d51c5c1e51a23aa0a1d651ec4991a3fcf222cea3d831cfb3b1150e897e92231c448fe8b8a88f8fe8749c7b2464a689230ce45a2a44a3a51a1c93111aed440ce7992b145264a21c1570b179c825cc5323a836916415088715512fd1494a62a1dc8b8ea35764ec7d276d145c8b9a23e90b5121e47c37aeca34cd0f43939525250931ecfe37d2c9ca93338bbf445e4b2759a94276871773f2764a4fca35385d947258b92324d17a8892a96a1c5c8ba463fa2aa39385dc551ab1 (by decide +kernel))
       )
      )
      (chk 9 4 3 3 5 17 0x0a5a7a51c7408b4acf62296a3aaac7c2551d7e9620b5d262efd4752128d4a4cd3d62cac95a6e52c4fcb74593f539564cd0e3acb0994ccd128d3d4fe3b23146117412555514f3d5252d27b235d88b29655d0c53c8d97151568b8ab22e938a8fd5283a92a4c91b1118a4a91a8aa4c629bcb12da5262a90a944ae7e4594a54562438f21cd17a18afd6d3f24d2927ac523f1513143a956e4ee5f335d9434ad2f22aa492a4c5212c576255155448d2624491ac5559333d1159e82953268d6c55a9e631d16229cd1559330d9183f656ff48d330851d6624352a9313648d4e999431fd26b108ea2e7a98a6694a46b7166918674992b48d222849b24c95244aaab32b99915246a184890cda8506f42a4c3ca244d9fa3ca5412b0d476468d53aac1d63a2de1a9965c3c6493e68899a562e528115fa4ca94d10c55b92a2dc4c52afd52ccd7613ea59fb4107d2656626526519173b0fd43946589164c951116438fac504be0e3efd4a53e155288ba4991a8b2656f33658994f4d12dc2ccb7b28952bcbb8b84c52b654c8fa68c341f4af9e976c5117a493268a9647071665887d518971bd260de9313e52a8eb309328d2f52aec4fc9e56049cfd4b1e4639bc8b4f9624cb2c1268b52aed272964c898d2d769394ab7998bb192a9176c512f2c4a51e4994f57699ade4725 (by decide +kernel))
     )
    )
   )
   (br 82
    (br 146
     (chk 9 4 3 3 5 21 0x00c73dabc4aaba3ea8c8306b97a3c8722c9b1fa5089521c833daec7eaccb715baf9164b976519633b139282a4a731769893a5c47b4c6992e4fa8d862be57a5efd30d772b04bcce875d96e618bb274c32dd8b331765193a2554f698519372d2756e2dc7d2758b230af23c9724cfa2648f2c28724c8b2768ec8c4c9178391e49a858e2567f2569748ca9054cad2e41a0e3d9461ed1ed31469f90a2148147a0e8b04992efd9f91ea16189922e49a5e9dbf414f174bcf649a554328ca95d82d8ee578f243926fd4ac8f2555609923cda4585b5190254b0caf4e96d176fd1fb072bd1d5b8b721c9723c51d3b9895b4ed4b9cbf430cd23c902499469d13a499f4524a5a837b4e4ab7e840d253b2b62869adcc331c7f04190e99698a34fc8b2bd6f1d2148ea752768c4c9b91e4dc8f4da0e2c4951f48f9f87d03e8af6f4cc6b1ee9ec728d072ed0e2964b8f27b2264148b18d0a2748b25cf694812e112ede49b4c9f444dfa3f60ea14dc27a0a90a6e264912c53a8f11e274faa36183facc9318e7b0f28b2bad3186a120c951fa6992abb10a458f6a727ea58539ee9ec51376198e41a3c3153b83a8e2e187171ec285fa4e916478f67d09d908f6c52544e87920cfa4aa8d3e414953144ea3aa3918c347485274a321da23f444ca31e58b0705d48e0a1ec9fa8aa9a2c45a8d238eb44428d1484834594648cf232a6c40a469d5bc0c0ba8f10a4ba7c2a4b147b1caf3e92d508579365092a43c1c4cd37b08874d843d86da978b09a49b4ea8d8afb (by decide +kernel))
     (br 136
      (chk 5 3 2 2 5 11 0x012a9bd84811a65189592744de626226899ca66a2bf4516da95c5421e7da6ecdb0cd555 (by decide +kernel))
      (chk 9 4 2 3 5 18 0x022727043e3b3191893aaca91f626c709b53e3a09b54d1344c7662bb4b493936fb12d3149398b1347d9a7f8fa15562c4e0a11a5de149b0599867f2ac8d89b463a085988ee49cd12560a5762a8ec4c4d52d66bee5ea309c87725ea190a8b2ce6289116359069f95ed11a2ab898c526262c8d371292253162c0e6a11729eeac5264d126c9d48d2f1274bda23465250846a24a19c93b13828176429790e898c30bb30e1e50e275f16b5da5ea1c5c268f245aad133111666a5e919464e52328e3e0cf1f11a4494b4fd1f359fc37a5e4e5454fcd69ba2c55916af89b463a4fc14f0fa19472318a689615565f138a899cc65ab71233eebe3ec4caecb38b91348c83166952ecc526e5245c8bd954729e7da468bb16422dd232465f0ba576731312ba291aaea3e147130fac321c2e8fa93acc69a0e52d105b96729486baa105d9676148499b6a560a48c9ca546991a8f8d32cd32d127222f4920d334ec4ca669598895acda2cd96c1c6197620696a0ebb30e0a1f65e2576d4bd1f4cca29f461a4e99c56260ab95a26b313383a06558afa9628d4b54dfe69cac8fc0d338ba2a1128b878ff4bc8bc7d3389aed2a4e5274a452c6f3fd2a9b94e30e1e8acac2562e53a665249f2973981c7c09dc5d131f9ca2a2825cd1315bc88bcbd155041bd565dccc8ba2b27a494728abda5e44c54b6a67395465713629030b781a66892cc41d335d8b32ec5d98a50ade0655c7c266b3314a722e065592b4cd7640cb35ba5f0f14e4ca763290e2cc995d96e2cc4590e4c94e264a74bd4155b1c54adc379325994e2cd1610f7597aed122ac9904490e8299aed2a24cb72ac872564594657e8f412822dcabaeccc2ae56a762c4c1ac8f2a47f20e260bf0f40c938ce429671350b0e62fd (by decide +kernel))
     )
    )
    (br 98
     (br 91
      (br 78
       (chk 7 3 2 2 5 13 0x10d4f5214d52521a8ba0a92c8c8ba3e27a8bc1d1f3d93147ca74153647c8fc5d05458a31dc8f24ea5a7e8fa86919ec9497e90a0a8b08122d7e518693ca4682a6e4b0306f45e1eab07f2069f9ed33618bf1c53322517559462a66b28c8691a37c5d2f1394848544aac559c5290d683a7a44c14558715fc951713 (by decide +kernel))
       (br 70
        (chk 7 3 2 2 4 14 0x003ca5ebb9985d8e6559e64649c3c3c9270710748d771728caf083ca5172ae668b0ce0ce1c62e88aec8524d4e13138a7a4fd1f9ca22bb09e73215561651f1e4855191757837214a308520e7aab41c41abd1545c4c44d3328cce4a4f228c9b2262d27c791c51627d3752e2e19b1f4e52345e0b03 (by decide +kernel))
        (chk 7 4 3 2 5 15 0x022c2ee0e26f17414870f69998e2623e5d1e6060e3032d699a2e82c4c82a0d16a31033f9465788ba0a88c0d169f21e7f9fa246cb3fc7ec0e3e1b50521c8b83a1a9b06d499135790a51836c4d16ab0ba8b90645e622db054864a11faca8a91d6c71127251263ba6317839314f420bf6261e51321c1ecc643a2e5d42844cda3ca4626aec92a0e87b2c0f73f36914fe0f24390a5d518fd48d5ea1 (by decide +kernel))
       )
      )
      (br 85
       (br 146
        (br 137
         (chk 6 4 2 2 5 12 0x07b1d4a9a729528c509922552649d1e8889343546bf0ada666f52ce6a0a72515332a61b2b12aa28d25489faa665a236d36cf44f5657ea3e86a14388f6428d224e622fc4a9a5469d (by decide +kernel))
         (chk 4 4 1 2 4 7 0x027a8527e5092acb25e99a8d2722e9d (by decide +kernel))
        )
        (chk 9 3 3 3 5 20 0x099c34ff08ad1529545554c4e22670d3349d5450b130235a242c9d17868451a48b3348b82cd165e8f91e8d23e97a748699a4ea16273908d1dc91a766691b3d4cc27aa73699a468c3236672b879294cc948af28e4613f4d48e67157d82be7f232664bd3b30e562a6470f868a18ab9e54391a9d3b131235434e67a4d59b333fca38f887a353308f428a74e4fb4cd2a508a74e5330c640a14a146cf49c91a42a2626cb0bb32c9723c8525445a4ca74cccd958949266f9892b4c49723e4e4ce5e0d19da7a6f2a73f14214689272956888911295a089c9bd3a428811ec691e4931433d53cbc4b8a125d025051242916478319bd26272a29bc42912a2aa29cd065e10a939f82624b99d45979bc932154f2b1129e8648de8915d44a2e5e4f48524e7e95ccc49aa69589cd4d2f19ca3689864fcc753a6727898934cc12a44a773d1de5618e4b946892849faa461a8243a143d90a51a74a789cc43991299c55fe2eca71422249d22d3f1429dce5a24bd3f9992f53c4c8aa52ff8f84cc4ad161a1a63d95e8928c99a74a19c90b13061d362a63e82a88c3215139c8a892d4549d4f2b4a41122090b3989a531f8bbf499a7a53a6a17e4a90afd4d41b6db3d3361e0851ecbb34a548122412f3f21d0a3d8e2348eacd535f6256bb095a553b65c3d2327a8528d1722e3e057a5489a2c8d2b28c9fa8b2f12f29d0a51cce1a24e892832b47d3311242830e4e99a7e45a5e3d91e89a2c3495a428fa66a0b342cafd1b5121bc552bc1ed2f4fcd28b4acf62615f2322d3527a3d8625d94f4595f2f28c3ed331f6a3339a65789528d0f45a2f2b14e51a2e45c7c4f53330c34515335e61a14e99aa32f4fc8f2bd1f0c2bca2d419ec4d1b11 (by decide +kernel))
       )
       (br 79
        (chk 8 4 3 3 5 17 0x030c9a8e2fb01d46949beda69522e9ac0d1f20e48498c5e0621a694d5f68fa743a87ec0e0e40c8b478f61edf6a10fa81849a464ec95031f44ad032b694a66c321c4cc4f1fcba4ea2e4a7183834c9b928fa4588b8bc0d1e10e7117f037e84593b07d9ec45239090d4865e94bed2b26691a42544fa07d1d4873f4b8fe484751f517072427fc7c45822d299ea4a9197643036588185b4ce0e8ba2a8b47c4ec8921c8322df70d07db4d034a51f2e90622cea7d1294c51f81bf546a924a9187d13a50890a4ce24ac1c91b2c45cba868ea22ec08d2371a30d1f51245c436972f48d2941d1a07d8bc950d4d53aa37dabc11a909ac88b3495274246d322d9647c1429c5e0608b4bd2920b2c7b275f6a7 (by decide +kernel))
        (chk 9 4 3 3 5 17 0x086bed1709386a5489a629d07ea6c97095cf51537a3c89cc5fe136d33ed0e458979bc3f936fb23c3ed970f22cfd40c45c4d268b87e90a45a4cff1f644d168751aa411a868f34549c5493a2233d46c4d0f97a064fc47e7b1340d0f276462354d01fcc6cb87a6651cf43190efd275fe2744693a4aa8c8f8ba9c6588b275f68f88989845c4d0f08183946fb4988d0639e9f5251469391811a93839c418d154693aa323e2eaf12145e06131a6a7b2512f2783837927134548743d1749c28f314b9d5fa44c92a0a44d1726d1e38c1c2a8279c626fd5d90a0753e90e970fa8b24d0d27a86a2643d13438fa13d459272543427f3d92a1e8705d459271383a1445a469484fcba94a4c9b10f41cba3ea2e421fc9ea1a1bd0f31a523aa2c948a23a8e29789b2c206674986345a5612f2b1167120d7e08796c7f20d264bcfc9586f9893f43d33318971fc6f2fcea4ae2e8b899251c50f12e5d833cf6624f6671343bf55210a6b1fa49c4d1721c21c7940a854e20622d0d9b8889962e91a4ea91e4888a12262e3ca2a222891e67a0433aa2c3aa85fa22c7520a8ba2a893e84e47589a0e8986afc26e0e899161a4752ed1242a3c3e94d18c85152919f5299e9314a4a97e8679abfd4605122e1f4d02d89cec5fa7b2907153c1489a1c4a55253a57170379c4872e9021bc93092c4e2e37a4294a2c9b035a768b26c7d429f68754c1c3694245a3c3687921dfa7b083a1a10e26694594e7fa8d3ac3 (by decide +kernel))
       )
      )
     )
     (br 78
      (chk 9 4 3 3 5 22 0x098a4e61936999a638c344b61a94bf51d083ace628e83f91b1747c30cd35990e5884f9a2619a6b3b2c1d2f8691d7ea14579464392696956388b12cc9b22c69936a3162599a645d961a5d4129baa7b0767a2611286a731355afdfa9505897f0d29df6698a393e61c9c254ab1c4a793cbcff51a061a30f11d2559e64c0c0bf68cae1ec313b2fd2b61c35fb351036792928d174b53561a4647c8bdf495cb5234a90f0bf8fc0d1d34d13226ab48c839fac3186999e8325a64c9234fd2b61c1c0e261ce48d51c4e1b051a249d0d67a9699a8e161a9a9a2bf635bcd1a0a932712f3f51c9396251ced3361857952c92a6a696b94a825191e99a2ea3b0da630c69c16460aabf1867113794a8c24ca35f85fa4d622fe8669a6a8f19249a6c26a408faa3102956790555d332a4a74f53528d8649d3f27e95c7493a7f174d451813c5e3ed2d3f45b3c4b8fa4aa7d7e64bf60649d0d34c17e9ca2e4794f0325dfa51da6998fd34c8b9f83facc3f8dea728c1fe56bf23e4e49ca3bf5415493f28e46c32bc34d625395e54b26261278fa6649bf42067ec3324a34bcaf127324937e94638afd5623ca311e3dabcab0fe89a964793e51b0c58b3c699864c8d3264ab2053526d46bf7dc9438889a1e909467a7e823e6303206fd9a87ec4d1f48ccda3f1d8293541d1f45c44c9a226c39ec154248c999272649b91d942cc9b91c14388c34be470f21e34d6725eab4fe72b289bdad1751ca3c9c6994693cbe0a99c4e1a11749c93d4d3110547cbd4d8694243666d326c5093657c8c438ee408813d9364fd1d07749d227b26c4d9227182c0c4888f18669a0a4c90e4bd3f1c4f6998872650545d861a50a7a13f4e547869957e284c92fcaf55c4e4ab7 (by decide +kernel))
      (br 102
       (chk 9 4 3 3 5 16 0x0259029912a8b10745d334a899a561abb08b8fa49a65f641946af29c41d124448190288c3d0d26695c1c3f65296a1a37a63174aacc47d17448499fefb47d174b52a555054d48513d88933838a38ba55664695ec908892d45c7b1f60e9559808d91d4532cb57a7c1f72b1f69b26a8b3894f45c2ed1e65cac369dc87a6d3208f5d9d4435f6918fb43d0548eb6539278990f28298a729ec4dfa9928da222699cc5114b413299b2e1e2569997671282a8a673d88cd45785f90b0d0afa2a7b1351a232721e0f64093257c3e22265969b037ccc5d8d2a734499878752142bcdf2f47c429414ecdf3149c59ccc9c9fe9da833d8992b4e4d12568fa4e99a7287c362efd4a821f355d85dcbe4689a6422e67519134a53143dfa9a87fa3e91a1f61116598890f1167e927131fb1757a551aab08fa4e991948d0854cc760640caacccb387843ebe91266463f442a648d8984293246d162e1354763e939230324307127488cb2ed324996657c3c215222153323116359264c57d488aa5791b139e827e0e98a7b232142166282a7b031169494182a7a42c4c4c50791850687058193142894a6f0521626996884594e37c4cb2d541572f89c141970f33a153510f5d90a2729b916a5c14858990743d969986adc1647d7da2628e2e444fb498958a5320ca4298c88a0eb3264fb2ae4e48d072aafb2653611328d4e2e7132ee2e96994995b8584eafb29e6ab1 (by decide +kernel))
       (br 74
        (chk 9 4 3 3 5 17 0x032c92b24991135864a4cac467851596b1918991234bda657926cb06d4c94665aae2632d3987867c9c48da63fa7e938699f4cfa794b4fc9fa5ed319f2792ac60e226cb24a4dc1ca364cf41c517a48bb28cd11395385d892b6942a79547d4c926b19ea344949f48ccb5089948c91b2d6245c65a5691c9499698a4acc659669dc951728d932d0a35995622eab6991a4bd171160f2a393936ab7d8972ce1e2be48e4e69a2eb38384990eb30e65f86591e65235763ec8d21c8f99899c1d2559946cf1116491a0eefb659160ea3497efb5190aab548fb04b90df691a2e499663ec1cbb2464bd3969a661fcaf8984990e3faec92b4c9ba261fd0791abdf61614e6b248a6aa72733387b2c3f9f65587da0ed31530f65a145f810486a92267f234af7d90f4953365843bed768f58843d164791abb2ccbf266a31635fa4665966ab1763f88d1fc5a0cebb2bcbf89854b2cbf2ccfab14cc34081c7d174d52f33a5a8aaed4624c731fc6f0ea438debf21ecb0664ca2e24d3561e1e45d7ebb06945a2e8d5495e2bc931268fa2c12e3ea315e87a9647d46991a29eaa251a5a265114d54b95a621cd4324c23d17338787fcad3149422ce69c8aca7248b45022768b7fa231f89aec87b2c4087145c9922d1354acd560935f95e55a853efd (by decide +kernel))
        (br 70
         (chk 8 3 3 2 5 14 0x0051c5e264dc348a88bd153586abc5d93b4b59608bd1546899562d4551d448faa908728d155b93d43d561347d8b93d1548521c4395249a2eb789a8411d0df135d8f2429164dadc7faae8a4bd0f28e6a10eb722cbb25a9ba8c87cd48550b4421f235590f22c3990637a523591f2455645c4d6e818205fa4ca73132268babc89adc659174fe3f0309fade3e17455cae1e08a9cadc8b4f6262dd3d2660ebb5086991e48d4e591962c2cb4c9267d0518fe4d9f4551b5071a90a10f6594681a9d070da0da5dce4aa5ba64859ea856305 (by decide +kernel))
         (br 84
          (chk 6 4 2 3 5 13 0x0244994c62683b0c97b3d1714ea30ea4f88710e639d6f20ce45c4d2f92946710c3244ba4c88727c6f2664a7d08a97946898ea55a243f8559368733841cff11399c3d172eb0d16a1 (by decide +kernel))
          (chk 7 4 2 2 5 14 0x10f3fc3d8d6438f3131a61fc6f4be268fa1e30a338e687cc489a248345936b7099a3e9dc960e2c7274ae1e2a6a0ade262e26992b1ec6b2ad14918b926b31267d02f4ca0a4390f41d1345c45e0e9f59881a268e9eccb26c98876206c334d2f10392a66cb33826a4e34e8a8e9ee2e5d1868fa656e11faac749790f0f0c33aa7a459331311f37a5e5bc9492c5d56a12265594610544d667128e4ac9 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 127
   (chk 9 3 3 3 5 19 0x069953110a32b65226697a573f2db2188aac55a0e94a460a321a371148e5611b4f97e4d94ea69f54590b2490831e328da5291aad961568d519290a34fd348d043cfe7a046a8e369fa6aae222534d23631d1a4ea8d4b350a129ac32565250430cbb314b918b33a6c8531099b1d46147334fe43295284f642c527eb5648999725adb53d5885296261ca44a62e314959a894d1c2c653171524f8c5519624acd6da8d0a318b29293358b8bf68d34648a12248d2542ad3ec59a85aa15a33d8d9352c5294844846d9ea9a0cec73251ac56588d11a4d6daa508d295379482551aa32fe6a9f89f2762969b6d90b149f98f5526a4f8ab27f3312a34ca34f8fb2131d8b3d88894a3511131699162b24fccd2944e7e91b2451a2691a94b12225153d5642cdb531648998d34f8f69fc45415284fac2d3465632124213f88c85234a48d5054a6492a23490a946991ac927e9f989631708610a511b53e46aa40f6a0d0d1b534a0c854ad156c54255462a49f292959a852546c716da4ac3175360e26b678888d1d444cda4aa94b12c29ba63172a55a28c95a6a9f88cdd4eaa928a31c45d3e9598ea3468c70f651a54a9888cb44c8d56aac2e48990a2646c4a6364926a4a517bbc449aa569080c4927d5cd348ba4299a26c7518c727c7b04fc84a951ae428e229583889b1c7756a958a4ccb412a5ca0268d051a1331718a50a5e4f533219aa3218e8d2e418e7b38ab462a542558a46cf463b1297c662244444a0291a563ca2319107222956288394690b1e332d2363164246e32232c588cd54a08d96a431b0fe38c4490c659e27b11485921552965a8ca4228511264a39ab1d62cd (by decide +kernel))
   (br 103
    (br 148
     (chk 7 4 3 2 5 16 0x09722c3894b4651a11b0732e9a888a2a971717e95888afce29ed0c276b5a2e95a05474ceda17e9ea068b1925e2c89f30e96065974fa8f58932a909797932a50b1b694ba6887e04999e94a9897f3592ad417ec32ac5d324af4ea6a4d45da7e9acc51113540c935da349d4a92f4644d52f33a554afd (by decide +kernel))
     (br 145
      (br 138
       (chk 5 4 2 1 3 7 0x04394a559371b25c25c90962a927a92a22955a93ecb (by decide +kernel))
       (chk 7 3 2 2 5 15 0x027d6588a9a9acf42caa94d702b120e98cbc584854b93e32e6a27d920871dd3d65cd51a11a54cf444cbd214c88d25c99588a927c9b2b232c55a155246936b1162c90bb9789fcbd3d6584da7b591365dcdd174fe37354a89792acb08d4ec7f65936b126a3eb244bd21988fa994ec3426525a893a2c4b92766b2d2948085a91299214b18689a8fe9e91a15e5dc352b4da6449936854a807e7f23532bb24e06cd (by decide +kernel))
      )
      (chk 9 4 2 3 5 17 0x066871256b5a1c952d43496bf4186819556a2fc86d649527447a3636154262bf4bce34d25430e5e5fc353246c8b2ecaf2744888f5c8f64fa54245525dafdfa3f48f049a068f92a849d2bc255fa8d13150d25398af2ed26496069966cd4236364c84b45491aa4cd52a92aec2555ecd0954d48568a4abf7e8958ad0427450d351592a5a15f014951926ab5978fd3c82c6675dbf52a4942bd2a53932fd2151923d9aa526a15e2d4af3fc9444a5f352359a038aad7e41c95fa494fd8a8559cc8f1354c9524aa7e46a4c8386b241b40fb6d478f67f2a43fb364a46c29687258a88f968bb29b1b4941fc8d8dcd4a9868b2a72a6c35352853211e66c950d8cac425e5fc355217572206b108b5c9925d8b13fcd4af1c40e3451f4b9998bf2bcd21656244aa45d9623d90a9b1359e8af2ac7b27c44cd572fd4a85852b38936136a0c867a0719a936952161aab21a459211fa9320d2aaf12a1224aa2d562154eb913586972b11034895e1dc8f58c659a2562a24ac304ca7619b63256567192842a54899ed0c909338688525572a285fc94b9172956692527c993367b350a1986432c64a9a84f9635f5454528b2f30c4a963358683ec950d9e912a90a69f64a4365e5dd352267a1f5621f59b195a85490a4fc54b0bf423cda214fa979364aa5a5959b250cd47c654b11 (by decide +kernel))
     )
    )
    (br 88
     (chk 7 5 2 2 5 12 0x011ab91025494211b375cc5c544fa605592a2a691a8c9f61a8a82a4fb2507f5191b2ad1f0d2662e07da68db2550ad4265072047b28e1a47a5a9d111295258a829551154af8888f8b91766c94fa2369541c8d4e48aa4a9aa8c19b3534cf62beb51229534e0ea6c444d93a468b226d9a26c8d174fa1273fb2d2b238686387d4f94a4a8938934aa962e26e472524a9ea46908a58bc549391a8b92a8ac355ac9 (by decide +kernel))
     (br 136
      (br 97
       (chk 8 3 3 3 5 18 0x13f25d1926a31d2f2a50ab94540ee38a1cbf2243889fc3417e7e8569a0621cfe4fe1e9310265895a533f7ea5a970871a48120d0a9b548854bc94a2e4690b134841fa86902a92350a38a1c7b53843d1a39912850ba43a2687a5cbb5586b214bf0333f9121528590a5e5fc6c12f658c67e970a725c8942b4d3e2248522e90a5a2fe2a1218dcbe461c52e4f47144aa48dc0c2a51b2e92226ead8ff1b42a7c8d51b1426c4b8fa44aa67a11a43a5d1b28c4fe469589925cbf4ad0351090dec895f45a46aa45fa5f1927e97a365fcd49b8e2a8a6e1a102819529712145ccea30b7cfd6334a8a9b145434e2999285c88da7ec59e91246aa62a09e4bcfd1b4553eb52065493ea689a9a60fea927d355191a3cae62a4852f07d2448954896cd53e46a8d8a13eb94644665b131658ccbdfaa5 (by decide +kernel))
       (br 134
        (chk 7 4 2 3 5 15 0x048cbc6291e9f2d490a5e4995eab45c9593e44c5867a254aa96ab2a7a7ba2cbebe25eadd146995e5a937254e5554d67616162a6a8b26ca92bc3db1d564d4d321c6d8bcfc1575b14737448da538d3315255691a2ac9f1f5175ad3492a72276a3c953999a7a2be4297c1c5783ca8c2553e3fb1c4d92654abebe1fc9ec6ca307b9fabd8b23 (by decide +kernel))
        (chk 8 4 3 3 5 18 0x048d290daab1334fd963d90a8d956226762362a55e7d91c8491a7f2b1522a4959ea9a24c5113e549f52f28a51cfa5165e7b152ae92b235693d0f7455a83c88a22e97b4c1a64da2ea6b28554f90642ad014f1aad30b141329b56a54aeaa54b2508d254bf4bc244a936cf58b350226425fb169a5543daab450aac870ea52561653b908a6954a58bdb55a5b51a12b2a58a690ba31d1b452467b15091b88a5548a5568892b57e89955979154fc1b67e568faa94d4c79ebf44be8a5144aa469f8aecfd4d38d0c52a76839654ce4697a6c5295f3592841c6d63ab44da548d4d67acd (by decide +kernel))
       )
      )
      (br 139
       (chk 9 4 3 3 5 17 0x004fa8e5a40b14fd4c45094e4e9a247a4228a8948d1551847a1c1ed8a5aa628aa8d1a1ec9d28d239289d21a284ab29c53a7f2f3d946284a38aa35fb35135508a12a49f1760e2875493f0710749a46a323446cd58a053a04f6fd41d234c53a20e28c8fa38a39189d9ac948d14b92c556b2924a23cbf1a2a39a8a72fc9a9422fe4b3f14192a1b077e88105d318bf4ad2341ce34d10e939465f898a032f2fca320240a266b0d5aa640be3bcbc7f2a49cb0a3ba7c2be9f5367227c8d2765f350ee4893b255193511b51d344f9029d5a8958f642a9c9f12614e6b1dd024fcbc8f13a2031910294c94fa1a47913e912758a27c7f2748f5ca8c5865a978ee404c520683137e84782fa7c8f236364d440cec5f7e89f2448f2064aa308f83c862aa52421dd2b09f54c1c09f619267d2742553aa383845a754ac5131549a691869c85295043f9a6954bd4aad1232f92752a0ecd9287f01dd3e45a948523546448dac5052a569548e4acd9a89fa0e5649ca7f07294338a327d4b4994b15010a324d5227d2f4ed5e56820d46c5097aa682439f4ad52c94257795248162b0a89046a244493ea580cd5fa3f49928ead99a979a7352b449d2f16a47d6efa2b4559395187156b1443ad69a08da8cbfa3d349799aa2d6e6a892ea93a8a9a8a6ad53534e362fc9534e4a26b1b49d395182ad6a6d56cc49f93f4d6372312a2a56a5348d895b7ce58a4949569c1e1a15998c3494a429da82c513f0a338cd45f96b318690a2aca70a323e1ab513562a94bfa6c6c988afa8c69c1d212fe9b2510e28d520a5c6d46acaa50a1874f08351b154a14a57c047146810f496290a46a8d12112a3031522a926a157efd11b516b294a424aa62928a5a090d2b33112a8b46ab62ac9 (by decide +kernel))
       (chk 8 4 3 3 4 15 0x089a8b214fc23699a7c95abe0e9fa5e89c948dcd420c9b9886395e4dcc55a30ca325e9b2b228e9b2727aa95a89396a54c1d3f16593c6c5964e9fcbd2a2c22a64e9d9fc4fabc2beb25349f48a8c2be7b072ca9e936ad628539fc912bc484a33f95e9e93e5f1563393d57a7e99cbe8a2bf313149d94597d364a2c29ba8c93a673d25456499256ce5789ed667f1b0aca5426aa49f8d98199a8a57a7f2f14697c966b0d206439031813fb067b46d365384960e41e1a7f1472f5680678693e36518be95a54c75589941cc757b349e87f2bc4295a9f658b3cf4a909f53d470d21aad8d857a8d134f64b15 (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 103
   (br 129
    (br 130
     (br 146
      (chk 6 2 3 2 4 12 0x033459d66539029d04facd9a29c9f204c94e9767d03e84b490ca684ee5d1a53a538288d29d1f53eb93441bca72053a5d834a749f4d572951494e5432cc4d572c3a7a82a5 (by decide +kernel))
      (chk 5 3 2 2 3 13 0x05242369da493e8b294a755573353442e4bba984594eb94fcf529 (by decide +kernel))
     )
     (chk 8 3 3 3 5 17 0x01a24aa6425696a5052ae45b9733d2fe6a64c7d0f4642e6668f99230e5fd24529612254f458a52eca32cd2a5fc066a17659a54cd2ea2ed2a66a941734ba7ac2286715fcd42a5355f8fa4d59a5293ac992a3317127aa91a5552768a729a82a50b55514a594f66cec5c8a346cd602152991d451932225594ecd4328ea449322e4c39aa144cb3662274a928cbf336320ee0fa8b23c9f5f85d5196e49aa4b91195b9061265b89aa3cb7a5a2c5b9671b5f8d1519929d132cd928a5845a8e6b0110e5485da96598f35d2a4a74482dcca875ccc43e91ea794666c94369121174591254adcc3a5851d524e8f34b51c654b1d0409929d2642657e719285fa74cd8c88fa8c12254975665398628cfa5dc653152852c1d3149454cf4970791bc992960e1bc999eacc175524fafd2b290b930cbf93a6614a5cb363311 (by decide +kernel))
    )
    (chk 8 4 4 2 5 17 0x0952944a5114a8a65296e8b04c937354151a4a4194e6994447b4a9172554a10a5c9364494c950b92564b35017f632c7251c4e69582b4426a732ca9ad0e4b1726aad92b0d5585f92a9912542b243356d92a628cca51103ea8268a44a9ae45ca556d92c14a0a944294a26c9d264bf3464b1d59c6c9489d264b91f4818d92f80a3227699b44b34a6624c5014654a4d61ac314196a4a5298627aa7c96a61469568846d045ca94254c951972528c92656628ca5acc255665d97f4113b5991ec992a86254a52e4bb99c6c5fa0ac38b8a513d4ee3699c947104ea04a58da54494bb30e371794c1c4aa228e91b82a0e86b2c2ec8b50ca329c9930e369d899aed1b8f8cb30e7e294b91471f4662e474950a94a89a94398a549d475571b04c91b1b456628cb0da2ff (by decide +kernel))
   )
   (br 100
    (chk 9 5 3 3 5 20 0x081a571f4fd0f2268dcb51502367f33504a554e264b656166a0c4eaa8ac4422653a56ff6395244d1ba4cbc47d4aa2a2b2915d09f22ace8a2246d529132cc83ab297a262a71328ccd2eea9913a2df52f9c8d34bca32ae524a682a5045a2a5e46a169211aa32ccab5062b1713331e268182ce5703456ba087564e299a831354c74186a325dfe4b45d65b2b4544be5689c455228c619130f09f8ac7c15b54c6d294e54669c1c9c9491112bc47cfd5651a2436a9211512a545953138b92b23e44a9a83c5c126a32fe9a2a53989c444b94a1c61ea48a7117178fa0f2981b1432c8db0dfe8a89695b130592b627110a34b44bc458a42a2b2b54856bfc56a2282c4cc363889a2aad41529599059acf429e066384290291598850c4b35294b4ec5493b818c54ec812b636a323695a7663b0cd307115285205224c857672932829928c9582d9a6438e74b46ca381a7d5ab3139be8ee95a524a55a3e83ca2c9f17d4291e3a90e97a26ad0d344c933c88a309f69230d031dc8344c19d865993e949f552a5051d06366998687c562e044d664bda68a1161f49921ca35992e3cc0ebaad20440d2e9d1172dc870862ea828559aa48197927d52a58e848a0a4f92e859ac94978a517ea931e7e14a93a6ac3276b32242153544889a69479d93b4dadc5b986bf8189f2832504e99a8b4495241cc55194e2a54b0314a439469797e4cc8da772583b0c1164c8ee49c749f2250a27c8952a6ab311283b4c5f94a3b912ab0a9a294b138bc044e49cafd8aaaa6a66a8a1575b18a1135bb5a9c62a8a2c3459fccc46932c328ab3898890a491e53a2c34d16899fc4ca31a69cc1c87c54b3022ab56646a5e61d1525043a9c9d6191259cd62f0d (by decide +kernel))
    (br 97
     (br 136
      (chk 7 4 2 2 5 14 0x0a325c8b2aca91b427254cf67f13087d35352a6565d22a9fa5a2a4ab58d3b4567a27b3f89a3417ea942c6425e7a5197e5482aaa292eab9f966852a6270d12e12e9f1b48b21427d722fc7134a444fc8b4baa435a065628c972fe1a2aca912f49d2d4ad529789b141f50a9910327631cb36166a96a7e9cc1572978638fa54cb440ef254b16261feb92a2ab859ccd399f91f1307daea7e2271727d0254cbe32a5 (by decide +kernel))
      (br 130
       (chk 9 3 2 3 5 20 0x00ba97c4ca712e3fe832b08727681acd6e349224bc95350674ae7e25d07519562723fd03519572b12f2541cd2b902b88659b897136820d2221688b325d154966a5243911bada2b3554456c3948c951d3a8d14d5394c94ea104ba7f2b7f8ba5ba0e9a88acac4bb4443d2e2fa9c9f41d721335b40d0f24ca70db3f45422e7f1305917d8e3693e44d2b46c6f68c1d428d1139f8adae4a18386d045a847d9fc9492a5627f2b495354bae6060e38552491049e973d1a187a2e9fcad074991b4acdeb9032cad7217238d24508b238cd64a049ee30f958a4a56a9c3d3f89ae67a12b87a3749839743ea65660711e4851f5664bc94ff12595a37074fa748985c9a53a559421547509fa968de2542a08479b4d251a447d68824e562fe37074f92702ea849f29cb79fc949f8489433da6cac29ca19fca606c515b958bb46c63967139696b8a92b40e521a4b326440cd2c8af21a6c26d52463c5d1dd16106478ba394a6920be459064bcfd0749ca72730f4bcad90344d074bea29927c8790327d672936a864a4aca10be479b5491dc8304d89bae9b47792a53031258192583a7d8a22e87a2b2b4744bd16518b33c93f2522645d0f9581f58e1f5671313f1b9683baaeb594422c9d0749f109e485928c50162b495c88d8b32149d8793ea4ae48794f2568da870f50c966aa5 (by decide +kernel))
       (br 142
        (br 82
         (chk 7 3 2 2 4 14 0x028c576a295a82979471661675d204a9b493b2b5062613b2b1730326d472512b2f6a931e269aa1e81824d2f878b389d753550cc45970a1f69a5c5290ca61ae84bc4c7923ca309d8993e47946599f5020b299d3f3290a3ec4c204fa4da8d521e4b35348550c6499a769893e2048f4d49b519734bcc725f192ce2701 (by decide +kernel))
         (br 70
          (chk 6 3 2 3 4 10 0x05167f1325e8994613a9fc4ca34bc653509ac0d2f010a7284a31c4b91425cc0c2849b3450f0f9acc42850f18f134ae6315 (by decide +kernel))
          (chk 7 3 3 3 5 16 0x0711f42044195952a8a6a1024c9b49726a50c7940a26b327ea992892a04a98c821d33352a662a12e43fd0f98a0222654c7f28c9fc0d0f688651f5534b9290a1252586f0a29b164714baa46d15b4fc9923c7144d2e1432520c9b23e623db44ea22651cad193446890e959034cc5045745c6f5994ed127e558df2b89913979472540502081a5d7e9794725054d6ca743ca368943312e498c0487ace6a9d (by decide +kernel))
         )
        )
        (chk 8 4 3 3 5 16 0x041d531711b4e90a9ca7a3e83450a96d550fa684ad0a41e5a1d4550bf20e0e44cbf59a164ad113a59c045150f8688550a034d8ba642a58a4c49587d524a78ca632f14995a0640855cae368aa8e9a56d2f266af92f24da6b920c28d0f4bd732b272a0a9228a9f93a59aa32d5cc4c31e5e4be1e526730107d43e5ea114395a4e4ad462ed4b4aca797c643e9432074b43cab20d5241c899474940c962ea50989ae5e5f827d322fda25ccc6362854a8a9034555b0a1456925ccaca5a369992b9797f0d4948797eb31724ae5ea58bcd44ae322623ea2a5f1ed424653a1532b17e51c0c3ca058a1f431ca98c8c598cbc31507a4a8ca5a56a15287f863a2aa3274a583d24a7a0e4094626b1b40d2f2ee97c1ca34e895d2c7d2854b250a16293a9f88d839660f64727c4ae1f2f23ca595695a8c8352c662f29 (by decide +kernel))
       )
      )
     )
     (br 127
      (br 82
       (chk 9 5 3 3 5 19 0x0a5c5c5ca92948b927e9e4c851a2b4b053e931582cee2e99882ae52f26c9f2866ad32931b14f4ce6a9ca3b030ba8959bd04334f643d172a76b08b1b4a95a9783ea2e9551d25761334a95a3d94ebb29aa2a930329a9b89740d1b22eab1e52aa36288ba8ca7015345d760a7b4bd268da3a51aec47e6a8ec0d335ccac0b756b4c25a8dd2d3b4ce2e1172d95aa31414aa4c9795aee9234cbb08ba36bba0a5529628870798ba2aa34bc45e5a5263695a73055cc1c29ab9a792924cab18e9496e4093e8705ca2d2931c8a40a8e2e2dd4f22cb92764ee2e45a8cbb08b5697644906cd8188ea9b4f0509128b6691751aee56256a34bc81a2e362524393722c9f2259b0304fca6071b53c6428cb9506065d82e48ea535d5048769a2d0326497a9d8e2ed0328c995490331ca7284206a321eea53ae51b9a8d34cd0327c81a568dd044ad765ca37354acc42ee322ca4fe23195c94225ab9a48446babb526820aece6ee0db398e91b4756e4e5771931426575c1cc549263418185d946b906112672ad224888a594695c663a5dd3f96c5ca1a7e4455a40d0a44a9c53cc48b92f53d24558fe5392e439494b55a08b44d24a798d04226baa0a658e06f5d98f19232c5408c72a651a3e1573928c8ad058f492f61846f44a0ec525623e479472d8b96188a2ab903d90e435d89921c4caad8f314a843a2d3b08bd048ac518aab11d504a0cc44ad24cebb23aa4a7e58d3f4b682c711628a8b8ea82b72655313 (by decide +kernel))
       (br 85
        (chk 8 3 2 2 5 16 0x0474c54d4cb46c048c6c9d44d6e6a03dd252a5cc162a9ca3ad10aaa24a493e68c566b330b728c526768e89528ca19ab4e2b1721e8b8c58890f23abb22d2627b1b9985098a5fc6d0f4442e4bf8dd0ca317254a8a2e4a932cc74287328d3a3453362a269a4cd29504cb9f8c728c954b52f2b28aaa89325cbb4fc9912e4be7e56d3f27f2ba0b443152ec727f178288d9bc8d05698b2f9fb1c4fcb944c5c4fe7a62aa6220b9b2c5d414ccc59689fa0a5688d3a93ad15563a2763465e4291a9fc15334762b130c7539522148d50d3b22694cfe2e1d5a31912b8d8c7274a9044d16268db444f43452b79274854fe2612b2b2a63699a08c709595a9ca91d487a6495cce5231c2355b152a454a163a32cd312f254bb43d1d21d1a4eb44286bf8d97669d066b31 (by decide +kernel))
        (br 76
         (chk 6 5 2 2 4 11 0x005fa0a8ea2ca381a751723a155a6a151f4766208ea348544d144f513058993121c32a352f08bd151abb47e0ed106d5d9365191328d1742a849f8989131d444ea2530740c8926e8aad (by decide +kernel))
         (chk 7 4 2 2 4 13 0x04fb341e4893aab49ca6e4fe268fa62a71318ea233311b56846a52ad98d044542365a23673054757244d8a5848fca4a0a528d4755a27f1d27f0344d3b8cc5c8189f8a846ae4a198cd45c883aed5a12956d142e4ad8d99689c5440a2440c0d1615a659ac43a2b1328d4ea913145e268d89fc4d1f4c51b4563a08d5da849f828d345434d1b319a90341536d1 (by decide +kernel))
        )
       )
      )
      (chk 9 5 3 2 5 22 0x04f4bf46422ca7265358dacd1724e4fcb3294a6a773d13ea3236bf8cc0cbc95f4ee062c74518b418b93210a5148946ae45592622d1aad156438daa90ad2260655a648191f55b167e03c8c6c2ad23cb93145ca3289069a24858ca045155d8c95f23c8962c0c58572a0aa54a214ad07b26644cb541b08aecfe32a559c4c598b31692e5672513b92a824b5416884894a09dbc9ed7253c9f92a8c2765a9d93eb38b8d145c999fc1e3614a9792613a7b59ae446b45a6494c5083b4caf5c8a5a8d8a9fa2c96a825063a07f4ed1b2d21e57cbd278389128c858a88d9fb441228fb34815189fa2e8eae4814e8674749d5089d4c93f45d1d5054ab3898504f665c9d1d059912b92666a94a7b1f13e4c9421ed364e9414ed3f26449902429329da841ecd1c493e274a2b959c94a48c58fa4a4da960634423a5da991d504992749519a4e92a5cd4d6652c94536a6254d114331e9a8b9d839d6d3f295438d81a25097522cd2543dae49d09d29cf644a95672b32c2fc933783594a659bd4b2ed3b51c932fd3f928224dec532cbba08bb5393216762aed270ee448206936f4965e47a4e57a94294895c8699dcaf4a98a1123d9728b5fcfe2e4fc8125c992148d0812359a8ea2aa10ce349321165198469266720b64399c995093962a958e23ebb2e45ca348f8dec519a468cd234f611a628bc21ece6db2899204b7235133f13228e719f92a50493d6c8fa4f473989944a5c1a5122777750444cbd2b156891d21e93a3e91093688e28114240a14990572e9265c912a0902951328ba8244a3a9d27e3b912a559c4d5705 (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 86
   (br 88
    (br 74
     (chk 4 2 2 1 4 7 0x023490a668bb4c9b2ed1b (by decide +kernel))
     (chk 6 3 2 2 5 11 0x08bc649b22ed31154688ec5c974548aaac8ab2e320872cc554625c9091a4cc4c854644286b468f6908fb1569b1c57ca1a952148e8a3689190b3d013f3fa2d74f63692e52c663b03 (by decide +kernel))
    )
    (br 82
     (br 74
      (chk 5 3 2 1 4 11 0x00a34693345c8d24c909a249cbc3a91a3d9274346da64d8a726d7715 (by decide +kernel))
      (chk 8 4 3 2 5 16 0x041c46a8ca190e234bb2ad4332626325468dc742ee32a1a668d946cd1491bc9b1114bebb1f4c5a689897b4d1b2dc5d9a7131335dcae3a09955c4d074dd9a8cc8420ec5998c522b192329691aab9191146428688d058a8e91aab898448f2c54748d1568b5187d11f369498994625e89a2c7f284971f6431503aae65e5188b3262625f3190c75a612b8ec84484bb48e2b490f2a74db1ca1a22098d754649d0c4852e2633950d1647926d3021d2c85235165d9398fadc46e6216e95c854e9b2729fa52a6845a24d3ae8a1d753f4e4db198e98b03091a2b496285b9371d8184449b8aa3b21115a4a6ea31374863a7969a7c12146c8d5b92e37c75164544ba573f1418aa3b13090add171b0c28d558614dc485734d2143e92e429274127c12e459ad729b863a664225c9922d1b2ae271d6991b14e5bc7536d1 (by decide +kernel))
     )
     (chk 9 4 3 3 5 18 0x01195d9964f897b451727da681881d551702e5174326e0657d2145d035d997311a681a2f1f05f9eda6197298185dca6261a23991c663a093aaa328b27c9b40e22750d622a8ec4c935d9a64748ea2cd324e2e4a434cf64da371d68829d1f1e421663130d143cf4f624d131d81a343452145e264b5158c94d9589522e7127ccb988d111e44d1f45adc65a6c89a2e90b4c2e2b928b1368869d0e2f198e8c52d490a2e48c540b969c85178aa3a31d178984dc76568c9d48fa56aa93695888273134ad1b3dc748fc54a308fa27154751730a5a57451c551622a42c4c7953b1c46d1d1e5463992e4588f8f2c769a7c10f41445178aa544fc8c89fc8c7389a567507189a46b546e3ad146aac1f5a61f4cb21e269184f93d1d52f41c97cc62a8eb4c98c8c98a3e668d39e91608fa6aa4d38ec6c4cd1f559a68a92a6289728ccb54c4e4213b4fb14cd5144fd9699a365584ba8e871d9594314945a0e0d68b98a3ad312f4ba3a24315475465390e23ad355c4d8e11b518a369a7c51b3408b46a364aa8cb727da62373155c542ae362871569c762e22c286b5aea42136a928d170cb5b9464ddb48b8a31b49726d5d5ad0cd398c74c581b2429f212a4899765bb4434cca4d869a86755587132d1327c34e628fc0d6e0bb2acd398adda355226909964d850e628fa46b7818b74f898aec4c56ecb26d522257eb58e888aac40d173467e919234863e83add9a99 (by decide +kernel))
    )
   )
   (br 138
    (chk 9 4 3 3 5 19 0x023ea522655b15314f452c642eec60a599c05199691611d5ca9498b0d334f5a735091a7669d34fa4c63b210a79534d47e2e68a3228c9f4649f852a2c9b80ccd864c49fc753d31454a948d18a52a334d5d8215725093e9892d8c843a2cb0913172845d63ad1a192f2e49f28d21a6a95a61172f1614f48b4665ea0ad42856a0aea7f43bac754a42b452189adc4a56e4a896a8d4a16f6158814b4bd2124ae4f62e48d5b897a8222e9b4b26d4625f4d2350aa50c554b24215434a8b92554ab16982827d9085d6388d42a94c92c45b92990ad4d189852b449b26294b1d1708b9088b2362e31c9b214ad9764d96f212c54a3445dc5d8b3314a14694a958e4a5a2909215ac4d870716e52a7a08f2149b4392ab5558b713d5856aa0aaca7899a623a64a8313535865885867ab5294c08c52e54a9f02ea7f9527d4361c642348ea94c51569fa08a32fd873109f51827d1b4198a566a1865d96e51a94051926c2a596ae412b6196a52c5062aaca530cbb2a49da8e9a4a8c92fe668ec0427d8a0c5baab2a95253513546d8546159a0d846496752cb52a5fcc62e5b53516f052ac4d9564fad49ea542324658669cbe9a4aa26a527a4f9369894d4c51352a6b1d68c6c8d9a6458a711a235465852a4656223c8e9571308d64a6a94a542ad199eac54d9fad5522a4a74147d19245ad4b11922d67a3ea564212d538954d5630522d8ecb0a92c67e8b8a50bb21ca35498e4d92a4f96ec513f324b762cf666658cb5553d9d82e4c599aed4305866aa0aaaa55c8ab2951762b4e3e1336296a9f2963711 (by decide +kernel))
    (br 98
     (br 136
      (chk 8 3 2 3 5 14 0x014b6d2366698e9fd0428230eb6839f6db210a0d8d1b27e55d1cc795d343394a99ac281a3345052a8eda2959a2a30f0a32fe9a66c6d339590311ac30a5c3c6cd38c852927032ad1b4be7f3516a1ec812154e518a8cad3e214a312b46cba36a7f4d4a5521eca32574d09f4495281908506c690cac19c891ee574d13327cc395a4218e90a16262266d2cac354cfd5604b9f55244d1b4ac841f6662263632c9f13ea92ae7f2b648cb4fc9fa7689a67035bcf41971b4fc9795a0e0e241d9651b246993350d1b44ca3a432b51a94ab5484ac8bc1c959127b5da94cb0a795aac95c6d2a0871ee2e53a958f2d (by decide +kernel))
      (chk 9 5 2 3 5 19 0x00c74863e27e570509ab0d4a95a53190bb52993330a563c4c2349b36846a848926c9d689312253e29b3d40a5a256a1a273f25690cf48ccd416b3546cc45d85b5aa252d2a55613d5aaac9b14e3ea5aa964890a0a89a5ac320a969529b29cab5290522e8ca3e95a3423662952a44c5231fd2b4f952c312246853a7b314a817e632d54b244d5292e81dc76c320d3e24295cd45865a80a57171f52a091619123ecb552a551c6c1f46d6388bc8446ec2a693f2d518a344d5212a2350317133909054b52a54a8d762951b27e9f12e9f816936a554cb428d3f3d6189b30c9f12a25642a303f9124391aa330e5b1764c1c40894a556a1b49f07b469054651336b1c7353840ca49788d51cd446cb49aa0f2108d93d1dc9f28e9b2b81a0f056188393e14f2d8da7f2b0549254d2265a9e83eaa5a62a5472127a44895d35530f2530364b2c46d075d9868c848d763fa260f6c38da3420b4d20a2ea3576a105dc8c2ed071b27a38c4c48cd6998ee8f9cd1a1ec8d50912ab0a68d51a9b0fe55936a56882766aa2a469ea531f4fc4f6ea4fd179ac649e848a74a728e534d25264cc426a94c6d452e9211864d94f19a6a96060832344f6427f619371b11f4c4bf9aa7a82c0c40d3b1ed3a47c8fa673516a2366a90cf636a34f8309071726620e36c326ccb96adc2ac43d5646586cb46ccd15618655c6d17274d18ca366a21e83aa53327d4146d9285 (by decide +kernel))
     )
     (br 102
      (chk 9 4 2 3 5 16 0x01433d25446c4c11ed18ea924aa5a2571716ad125a95468a50b925a956794b2b48e6a4d4a58cc6c095a1cac45d1b135ca33112028c845a0c20e6b194cd1f1cda2273434ce2e22caaa7a829b41068b68a94738982663649b4646b714a88831d62478e30711d4f5a2991635f14b11468d148c33cb1296362e6232b9a811e8b88a3a91aac88a94b18c822501529324151d5348d4662e8b08d24506082c4e7e1b45b91a9a8d2454e49882c4d074f5354cb456ebb0ab9ca42948526469bce5215151d80933090ade32a52ac50d1d808b75c9499a883c053d44d35296422d6331b4584b632b1132ab22ca5638132b7448b74ad07464b55cc6c7d4f8968ab20e8dca67a80a228d16f106ab99d767f1238da222ed4b354aa8c4151d469410a55a9625d97f2b9a858cd63208b99c749fca53505d94a6a4d6771913d4a63e9f9358ca471b11a2354e4f8714e82968345aa2892ed4b4d5b8539464fae42c67e28d9f1928aa588c0c4c90e418264fe5390e6d8187f4f86d31c9f105234fa9aae5199182651ac74660e20283a7c0da9ac0c9f8ca02a704f69a91a53038ca02b526a995b81b54248c7b8cb1d564444d61e899ed2acb (by decide +kernel))
      (br 90
       (chk 9 4 3 3 5 20 0x022e81a728b4febaa6d0c2551b3548411a8b15695a188da366a90db4b1a7e8888d9468d41d234fe8646ca352e6a4bd3611b45ac64ed042376146c7c1651ab12642866a89b0c5892a8fa6c22e3e9fa46b7818c3254b94fcf428cb727cc313b1b9ca8a12a4fa7e9b90828d2a4f9872332e6a9ec0415652d0c9b9590a23442cf54d5ba0ed11768d880adc5b8619325fe1e6b1b989115b65613255a24a58981950aa0a9a257112167a890ab8d89eaad1e23c8d658ab12bb6a9546b911f5b8ea4399ea12469988b908cb15645a964bcbe7e0ba4393d22471559324dcfe37012461963a90e55c4e7e296b6b2c23c44ab95c655217f2b294b72871311b2dd3550c874089cc148725d626791b50d322a49ba691b222c347d3f0a95b91b1344cf446e6aa195226a512274326a22c835b8b74dafc42a9aa944cc42fc2ed0e5fcc4548f6c38da224d54626a1476d54c6c3fc454ab908b224a92845768654d2d235b94a444b78988d1f489ce54d139206863ea749748d4608b5bd2cbb26d2b5f82d90e4293b9758c660608b204b18ca6303263332ec2acbb448b694f4b2ec9fc4e3280add2b152176a798655c841066553d5250e6aa319e619465dafe620a321d53314ccc3afe031b8b828d564dc8c8c8a15bc0c61a7f2b1038cc442347f5c84ca52c3152468feb9988b6cc44dc853d4fe031b4f850d564f974bf0a0aaa9ec063641498a9b3311a50937235d8bf11a9ccc51f8193f224712365488350aec44a729ea4222636ab89adda31d (by decide +kernel))
       (br 130
        (chk 9 4 3 3 5 20 0x019f4f58889c6c7722d8647d6e47d3941d2d8b93e08e9b67a55a6acb28d0763a844990a4b883d2535214a725d1620eb122ca7638899ed1f558b741c8b25d3eb911d03da0e8dadc8545ae62f010834dd36a196e9a8545434d636c331cbb25ab7a49352dc3e889a432d4bc22f07444fb1f6990a5b9218e91f9a91110e8f8d63cadc8540d1a8b23e34d46117a4885ad9238fb4e0ec72da4691f5ba7d7216e53c6c535768e94d47d214753545c5c11a36c6d869f09b41c4da8e46c780a9445d9e135071f5556196240d6e47d354ac47da68da0634e4247d2b47471486aa8b5c8ab30d1b0c95b8225a6b75c94d41d7e4dd3561c5e0214345a245ba7e58a5691ce4995367a03ec8d465547d699394ec5bc86369ea7f0107d8bc1c4f5732b4fa7427d2f26e5a80a7a44c8d28ccb4458e202cf11a405321074051a7d26c9951a22a55d91b40ca134d7e22ed308bce576488e64d9f444d4e3ec443e94183a4653b2c3e9960fabb25d1a8f09eb2cfa0fb3d69a1444c6386d4b596a1a372311a958fe4dc1e7a995884d9a6bf32c8ba7a1091e42ac4a74e8a3046cc72b32eee9fa469e93b3508fc8c18f399693a9ec1c975888f12db0a727d52b4c22e699f5763c93e5592e0bb52a22819967b45a3572951232246d9e91348c89a56bb50c34c8b4fe2680b0d1a34d135286997e6790b3d2e49f2564f93547c5d8fe53b0d322e50a8d12f29b2b44d86a58d91d4a51f48c89889a657649913699172f13242a2694a3e9ac6c8d90a4cd342250305d46c4eba2968fa6e8b8e90a46e9aa55b850a344191b48d7248467c6c974ad86a527e0ed1 (by decide +kernel))
        (br 104
         (br 141
          (chk 5 4 2 2 4 10 0x09ca6a5d0b716f4d54eda9a8549575b6987f22e0295c841fca9c856f13 (by decide +kernel))
          (chk 6 3 3 4 4 10 0x022e6698a569b92ec344c9ba26d310687852e269ba3ed33f83591e41b4d1f23e90c4d16089b4e968f9ec439124193290a9a8b81936b7 (by decide +kernel))
         )
         (chk 8 5 2 3 5 15 0x025647d6f034bc9f256c7103ba8b126a54c6e569089098f1327c44521534ff2baaae45490a0ef21a68a945c214d3214d63601d90d3c519c88da874f9785d951a6c6e5623e52c7981add2f31c2ee3622c5d27d6e63a5f2108da2cbb4bc53b1d33350a0c6d65a6aa5124d49a9354bcd345c84c750cc4619a6256c397861c0cc78997629630e46b90abaec4c176459cc0ca1a5e9bcac257035c89d247372734761cd452d86418d34d5722e5565dc5d4608b206971723ca127c0b9699ee961734b459865d93614d21d2d4f031033a89f53c8c81a52559398bc4d6f192424ce6a09fa053548536c718e5191626d76a94c8c327c5d88b97a2f3344d6e1763b99e99098a8c8b594a79161123f61db55222d6f2126653c42ade42a5c5e3701 (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 142
   (chk 8 4 2 2 4 16 0x08b2ecaf2ac90a673d4645a9664c94a61b444fd5747d6a31e0a61b2c5593f4ce1a2dcc36893315e5dcfe2e232a563cbc2cd3f8684693d5656ab7265a21a2b75282cca99dcfc2dd6a52c84a0d4c08951c34ab5baa32f2fd925ac59a2a52d1ca894b2f61c6c28cb327c9fa6d6a13219546a911751ad4cd2764a10eb56589aa4a4da743d92122ca344936b55b8215124953586a757e042a9e3692ae4a328428d066592ea58a3262a0a7a993264a132bb04c8ef4343b2c22d33259f93b11246a7a4c91e28d6f7b2769edb4a596ea3d0c2167aac97e37c9e36b51218ba469f8909a283a188f14545a8cbb3364a52c6f1522256ea1a4eb32eca1a4ea38da959e24f2524f3511e06792e8bcccec5191e5b93b1748d27928a32645fadc9b13d5057e91c9e36b5098c84a32469b49e360d14d49d1e47ea329e4a89a958703 (by decide +kernel))
   (br 130
    (chk 9 4 2 3 5 20 0x02434d4551624e90a7566b70a343d2768a93071a29e9865d87b2acb530c3a9874f2ee4a24a9ea770d4bc5259a44a7a4c91ad122e6887928499ac94abb30c6694e529a292a7a0934da7586b35b8a4cf5210993dcb52724ea1936cf146b71a2938938789b63b0c4bcaf25c99689594a9669e98ebb83c8c18a91136b511a99284a55b89926c9e93f4e53b4be46b711ec524a90941235a248e7b43558224b75291a4c936869213dd34cf09ec8d1a52b458633c91a6c3da94c91791dd369ea829930c2767e9ca769e8244a58ba76cd2e29d2653da089ea7586b75992354c11acd9ca4a5f86694a4e9ec9ca34a7ab69f5b993170c9a18336729693a919ec91a7d6f2124e8b850eda4a9fd2767845d22a30de4492da0a2e1bd3ea5284994f45062e909329d5bacc27d2333c4cadd669b11746936529519184cb444fcf7215baec4e53b50e2e314b799ea5265a2307394b642c383c6c2756e6199e26a5767b2322c91cecc38684c99a7b2744eadc4ca863f83ca729ac8d1b494a1c9d3ac3505663244eadc2d54f91c860e2658ecb1664e84b532d10a19ed664692145a756e31d86d30d32833f55845a4427e9ea145da0a7410341a4a94a0a656e0b791c3d3761813fa9ce53d2f32f5a94f2734cc512f44a4614ecd59adc12f44adc97d153d5a93a32cab2dd32c911b2656a4589396e9d59b0e1a29450d1a6295393cbc52a649f91b59a1a244713165a9e87108dcfcf644aac8528d074692322532214a32821e8ba05d55d9c7f4ccb48d52adc41c5b9a6518fe45a9699468b70b79697496a654ac36883449997996ab12d93b0d8e1669f8b730e473914512b395285254586a82ab9fcbc97c1e2f13 (by decide +kernel))
    (br 103
     (chk 6 5 3 2 5 12 0x00b987cf66aa0c8ca54bc2dca52564683c552d1039a89940d314949e8bb21e5e9292a51cd56a2562f0d23652ca1a4e8cc951b5294b4693d5352d16b252ac96a940bb8dcf6068bd0646cd (by decide +kernel))
     (chk 8 4 2 2 5 15 0x12516a448ee6191a54966b7098a7b2f534a6c961a9922a262c51f49924298ad53d86966cb0b5598528fa669664a933219698e92c1c62a2a4c8ab28c994f449d3d2356a3eb2e1b132625fd4f4fe3614ec5a694113b4d294a893a52b364b0312128d412d52f5282754657d862bda7070a9a6abb2329441d239894a504fab56482948d1be9b1b12f4684bec263ccd1b52b0c2c29db0d6f0f8a8b714e5290348e83256688d88dadc9924725619664fe26c986c5c276b2264873b835b2c98b149b5498e4956624b0d4a94a2965198acb14b98c94a58182433b4cc4e676bf2865dcbd6e92b0c27c8d628529029d09d5b97e116a51ed46c561c0e2f35 (by decide +kernel))
    )
   )
  )
    · exact
(br 103
   (br 130
    (br 91
     (br 134
      (chk 5 2 1 1 4 9 0x0b516a3ca8c931062c54649a343ba7a518b32054e17f2792a7e4985ca7a7b2345c8e244c75169d (by decide +kernel))
      (chk 6 3 2 1 4 13 0x04fd5547429d6614b3545ae44693a29cb522d0b3d1415a91a8db4428d22589021023da856a214b932c9123c5853d3da2c47a4c8ba7f4109ed6d433da7e47926a0c9c5fa7a91a831d4e8a0b454b25 (by decide +kernel))
     )
     (chk 9 4 3 3 5 16 0x045ee67b284d148c1ad622946f28436434d13da467f092832c945f3facd3a1f52b52b0c8b12a5292e538b34d49f4f4a795a8630ca78d8c34f49527d164d45ac9c2cd2a4f9275392f2b13e2ecb34a87d5ac94f711058eb73f46e4a9588d916b524c242c322e4a8da949517e22c2a2c31ed174f92a74fe1632753d92ae41fc9f4e91b52b0e4e8f23e8b82dc7e4a0d15a94a92c6c79254bf93893a729ac6cd122c1175b86a9222d425147d48ca54a9a32b12a50a3a4e83e92a40923509a35113b43a7883544d11031b93c94fea31424b84ae9a1b67a42a84b91167f0da899a847c6e4e1bca728cb91765ca2c9ea36436a27f02c67a413e94e5ac9d2a0faa1a8e7b081224f691a9c94a7c4fa3c084f6349724756a9193548d8650cfa30cb51f61a2474f13559a82a992a4f902a18fb27929fd3acb27216a61c449d0858e8a79c92b1b0cacb938b78ae30f1b3d93eb513ac30c388a474f9a832e3b4751461ce4a317e2228b46ca35a84fa1acb46d3a66cd4d1958cb0a12751b2d4b965cd63e0f73f0aa4897212645d6325d8695a3d3a5187b23d9b3512a5194f23ca33d9390a35fcd6362c33f4e54d28e5727928b928c2cd4640a84929422528fa2d2e4948f29292a2d464963ab5092d4cfa9511665a6a4b90614ecb4ac5c967253d8b52fd0249a76867121a21a6892aa32c4b9058d467aa4a6a45a7295b0cbb8d91b2549d14246d2a91ad73d13e458f24aae40892c52a5094e4fd867a1354b93e4aa2d731f11f48d3527a4ac9d6a1f535589395cc35968d (by decide +kernel))
    )
    (br 134
     (br 136
      (chk 7 4 2 2 5 14 0x125214754d45194eb112521d273f899adce2990cb588734d49fa6a669c4bf17e894c8b923c831ed3e2254e2647b23cb1196431c52e16e8ccf451e3b354e53b51853abeb711e6693b9e947190e29e9521cd7e51cd516b5099588a7aef3f928b32e4ab93eb50bf3fac64e5449732c3294e4593322cd365010d85662d5764bac55216a53b34a92e44fa7645afd3d2c66a95 (by decide +kernel))
      (chk 8 4 2 2 5 14 0x0132b105bb2a742c69ab50b14294e13a9fb2453a32b15ab2cb2a8a2649d28c835a88753adc5a9123e94e2b6b56483ead428d6aa72e5631b23659aca2ec8d4ac9391a53b2c5a91a53c6d629509eab33f28caca623894e5ca749e96253ab29565853a8cad899599736b30caccfe373507d51562518a6ac6a24ed455b853ca6cd30cb12e52b9ac943a853a2d3f5a9621624ccf5595349fa2ca30714c887538fa4ad194fd3d2a4b1a6a75962dc51cd447d274feb25fad67229c9f8599be8e648539468591a725ba74bfa7695955a791e4fd3b4c6da4e5555664e21cb1112a35b97eb515b22c9f916a3ab2b5c3cd63616e9d26a5ba769589c9533b08f2b4eafc13a95d453b3492b257334cb3465d3a8d89da8ac64b1d (by decide +kernel))
     )
     (br 142
      (br 82
       (chk 7 2 2 2 4 16 0x1312db191765185b2b6a5889a696d9ca2c1a35b45a763ca8ca1942bb988a322c22e689173bb6a7220e874b036db506bb116a78cadc4d4894197253c4414658a3e332b14b5c8a96896d51a6a4fc2e5534f3442f9a2a398c6c4d4932648f3f823e6ab193847ac52b548b18c84190e5d86545c656e0a745adc8f68853d2b459f49d46cd14d54725 (by decide +kernel))
       (chk 8 4 3 2 5 17 0x03d977170b92253d2353a8b232a75351109aae6631b16e4994e9928429d724642c4b932d75352ba714e93e65d4226a919fc2fd424e9465382e96e8b1ecee714cc94264a928654a267a2a49d5c9a20a745976a5d0c9aa7e4fe86cb13aae9a2484d15bce662152106a3272a1a9d164eadc4f5559aa8e28cb154b2e3228d2325cb687b18e86468de8ca6a8b4fe564d41b4e2991424caa4a727c588b9284999e93b56cb75fdf42863d94695cd4b74c8479c5524d5423ea2c5883acd51e389320e28b5b88f51a745b946d19282677da7a57250fa51c649e8a727c2a4fa4c8e37d9288f224458ccfe2251ca12965fae4a3cd451b44b99355f89919a9e97eaccd67e2a4c948e9e2dd2368cc41169eadc992c4c9548b12833d5552b9aa4668c9636b5 (by decide +kernel))
      )
      (chk 9 3 2 2 5 18 0x014a2c4994ecd42deda528f61c47b4c9634d32423cb13f9325bd0453562649f4145a59a22c992262a1a36714c974b1a692a1636d0bf264e24a9a5314e8b11a2a352858db4478f743464a523695a8cfa05db594347d5340db4174fa4a9433b08fa2d3f2c4bb45264409424cadc57d53b6a77359eca49f94d4c4a54ad3d2e66a2c545534a58c850ac4a3275415bc8c9f94358d3b3e82ea568b2fca3146a1a327da6961282b2a77432dc9fc644acd4214bab99e83ed8e4f1120e038a2c932a2bb29d3249d6249d4a13247976691ed6f4d1469396f411624c8992857e1464cd2e9f359289ec1d2b16583a8222e8d94aa3264bb4ae6a2e4a55bc964649c9597f3508d5092a4c8a558893a64b19ec1c95891c1d3f52d350a145d0cff252de522c48d0b92964b351624951b9ac8c5356a5d55da2a6a2764eaba9aac64b298c845cd41ec7f4a94a13f2dc83388fa99244a55d824566a714e95295264d4a1a6a52d45461273f0ff514f829ce25c8f7430f65ccd450cfe5cd044c9769d972b727d17250a6d44b94d4953f9255bcf41469f24c99a7e914ee4a1ecbba28458e28da466a52c6622cd (by decide +kernel))
     )
    )
   )
   (br 130
    (br 91
     (br 82
      (chk 7 3 2 2 5 14 0x02bb39224a1474b927e8db4458a3aa085ca25165396a4c91d23a7b235a21ed3611268dd499135449a36b27e371f176419724e91629a9fa6e5d27e9da9a8b9027b0a322d9a9fd055147c26481a0aa31d29aa8a3b236881ed1d91a82d114347d2310a6736a84651e49d27d3725 (by decide +kernel))
      (chk 9 4 3 3 5 21 0x02d50f16b2720ca721e9b344509365053bb0a7a2d5a32516a4994e4883b96c4b22d3a08b494ca22c8d24d1e9d106b50bf234ca5da644693a2992693927475479ea9e1a2354d494c309e8ee91929258fa7c11a9129c6545848c951349a758a30d294748e91a996888f2348ea7a6291abb0bb494a79c93e935091d49c0ea4e9269121479284996196d285622b7578e85b1c4934fc948693ea747d36086973614690242a9c6288b328b547cee45c86a2d395ca7492a3e3ba7c2d64a4fa3ea108b5351a1dca12042e6d640c94a74e9254f88b2149f5acf43890aa692547c8550b4427a6cf73f1394453f3d8a3a773f8d86993b2716bb7c6d0f0b518646a9c9b27c998dcfe1a4d45b66b6b11b1726b3f27e4fda3414f63e4fd391519f8bf24e730d47c4e8b52767ea0cf63a136b549d21243452449d176338835f9271da6a241c45d9289285f6586a3e4f93b1bd6223651a449327c8b5c8175464fae5124753b2428f89124e710a2896188e92265225322d6a3a7e8953c343d94e8fa851727630e7e14691504ca49c51c5c3f9273b1468b5f94b24c7b132409c4a13b829a4c811ec6f47d362451d9ec940f67f24e2646d4e8b82e94c1fc8517c731e6be4fa773d0a677928a74f63e4949345ae53ab30659369bd34992d4d1af9571664c94e5ad361e18a44a229326cbb2221671b1ec9d216c24489f574854d976a70a74d966418fe499769927a31485a6b442049d264899ead67e09d264852d67b0f27c09e96e964da74d1214cd49cfcbb0ca5993a5cab666c932753668a7b3b27a544a8a74b59fc764a16b2ceb2a293f612e44e99a9e962275728ec963f23 (by decide +kernel))
     )
     (br 101
      (chk 7 4 2 3 4 12 0x012b47d3ab52cc5a9672516a8727ab596a2564ecf54987a9e52419e6a099a8abe7d9ed863e5c88fa6c1bcf6d323f1d13da89a619a5ce166b4f92ac4a69161f566428b31513ea4f2304c9fc8591a5434cfa48d3236a75629f116a78a71e4779387f29e8b2b6b91274e91aa727d2e2229a96b9e91b5ad5fb7cad1249c7f12b4966a0fe4fd7e4e9d5989ec3d3727c9ba9f2b02e69e7f4e87d62c9646c3 (by decide +kernel))
      (br 97
       (br 81
        (chk 6 2 2 2 5 12 0x07f23688a9a0a28ba3a3ea2d6a46a24970fe4fc8c29a8ed3d1744d124a491a253e9d0c5189350f28d93a1e69ac5958526a27f097a79223cb152707da4a6e4a4ad2548da2a5 (by decide +kernel))
        (chk 8 3 2 2 5 17 0x0a124e50c748b0e23e87d498388fa3dc9d660e26b4f9169d06d538ee0ef793e90f508a112327b45361b66aa51264e820cd51d1f56a43cd326a4d9a73f3d87523a3e8deb50de9a9165ca752e27ea79365354f9da4e9a8bc49d5fadc8421eb945a4e4d8da32a753707f3169e68c5d4a8f10a26e37a2e8f21d422ec8b0712847b9f913354c826ab52c48736cfd3716a89112bb4d88b9354c90a6d538a714f254ac53a24b94f83fa6ca126430f6b45e4e1a49f1ec6f9a93626b274ca75661511f4b31de7e29d3f0d284d11665393629e7e4f89d92a16462154923c9f4d4136d169a4e9a869a434f24ea8b4491aa29b4291747c943454923e7f131364793e2e4c54ea9a4589f22d1b3752c6c26c8f2e47d588e24493e2b64fc352524a9e973355a853a448925c4f9368d16a539ed8a0f76d29a9fa6e89b14536429a8b9aec954b11 (by decide +kernel))
       )
       (chk 8 4 3 2 5 16 0x001eeba959283e916952228da661ab3085889254c8539c49524b4322516494434893da871108f916718692a994dad42768ba46b52564a4484a96b2322c4a8f245a7c9316a9d86a8c27d4e1ec9327ca551b142fd3e538529fc698fe3b97f1727e37c8c699423f8bf4aa7a9f5991a11ad30ca434b995a7a5fa4c1bd665392e9504b34cfa9f091a52cd545365d9a65745d93f3d4a89a92b25234b513646a9e1a2347d4354f4f49527d727b8886689b2ecc72fc9f2ce1a7d013b91a6c773693ecd1f64a46a84584753e89f2764facc1f64a8dc8e7a1ed232ce1a954c83faec9d26c499364ed3427c9b9da2e4aa94974789290ab323c598f68fc8c598ee46cc646c5c2ecee47a4c5c87d1e53d31a7d46b1 (by decide +kernel))
      )
     )
    )
    (br 97
     (br 134
      (chk 8 4 3 2 5 18 0x04ead4c52d74519699cd4ada8f1b09d3149f28ed63ec9451d6a9289d58cfca7865c3d4f4ae9a28e4a196872fcb11363e96e5fce44d49b5f963259f88f27d4f10f3f2c49949d2304c9fd3d9fa4ebf8d85f14671136a713f95a1e9ea4e4db2c9888528c9b9194e4c4aad44596a3239f96d10aaad468e2fe4e2fc992b73f1c5479ac6c40962448894c93f2dc8926ca323c712349944d6a56ca3264719ace452eb653c5fd0fa9823d26b15ad352dcbfafcfc5f9634d28cc0a9e51c8ea256d4f10e3896f0f48ca398c953b1d1379589f9188d9f84fa9e42a76a990a265cc46cdc9748d464941522fa3647d366e89a24975f81947b8d8df4f23c9704d952872667a21e2623c7d58cfc46c8f4fe569f102479321330726cb723e7e8dafd6b11 (by decide +kernel))
      (chk 9 4 3 3 5 19 0x005fcfe6a58859c84a32fc13d27ada52a1a68c927f4d4648f49cfa1663d9c45f942b714a40a531917e51a2659c9d3b171333e9215146d27e519167da6c441f54d8c93b5c9333d1523e8a323c1d5465dca35fca44993e5389d5191652b262e484a353c2049f9da5d370b99095240a9420ea95f94a908db4d12f3f88921494485632fd6e484bf46e6253c4ea8c4c4dabf92c5c2fd252e94a8c91b119a8851ec8f1b41ad1329c7b208a719cbf2a4fa810319128b25d5223695a14cb22d3e5d14e4fa268d0f60b28b2e91a91a8e7ac511a46c2ee7eb75097226b1113654a6a379478da844fe22afae5239585f24e2a45f90f35b4a5288845afd6e588b14d8b716cf73f06b1fd0a3d93a4d84d93a939c532b315b9a88b548be93a5c9a96e51c8e4a2754f43c64db49fa373513ab682e4a1b5df464ced179ac9662234b697e17e9a4dadccb13f2f8478f73f45d032510ea3a1e0e2812353526e7f112c63213f5b946afb45550854ca76a593644921a692144e3611744a7d4f23c9b51a6b3129e9f8d128cb9a3cac2467b95c445ca262c55f28c4591e3bd2d4d2a56e04b9633f89ced4d28e23190a14c96e8c8a6c449d136b71029aa364ea3d624648c9195bcfca943e262a63b92e996891725c8c902549f457c664ba3c1dcfa9b12ed10ff2351c954b1d (by decide +kernel))
     )
     (br 100
      (br 139
       (chk 8 3 2 3 5 19 0x0286ad44411142946955994e5896e13e9328c29b496995251c8c538751f4611dc3b915260ee7f2a54628c6b4f97c28d3e8b0794a932498932648a5180fa7f49cb69321d1b1e4a35889fa14951263fced1b1ad3eb356866ded4349c9d47c4fa2c3e96da0a869393eb35a82dd3a27c671fc8556a4c5693a3c92a48a8c8b628ad1dca320c13e955255b5104f9fc9328d5b271624988524c8b4fb4ca915ac552c94628c503156e51d353f219882f94ac514a4c8e2cd92cd42cca35a8b5226a894e51ce42945fa155145aba53d0c69aa25fc6d5a2869d946ad146b502fd1345aa4a327c4590a54a4d5a2baad5aacc9a95251a964b1d (by decide +kernel))
       (br 142
        (br 146
         (chk 7 3 2 1 5 14 0x032c26d6a29e4e1bc83669ec534adce489cc42293f5d0935992ea95682155a9726c27d5a7b28d3a1fc4dcfca315a3892751a7d6b3b021c854d952134614c88b4a4a921443d169949acc4d90a4f9267b5687b4e82755a7b5aadc2dd5127ca92a27913a2a92e42aa2b10f252e3e49a8d5a1c4b4a62a0aa2ad66854cfc9d1f56b23077919262293e3e89954a6aa5 (by decide +kernel))
         (chk 7 4 2 2 4 14 0x014f2152ccb334a924d3b2fc2765faa67f132871f27613fb5a66a7821cb729c999fc453932ab68a28d4f2728da7c49e7e8dc8c3b8994188b5693644add6a0669c48988871acad49d13b39111c4ab34f2fe6b0d16e12621c53eeaa929f2145ab50a236cd9a8699464fe362bb3ba1ab5352a54a16e5194d57521569136d46c8da77350b787a9e9fd0d6b31 (by decide +kernel))
        )
        (chk 9 3 2 3 5 15 0x0c55549f8599635f1673f26662ced2614e48b145393295234cd14d3e9325192a468e2b54f84aac425566cd2669fafe6a5144fe8acd3153511622e7e1c53eb55bc341ed3f628999329bc855a5a8832fc934dca322d9a254909a663ab54a5bd4f41c3fa6a66cfc6695abf34c2547b2c61a4fcd35689facca36694a93166518a96296a5284864e7d14a9528c8b6695a9f9d8488ab0d2149909f599162ae65cfd3b27cf6ad09f3dad41ed5a45b156f252220f64da7e9914eb5a66a7a7e518b71d59b4514e5195a24cb328ca927d329512128c9553b1429a4d4e89f8da8a293474451b2674d9fad61a4842b7274fcacc7ed632e66a7c366a2d4a59524a9625ac34a513b3156e549624a8515a94a9d14f889418f9265d67e0ce7b2964992a9f141a5c3d1f98867058a6ca3a8a1c5190a9327d4aad047ebea8953292a34da587b031ab47b4fa3ed32a4a6d45627d09fd4cb12049d3fa3e1263e9e53f4f8a314e4a9024f8fa9b12a9924ea212aa327c932666a1949907b599c44f932ad5bb364b23 (by decide +kernel))
       )
      )
      (chk 9 4 2 2 5 18 0x08528c811467527c4d9463d91e49a369d81be4a539947586ac424676495358b8854589fc6d4eb928a45ce24f92341d728d06f3a90792a6a9909123c931ec85091cfe32752668a0feb124c1cd2624d3b58933070994ec8558acc839663aa6c4286d26cde4789b3a9ec429324587b3aa7c87a6e32c5f9fa824f44cace8a4fe764f4994f95323928652143f88dc853e4d86f589253d9d41cc8b4f86558a661a0aa871268523c4654599a4aa093f899d44d92651421e7e2fc96464584fd0f32a2c9359912998e91328a0894ee8b3d44c8b99c351aad0854d94654883a2c4ff2e9b23c409ee1a1b54d0bf26e7f1d0813694e918f64f9472505dcfc83a2d325487b4d9464fc34e20cd38a6d1323c66a824f93648e3a992355a2fc197192167f131139fa6e9197f0d44ad44fd13214da44d02122428752148120d16cd2fd3e1a43a97e3da453627c61568bf44d174484f9ec8948d4629c4fd2346d1353936cd13ea346b144ee4aa29a628222e2e99823cf7792ec3da6c4c91f7b18846562439364cd76472504feba45c959a24a9ccfc8f2662690c7411e9dc947f66a7d5a9a88b045ab64a53a331d5c91344813e9f9069da2e4acd0a2d959b1328d8aa5 (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 137
   (br 91
    (chk 9 4 3 2 5 17 0x04948d224445075da4ec529608f4e94f813367e07b27e51839129d11f3d95e8d0628ea957252cb6cfd254e423e9637c1d8a8b0914f4da96840a5aa293794a8291096a3a5d2054653a259a08b40a8c41946a15a92514e44cbc92c75454a5414c8559471f59c968b3cb53d49e472f12f4c9470725f1b0995d956c0c3c8b15956e5a8e87f45a362c32f1fc93c0cfd1a4f4d311a8ba8c9313249a2d0a5248d2154b15744a3a3691a42b4c45a0eaf49c5c8d6448458db2d6994646857922ab2145ecf646a5ea315e97a1e8b17d8c14e8b1ac7f215a625e92a2f1d2148d51a1c2368920d473752b448fa5a9390f22d1b49cd39792f8b822d12c508f225728d2142251a42a9c6291746abc9783890e8d25e9ca248555ad45588f5d8714985d956b53351299046a4c993bac48b8894594e1ec8929d56499251ed67225869d9f8d14b53707732e8b2743ca2a4ea3cbc6995e88cf4a58d352d562d4912c4994dd773f91c3447ca71bd121173f14f0f1fc689131f488a71bc244cb0d588b91a687d25410e24f67e2048986a2c3d902a724ab388b27f254a61e21e9fcf5378d848972389130d93b0c4480bd16518e6652261a990fe08fae50dafd2d39475a60f644d2cab2be83a2e7e4fcbf93c5d3a048cf244d7462b91122b88b3d99723e9fd0d1b2649fa3e3ba465a368891469946ca0aa3258e90ad103d9346d3fa854ab3 (by decide +kernel))
    (br 104
     (chk 7 3 2 2 5 15 0x024d124892d5448b46e5e3fa8c18ea7919232a249aed2722d4612f96a860e566368d21e9f897b4d3249d370f48d428c70a4aa27d225a65b4dd2746c851dc7f51a942e96a24e1c65a5d2052a149545439194546d1d44cbd1a11f3d90e938ee8e9032f12d1dd4750483b190e40c954a13f36a46a2a832702a8f65a36a545989522c8969a9451c96a872397a3532ab (by decide +kernel))
     (br 139
      (chk 8 3 3 2 5 15 0x0292c318f91966af23cbf13ba284a9a67b28c49d2aa596828b232cd622d557510add153958a7e4fcb3126bf559872727e5c912d386896c8c4ed4196a72a54fd8b1108f5d94614a4e967612fd861867117b2bcbb9fafe862acaf186bf628325464c987230559c4954ccfc45a923692a51e56a56985ad84bf156619ec19c7b4a96a2fc9d2d4af4c946b311e518ab28ea6a0986a593c9493951524586a3390b9a2aa36918f5b49d4a284a531ca1aa262aac584bf88932bb0a72fd32d317f499fcbc928956283357651c954312da49468d0959289528c999684acb53ad35888d1a6b913b253158707 (by decide +kernel))
      (br 134
       (br 97
        (chk 6 3 2 2 4 11 0x0889464451eb11114bd1b589dc8b22457e7e9789fa6f514bd16b50cb469a6449468da7443d1b224714ea22092b2ebe8d8de9d93acc4e88f4492648946c5 (by decide +kernel))
        (chk 7 4 2 2 4 14 0x02ccaf27451cbc2254e2d68a9ec8c9188b51b144e94ed314628cb90951dc8db08b5d16235112651c9d259183dc451b23d379f9111264e9464ac9444647272651b59865a5421d3f91a9da6b12b647d0f919169f8af515472b69e94f2f28e54cc74be4b3f0ee2667a9fc8e4e12b4ac949f8b12549d4fe5ea76992d5654712e48d3f88cf58a5f88b4fc93214bf314b54481de4a539535a9125fc9d66ab (by decide +kernel))
       )
       (chk 8 4 3 3 5 15 0x025ca349cd3196939a6b125e5793d8d90fa5a7e28c971bd3a968264ce92cbd474b5a62752d1419e93a5396b4793aac23c91b2c2567a8d12b4fd2727132979474fc9943b4d6212f9fc953d5044ca7ed31428d11a50a95562844bc0b72d23692b9699424964ea56192d0d2468f33d24aa362b1c6984fda6939ee4624b274993f0d34aa1c21e42b2c5b3f8f6931a649d2648c51d1f91b4d27929bc1a687a551149d3f919468da9c919236993a995885ca4a91cfc95a7e5fc9c525254fd2b4a93ad35585ca4a9d24a8894a4fe867f12d9296a4dd4b5053f4e852ebe9f9329d9ec9d86b3 (by decide +kernel))
      )
     )
    )
   )
   (br 131
    (br 97
     (chk 9 3 3 3 5 18 0x0494891221c491495a246d3b45a8cac926534ba96a7aa107d96896a8c734ae4e9f8a1458458ea50a7e2e91f5b8da7c4364e9fa1e45a362844a53d50a0c63a3645d257646d274f4126714b8e64fd168da7d722ecd346d2310647847a4d7250b1d628d1639193f8d8628bb1c5362e51b1121a6f071226768dadd160b745cfd271172b24e94a569fc6d234f84fc9c8b25c9b59ad441926339123b91e34c48c8f69d342ea350a4944ecfa44d848da142f9dc8f5182f8ded304be563b1de46934b8979064fcbe4d91f2145c1bc85495a210a7d1bd720b46f62a1e1a7171bd1a225372b13f8bcec2ee1e4191e4699e4a53637c6d160645ed493ea7223c855cb4c4e6be87a7e50c9c92a6c8a8d1a8892b44a1939254b5373b1a249d7292850c9537236385cd8c9d96c428c64db1c4da2c49d9f1b5987914951cec9703cc9cc551cac9b27e8b19f1b4fa941bc891c64e5ba7e2769fa4327418358872716cb74984986b33c3d3624d2e24b0f24a34c2e8c53dcfe570d0c50dea515b5c943599596f210bf4b52520e7695c5c1748dac96e529062dd2b4ecdf1b4592b13d95c9c95cfc544858ba568b0fa3786f38a92a7a76ab90d93a7e41c6d3e9d (by decide +kernel))
     (br 105
      (chk 8 3 2 2 5 16 0x01025293a4cc5c1f4872a7174aacc1ec8521e46172a4cbe82036a4caf2ed2b4acbc948b34e94931d2b2bd2a052cb5674925b0da7c8e4a16642ae4811b4214a38690e8d146525213da7431a565f86b4992317c850be931664991a6f274f6958b89681f52691d8cb321e7a954cac4126409170d8b9a225e91a528f916d14c85c91b48c7192accafa469796b5dd170d0891394fd661fc6f47d2f24d16b9a58b95663648687174e856d2515e5a1122fe4d56e829fcb52914630c94f62b6894965e1ee464b52f4a51f48d1ad10f6274793790a1fc3dcb48d689173452f11aa1a7f1f4852545ae54ab7 (by decide +kernel))
      (br 101
       (chk 8 4 2 2 5 16 0x10d12b4a8494f72b48d6616a815192b49c9c0fa9d57a6c116a35a85452791ad61a50a3448d0d19e95c9d5e1bc2ecfa8112b678ce3d92f48d1b9087b4ea5536495462a251a370d438a110d37a549d0fb272656612550ade7f1bcb1c3c49e4a879329d23526b10918de49a564a5184b8e72b28c4b90e8d9470d5a85a93281578992d55159b243e89b07d88c9ca3929512844964eaf091c9c53d47504fb1b3f83f9f50d57ac52a09548e4e7f224714e83e96295275724588b4351a62a7c9184fc8c4e9329322e1a1168da4e4ca7566b7 (by decide +kernel))
       (chk 9 4 2 3 5 17 0x049c9b234a3a4652ad44f92ac9040a6d4718d178691a50ac4093d4d02a3c942752b412863dc5d9e4fafc4a96a43b14b90a1a838f2974725293a4aa548d6ad127694a829694d2851a2864f9a34748e42274811225096a4ee244596a4c903412944b5a245a34b117ec3a9eada7e2e204832248d2455b11a99344b513b96a728b86adc929258d821e7b9290f4c96a4f92514b49a8c8c92a471b4d8919268ba56864948fa569ea7d239387b2962d61e689c42568238a4a9b03dae4954f56a4f64a2945290251a74b0ad6832713a5292a0ec8b8fa52a543dae45aa52689c68624b5150d411519292aa54d8494b929672276835393c6c53d43514fe95828ebf254d8b593c8d9e2723992e96a54a3051ce44acf64ea3c9449c6767a76257253f86fa387d4942561a2fd3e9dc9d0a05c9f54a7f20d471b0fea8a923d9494d9112364aa6e4b23276434a1496369f91b4fe8717091b1d2a99588a517317344994f41fc933d9330f49c58912689724fd1f4f925504b905b0a12da4e9dc94f6a09bc4b5434ed3f3da824fc5d3a13ea388927c855048f8df2d1b692d10a0a7e9d8fe4fa465b68c94379164eae54a4cc6d6eb31594a88bd0d1a28d36254a124c68a2e0a12e8d29524d174354657a349b9584a5a29ea1a8d26d25919252254a26c8d2873b07fa597ea1c5c4984acbd39a08a4d8d438b96a8692f92cac2e4958ba7a145b5a55321669b9289695e49c5ca299a994961b23588bba5aa093228d1ad113251c345191e4fd0d41c5c588b52661a28ca124c9914926906498ee8d68c8d6ebb (by decide +kernel))
      )
     )
    )
    (br 101
     (chk 8 4 3 2 5 15 0x092adc2d542cf2e41069d6792697a460a0962cf4bcc7431564e97658a4c52652a1a6a2bcb0a5e1f64a4c927639e8b124d3b2395a542ae5614f2b67849cad2e52d490b1ad559266a3351573b04f5a9265382152aa724c5597699b39733d13bad8b0ad4a79ecae470d2762649390aa725693496464ec6292a9393d4c89592c8d56c704a9127b125b083fa4f614a93ab19185ca4a59686939ecb1474254b19583ea549331d059e1ed291639193244a76635049dc9c95a4aa0a3b435588ea4a14f2386a764ca756eb3067ad65612e2567b25e7ab986895932a125c7f236aa8a79fd27928aacd5271551e47d224fe91cf52995a7566c3 (by decide +kernel))
     (chk 9 4 3 3 5 21 0x0cf13d42a9a535069583261a8b25551614bf4f52b346a735057cfe1a6899e4488352a6c5083254f38c962e529124a91a5ca7a688d18ea774312b4ee86c525624d1b5461a0934ccd54392846a5572495436898b230bc98f2b9ea4a3e89ea1a9550d1d13d50a1a6896d448a120c8ea251aab4c8276acd0e56ab47aec525215299e4d91522a9b27e8aa9ac526a6288567a2b1795a7a13626d0b1b09b4be7649a661a14e9b9164fc5593f53c36368d236475232164aa568911050d75152354d49e56a563b0c45c9d26f26a189adfc959a343274bb91892a867f01fe5695244cd29c9d3dcd52319a5a91213a69474e2ab03d9fd3ac3135204953f94eb10914ed2ac915147d426881ed732b0ee91a3b25344fea508148d9e5a8338fe7b47592529a20b534992529fc8761a6c5889547464a949129c5e63f3b55895aa3352962e26e466193a998d871326a18a8d0e47251724c8692c48d8b13f83799c794d9ec4da652b3d88acc2eda21a3414f42951d53e2f4322ebb928998693d4949913253cfc89132449727715b86a5e19d434749992b44a489d92c5c46844ad4911571724c9929e1a92aee461692e62e689368b4f52313f6293226c2e69b3b45c35861264dc950d3448909b4894f1b0a0cee364c89ed3527173230ad9ec918b9321fd861ec812654f1b8696330d3d4fc3b91d9fc5c5caa22e6c68ec8e4a9d24645a3a163536deadc5c47d223fab6a18f25ca3a2153b2392a9566b7 (by decide +kernel))
    )
   )
  )
    · exact
(br 103
   (br 102
    (chk 7 3 2 2 5 13 0x02556a2ed332113a4f9324ccb5265630d266b2859976b12649586c94145a8c95672b142649023d96e5a94a4952a247450a12548b2649f4dc953395899d0d2713693a669590ca42649522e1a4f44f936255770d9184ad0c92a6d332c4a5093c94b91e5334f832c956252ace5711123a588b295290b11ed463f91652accbb5b8989725bcb51a4a52b48e864ce3317 (by decide +kernel))
    (chk 8 4 3 3 5 18 0x045ca322c4ad4645aec5348d428929f49b51b0c16e92a8c51aecc38bc6c5ba565794d5063661a624accb464710a15d8d1959974d46e522a44aae62248cbb32cb310f22aa395a6629b2b4c6365358646d4a2cc132b328cb10a5519667db6c6cc38b82ed0e5193f630a32ccbb21e9a9ed46462a32b4ed3388aa42948da46d1949628ba231901434d51c5e366594d4f49d91adc2bca395c9e4ab524a5a85998651c6c4be9a4accd6209551c6d924948327ab526c5c83bae50a3e9819287f234bb26c53d322ce2f594a83f93a469f49f5aac4929272a52a4f54907d659664fd356ac99184c88f58aec13d16a893e47851a2c9f23e325bccc4c91e4fc9c95a46af0bb2be562a4bb0b159d5e462d495a46a7acab39381f4b55892f45946a91972799a56230d (by decide +kernel))
   )
   (br 97
    (br 134
     (chk 7 4 2 2 5 12 0x0a6c942a6d651b14b314693a36b527c4bcbf5aab217f1b4fc95b4cc764859c6ca323c28c40a46479f69ab558c5c32c1ae772f4849f92e42a1cbf548429162fa772f23cbf2354622e5f8a94b92b23d473349d3b4f897aa25f9324d1165ca3d2b26691a564caeca7a9aa2899afc54ac5519da573f29a958aa13339e0ea29fc9d6b11 (by decide +kernel))
     (chk 8 5 3 2 5 15 0x01f42ecb922d3b27b135486d14d38972a9958b790895d8d3f93c444462644d7651a469589f09fa697ea98dc5c4f53144e4249d2d0bfa6a7627e7a2fe5a9788796165a533d0e32d9faa4a6a6622442902a92e49994691a7e7a0622e4a92269a94a947196c86224fc9d5752b4ed1b48c2ec5dab7334ee5e4ce7e95a36113113257e47845a568d93d3f4fcb62ec524e4ed124ac8d5c92734ca91479087d518a32c676b95284ce7a85146978cb2e53f2b1924293d0a95fa1e9fd34874a51629ab6973334fc858a25ea7a8c8f32481234479469f28434c99c867e0bb69ae525978929068146d3e47a942e4b723446b153199a568dad62f15 (by decide +kernel))
    )
    (br 100
     (chk 8 4 3 3 5 14 0x02561a8acec9389b2652a434e29f0de4c84ae4a869544cca9929f55a1269f2a4a32558a153332cd2b5ab2c2a52e578b74ed46334b52bd6663c4c24d5a62a1ad31310a4a26b35a85ad948d4acf59a32cd32d499857b2d131ee7a98c858a0faad294a92542b8f64f94ab50952d4ad65824d5e87a769b2a56669cac34c7d264955693e49b1e4a2cca90954c9a7650b12cebe5b8ad255a7250a6aa479204931849592b142dd3149ca32bd9629a8749d664fad61b2310d50e960ad2bd525193f252bf0d9586ad5a66a5b5150d0d15a4a85699b25a89254b5155b8388a52464a86a7c95628a925686a38d857c94628ad3349d254933164aa38980e6b195a369887f2749512a8da8c9392ab421c93519024ab1454ede9fa661469515a4ec951ba59395352595c35a717 (by decide +kernel))
     (br 134
      (chk 5 4 0 1 4 12 0x004398a46a2cb516b279d84bca94f67649a2e66cb28c234b52c6669794f91aec5348f49e66d3 (by decide +kernel))
      (chk 6 3 3 2 5 13 0x027e99c4c2672554c9956b4c2fe6614a49b14832248b5d95a24a8b69c5c1332556851c956aa90ad316429f0a52655a11627d973f45d9ab3 (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 137
   (br 142
    (chk 8 4 2 3 5 15 0x0b52e44c8459ec8911646932ab5685690aab2a4892fd6b3f26e4ed5ba283baee7e69c8c58845a655ab3146c1a2e22c8dd1d0f45d1a28c992fc919112db47564bf3f2b292c3d175495b564995765e17e51aa49fa672faf88106d22523328e2992345fa46a317e7b5b8b5d2d534ccb726255a773f4dc4aeb24fd2ba8d1c2dc5bab35f9f9468d86c51742cfda6266672f2be8ba462964b92ca8b2ca8a631b549a610a992c4b95bc9451c65cfeea8ba4a2cc811c4892d5255b9a7394eb0c3c932448928f6538da8b23c892bd5a247252253a56c3be6c3693b5923689147175a89727aacc3c45a8c4f49921ef71b1164b84b95e711b47d46d668b946ad13192a755228c5b90e132b5b2ca34ce5e4f48988854dee3622672b546895c944ee665588b25d3127739929458bab5a6c9 (by decide +kernel))
    (chk 9 4 3 2 5 19 0x0256b288fa56c2a718957a1e8f887a968fd7ec251d3d93ad4c328a638255469921c314d34a98eab53854b15865149913b6b5acbc4a95a15ead5b856cfda662c9497ab25aa465994949cc734caf1272de8a5aacc2bd6e69cfc4e662a28c55167f2f2b6a38ad59c9593170ce236ab5984b4afa2aac9ccbeb61664a8f7259f83baacb35a859aae2e28eadd164608745ec2b328c4590e9705936cf43ba7b2322e49a5ead0ab3aa7ab55482d4af45d135b0ad2568a9ec8c4392647d573f62837a2e45aa47b09291647d155616297d14f68bab5a621c6594649ccc5155a51a644ec8ba2a7317099d868a9c946b5468c5266cd94549d5f33952b50bba2a7697c5c5890a53932152531121ecbf3aa2c85244a726e44a641125947d1642922ab568a91167b2151a29c4f4853d9125fa2d8a1fc539ec5388d4c95297962bb057917538f90aab5acfc9b92f28c6354c77a2a5a2ac27a8d2c47b5a94ebb9f917495a6064d6e8b170aba2996b593c8c29c4fcca8b46d2214e9124d622440af3f45a36992248556acd6e17d3f93f4cc9fc6d1b5127e51a463dadc558aa1fe7e8dc9c9d93d224bf1128b559265154e25d2251849cfc55a5c8b21cbf2255154b158711 (by decide +kernel))
   )
   (chk 9 5 3 3 5 18 0x0bf2665d84cc6d67350959fcab4a94e469594d5322ed6eb10b35a90a3ea4a4d9534bc6590e9d0cb4c93a566a697a4a9510a4393a4aae44ad02cd9a8a91fca72344a83ea349d5a94e4db2c24ea8a56caa6a6a9927e599764dadc5487d4dc956323097adab55b853a14b52ec68a7a4d94e5dcbc98aa3259184caa4cd042a4a9d5b8792d53258acc25e5aa7a855489d2648913a58912a9ad91aab1254e94e469329b8d9214943eac4242b39d8b1132afcf64699ad5971d24a9aa665685aded3559890ad49316a9accd96136b524c912a497a36ad0e2539121362a9532f4aa644d4b78dacc08daf9ac9b0fa3fac56a2d56524c992d63e933274a8ab2549125c93628b1264952562da9a4ca976b9a89e92a6724c274b59792a970932de7aa5ace66cb0c5264b52b69a122cb9a94b264ad254a6a6ab3a792f575358e8b7314952a4cb2cca7cd66325918b3a562a49511ec5adc6c22d6eb38bb2446d1e2dd522625990e5b9944c6ea894c8b54c52503fa657e29c35ccd2b97cd43d92f2e5259f91eb110e4093f9aa4ac94e8a7089a6a72555195353999adc1c48f29e6a14f350a994d9e85225524bd3662c9b5b9622fc9aaab3b54d671b242a892f9ea6a2aa9ea9b2f4e49b9989b2ce36cb06d5f9625999ea993617e992c52f26ccb23c59a62b799c944bc3dd353f25f335b92f16333659312fd2f9293d225315347b132b333c45854916654c902bf136b18dad63a52c9b07d27e9e8fa48d856290b2c162b3234a926d0a172b19ac6c3e912293330a72267f654ad532f25e5890259a572509acbd254cb440ff3f65a4a4944d92ecb21cb746d5246d66b5918b725e4e549545022dcab29ca964c5d8ac3 (by decide +kernel))
  )
    · exact
(br 97
   (br 98
    (chk 6 4 2 2 4 9 0x09a93d44e7e95b2c9da464ae36193310d190a952b2c723929252362b170ab1c4b9959214bc8ca5645912855482a57f4d2362f11 (by decide +kernel))
    (chk 8 4 2 3 4 16 0x009d68936639532f0a7286b2b3c54ae6365ba47210b18b98e548c74d4a94d85d68c94484812a4c744845a369faa299adda22664b1313316299916b344c57516d122697aa56e4ce231904caa5313264605d4fc853ee0445ae4aea941ed0e4092b5f93252ace224aca69f4719089d53458a821fc8fb29311f652bf11e548992748f5fa5f2b163238b81365ba1cbf8da764ccc454541929132308999898a1cb144c7f8d844a2c972c49b6593229489a256f3f13548d964d93205c9433f9ec95194388dcfc46e6b315f854cf4bf46626b30c99ea4622cb72a41ed1632d52892e6632116ea78bf8da664ce322c45466a40afe4b178ead425c8b67816e3faa67e850b745cc63a152b78b96632c5491ab904dded273e903258882166244e86a6a2eb729a9a87fb69522dca92427d92c454b15 (by decide +kernel))
   )
   (chk 9 5 3 2 5 22 0x09288ecfe32455214941266b9fb2d5a2ed4aa91334ed768dc5c2449965892c8d4a0cb19126b924aad11b56a959ab327a334a52241bd3638ab5562b4152ab53656c50adafa5e3ec959612b59cf44f556c58d84a9669b235272dc4acd45a83e95a9887b2ae3da624aab499afa6c89d0c1263fab48166add662cccb24cab2955219a959a8990ab1f52f4d952ad63c942433124d962269306d42aad52c514d655599e829e86a6a7b595694a6284a9745992aad92c564632ca08ad5991a2cd531316a4d89dc4d1b59849956b726c5384e32ebab30ee89926a9908ad44d8e236b331e6b310ad65956528549c450d5d26446d4b43aa55a57d9a52c8c2ba932a49956add662ba54ab51363a6b258e862ccd4314b250a998c742dcad928ad2de2b23050eb6ab52c52cac5699a9ac6c1323cd055a58ade4a162ad2de2a14b252263ab38bb2429b21166bf2c6362a5312de5227a4aa4e5dcae22978992dc9d13b31098aa47f34accbb91838a465dc9426c8d4c81fc7b95a2e48e4a995d810a6348d5657cd44c8f69b23636951252d656256448e33526c1c66a19d2392937114291127427562b9225195bacd9a153254c4d115250a6a929a2b722e688a929cd1559362641a3a39090ea514acd5993f336662a4b32acd1162a50a526d0acd92c6c9a8b323697cd66226c4d93216a852667ab3928b721c9b25cb5275a3238e855c8c7b29468a2e1674329a5ac9646b78a82cc9aac72b918a94d43aae6224ac55ccc0632acf4b94a8b325cfa93c445496698c8e4a2333f12e6b2c44caccbc943218ead596cf (by decide +kernel))
  )
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 98
   (br 127
    (chk 9 3 2 3 5 20 0x0236bd17a99a831f17b1941c4aa6efb096c55197da0e871f68fa0f17044e5a877d843e6e83a329f5e896bed190fb43a6e87a329f23e6a25533818fb21c8f41c838fa1a49a8358df2d5494afb464ad4384392b0747d2c8fa8c4c4d628d1f138baec8b8a324e32528878be8748d3d0f615a5dc551945d0e91845cb6bb4aa7c53c5f96a962924aa95238c85290ed32e28ccb62aa37da8605f96a7697a62a506f1fcd6a90dea58465315e97e464c54a8aa8c938985b12f5292a5483ea35194faeca10de529429383b1c4f87d46846a5a98a1f15a992a4653d21c54a8c2953e959a91b26e8392b4b17a4aa8c96a63138b88124c44d0f46926419ac7b0932455383a4e4b62695c1417c8d2865a951154692625485234f6a3226f763a9c31e0e41a3e1ecfa20f239587b44c2557abb5388f12da5c1c25b310f7235dc4c1ed4e83cae2eaf1f6089a4491a555e21d0f27d5a44d534112d25b318984aabd51526465061e93a9c13e5391b1512243c4e5afb096a4e9ed4d4f1963853c54a943c439f7199a82be9707095578a714e9363c4d1f49c4ac665681b2c2be264553f43c98a8a9ea2b1325e96a9298c6457c1d7a27a4f95298c550f05d515314fa7a053155ec666a02fa7df6a33dc96a631341e2e20a53c6c44d528b93e83abc0de9f528f6a3958a511295a7e06c3 (by decide +kernel))
    (br 99
     (br 87
      (br 140
       (chk 6 3 2 2 4 10 0x0296116fd9787d87837b2d5b4ec7b83d3c4d5232034ba2a0e98a5e59485ab69584197d574514a40cb62717095838958ba9295a6b25 (by decide +kernel))
       (chk 8 4 3 3 5 17 0x11507b97e7a5688acfe5621d0f48cf79893f2ce5a4f65223e5e24c8728e7ba5a97a4f3d16645cac7ca5aada088d10e7d1232f9f25985f3e4a514ab33790e8b2ae9e29452cac9124c7ba5e93cb44ad66509228a9f33d1964794952906ad9289e98c8d1cc529631fd1a2352638865409068b5388f25a97a8294a2d3112d1bd5b0b1065391f2b256ab8bc4c21c9acbca18aa1614b49e568f14a3da9c95ace2e257394c5411024a94f529f48aaf62649c95928245465090f154955b0112f4a863488f64f8658f691234b18be952ccde16c7d2347b49824626a0c145145d24659286bb291414052b310a0c4c4acc6bb2d2264a4bb154584f91a6f4ec379ee9793e8b0fe7b9ee9e0ec46b2c96a0a4aa2c46a0a7b538f91e4952443e922811169f14a4c53b53dee7b1291e52a549221e5029392818e26978de8b226b31ee2f07 (by decide +kernel))
      )
      (chk 9 3 3 3 5 17 0x07da0e7b24c0bd4b60a3d92a6f839f6a921c79284ad256455f6a325a45da61b52651a9c1b522508fa34a6a4a8a5d750b2a52b0d0c9523a5a1695bdc2365296ab295838954bca94d6324d52529a7ea5a24ab380892acc8f27e0e27f0b1fd0f27df74b09f7d8d3546cea3069a1df609510e95aae7efb85a0f5924a87a9ca1a0e55a172f9390f24f254cc94a9a4ae5a8a8954bcf792c1c52e4a9b92a41d153f9192f88787bee76a50fba391e4588f4bd4610b3f21e9f93f96906b322c59aed2a4f42adb451df331508a3bf4554fcf74b5520b37d9169528c114418aa62a1094d3df6a9ac8448a6a922ca14089ea5a890b59be7a96c948b4986920c388d29311e8122e938379172322515a7a5e7ba8c459ee4a90f0fe4c5152fa2cf746a9c4787ca4a791fd3f1b51522d0e4a4794651aad3e81e482bd2244b5153786d12f36cc43690715438919652d10f1546ab428cb24391ea110615a6d1768943aa40fe37a1e593de4698a2a3dc8b36a9c418cb20c8b25aa2a4a80c1d1553a04379494ac8b5394251912934884488b4fe5e93a56fd15a29d2b7ecc45969298893df53ba295aaac642927922eba5492256ca4233294bd0f08711ebb3145a9253d2324e91d25319fc54948411f54907d94c1d2bae80e516488fe439b47d28489252795255b251662ccab2f94220e2b52baecfc1fd3f9da4694a934f11535cbc36a3d1628d3f49d5348d2f928919654a487a7a73174dc4e55921d3ba791256cfdf626efb54d2724ea9a56a49574f22e8f1fb2f53cb54b13 (by decide +kernel))
     )
     (br 123
      (chk 7 4 2 2 5 13 0x013627c4ad3b4dcfe3e43c9ca52623f837aa64a91892a6d2723e97cad4f070a58b83d8ada8aa72bdf281c950f839474b429e7a2ac529567f4f441d3a9eabca792be409ca74fe89928a54c65b1725abd89b0c5393b28412b454ed032b57857c1483be42be0ea940e3e85831be44fd87258792d4fd3115e4d9561fc3f90a45a9cab9e95a13d4a95aaf29cab92be45693f96aa626cb (by decide +kernel))
      (br 137
       (br 139
        (chk 6 2 2 2 4 11 0x011a54aec519294640da470714aad12f8ca82fd2c72508d83a4648a632d5da9c2db294c6568c9274bdfa2730b9689d5764a838fd4b4ad494ada631912da5c1c0ae8b1fc7b53c8d76af (by decide +kernel))
        (chk 8 3 3 2 5 15 0x02ce7e3c9428b1f21313ecfd6654aec8393620ec32b49b31a4e30c49996ad26c4f5071bc83465869d598308f34127b2510e8cacc7caed2a1429892a43d1c4f6625bd3d968ad2845065297a628d7cc1d1627427e49c1d5a96a2c871bc53e7e83a5ac3043a749161c9d521873f25e9687b4b58637a470747c2ad1f275eabc879168384f54c0deaf11a40a731b27aec4585698d5e1164795a87295764c53746d870f08724ca5948bb30e6230c4c516bba2a4b0715f277c8255771f1394552922c1f4bb4acf49d7cc3ca4a5291c6412b3d5149d49df30759a9c928a723c472ac6f2cc8d61814e859bc2368a1bd2b4765abc8f83837abe5f2b (by decide +kernel))
       )
       (chk 9 3 3 2 5 18 0x0256952a4bd3e4699f252c9cb304ae4aa920af940c8b2ed365984ea06b3284a56182354abb081235762668b40cbb9790e06f99a2cbb82b0d3e0928fef9698d345a6c495277ca94b306f8290e978f969b0ca290e61aed4f07061a6ab328261af49580859d252b4963212a4e90e93c050513e25443aed664150b5e9f27d1667c87c9bd1b1ec834394682a9c12f4fcd6024f5274b52382c963e49d314bc97b0c5d94a4e8792526f49d2a27492a1c077c0a752d92adb0524a24ca596a555229e93a03154c49547d7b3f48c12f256629ecfca5865d2e833b0953ea7b45929054c54113d2f52a97d16468f89b52d0b30e4ef906f658a2b4e464bc49b4d274ee4a25a32cb3a2a4e955394729c9545853c152f494928e6d361cae0eaf09d53a063c8a10814d4911f64e9f894a2a92a1d2f7da624bc878c822efa6f22a8183a7c10eb34566a41d317ca0aa76192f26aa74ec26e9f29e5ec352882a9a13b30e8ef99eca49ec8d2709598a0a13e4edf283a550565c7c2ce629e84a8f2cb9ac941866a92c655f0f08cca50120f254d5769581de4a56c04d325a2ee470728e53cae9622b1f34c34d77074ae5e1064a9f32b29d4625659c047d9014a52d49519a7a1c4591e7c91512b23a9e2f91e3ba953e2a4f953a8c95a6e4089f7d88914e22d352f62b013ee9f2f1635da0627d2d2f4a9a295f07618d343d1b10717cf9a296687a36af2021f32b29d5e4aca746586a317a13e5e92aa72b57621f4d8c84f90e569394555ebb8f8a7d754104a94ed352d14859773f83cbe6225e409461fd4ac312f0fea361a9c1f72f698f7432868f09f5189f69cac29d8612b0195abc4394e4face4f17 (by decide +kernel))
      )
     )
    )
   )
   (br 125
    (br 86
     (chk 9 3 3 2 5 22 0x10f232a708f4be0e9b022e91cb52a47be52583b3443d3d7ca5a117450a58ccb62f130a2a9a98cb6324549b25c4b62f195e88bcc44389fa1e6222edb2d11728c6552ff22e92855dad379698508e3faae7e21f255151529f2349c44848aa64a93845a46473f2628a8870da41d667e49e472d8989fa6e4de5b134ec4b66287a2a0da9bd843ea7f3126f2989c2c4aa344fd2d0d5458992a11e4fc943543cf93d8f9495463cc9d4a29f2d24f2512d3f8294d6a3a3ccfaaca393c5c4dc92c5d473f8a393c4c93c3c536020ab93a273f96a5687c2d9a045cc62628a99a4658a2e2a95845c4c3fc565b4308bcb5154b94e45d472710e45d1507f8aa1c53a7f1396aa5fe263471455365a10e93d15318ba56ff113448ccac483a567923cda184891e52aa527a7d54632c713f939168c87f28e3f89f270accb5319fc2d1943885a5c9d90e23c872544a9fd0f93849d1337cb52b43e16c76680da4a9132d89a1e959138a8955153f9492d12a51db47f9384ee1e958ce32c75293f4d93eb312d48d2583a1e29e091859bd5506f4c91a4a92254a87314f52548e7e8c9312a51987b1d1f8982547b668ab18d2243b1e4e1438aa1e08adbd17439189dcb63293b1dfe232c74fb2c494938394e8b83c96251c549146c4b83f8fb3b63c6496a6e4dcc998c5dfe0ff5ea5ca727d362528b89529c8f8ca2a12b1945e4ac72ed4ad3 (by decide +kernel))
     (br 101
      (br 102
       (chk 6 3 1 2 5 12 0x03f9279f8de9293f26b2587a5c89a6a85a1e1ec89a172d4952a438879423fc9d2513f98a5a92c4d235587f21d76226879fa85a8562c7043d2e9559956f9 (by decide +kernel))
       (br 97
        (chk 5 2 3 0 4 9 0x00ab358f30f25c4fd2e26b3d4951987a26b310f2273f97aa44a61e92a26f9 (by decide +kernel))
        (chk 6 4 2 2 4 12 0x04f49555b1c2551563ac493885accab12742d0e8c88d27e875591ea11663e83eacd2a1479fc9e4a1253f9f6468cac44a94246912a963c4c43896896d26323eac58e5a84a9432d14e34a6a4ec6552ff (by decide +kernel))
       )
      )
      (br 80
       (chk 9 4 3 3 5 19 0x09544cfd08f8992d7fa8c1ad3e4d92e13a670856393e4ad274bce64e9ac3e5024fa1c975388927ca71ec26d648788ca4a5d4ba372f24a538a7879ff13548968fa7e88946b1cf94bc4b881235fe92aa546c308d4b428e358f30f4ae7a51b0c4a8fea5093cb515a7891bf52d49491cf67e49d194961f1363aac8c92a08b8a9f52d1faa58987d1fd277fac49e87f51e9e878fd49494c650b10e7f3e87e9163ca4a53e5b1313b45ac4950854b616871129696241d274a9293c93f2151949d0e7f5284fd0a20cf22629ea328543b1c9f274464fd3e8534f50e9761936b312e43d6624e91bf4146558ff1793a8689cb42172dac93331123224ff4c6273d4d4266630f081254a3939272c4ab3f8ab2cd174ac7f9ac958ecd12f4b9fe5483392e7d4f946b5031d59495528725c5392554cbc46d154f9e58610f9aa32c31fc9b10a45936548a543cfe87098cb4fe9559846cce21d2e54b0cff5a86390e4bc643e9fc59a6cff58887acc87a16c766b3c13f2d7fa4a0a363c551b465174bc9f09f97a941ae5a9284bd9e4d4950e3fd46a961827ca79384ccfb1522e8c8811947f52cb5fec726d62d3 (by decide +kernel))
       (chk 9 4 3 3 5 21 0x031cbd54d2b27e0e9b9254661e24f0733c9ac3e5ec31194b5769588088131d4b8ca4e8daf4c92767aff061cc5278b9f2a51173e5762252521e9f25f1741c2767af961822a818ba0e0899ec3df24fb0e4e5a827d123287f8ba7abb7fa1c34d2d4dc274a95164a2247d9892f2a4892763317619191152351793a360d23ea3576bd112a922c2362a5488d25c850899691a34aa632c77fa8c3e4c743d174657625a12d21d4b192250746a7a4baec9d33cc97fa4e23287a2cc707d468be4baed7a950a56384b58e43c65feb10205127ca8e2e8d97a10f8ad4c48e724665258e6258e4a2631996c5c92a7af95d9373e48b15348e5a4b66e939fc94a4e8cc3ca185ea2e6254ca92a74348e5aff63c4c1fc993e94f4ad074a86394e8392c4a6168d8a92261e83a3287a584fa364ec5d4621c9290721e32c712a449358cc3ca39d81124aa570b7ea9a92cfca71fc1fc691e45f1bd2a44cb64e1357ec6d0b4947f1314d5faa8a5a0ff274c4478fe4aa252b26b4f8bb1c2549d9a89d26b1b31c9745e62938b1a4f3592c3c85a4a12b2d4947f93c1d9a13e7f2648f31c9297a0de7d4e8fe44cf427b0f4b83f9f53e8d84f61e80a2ec7102973f50b4c952871126784952f278382764f3104e9fe6b2587a36cd61917129b7a5a8f8f987aec4f6dea7a5a2944cd05239887949495163a38953fcfc1fc594492b2d938448892667f3125529858892554f5492d12d28e8f5292d4a539a7c5d0f8cb1e26b30bd51a268393d033468fabd3e48d93d7ca5b131158091b8ca5a17d2a4b5199abfc409f3075d91f27cb1699190ff45c6c9709d4392ec32c59e10e42d234c52d4959abb07ea6b378da2a8ca2c255234f48912396a4acd5da330749d669b (by decide +kernel))
      )
     )
    )
    (br 89
     (br 101
      (chk 9 3 3 3 5 18 0x01fa58e4e3fa9c9392a24c8b1bc815095a49d0b27e6f4cb1c49c8b1fcfa232814b9271e482a0e93a323ca0487a0f1350919285521427b25d5a2428994e711f47920a8c83d99e262268c9054e104fa3ca053a0fa3fc94204fa9d0793fa32ad4f9012841ec8b1de023246f1dcfa32883a267b25c6f22c775693c12ea0c852d2064e06f89ab5018588192a6a794c92724b0f41d1911341d4e8ca4a1059ea0e7d44d194953a8122c690e23c8d2408fa85a652aaf10349527464a1142498de7f67892a85192b485a658e4b9160fa56c04fd11d5095a4a8c25d849ec68c9c52e3f86141c7c0ba64d2c979394b4863307037ab4a12553224e2b5aa028cc2d5e1fa9b8de85a320a1a587c994964e55b1ca704abf55e939571f093d2d5f0789a1c227279c883cf449e0e89d26529590f24f079890543c82a027f3f4899be8231d030c721e0e57d443e92a11e4a901224a13f92e81b590f49850abc9d25497a3c9c1ec3fa549d87cd64a1fc40a0e92c3c4052541d2e3f8269c483a169aa850eaf24a57a3c935a8284957ec4d050f64ec1d16cd11d4d49d20602256a4c05252862608fbdcad1353e16525218c83ccac2bc7f8089d486332742d3f67a6e10e4c93b0b142a909fcc4891bca1859524fa5c8b19e4b9530312157a071983853916a122406744cd4819392ea381e53a53a24fe54c9490a7e9da524a5214c53b93c1c9a8f22764289c661ec3 (by decide +kernel))
      (br 137
       (chk 8 3 3 3 5 16 0x14942d4111f2b11d57898d7c56a3aaf5dc5c45a6e2576f15a95a1614b178ccdd1e93895ce5414c4ad474506972757850a4c87204287233e95a43a644744624f4556c5c256fd4c8fe56d067ec7089539371f28e0a18595292cfd5e53a4e13fa3cee1e2a4b528f194dd0f0932d632859f4cd15a36864d3c5b224fa458935aa6c2054145a9e4c94753e164da4a548a3d263207796a4b4b48e2eaf28a3fa5a21c890fa52ad63254a9d7630c8f264b7a9e9f9fc9695aa901f4af4996c6b29d4fa5c9c5da469d9862ca91d2e2f1922e498fa14a3e9bc96c5cc39f87d22e9d9873f47854d7b4ae7e49e1caea2f4b57c2d8f07 (by decide +kernel))
       (br 140
        (br 131
         (br 97
          (chk 5 2 1 1 5 10 0x05b531040a84bd26c9d67ced290a18197a9693b471164da1721 (by decide +kernel))
          (chk 6 2 3 3 4 11 0x052cb52541e696b1c949d4b415b215265a2925a95b239e856a54b52a652494a594f33e4b492d676af12357a9e4862f312424958e968928f721254c757c9c2bd27a4a069096a9b (by decide +kernel))
         )
         (chk 6 4 2 1 4 14 0x012a43a973b46c2f6768e91d63cdc4aebe438a4cf40fa8152936a314743a56af48492a547967895a8f2563c9c3e95a9596a28c4395ec78e857d2e4e2bc4f91e79127afc85871715e28d6a4ed771f (by decide +kernel))
        )
        (br 143
         (chk 7 3 2 3 5 16 0x05450e4aa36a74eccd12e8b8ee91abc3d8de43ab44ca6c5059a264955d92b518fd8d85059a4aa0a3ca2466cae4e2648321c9590e41a555e21c9524a3ca46a30811ee4e4aabd36cf1279582534f4da169ea8242d6b5070e959bd3b2168301ca6d2b0fc8d5e8792553c9f48c4a523a29299ea5a53d3f51e4acd1234d95285cc4a484b92c619f93d87ced7707 (by decide +kernel))
         (br 131
          (chk 9 3 2 3 5 17 0x05a93b2148d174b428443a554f45945538954c9455a929254c78babc48d3f12da5c5d2950d9a08b296a296c8d154967624acf13d33ea2cd4382d6928094f234fc4fd5366a8b2514b4b59b171412d6429d92187829e8b215264629632aee2f43579fc02ee2f3f90a5a176aaab6525aabe8a12aaf1768710e9f8516429557a641755f179893113f4c6bb299d894a6e4aaee9f0b12a4e88718ea1242ad037a2d9e5d88b2646f85a555ea90c71fcfa5689193b92b1e5a4e9212a41e4fa96a64ad28429ce23fa541e4990a1908f27b21e960f6879d92a16d4b95b3d5e52cb792a5ad2b1ed3b67c9433aa221d5e94ad59a0b553d49a5a1c8092a7f11e44b1c9785c9c0de5ba085b9292312a80d044aa6525579231bd1612f494c412f6366a82988cd2bca533e76a78b5a633f4ee6f2526292a9f1513292a823e93e5ac844c8b52653e4b850d2a80a4a3ea655f235da6c4c54590a1e29a2958e5793e4bcac43d3e45440c94a56792f3b938276421760aa12255240c224d281827c8489b790243a5c9f1accf4d92d48482a434913720d9a90cc45652750d4790c0616c3 (by decide +kernel))
          (chk 8 5 2 2 5 15 0x050c4329c3cc54648fa37c14872571b03bded2e47c2c7f11b48d2b28277ab85dd0d0b4551b4382657651c753b1372b42c4d8c3294a7a49579095195c6e6e4953d216a30819eabc2f4ff3712357a07430956694a505354960642d4617a50a0499294a09e4a0a555f2b1375187d57a6e4e40d1548c7f46c334af2949529c8f959463fc9e8ecf09f93251c75fa0892b52b9fc75319191d81861c7616242504ad8ed2cab0a1d2cab8ed452b04aea255c751592856c76833f11d50449d9e96645399592aaf14a5792b2bd870b93b1c4f95e1f6c2263235689f8fe4391e21d12cd0ba9b89ba1d131d49c49d0b1c51f2b01b48c7156a721fb3995abd8e1fc8b04ecd4a51f53e7904bcac9d578d0a952b4fb3450c1ed5e8d9175f3bc858717 (by decide +kernel))
         )
        )
       )
      )
     )
     (br 86
      (br 101
       (chk 9 4 3 2 5 21 0x01ee993247fa7ea0a0e87a3415e8a8f71387d0c3fd36d314ea293398c64242af121979a6175234864f1d80848a4698b4ccd1774bcfe245254852e2bd4f27838d321c53c9c2641227d3f8d698a2da65384c9fca793c1dfe4961e52c4bd1b0f4dc3fd16a7a4b3f0fe5891b232ac538f296a7e264735790f278983f8de87a5f3151c83a2a439764bdac9792f83cce1629d2521d338cb1c4ed299892329c265a6af49caac9448e4e46b1ca29599889922d255790e66c860e26263c4d2711a15e53d14aecc4873360f21049d5e66c1c8790c7dfe263210cd90c94918786383557a66162167f95f458ca5412e92c9c6f22c4ae9293abc939269b21e0e19a43b1d1f8e90712790a0eaf21e2a41c92a028fabc878c88a93248d4180a3e53c9cd315f197f85052529e4f214661e9f0891ed0f5392b45871038c85165d08394e7b45c4c99090c1d1945a344c60e41e26a6a3a2664af70838b68a4ca4a955787b1fd2522d450eeff0a722e0e85a541ec412547557c4c2267b3787f499137fbdd3642d0f4541ee8b2655e1ef6743d4f130f79f94f1f10f7b8af898f70ad3212f3f49c9522a910794a4a3dd364f88fca52124f2509b49e0e13f074958f236687b93e9ecfd1918e4f92e296f743dac18e9126e4a93a7a8ca3f238e9ff030afcc457e8212f51cde9966cb4262538fb519ec8ca6864a469bafc860e14753662acc851f858af0a8c7d5f3d8782555e9f9ef3108b6395653d0c5ad4190a6e2608b63a3f138a816dee2bcf74d8f729cc747d53131531dd5e57d3f4b444ceef74cd36a1cc64af9 (by decide +kernel))
       (br 105
        (br 131
         (chk 7 3 2 2 5 12 0x011e6d7ba921ac891852a26642c704cc854ebb0a74a8fa5d8972557a9b152099a2af4c72825d9088323c479068caf4f226252a642f98ea70a52668b1722e63a57254aabc2a52e0de4b9329b5e84868297a9ebd5783791f6b48c24a954ad2147a94af638954bcc753c9c265762441f47599a5caf5e8bb2543597a9746516133212f4bb1768b465522bcbb8b84bd19ad9ac2c62a9193390a5e53e328b2bd8eff (by decide +kernel))
         (chk 6 4 2 2 4 11 0x012b1fca70f736a3e3ac747c11f3723b1f5e98eff0c72f4ee2f63e2f51e4a94eaf1219389fcdd277f83dc751f7b92e22d929b0958f826e433745dfe45d4ebb (by decide +kernel))
        )
        (br 99
         (br 140
          (br 131
           (chk 6 2 2 2 5 13 0x04dc1498ac4d31515163d91349e421128b4a86d254f2a521645c7b486464854a4a94eaf0a128b53a795e0a1a5de45dcc5438b8faff (by decide +kernel))
           (chk 5 3 2 1 3 8 0x02a22569bdc63aa528a9390e4aabc51527486569ebfc29251a2a7b13 (by decide +kernel))
          )
          (chk 8 4 3 3 5 15 0x022aff2420f73d95743538879b9fc29c794fcf6558a71c6569bc9c4c51d21d2b06b3726f2747c2c4c436c9445c8d9a08b4fa0c7b57931526760fa4ca5c8b22e39a9e9d9fc264a731853d5c8b132489fcf6af0e654c7757a9e9da949ea5a8b8459acb18abfe864c43ca42648ba4ad0c9689598a2a184a190a9422d5b2ee4253852cc52a524a745686ff46848a55211ee4ed213d92aaf548f725a9506b98a521fd2f4fe42cd1154cd4b3b22e2564ae435d131478df1745516af858af24443ea24accc4ed4a4895f2553c5295ea793c1c4794e2b93d564575219ea5b233fc2ba53d251aa54594108b9195c8f5d8578b68354917131556525754b22e97d2497d544c6bb599681fe935d8aa2e169389ea2a284792651590a2c529ac488be8713748c49459c421cfebb08b2654129cfeab1572709bc5d5d988a5c5d378ec2e0313 (by decide +kernel))
         )
         (chk 8 5 3 2 5 17 0x04dc21cff48d4e29453cc52389c5c4955e465fe057a968638a168cd162e9522a4755e226af8b84b9ac9526e9f92e9b465febd40c47a4a57885936af23c7fa353225c8d5384bd9a879197fa5c4544da5f43aea4aa0a32af2461a84f38a9c7f99a4da3d160ea66cb44cabc2befaa74941fc3ea62ff5386b21d2e48c972463d9dd5e09725d1cff47a2e2e1f43e897c55232d6a0c844bc5d2d57d0c4992223c90a5b4724d5f0b015cf28f25cfb190fa4588cc8d5e4ba6c28a32c8d0f25d191ed5e4da9d7a08fd551766cb422d9b3d4842252e3f91e23c9725e4acf53331099c8d365290ea711e4854f13495f221c930ca4692a4c90e49abc91a6c29d1a4b490a7e8d9894d5c632ff5487d3360707 (by decide +kernel))
        )
       )
      )
      (br 80
       (chk 9 4 2 3 5 21 0x08f1471541ca525caca7c20546419161fa38835bf4fa52cad8614b1d22556c72d43f5f24b94721cf74bd3f4950f0ff134650723242e564c42473d496d72742c69a969290637cac8b4660e22d2e9508fb34874d60208193a5f2b829fe4961e485352563247d2549c24a9930e4f2183a7c46a4a4c8793dc918fe82a2b2511b13464be48c4c6468d262d312353d253f94f274650b83b1c87a0a8a9314c94e09529e3e4f646fd42d2b26e2604ccc53b96c2d3d838b6a2a919f483b4d3592be55e3dc2a35d2ec1d19254474ca40898bdd1a8c92aa70f94c65a4ea3b25035ac91a4bc90d3662aa897a0e81bdd214164a27d254ad214a632081474f63dd167cabe26c3046abc83a2a8ea454e127298de9192b1d5205f1fc7b9390eaf0d60ea9121c99234be1fa46c4df217512c703aabd279288c9067babd86a90f695558839fe9b34d191fe14e99c9e0e4ee4a8c87ea327fabcd395a7c22e268c92724e7ecf5194951d8a927115484be96bfd13132428e641916cd42d1983b1c49e0e0fe1aa16a7a4b07898d37f9fa8ca547f8876789492721e4acd83c0d623dc2d8fe8f41c7311961a5c879fe95a264da0e8c8c31cc9b1f4cd41c8ebfe068b07f24ca722c813ebe423289b0c9b8eaa56acb (by decide +kernel))
       (br 101
        (br 140
         (br 90
          (chk 4 2 2 2 4 7 0x038e054553490aa441d864d89d2a4b17fc0caf (by decide +kernel))
          (chk 6 3 2 2 4 11 0x01334dc979a8146627190b0c53a548b40c579314ad8630d49358b29032d1964215eff41d0f21e92b1e260bba79a49b4940c54e92abd2aa918e90a0609ed149daac1c7ec8d2ab1 (by decide +kernel))
         )
         (br 128
          (chk 7 3 3 2 5 14 0x007126c654ca35073347d0874c8714b93626e0eb50f741d6aa71075aa740fa8741d321213e93146a6a9924e8f90747d2590a6a9d578c32754e0e2af55a7c48822c8167a0ec32749e9120da459f48f61a5c0de469b5ee91a6d6a09936c751f55c0c4d4a744c22a91c74ca256d349d0b21c79484faaf2ad32c7 (by decide +kernel))
          (chk 9 4 3 3 5 19 0x013743a0e99061c4df29a98ea727431e26ab23ab509eb3d6227a90b3cf943d0b57867ac4a929caf7f812eaf2261f3d668aec84af49c24f1f539172d15e93b3426ca7af9a625cd34850f48c1f532a0a9f27579294852d5b5633d8390508b96cfc9092b919eca28a7504cdaa8c70e3559ec1c54a242421ef5f4dcf55e2bd567e952f989a5426cc37c89f9a8a764891c1d9a4e87f9370709b379161f253bdd87135484dabc0b64cd04264a6a757c3cff12d2653626d3e668485a69192d48e4e51c4eeb2a3cb616992755e3fc638991d50b5791f93cb553071220c746a1e7ea9d764e853932c75591f13254a167e9bc5d10b3782ec9d0b4690f0757c4d2a27c1c69ea0843c9f9e8a8cf64643a16f912343d0b7ca55214c827a8d89a3e85be4996484cc849544d3aaf15947532a1a1619a8d29d1363aecfb310484d34faec639230ded31fc877ca4293abc814c89964883a2a87a264fd4993902c71273360e8a827d5f278789b31e27210d349c814f81edee8148d370358827d7655a64cd4484dc0c6187d4dbe48109940c9d6a43c9f2249393627c8f5898555c0d3a13f0f31cbb09cad31d33606b529e6a262c311330c8a30d026d1136186792ec38e97433d0740dee82a269d5492319f275b49084c5324eb4c58932a95785255e812a4933264f0727a4e95664a6a54c0c4853a2a48392eaf93c3c2ec7f22d0f2754e10f3f7b895c9ca93e55e224a948d8f1315e55b352b25 (by decide +kernel))
         )
        )
        (br 99
         (br 82
          (chk 5 3 2 1 5 11 0x01ee92aaa44cf736916909131d095c64ce578f67b9167d0bb2acaf22e26fd1594668a98a6a95 (by decide +kernel))
          (chk 6 3 2 2 4 13 0x0652563d95e3ea3c2bc7d32a2c45a5c7b9463e88f0fafd44e561fa7f91e651fc715d956990f71ee458feff1ecab5ea14559fa89143465fe939fa3f44b22d5e952265d95691 (by decide +kernel))
         )
         (chk 8 5 3 3 5 13 0x021d370fa52c1cd333c9d0a5226479ec23d4689cac4dcfb1b61852a1c8ec8435a8c8ec4d7622621c7d2254abb458a7a331d23b135ac5c529fe7ba0e22e6d1f48fc850707b3ea9576678871213ec74cf5aa7c4c4a54647f88bbfd935d09991cf414a7fa354b98a7b351135293efd5da541547d98a364c41bd2398c7d4f579394c40ed474f2c698cdc9ba5c47d2e8da55fe48d394841ac9545bfd178989ba5e98a66ff0a5c5517131134c6964babe0e1138bcc44c51a4092b464fa9714344c9b46d2b3ec544c5215da4e999ee4ea57076192715195a6ec326c389023b9063e83e906a31591f53131a56563dabc938814ad36970718f95195a6290a6f1b26e2047d4ad5e4ad378da2d9ebd (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 89
   (br 105
    (br 131
     (chk 7 3 2 2 4 12 0x090d1c90a6692a92bb4ad0513a24aa9284ad10ac994adc15a4aa647f659162145909ec0c6d48533011163e95f928891f4734caed9e26d25274a13d89d22c9732445ab4a55bc8c4a94d49d0e458fd575329588714d5153f286b2b0a6449d2a43bec9f99f3396893bed33324286e2992a257a9a9fcae530b (by decide +kernel))
     (chk 8 3 2 2 5 17 0x00ab5b84e93f05928fa5f933271299093f49c7d1e443883a3a4e92a9445a4e92a8452a6a52d3d4868e9292593a663acf0529134114241a529909d3db07256784c94244b3d562948908f25c89afc956f1f2ae9f9575068e2ae4e5051f4fd275bc8c59c948a18eace872dd2b08f8992a253674acb094245c4c7b99b1e7e1971d4c4a6d249510153d135f8b399d0167a644754d1ed1e4d5495f91d67cce4e4153b272938eecf25c4a90651d7e4b95e1dc3e92abf44cafaea64c72de3f0b00fe3f56676938de40a541eeb62b64ea327ea3a4e94c4c8704cce4ce56afe165384fd355fc65034f88f5dcb5a965087b4ec645d8a12763e95c2d9efb (by decide +kernel))
    )
    (br 125
     (br 145
      (chk 6 3 2 2 5 10 0x05255f4ec66b0c89c5d1f2729589f4e4473f60651cfe26a20d629527c83a6c930fd4aa7a4da6576cf29327 (by decide +kernel))
      (br 133
       (chk 8 3 3 2 5 18 0x0cb4fcb12551f49d174ac276a5a9a8f968a5dbe52256629a867d0e4d92a568cd9cc643da73290b194a772b153564ab91ead2b3392065b139f89ca533f4c489a62ad27e47a932b9386d4d4b587bc9a773f27e2ecad4393f4b4f63c839a6d274c5569509d9ed2a19d464bd6c10f5956cab2065a94c4e3e17d314d48f1354c5fa9532e1ec703db1c999f8a35264e9989aa8aa4a669cbf44ccc59207b4e5279691794947130879ca555a19437c7c1fa959aa5a98c5d761534aab6a6c649fa2ea6a6b3187afc989060ba4c58e958fa669389530e5617ead29ebb07f2ee7e99b241ec6f4acae53071299fa3e119588f2952244a67e4fe3ea527e995d89aa952d4c4892662e09b4a962c709b589124caee5627e1436d32e6aa6c65172db2b087bf9964ecc61ecf (by decide +kernel))
       (br 139
        (chk 8 3 3 3 5 19 0x03ec4cb11fca8a3e44927224a54d4a99287d24a45a94a92565298b24a7a76439130a394a79c2c9495939130db296284fe8e3fa1d5213fabd1c4aa9441c7e322a52798ab429d1e22ccba8eafdd4afa9f4b3794f558ba9ed4b8fcac4d4958ca820589ed4f4b92a630f28e464559fd1e5188cd1d164b925439321fd2a11b1e48118cfe95116996489ac648c8c63fc941a52a429424e9333187afc232639fa953149715aa329d0e25c519f41fcc69558811a1cb154892c4ca321c9522d0f528fd4caec51ce651d4118d2e518634963e0fab1265769f07f53898c3c089539033587a759a24b0f5f8c78994743cadc6d3ec31315461e5d8c71254fd314e8cd449314ac3c87a7c4ad1e8b14abb8c8c327eb10c39289598c3c43d629f14a9a8e6bb3f9294d427d2a2554a4d532bb43dfacf (by decide +kernel))
        (chk 6 4 3 3 4 11 0x05d992568959ea6c43aa427e7e63a4e15a5faeeab296cf81c7c4ac5360699a5b47678a399e53dae3e29256afcc793c644f84ec1c4d64ea7aa6ab2929ad1d7e1269f29ca961c6c938ab6398653a9313 (by decide +kernel))
       )
      )
     )
     (br 103
      (br 133
       (br 76
        (br 78
         (chk 3 1 2 2 3 6 0x0585311f48320489 (by decide +kernel))
         (chk 6 3 2 2 5 12 0x08749c27f1749d2380a57350bb4acda50ca41173f7ecc421c4060641a167e20367459464d62e93c744ae2e43a0e21d2b41d1748d7645c8751a4f2d2ba9aa8a4090e27efd45d0f1f52aaf (by decide +kernel))
        )
        (chk 8 3 2 3 5 13 0x04d95e15d0d07094aee92809068722e269021bc8980840a5717419012052b45a8c2062e49c813e90e12b8ba0d0a458968fa81081968fb4952885559334dac495a4e4661e43e72203354a5312772d25a4d59b2b10f40a56af8b87f162bf20d014e50f48d2b4584a562379fc9b2fc793ea548ea561175b3285465687b351d42896b3502574813e84299c83a2e37abc2162ea31fc8ba2c58ae2409f50626245a6a5295f1711d3c87d41d1757b0e024b440a5a2e94b1704f3f8f27d22d2aa1048d3930e7e67ab96e4ae0e2727d93828d133349caf8b95730c8b4cc369195466a98c5c17e2eb715ba7a6665c9e3a14355e6a93a56256631707b4ae2f33095a0d318bb0e1e9d (by decide +kernel))
       )
       (br 129
        (chk 8 3 2 3 5 17 0x043a4aa12249309a24cfa990b64994228459204de225321ecfa9d0653c9124091748d2a368479032515b3da566f22ec34e89f26a9090223a43d3d3945a848912532e7e94a74ab1911950539aba4e839235153310147f06286a543e97358b865d8d3b1638ba664ca76bb4e652056791068914347c835f90e49e02449469905f4ecf2939469d07d21cb2b18ebf44fc51c940de3ed5cce3b95792a743e9964d64ab11164ec9d92a863a24aa0cfe52838a351cb109d27d0250cab52c944ea872114b4854a5452a4754222d4b1bcc34ecd4a3977298b8aba773f09dc66ea9f93b1751d079193f0474f77343c9f48e2f5b2accb0bf9d99655c964e7f08f224871062e836c749a44a2d4a1254091e498f65b2822048f92912a48be6f065a46593487316d021bd128b4e828e4b1d27542b7 (by decide +kernel))
        (chk 6 3 1 2 4 11 0x0252bb4da4e87ccd3b0b787a664049f939362869b5d86191743203272de93232960a51ed2a44932bb177297e96f17129afa962bd459194d504aaa764f2b (by decide +kernel))
       )
      )
      (chk 8 5 2 3 5 19 0x049d290973e90e041a1d052a98a7d87a0f3b0498cf253d9369dadcaf8b793aac5da66238a8e0cfe28e4e0aa548fea1aec2a26b3f9533b4388791f3b2256e29f1f49c7f2a4a50fa378f29529e9d86f3ca8cf62fd1f12f411eca7a666f55c5c8ea865264e2529a97f5b0f299a53438ba3f0b0fe478872dc7e96ea524a89aa48f87847ca60ec310b1054e93254b0c629522b4a93792a4caac8ea329a8b4a824ea72909443ec1646929564c89ea749961a7c4952150e0a93a6a30d2791a16b78790e2ac5ba170f63812f2b4ed3ac518657aa490c9c27e9290adc46d254f892a7c979d93254834a74996184ea156f2921e3f92e0fe9713a4090a9f628975152940c7f7e90f25c51d87035b8a2a7a7d29c53d3d4f94e809fc90c3e4e20527254fd2655f2312e25caf6186f998af4cc2e0ecb (by decide +kernel))
     )
    )
   )
   (br 139
    (br 103
     (br 83
      (chk 5 3 2 1 4 8 0x01cd06b148c3591e3f60e1030f31df6c32dc54cc38790691aaca3 (by decide +kernel))
      (chk 8 4 2 2 5 17 0x02bc8d2049520e1617d1ea3023c8385ac4c7958c7063c748a4cc0e3eab12a808b74d5333de3a4741ff434bd35879358e91d1f54643d1d1f491509192b735204319c53e0479a63a2527148a756e8b81880a8d0f0f74ce3a8093587a2c4a906464913f5161474f0a7a45168f21e8ed0c3caa2519331f9a89aa834f47d3337847a2c388de9d20ca15bc0d56bf10b40e6a1029951890a0b4315652a5e51cac81a3c42e3a0b292a2e1e42e0214f56c8581a67354fafc574814b55e2966690a070750b0c4292e27c2987f66b1d560fa8318e4bcac17e4b0f1191fe5a3ea7d621ccab07322c9781a4412f358ca8213a4593248aac7f928ab30e630f09d3990318d1661a7d7efb0858ff2d49439cd4ba7f89107ea456239a555613396a548b18d2e12b030bab14f8955184592a41aac7d28c9aa7d32bb (by decide +kernel))
     )
     (br 93
      (chk 8 4 3 3 4 15 0x0489cd4314e4fcfc4f9169894e92a5b0716292a5a21c43a7e6aa39fe970914d57e1072d4c5218392120a90c1d354c63e0e64694652a9c829624aa0d3108d3165a98c1e562b4a5254bf29ca30fa1fd8b0789856b34b121cbf11229e0e494a7529cd831626294e55a0c28e5d56a629a952558873154b4306e7f90e2ac9f4492552a8ca087fa24a523e5a9ba53137d929253134153548425e6e7d94a8f86b21c8323e2620d13838a541c3ea3e42ad07b5a4d6839064790e9513e13e3e9e4874bafe06c708f1c53e5490611b1da7d4b44df61f63fca344d8e8d0329ad1a44846c4ca37daa420e6b24683a62fb54a644fa954ec3 (by decide +kernel))
      (br 125
       (br 95
        (chk 7 2 2 2 5 14 0x01ff074bc8392e3187b41ea6730f64c9029285d48848d1d0f18d6264843a374718cff56d0c1d4ad4ba0f030a139a86094a829522c91b19cc93848b358e8dd0e6281aaca3c4c09787a84994b50211998a0e40a747e8fa974fb0c7e98a4092e25c992549d4f8ff095b59fe7b5684cb3592a3 (by decide +kernel))
        (chk 8 4 3 2 5 15 0x027c3f91e7f90b13e7120e8d398b13347f23c7321cff31ab40f631aa6b139a9c2b456a3e5a94c4c12a8f568a11439887b94a5aad7b8ad4d47b588730e644bdd4e46453a252989a0c28552106238794b9bc8929aff262c914196a529891992a955a2246f2042065a970ff47d5a42902419ed4ea3056d3c9f14b1f5194d12b31494c52848788ea57b898a8296a44a18fe97254a1668cf8a525c91226c6731628349d4e4b52529cc950492a525de5aa589aac21c973fd5228d4b46d2f95898aa61e1acf74f84bd46669072b0949b51a519022628d54b242049faa4a59292f8c84feba46a8ea998c3c5466a8d90a153311634be7e46cd441a04a2a7e3fc8c1066aa57ba7d4e12e5193f1910628d3e95cb481a7ea5ca58ac3 (by decide +kernel))
       )
       (chk 8 4 3 3 5 16 0x02dd350c64f8734a53f5ba9e9708f94aa2a8641c4c4f90298935091648f65bcc4810fa9785a26bf7b8649fead2dc8087ba3d1f56a9447a5c7b0c662848c747d2b5eebf81a46a3125504a58991f8194e0f60f641a2e9a1ee3681a26f75fa46ab11352ab64b93b8392b2572d4854b28c57947130cd25d0595a424c60e5181ed5e5bd1626a10a594b2b28d034cd428f7f95d4b44fe4294a3a96a85ee23a7b10f91a666392351d2c5358e4b95e1124b90b4d51cac95a9266a6a51a631b08ea6b317fa7e4bca54b529a781ed5f4b4cd3f585252ae26f70a8cb6564b63698c1d4e0ca268d636902f71f41b4ff9892e40a747f8ff44d0125d0b40a8446e622ac2056e9a9473b2531b7ba7c24aa13fd2f0308b999318dc1d7ec3 (by decide +kernel))
      )
     )
    )
    (br 84
     (br 125
      (chk 8 3 3 2 5 16 0x026c4ba265393e8d84f95aff8ca524ad2983b1441d3508f29c979fc3d2628c56a5c8f8592943d3e49646234ad0ad27e7f2d4c5fecb04bbdc9f9aa46ab20646d0b4392944c4f49b94c0d3514796a530b7b825d964944ea5d422f65f60c8926292a329e9133f25d074ad4f2f87895a8d137fb0c2c53e47a164b5232471908d8da469ecd451cadfe27e3e21d0b87aec9f8aca933f2ac559475b8591f83812a7334ca385c7c4aeb27b9ff0f9892d43c21e8ead14556a564fd3196bfe3211b1913f56cab968674fdfa46c2e6a41c9f89a94a91968489369521ca356c2ca3a869a95b1944e5251d134f64ac7 (by decide +kernel))
      (br 97
       (chk 9 5 3 3 5 20 0x04d5214c46b40c1267f9891624c9d22c6f3d8279fc5b8499fe319fc8d36cc47b4186d40d133bbdc4c8d651cf64c5ee46abc98a42418d62649d2048d1ad5f07135b38a398a7e818aac146b83a7c8288ecc5350713d91b217b890bdd0743e06971063b890b2c830839fc153e1213a9072b4ba264151b32d137b84dd069f196f720641a5c872428cc4e1e2568b48440a74458f71dd0a40a7c1be0a1de42971ee3b91390a1e0ec50f7418ea9590327cd6839253fd1d234b29886b3dc7ba0a85a0c4c4814fc1d131ee8725a989b58a891fe919124b9031212fa6e41506ff2428cc3e5615eff4149fa5687c8c27f195ba24c789813c6b21cee7519496a4a9493d90a5681a744acd64ac4f98e4f1ad0643a6e4ae26226f787a341adfefd83a84476060d33b89f0526e6b23a14475484834153f9593f89b1c0db2b13e0a1127ecad1d51a5dfe0f64720c8904f1bc8336a7a7ea7c2469793c75959929721e0e4fc9d9464492e4844c67f0b27ea5bfe6e225231433f89c7429a5e9da36818979b52383a7dee9b2429588d5092f2bc959055dc8c3da5f333586511b32a34812248da15464f535263334fca126aa7c6c12e9fc748999a468dc15ee27e43c75290414f6a12667e44bfe261044d6466b12f2165699cc49789a93f318da2691bde1e43c92a1f2b0f72124295d5446cc74ae524ae5e485ff3123697a5687a461ee42c51fe9183da36ff9593e87a860ea7 (by decide +kernel))
       (chk 9 4 3 3 5 18 0x04940ff4d9d4b29f0951967e8f20e9286d4793e27e89a654f4948589b09135a166f839611be1e9704ccc5fe87927359469f65ab408f12247a659292bdc9f65aac8384cc4d5a41c1edfe48cfd83d745747f06551cee939edfe15a329ed137b842ce6f748d2e12b311ae0e9909f48e0f2565abc47d2b82a163fe264853d8390f48d1341d960d685a0a9724282a7c8710e4fa0685a2665bdc91a0b0f2ad161030757b144a448d29498f71314752e4305628879172327cd6256632bc8f067afa369a9ac47ac49591f0518a43c57cac8b91828b148b9fc4c4c91a44a8dfe26244a7eff44dee06b23c47a7ec52be0e9312f62a1c9f69a9c4ed299092224247912224d61ed6282bfc2772187a0a89a36f725a9493d2b55d90c1d0365889bdc9d96289a430708b2751ea1c0c4be0e8788fa8647916f721e0690ab64a12f81a0f29509214fd0708f9fa531312741d0f35c8c8990544d1f46d292532148e0ed328d4eb726e8f89f08d1d56e47a9a226fd2b6baff16e4993f0710565a264d91e4a90e27eb723d2383b4d161fe3fd0b83b2c56a160aeff65a3c1b6429f0249b5077fa1d3215a4c52965c1d0f9282bc9b90c8c4c91e24245c8c73359232260a2650589946ff11f48d6ed353aec4152f7ba3293844a628cb2cbb4ae1e3dc732244a5194694697a6ecb85821e7f0b4bd054a626147134c5fe15149d272f3fccaa2693c2e0e4fc95a6e8fa769792f52c0c9f94b130a1d45354f63a9788ea5ecb7bc3c5b89b13ecb4ae5e9492927c7b56a770792899a7c9088d829124a94665bfc449fef720e8fb4c4fdfe3fe0a94c4d4ec7 (by decide +kernel))
      )
     )
     (br 144
      (br 131
       (br 93
        (chk 7 3 1 3 5 16 0x026e9fa7aa0a64699371346d2b4cca70186e2ad295a68b25699b1c4cd1a8d96e9f13da0a664f86994a8b5b98e2c4992959e2647d29d872909527d325896e62c1427cfa27c934d84c52a9b6789b618951f4ad132af29da640c9f2c56e22c5144acb55d1b532a0b3cc3a1882a2c9f2958b23 (by decide +kernel))
        (chk 8 4 3 2 5 16 0x0315fec71254f98e24d4131d1a4a4ad15a58cbca9a82ff13e27d5e5155b23938592144fa7489a5e59e46ad117315b89f2cab8a833d12921d1657a7494a5e91926ad25256ccd8acb1472852f5fa566391633d234bd4e2bc835292f1314ca52cb1424c824c99b8afdfe9183f94e9348c9b94a2c1ed5f7fb1d5a24aad2025386148d5a52a2ca15bb4c2d6a3b2cd331d5a32ccf22d6252c4d99669c945f9964d98a8b5b8ad2c49ea934119a67ccca4ade521329495f49d414f962cb2dccf91c0c4a4ff4fa1e27e5a4d94e204458f64148b4a4854c5961c51350cbf3591e4dadc469fe6599e40a56a74e92b23699a7c8b1a634ca795cbc29d9e4fc8c27f1b48d3e9991626eafa1c146691a4e916c2ca542046abd16a127ca74c857d432151a5ba848099e41881a467d4fa6c40c79afb14a4ca54ac3 (by decide +kernel))
       )
       (chk 9 4 3 3 5 24 0x0b58a597a2c7f95b9a8ff0ff98a7ebf14ac74bcab698b1295761773967997332ae97cec7fcac26ca7619765b84ca2d97230d34adff2750c5592a4f9625f96e34cb77f92b2dcd36787bb14b714e7fb4c5398abb9f8b12de863fc5794e5b98ad39395f49ca131453d96d314e1173750d865896e4abde470505ba2d3a5295a14ecb34c6693a4fb0e4625f555165631a96a2e771913f2de0a1574666214257976956794ad316b63cadff1f1fe315430a79ba870525624705265312954e5fbfd864a89a93230d162f2b757c994d53d316462648ca6a4ca2e62262a74b5354abfd9613232d769f2bcc3132439421ec774aafcb769c6c4c57e9ba862fe769189eb1519958ad1fe7b50cafa56a18ad9dcc44e9325692a9708358895abd2a4edfecf0af2c66a56a4e4c56e62c8d9614b1b48d2b5597327b2b46cc316730d4e5b98b235dc3c1a64db1c935684d962ff43c9f5d82c57634c63465164dbfc7fa4d7e1ee8b494a15b8bb20a94adc99658b713a8eafccb4ad8609b4955a55b1cb70ee4d88f932ff69aec0634b93eff2dcf74753647b0d4a24e4392a52ac48cb0cb712525e99a868fd74164a1459870f08b4ece643a0ca7a3e9f4e83393b5713a45d0d1949cb76690f49d392ed299e943127559464fa6497a6693a86a1106b18eafc49c994ea3a0c34ccd51949d561fc8ec9d195891a21d761169d5bb2d9e26ca10ad2ad8a9aa4e7fb2c61996d33dc22d9612961b2d8a50adc59d96cf91c0c2dca1142d31a64c9b434d765895e9531dfe28250b0ca72bc6194ebb10e9516ec515aa08934fd2d9d85be5d0ec70a122cad29d6ea18bb09b6395f5b29d3f69c754a0c730d42f756e52032ecf3b5b94eff0b7314af2aca16194ef71a67ba564713 (by decide +kernel))
      )
      (br 74
       (br 99
        (chk 8 4 3 2 5 17 0x014a9b34c69cbc999a629e5a80a6a81869d4ca0a8e67c0c8794903979561fead2c494aee771f2863e90e67896842ad20ca32eccf25a56ac5f65392547c9295aa1896bf5255954a9abee5297c6408ba1c65f681a4e15a58ced962ac8cb2e5f0f12d7fa4a40c8c8ad2c4a19fa0eff9d850cb52f439562b4adcb51f4bd0794c4c2ae4e40d366991b0507521e5a55a0a58a1e9a829912cf21c15ce60f2479ccf65287334d133a89726d3f244a5948a1a26379c48943ab44d672649765694aa311640946a1052cc63e87a4e67889295462330fa1a26ab23247c8fca52726b19524e689ac5f622c66a5aa32ec3fd16438faa517e9799eab0b2c9e6221cab96a324ad5305a43aa73f0f230a94a2cc652ad0931bc734ac9733e5aaea1e3eac6670b (by decide +kernel))
        (br 95
         (chk 7 3 2 3 4 16 0x034cbb28df719098bee5e9dc3c1a649cfdf67b9ff1b069cbd0b56a0a9a9394a4bb4044784a5fa38aac12e527faed01ab84faed0e34d0127e4f1f07f50535928ab93c3c508ffb3aae93a53196788fa4ecf4ec9ac641f632948d38fc2c45bfd2e14156943250fd26d3e0bb1f4ed761ee7da4c8756942106ad64ca60f03 (by decide +kernel))
         (chk 8 3 2 2 5 17 0x0113226cb95a06f743c43e628ca16a190748c9193f2942d193fe0620e2170764a5c4c61697a0e8f20e65a9c9f3fda6ad07dc65fe3fe1e1fe9f9183d9369f4ae0eb11231372b4f91e1964392e47c0d2b7f89f2b63e04ccc50523dff2b34d4e246928f28ca0a9f0ad81a6a9720aa787aec92a4e8ca560c72b4651e3f83ea0d3e4589d22cab1f54213a0924d1f46f458858ea4d4bcad360f29f12b41ac404ccb529494d391c1d01044bec7d52962295330b4141636f8392e8fa32ff95a6d7612f2b53b3c7b88594612324e0ebb0a34cc2d3653b3c91a1610646a470f24f074650b6791e3dd071bd2ecb12697852a661667b4e56af (by decide +kernel))
        )
       )
       (br 99
        (br 137
         (chk 8 4 3 2 5 16 0x031448a9c5b88b4bd0e21d2f3a8792dd36ad0f745a4a11692adc234b78590e8f56892add4247d2f5194e42d414bd568916d5692b29d2714e20912629424fd0faecbdfa27f0b0a4bf4ad7fcbe32a08fb4ccadaac136ae90247d667f3b13b2dd439f94eff0d62773f7fab655cbe5a2ec9b504d3103319424993623c9b61dc4459625b9262dd5aa08814dcec0912e8f24550936ab15669a9e3a40c5a5417b85a4a35d505571d928c512b47c9b4bd250c5c29048fc892f8ca5a6d1033eca753eee3ed2652a503a8c52b74129e5f7128297b0e5a3fcb70a77fa44b1136a18285895a509872d9d8565054eeba8b14ac385a4a25f4915e9319615b4151553295164d94992adca129c4bd3650b0e5307 (by decide +kernel))
         (br 133
          (chk 8 4 3 2 5 15 0x0bb24cc523ca18ff50d5a5c543479310ad69cdd435f937296ff1ccf74dc750714215d5197645cdc1646d37cad5a3fc95a6e9f8ff4ac974fd3745ab4ab4d87b2ad3f14349d3f3d95643ab44d4814ba847bac57e12e51936ad1ee4b90e97aac8191eb16585f9454bd5a5254a50ca60f3323e24e5f5f92747c9b3144db25560ea9741c23ecd67912ab4dd4221c8fa8c519367baac8f2854a25c16516a128ccb588649567132c55cac26c8732e5293a57852329489b50cd39fa577105593671515398fd755afb16e252a32ca792248ebdd4a33c8925d374fca52569b8e2476029b14a67a868f14afb41d42c3 (by decide +kernel))
          (chk 9 4 3 3 5 18 0x01d4934dcac25f434d84ba5e9b28656c31862857ed311295962cb2763da564eca36594e0514094e14a9fb3d432b61c6430cb195a4e4cc6192552cdd279485696e3d9774d0835592f56cac9392b29a0fb4da1c965e9b1274bd5acb043ab4a1204fabf8ec0c29d624d81e52f0350c142c4a5285fe678bf10599aec294b17fa8e82a53030b17fb3cfa2dccf4bcab92834e3b334ec51cad359890553a7f1f0ff9789b15b3fd2f2ad5a52b4ccb9989899e82b4e561ee7609b569572b13356b2cbf818ff2dd3b2ad3f2770514b038fbdc27e45a9c93958c52c4ad0a19ec8d4ed5a15b2b4f92624d6253bfd960f2bf23c7b4aca515a8ea4a5faec6291d4bc972355a2f29f58b2c41848a574d65aae064ac33d05959eea723d870f24e24e4da7c930d698ade4a0ad3ebfccf29cb74a415b2f5bc95a64eccf052d7666ff50d76142568ad4d99725056adc9316eb10daa52864b29818a112b14d36a5a9b9792b34d2950c958707047d46bb284a7334bf12d4aee2ad1965395a51ac6322fc576b258cb60e2fd3d2c46785893652d4d2d33e0e439571f0fa429715098a4695a2ecb128d4a4b51f9ac6652fb (by decide +kernel))
         )
        )
        (br 149
         (chk 8 5 2 3 5 18 0x023a9498a07729c8f2ae3a949f697ab44bd318f94ac54fbdc64c1c42d622530b43c87a46ab4ba0e7f89d20e87a4a4a5193c99a93946ad2462cf237fa369387fc6d2340d0f49e0eb12ad3ecb0f6504994960e9394669abc1226693258946ff1471fb233fd9a266c582848ebe9b4c8fd58c1d3e69aec4654725d3e26ca10c689a8e4ca3c319469f5289b246ff092c0e5ea5839051f63ed3ea509793ecb4baae1e0cd4161e20a8d294991c576ff34c4be1efb538990ea8da1e295051ad355092326596ff34d5ec3087b0cbb12f92a469b49e0e2665dc650f7d87dac5ee0ee19b19a3a8497a942394a318a51f64a9392722d1965ac451aee06cf (by decide +kernel))
         (br 129
          (br 103
           (chk 8 3 2 2 5 16 0x03ca749908c9f53a4ca04a1a2c9aa161c48ca469f4e8f7093458de0eefb1beae2530b7ba75270de9aa5292a3e93848c752947c24cdb2738a657eab023b594fa657e51aec459460cb2c8e21971d41d19479128b156859166f4eadc165164087d8bf458de9d0cb7da3e9f25c993b90711d465162064a4cd0c3990efb47d06264ca1028b116830fd4bd256588193a329f0cb4fa6440a8cfa1331d4651f09d9a96f25119a4a5e928fa233333fd2f65a0e8b10693893c75969f24a8fa051eb129494a0e27623c749ac652f49c4bd3b50c3ea663a94a4e4d47d8c9c426b2f8ea3e93c043fa3a97a764bd321163b92e5d1949d9ac94535358c882d45194e64a815f8a521c7d252fb41c22cab878a58ec9562204a32ad6ea1 (by decide +kernel))
           (chk 9 4 3 2 5 19 0x0325ee9703ee3ec97ba7cab14f8e91d85897a7e1e29ea1ce54127d197f8870fe7b23c2b63a9286f0f32f4f61e9723a7da7c9ea4b2355847956f724eff1273fcfa7dc8d62cb08da3b4d659f691a265084ca3c4ba7cfb878929f71b474ff11d4a5371313733a3c286267dc3d4ac309f6584d63a8cb2c9ca67130a3a7963371972325dfe8faec44da625f1348d961ee49d1f4be263bb4c1373f4bc7f2054327cb24b8b125d1e4eb2c3ba26a192866a4a7b8ad899361650e23a87a269123c9b4149d4491d495293d87326c874b8c591b2c25243cfd234e897b2d3723a4fe5e94c4d5ad34587b9294dd2f4d8a30674490a51a052950c4c4e535465296282ca044d6ba712248f4eb2d86b709792f92add5a4d98a25c9f48c4f92e91ca40b21fc8b7dca53eb11162764a4a6aa62add9613a62ca52513d4a5eea123c27d3694a95861255b92e4cb2c9b30d1f163234ed770724a8f8c54d89b32ca0a4a38a2c165a66f18a47b0d3a428994ed761169f21c3b9ee52d0e93116418f749b244993a479294890eb75694f26661ca50f0cb97c94a190e50e161ef3b22d6e1029acf5437f85bb2e5e09345a164da85871d24a93861a523ea4ad33ed425246d42cff56963191364bcb7699f71f4b82932726df65b94969c9465a4a5246d9789f494fb21e7647d252856e0a18d8da629329f61ca60ebf (by decide +kernel))
          )
          (chk 7 5 3 3 5 14 0x06594f464d3a694f47e7623abf316662fe364c48ea37335c52346586ff0a347c18649a9c9138a932f5f8aacc5fe30c1ad4e4b86d24a98a9d7e6288b25d3365861a744eac4a52859f2f2ee1e91833d0f2aca761cbc0e25d969314fc8125d3abf2ec43d1b5f93653843cbd965dac632fb12305bcecab48ca726da71f8085fb0e3611b3166ec347e1e30df6f7 (by decide +kernel))
         )
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 125
   (br 137
    (chk 8 4 2 2 5 16 0x06294792b0c155afcfca530e4b0327e276a3cfd5649586c72be2b67661a8ebd0c318e2873f9ca9c1fd8663b1414e55a467ebf1562ac21d0655b1cd39f847b1d4aad929610c7b0dc42ad8e15658a457e24e8161ce65b170beb1c408b16397a548ab224a945cbd196873349b56cfc07f23cda4ab1d5a1bd8aa596c2c638a3b1cc392ca413936d6423d5aa563953948b52aca530d29152558699bcab5f96a2a5872509ca94a96397f2d8bcc4272a79f9365e82f7254b6aea1a033f1564dc7d8f23 (by decide +kernel))
    (chk 9 4 2 3 5 18 0x010794cac858ad5250b19e85cad3991a6a80b1cb5080a252512242a5d7e62880e452d53897c3d1148c2449aa24859888da247d5f935235422fd4548d8b174f94f48d2541d3524a147354957e235431724a4b89fa46c5495565ac440fb3b5f89f508db298193155427e8da473d09da467eb6a2f2d6294f110a3a6b0f40c919ea5b2908725d8a8389fd1e2e11296a46a726ca198c955213f2312d44c5c4a543236630f4449c8b0a9e51cb47d8ba024961e4a52d83a858e5153510e4b86d21ce29108392e911ec8188a2e4fe472d43c18126c5e6b014a57ac302a4a79fb14a10dead4c62e0c54b91f2d85837824b633da873f09f9290294d344a53f316990328d571712a4d8971bca32ac934c451a6e5b0b5f82249728f4d92a5a4fc448713eafc27e6d204853b92518d12a70979691aa14fc5c8b9015a84fe6b255f9494de53030a3c2d179684ec5e4aa92168b93580a52bd61804f1fe7e47a465b0b40d97270ad8197a202c733e4619eab2d458e6aa1a4e96afc55a9c2acbf29e4a9684d512a798b0c50d279292398a5aad8b88b88bcfd2b31554bd8584baaccf0c75392a43d7e4dc940ab92cfc4a94e4dc8d8e50e2ead88b3445d03a282b64b1742c0f6834f84fc8b2fa1c4da7d533b629621372522e13e55cb41472d4aab62234c9b1fd3794826eba9fab456a56a1c5c9f8d38bc7c4dc1e4b3b09699d424d829c8b6991a5192b1743c94c2c959429b56953310c58ba6b01638c744481048b1c9f92a22890818b91763c044d602929120cf172048ba1e8d9068926d074f9352db112024f9121ad232581892a7442e7655a2f2d54b1424a96a46a74049b6388bcb47d4f92524b2d27d02a16195d254225614ae6a2c53569937251369ac059ea5 (by decide +kernel))
   )
   (br 131
    (br 97
     (chk 8 3 2 3 5 16 0x01432d495110a2abc9b2268dadcceaa66212989cf51b0caa39172d50850aa547142b792be4116a11f5062847d87c84142b792c0c13a4c9165a8a726c94ad4fa22e8b317c8a3aaaf99288789693a91458c6f9509311431b23698c853e0e25bc9427a9296f294fa86065eafc4b53d88a26879134ee4a9893d11646e9aa2cc49ec440a12bc7d9dd6c2ed153f257c845aa6a923420453aa4874bd3a4bd4a46b2461e3645a5f0f26c29b5b26eb2988a59194d4c53d8da7e420a29c6228da269fa449b14593a5a26d27909058da469f236a2a5e91a9c9094e97c3d7a11a48a6e5ba7ca509da465f3d030af53e4cd2fa6a7b212ae4ed45409163e8a948c9606c504098390c0e5e4bc8289b97c858a4cd7e5382049b90b148d9215254191a5ea75e891a9248a6d8f01 (by decide +kernel))
     (br 105
      (chk 7 3 2 3 4 13 0x048c8733c2b5012dd7a4460607b5b99f039292f539257c92f33d3642d25504a795c9c06b939bd2e4d94e25448d214ac9bc2d8e0f6c74acc55aa5142494ad51e2228440d22ad03d9c516bf9482f4fa4cab4b121ca508b56942b708f6396e5fcb61614e5e96e92d7e4713 (by decide +kernel))
      (chk 8 4 2 3 5 15 0x027a88a02a1abebf0bd48a0263add2321c1ec3ea95115696e4983364a113668e2ad94a42b7092ca45ba4f1148a4c4fa0216e8da4a4aca4aac45019da6d7f032222864ecf0939d96e24d2197897c0ca905b96256cbc2b64b1181a453b4ae4e13320c9b48adc438ad1294c55b335bbe45682b6ab254a5115bc0d2b668a9cc420d0e67cec2a68b5bb1d211512a52767cad5e57c27f5351e62a28919289eab4aa8f92a68f2549d332432d8893343c56c8450a4b0331e52b7057a1cbf7c96e252b72b58e95cee26cb1335f831cfaaf4cc36952b52dc12ba6ad5f2638994aafe6220457a54a931c99a440af26c8ba293b5d1372d3365648afd420a9c855e8b2443e922a4af4515169503fcc536262399274d3ba2626c8751457a652a26caf54b2c22c2ba6536c7568ad2568b0fabf0a999b2d8b0b (by decide +kernel))
     )
    )
    (br 143
     (br 101
      (br 159
       (chk 6 3 2 3 4 10 0x0a8c754b50466c3d0113d8ea52474cd888889573d5052d4762618f6b25e035319a122612d6224da02514a94962615650984b526d6e31c47697134050f3b (by decide +kernel))
       (chk 7 3 3 3 5 15 0x1051258891d95aa42dcab80a1ec705aa835f2a4ad54e3a7fc0c2bccd475565b91d81a5c4690366887a22950c92b6bf132726495a6695eb711156a7295cbc9c93281935a1941a589995bfc3e95a4ca1f3b9e8c93360a14e4cbfe5a2971116e9dc4e4af90c74ee1e4ed330b74ecc94e67b137c84956e9ab1d2b8e8f909929e26c72fea94ed3511363c7447a772b7f91b4ecd34065f31 (by decide +kernel))
      )
      (chk 8 4 2 2 5 14 0x04d49b09b8eab4af13d235065293653b14474a74d91d26d6e9187ca0c5b4dd2313d4b53b7fa4a9196e9b06d43a464d94a53aad8b1311d919173fd8b0301375d8ec8c91bfcc94ecb75697a244ff4c498cbc5493199c8c9d952a5036a6d3e52881c8d2f56c9415aa524b139da571712a378974bc91a5e6f4da2eab11789a9d8ad31fe989568080f6958b98e5eb15270f94097ab71f26291228b5393aac7c97a27a96a3aff63a7e9b898b708925cc625dfe9b45d3f19a123137c936ab818a74c480a064944fe3b014f88ecee2e2de62912221f52e4853b4d51798bfc49e02888977fa6da6bf (by decide +kernel))
     )
     (br 137
      (br 101
       (chk 8 4 2 2 5 17 0x018a44a82091b8b25525b4c595cb42b585b08da9cc84152915165a2ba246ab2d56844aa4af956a3c867a25a1f53b56d5454d1e4b11272223334e41647d286bf2581826cb2ad40426cab5ba258e2b4ab27aa113a5693d50c95531d0132ad63a5654cccc3968a98ec2caf9a64a84cab5412bcb729d8e4b54154941958b74e55d15a558559fd2b46d121fca12b64aa90ab548439b5a62b49b2856ec78e84ae6661cb44cebb1d8583daa49da8ec794cc417943956a0933310556d6a13ea6329b684c51a409124cce6ba126a3a865bcc59a0fb0f324ad2be55d434e6a60bdd5e96a1c3d6354ca5b268207d28ca1515864ad7cada38575fe55b1f0f325479dcc4b596ba396e1f531568b751e1e9c8952d65bab68729131b69a6bdcae7a0a12bcb5314ea16d227d04c9f5233d4ac49abe24d5651d315bab64af9 (by decide +kernel))
       (br 128
        (chk 6 4 2 2 5 10 0x018ea54fc7fa8656c56b3652aac9bb2917a0cc42635f90a869597a2dc9929d41286c3053d0d7a55b1e473d18630d8e5eabe91822d3f44a62bf31d6e1eca74c52314ea5dada71d (by decide +kernel))
        (chk 9 4 2 3 5 19 0x08f40c8590e28a52c842a54b2d14323d5b31638439a6ad92a462b4873fa8c568ad4adfe31e4611e8b85a6c25717699362569b4c5fe438f6a711e53a7a45837d3c7f43d8e4ac2265ac9116ad08b53a1ec7528a723d36ab08b42d2b4688b23c915290e42d254d8f926ca555abc24a99a5b4f43c83559173fd2553d4611e8b4dadc23622909235e84e66293be426d16548c94e66321123032f67a3244c593214e4458819cc5cbd9683e6233b24427e7f2be7652e2e91ce53d07f11744d3caf4f5074792829cfa1574e94253be53f98a4b3d87b0c2f45257b212458a5085194e55dac1bc93b6a85472de524853b4cd2b568ad2ac388a29f58a5096e5595a30cab142b794a5628f2993be67a27ead5753d448a1a8e56cec5ac3ed553d9dabe2849949cc550e8ec32ac22556a395ab70c5a38da3e53a095519ecc308b5b9869d2ac2867ecd48939287472acb7418699ecab0f6c50ab48add5a2ac51b14d395c5c2daf99d93a5b95622e574ea48be44ecfcc72549faae8e2dc932ac9556c4461851edb4349956568ad2856f299289930d7d14661c5d110ad30d7a4489917fb093688ccc5eb0e161429119250b0e2f3f9682457b551b48b95623d6e3dc9445a84af95fad98e504ab2b53d23ca145d6e85a263a34cb7142a1a8a3ec2caeaa68dc7454d5f133474a4fa2449b282a99369916f290c3509464dcec52d2b4ec9b49d3aab156ad9e9412b53b094b0c934eeda56d1e4af91f2ae9924c99a559615682b5475b116ab0b7b0cee4a293394ae5a0de92d755b57e3b17093936ab51df227645a6cd37f899c84f94a6162b4b0b4c69e14ab334c2957254b62e950fa4a9f244885d1d5915a8ebfda61f236bfd36648859f450946894746d498489b4893149b55b1e62bf (by decide +kernel))
       )
      )
      (chk 9 5 3 3 5 19 0x0834acaf535032b44e5477ca5629ec381c6ccd206548ad13a56957034d522a389f89d818fa7ca45862b4914d490c9d5e2b54725d9b1104dced1227f5d2a4a10a9409272a6d6c30aacfcafa24b24a4815086690f3f47adc2a62223ca15bb3c24f694f5455767e5759ea6854aba69da69f2f818a5ccc48932af8cf2654219e4c956a1a7a5f039a897c445ba5f036384d481489370395c75310b72c5359994f4c497a873f619314755e16b5babe97cfccd19b43638c390a570f04d98b2b048cab2dd371d56c0d8e24f0545c13647a6ec7014c7b9f9f5363fd3b24d1ebd8ea2ead2dc93855a6ec78e96ea76982f64226f2148e069aa6c52d4a2945b1ecab13799a46a1a6d8e52d1b4f831536a18fb2325d7aa76181a52e3693aff4fc2f64e2a65ea969aa449aa6e6613e2f52298cce771d0f62d33b4cdfe53e3a12b3b98c5c24aaba7667a24974c422e672124ebd8ea1e13549ccf19e59b389d6289ac953950cec18b4d55eb733031cd677318bb0c26b3b5ac47a7eb5a463a29a98a8e2f2b1555b94b2158a4d8c59580a39c98692ade9a50c5c9b4493954c8ea6e9ec85171432b6784dd549510a4ac5d2b98c6ca794f9aa92a0a8a04c9b4e244aac4e92eb728cad2863a4d4a1514489322dd422de9a1bd4b4d53b24d9e143354bc75862dc5694249893274ab938ae902895bc759a16e49902891865aa5d37035f92b50c415860ad99d352b8ea5c4ec4dccebe629a69aa873109b2de3b3f236a18af95b3ca69514d453d0e4d91e2b499224eeab25e25eb62ae9ac310e4887b23d3625c9b21d16b7122518fa5096ecf8e94d4bc264a18eb3e370302449b28489558a113648ab56f33023d6e8999cbc3fc7b4dcae3a31449d0d3387b1d9701 (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 146
   (br 103
    (chk 6 3 2 2 4 12 0x011b26cc74ccbb34d8613a9b256d35796e103b5a44b51425acac40c9b2d6af95ace4f0713746c34e2e83a36bf20e8193741d2d4fd11a2cf586fb (by decide +kernel))
    (br 125
     (br 137
      (br 99
       (chk 6 3 2 2 4 11 0x05f94a479f4a907922d393157e47952ad14a2fcfa2a543568a76194326646574bf032cfe8762936ad9d8a514a48936ad4f5573f0ad8b828d0f17629362949fa736d55c7c2b53f1fc8f8b95727 (by decide +kernel))
       (br 147
        (chk 5 3 1 2 3 9 0x0c515f5962e4984eb4c7f28cc1a4e8e1464dac2c927f4797afc5053d142539462762e59d1d7ec3 (by decide +kernel))
        (chk 6 3 3 2 5 10 0x051d5713ad313f4bda65693f52c4e8ea3f95a5db14ae850d1d225db4d7f170bb439462ad2f4d922659531f (by decide +kernel))
       )
      )
      (chk 8 3 2 2 5 18 0x0b301fcf25089f4fd1f4dab69655b1c1fd3f638a325cd3245435f82849b324915f953038383145294ed38ba0e9f9f42be7b8397f3d117a5a7a8397e50cb68ac34bc628a5285861a7454ad3f2569627ea0a6b5f0b0a7e8e0a723eb69d64864d24519424ea974748c5c13f47b082d499b0d1e9a968b4a852264c557e4555a09fb0a8347324ad9e9414553b51e3e26ca2a76ad99227ca2cacad952c99eb0e0e0a56995a96957150c33267a5fc1c11e5fd1d63a5c5d8e2fcab2b54797c9c9da8e30e2e51e961553249d4da2ebf32e5f31 (by decide +kernel))
     )
     (br 101
      (br 131
       (chk 7 3 2 2 4 11 0x0b7313230b34f8a143a473b09b324569932f2450e0af9ed16464989109b3d324093439feda2bea5a675528522ad5bc4c488d3314fa2dd2f4ecafa692a0fe97d4d4710e555471775d89d7c955689dded5f51e5a09b4491356adc9f192cdaa6a3ceedb311324c5524b457a668da064fadc95a6d4229c9f0b52b94f5f3e8549b427e8b3d1f58ac3 (by decide +kernel))
       (chk 5 2 1 1 5 9 0x021c5095a6485093d57d22ad2a63eb70aba985dcf4ad978fac7236c3 (by decide +kernel))
      )
      (chk 7 4 3 3 5 17 0x0049937435f96e156ad14a3ed558b1304f9f51f4d91f5984da3f270935293713628c526c8986495537275fd8c2dc95264bb5f84b893a629d26d2f5784bd1323cd29d13695538632554ac928a478c349d4e24d2345d5e52cac368ea4a91252aec1876b55511255220a1265292bed6afa22c345e5625645c4c22e26a12568da62afa382652aaf5d931284835bafc578de25abb324a2cae2e2956e93ace0ed3 (by decide +kernel))
     )
    )
   )
   (br 86
    (br 125
     (br 101
      (br 102
       (chk 5 3 2 2 3 7 0x11140c4c67a4cd2f96a364f647431532ccab2a691cc65b0b (by decide +kernel))
       (chk 6 3 1 1 4 14 0x021e5590e2868748d8e25e871ec934a57f3d2864e63e18e8b4e419d4f3f47e6291a9a2c6cb8f254cf52322d3f46c915362a262730e24ed159ea634317651a3e98c2e5aff (by decide +kernel))
      )
      (chk 8 4 3 3 5 17 0x01568ba96949473110b7f8ab28d07669171cd3350d2714e4dc8c831068728e632d0ff13664c8e0e4a61e2ac558df2327211b6d9692299bfe233d25a93896bfc49e6e9b2aca1a0d0e3fd274dd47151569493150c50e62ff4a52748c27f6d4da868793f93aae7b13071499461c49540ca39e9270de43d26710e6a1a4e51aaa49cb449e1e96cf425e4bce3439ec459a0e327314970c4cb47988a2a9891585a2c85a8dfe13f21e639fd4b28e628aa521471f4bd8a2ac9fa4e4f3d89afc9b9062ace2325115fc889fc4550f3748d3609da630b49e5b375289195693cf62645c98c9caaa9b0b24e930ab93a2e85c4d7eb31fe3fc7fc2d17969334b62a4b51591a5245d2342e62079b693255a8691cf50b8991b45c88a628b94fa19fc2876d96a564a92688c2c4a4c59ec4c96a9a62bfd7ebb (by decide +kernel))
     )
     (br 129
      (chk 6 3 2 2 4 11 0x0b731d214bd4f49d3b0fa9398a1f46f44e0ea891f23f4f08b24243ccd6e4cd564c8fb132424cbfd973d (by decide +kernel))
      (chk 8 5 3 2 5 16 0x0445234593208396a629eccc96a63235dc1c26c4fd3998db5439eaab1314b3e94e9ca8618a5a9333b50e2a4dd314565a131a98a35255553931505332d8d888a1c9f48c07694a7c879e9f491a64b525e4390b4f52a23690a7a1f566919fd2f0994f90e85a555f312229192f4ec4fc449889f4ce7b234d92910e5565298ccc9895f9ec8d6e0df2906f4cc8416337dad234ca223bcb616cd29ea08243533fc6d2b4be622aa50a3e4cd8cb6a1693969112c69fa972b9e95f265414ec12a3faeebf3d91bfe0e23645a87491378fdb4919261228b29d6e1265bcc6963349921c7d24e424c54f9f831a6ca92e2992541fe969ca8eaba7f314ac668aecc51f2de9655e1e0ff319fd7c2bd2b112c72a6822a54ec51236394e1fca78793153e7f437f92f99cf626cb (by decide +kernel))
     )
    )
    (br 98
     (br 125
      (chk 8 5 2 3 5 16 0x02766a53a2a4fafc48d3ec72a24ea666553f28d3397a561525f9766594f2fa284cda665cf4236d34f8d351936bd1469fa36a713327ca746d0e918f248cc751aec5da7627e4ebf8a93d234a746c28e2a8da562ee1f5f1591e67a46cec3688d5397e2ed2b51d349d9abfc41c7921c4de4e94c3e7a10e9fa5850a729aa5d1b1fd2914e272694f6526066a9d5f8a717a3ea2295a6a4d53aff0a748d378aa524ec5d46c32da47c8f976bf0abb1a7e91b1e7a10f4e942bf10ec7127638bb2857f45948658bb53bfd27142539764d956c71579ea530f17a948fabf8ac4c23f594389322c9b89a729788798f153e81068745c3cb1dfebb21eab4693aa5 (by decide +kernel))
      (chk 9 4 3 3 5 17 0x04ac95a631703da4e7d127599294c62e95204a11868290e9d85afca718646926142c344c53a6ce645ca10e6a727aaf08babcc394d1457a17272c890cf54d1554f48f90b0c4bc664fb119ea431312a438fe57a5e236af30e9b3164817aa92268d2564288a52af284ea22ea712b4c62eaf24c29d0e9b112c35d8184895dcc4448539a4811e4895dd155552c1c4f44f4dea9254a56484ac5d76237310a92869a4ec84127399764bcad3790a862f4a28fb2191cf5860c951d5e5488d5da7b411524fc8f5dccc28ca3afe8b170a11d4a92147f17a3e8fe44d151798a424848912b2a6635f09b41a565daf67a21e6310abd8ab0e26ff0bf9c899cc449898a673b4194f4706b5294e4daedfe035a962e4992e4d93348d4ebb83a1e1214a62e99c4e06c704aa2c4a90e46a9c7d06f1ec85538fe08d5da9ca14383d90ea73ec4c4f52a4684692abb0f6750f72b20a9f4589b21c9f10e4fa16953e92353abc5167a9891643c414ce415169f05d1d469458f6af1023aa5d5248d1b44b0e0e48426c8d5b98e3ec4e062ec9e9764f94d2ee57210a730e631b2826194f11046abc4a9367da08b72bd8612a5082367a4dabc7f28ebe6346c27e955d90a8753c4dfecb0a34cd0613e892a4a52349b29d76166529f51781a162ba8d13e5ba4629d4157cc50313122a4a9f51ba080fb3d90d7c8746d434dd2353bfd971f (by decide +kernel))
     )
     (br 74
      (chk 9 5 3 3 5 16 0x012f49e9f0b13d9089998bfc51e7294a625dc5ca70fe4b8830a5c5d0ebb57a4e1851e9e8aa92637c6c4fa832b13237a570b28e4087f8890f42cdecd1763e93e37a6d9e2cd0b40c44846d267f932af2ce825089353894c4d2d3fc7d0af5ea5a5dcc62ed35fc1c46c6f42c389fa9eabca90de9b598b349e071f13211649aec1221753efd42e9e2355223448cd3a2cf450a632d4cabc48c735781368348c9eaf13e85ace9e09b5d95f2346c875387ea7c9da52b342e66cd8384dc879eafc10f3d4fc1e0627c4c5764c53f2315e4c5523ed044fd3c5091ba992691a9c57a0626cafa0a9e548919073d21d76223634b4519527ea6b1b48d4353c7dfe40d3109348d4e21640932489bc8757c1c55c7c126a72be0f0f0af66a9e5d8959424090eaf2ed4e066aeebf3d08d50cd39ecc53211aaf54bfe26cb14a06f28cff5fc5c12bb5a730b5fa0f2720f230cd49cd32f57f1398a2204db3e6293acc28cab4886993685bfd3a45c8bc9d1b50c9b668b32a6564ab93c2d3b0d349d437fc6c1bd9a34dff1798afc23685a46bb7f943a4b2e5a10b4eafc8f818c7fabc7c97c9d3b5fb34a5029d76cd8d94aff17621e2168d9a45d1c6dabf2cd3a0ab2657e46d762751b42d3b59c3d9b319a811647c8fcc4e6131a3b4d0b47d22ff96827d23313eafd4221ea721d0727cb1a1e9aa7e4591e4f90eff2a615693cd60613b2750c2763fd5c32d5643cbd9a50dff354a61e0ff432ad1f3fc559fe9b1517f9569dcd6224a453a6c4e53a9f89151e532789afc88898ab22fcb395c3d119a8fe4691f2edfe548599767fc4536cf24e53b4e7afb (by decide +kernel))
      (br 80
       (br 125
        (chk 8 5 2 3 5 19 0x029a48ca5db47f8c334c5a8df1b22c7f26d7e17e634a5175192726cb597d366209f8ff4793afd2b06998e3fc9d374a53e5194b9583fafd236d17f5d8a9f428d568aa3451e4e09321dfe4dafcba9fec3146b398895afc30d7e9793643cc461a466a9d09127c134ea4f853b6922ff24f455f82693a85a2ebf52c3193aa361831cba4eb0d4527d6612ea6893e1d457fafcab2cc5ad171bd1b5f91746c6f5198e46e96c3048c2eda46a6c9c9564d9884893ec752cb41236d0752457e5d28e8d98846acb478a93b1317e20ccb2cc49c976198f238389128e61aa42353eab2cc3e8939c47f26d22bf0a5b3d3761cae2a09d2568b5fbfccb2cc05d276da53cac4eca66a40d372ac2ad3aa79384ee5d3f4a552c38789143c4fcd32754ec3093a354363aac29e1e9393669acc93a5230c8193a874ecab489274bd2987afe273d (by decide +kernel))
        (br 137
         (chk 7 3 2 2 5 14 0x0206c72768b9560fa5d1ec3e90e912652b04b3e8ba4e9d4811224eadda625e29f2f47eaa34ca3916c329c8798bf5152d68a93952d0f98a3e95cf5212629ea75febf272988c729d1548a1e4e529b692b22d2312295a1e9d8ea55cc5157e841d22a74ac7d22ca2aba87a56b6cc51a2bc469a6a72ad332a67fce4a19fa548e63f91a31c7f3e95e30cbf45c3c578f64988b4396e55845c1d034a58699a467acb (by decide +kernel))
         (chk 8 3 2 2 4 16 0x04c42fd4f4c82a673a793f1b48d4e5abfd0f1325ac0c2ba7d659a6918b748d4761a9a9394a2bc29dfebf2cc2fccaa28b734eb291b0c61c9ca59685148b2695ecf26ca51f446861d34fa4c936cb28e1f59687a1c4593b4f894d3496d1656a38fe3f4cf49e1ebf1a6245474ad0f65cbe6213394a430b50c0af6598f2185a8694d34534ff90b4c4880f586bf2a4ea5994b2d17e8f830cea3ea8ebf4be62a2bf6aa07d95a1ec334c57a769fa06998c328aaf918619a691abf4515f3e87b319084ee4640bf4b71034cd23205fa4cd6ec387b2c10e7d7e99e939a62630f20c48d0351596fd0794b596b750c67c9d8634c9f4dace7b07 (by decide +kernel))
        )
       )
       (br 152
        (chk 9 4 3 3 5 19 0x13d34d170a8c5c93c3d868da5e67b344bc658ba8c3351a4da8a639460fe8dab6cd51430f2787a7e3f9a73d618ff5a9f46693a126b52649d3e885cb47d2168ba8a4b98e10b4d52743d8ea533c3d94a9aa7512cd0875ad64224bd66cf466a5aa37d89b10e294c93ec1da6b308fa28fe4e8c93e848d333d3342261e4fe8a8d89fd0ca949d8e4f52f69a9df71313a5a93249d1b26d868581132b938898db0cc77f85ab3d761cc9e97416e9120d3a8969826b1baad348b89b4d636cd1553fd332d17426a4d73aa71aa7427e9d53cf4938e219ab30feb529c8b878b31c4a727cd3324b51932f8b8a71a6add55298d828ca74896a4c99317a28a39fe97c9c9fd0e7a7d7d853b3c668cd2ac9d96a7a14e9fa6d0f3ebee3e4dcb755c44c3d1b09143d3244b1c22c1236d53cfc993e90f31cab28cbb18e9b09cb0d2f4ea7e55c9e7afb1214bcb34ed2b0fe83244fa36848a576d1fe5ba573d4e851a457ad389afc09f5d96a5996ecd03aa668b2f838998bb244b32d59b0720e9abec5d8a331e16ff8f89689cd352d2a5f6ff14d5f91b07334fd8d8489327db34a6bfe1e1767728cc72a48396ecd11a649220b748aa4b321cba66cf41bd525391a43956fd89841d8649a9c69a3643d1f12e41c49c3d7f3f46cd353844d2343e7a9128a7520e9f57a6441d1b43d5e8586320e8746d0f42d1ac91a689acc053b250e3ac4dfe67834a0d2b8388da5307a6ad4facb (by decide +kernel))
        (br 137
         (chk 6 3 1 3 4 10 0x0fd3ec7d234ab0bb6597e2a81faa35f99cfa9920e429fa3eacccd07f906bf69864a3ebf30df69d0cb619165385d14e8da289da2255b2d22a9 (by decide +kernel))
         (chk 7 4 2 2 4 15 0x01524eced4534e0e95cb453c9f2ee0e9fc8c838fa4693a1457da5e95b2c8754a46ff09daa44690ea77f97f152460a97fa45f70f17e17f1543df72716617e917d80ca915db2cbf1465da6425a911550365aa49d7fc7c256a0a9d865d97e6585b9670329e3e51d235c60ecd (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 137
   (br 127
    (chk 8 4 2 2 5 18 0x05da7a50a1c77099538994ed22cb30c1a73d28e9fa9229383a1aaf338aa2226426d5a628ad2a4a722d962f2a9dc68622e773f056491b8d853d2955b159685691543d4d3b8c94b4e545054a1c831bd5a45aaaa19599ccb4232ad2a50e9da8653cfc568c1a864dab4a943896ab4a99dd745494a9dd26624b5312029ea649cced1991b1c5694e6194318e20c7946d4646ca353b141467a9bab42b36156cb5198a84ee2aad29c638ba31d4f3f0c75694e594a730c8d9224dafe2b530bf53953499885865a8ca7698a7e4fe86c791af42ed4e27256c8c2863331152292c591a3298a7f2d638ad262a321da623296cc57f17 (by decide +kernel))
    (br 135
     (chk 5 2 2 2 4 9 0x1030b1c953d4c48b5587961b1c55c2832546586a99f861977315e94b2f (by decide +kernel))
     (br 95
      (br 138
       (chk 5 3 2 2 4 14 0x0021cbd2668e55976264bd48d854326cc99fb1c6396729 (by decide +kernel))
       (chk 8 4 3 2 5 18 0x05593359cec7e8c52f4992c4a1139aca225e8894899aad9692d8cc2c2369b28cbb40d562a6ad85997ac59faae220b1284997ea6288a769493196b1c5198ebd85c7c26255b1d457e8fda497a0ab36d64b32f549969494c652a0c9c27f19938ab07b4ef0e8b58c64a74a2c9c286a72ad224454728ead94ea1a2c53b4d5a2baad3346d34d762b5933f1320fb613353918b5d232a09a695568a364ace4a2848c9a7252765228e2ecad9cb4c378a212a9169c9c93b2492aa65e8cd2b456a54bda385697ad3b590b49d93459889d0f73f063a1c95244c3192b328e73277e8204b148a2244485b4d5b3f0c722d0eb319a314b134d199f8abadaec246d65dcc65b170b2ce469aec20516c94067e2869ec44c94e5013f45064a6d8186997632517459888c88bc9d3f34cbf312b57b2f (by decide +kernel))
      )
      (br 99
       (chk 9 5 3 2 5 18 0x02acc9b6cfc0992a6b293acca17ecc45267e5bc5682a4bd2b50f61a39933f988b0cfe4f151312b2a4a3e6e272166a544cc495314b296d23c596db3955c1566f36a449bac8cc9566d2554aad9fcb4584de98931a3a764ee7319069d6c565573f7e82ad6650bf6624c44dea6a485698a50dc456936ab9fab75996c7c22b6f85a9e9e9865fe6253d634b64e24a93aac52d6d318fca42c745a993d5bc529524a9372512562c7c29539556327ed1c919f8b4cdcab133a092251eae11259a1d963f51f3f9d896cfc4ee7e948236e25597a244a52f53baacfe5aad056cecab9697b1985892a9451d565ea9d3761c443168a3f4539573f9c8ab202b35164e516322ec69ce54718618ca949ede8f28e4aa7229cc5286629f6ba112a72ec8b2cd1912aab6686155d34ca9bf8bcaba9d43232549763fa3d5b3f15a2baadab58a69c7e4a232b3047a86a556c96525253b5fc635774f125528629bcc35d8a2a945054a6756945b5d6c5cee24e4bb928a7accab17757628b32aca720c336e2bb8c89133421ca629eae47a94a2a72ae99ab2c455b3f968d350ccd0b2d75a7390b32b4ab9f9a727125669521a6a1d7495122a95691a5eac2054db54abe99b6f2f53f8cd141665091f3f51495526fa232b6ad7535154912a54d954a296832d98c5c2735756d3b4dd4722e2e9396330ca28a4b165aa1c5c2932d4f6c727a79394f426d8ab08c5526168ca2a0cd2f6327ed85491793fdce8e2ec9b80d5c09126489b19bc7f5597645a76cb1865654924eacce556273658b97b439f8c53f44e60258c7f2c69b62aac989314a549a2862ce4bb262ad96c2e3f23 (by decide +kernel))
       (chk 6 3 2 2 5 11 0x03364669acc96a32b4862962639f84b50ebb9880febe6f13918eaf1f28c874fd6613a48ce50108d40aec4ea62a3102d308123d772d61c5cbd (by decide +kernel))
      )
     )
    )
   )
   (br 127
    (br 139
     (br 86
      (br 95
       (chk 5 2 1 2 5 9 0x025a2a6589cd7651c64c549c4b9124a8a2c052d2547b4889722cfad3 (by decide +kernel))
       (chk 6 2 2 1 5 11 0x049c5492a24f4b5d487a6c651124f15163419165894e534a55192a2559b2d08754cc44dc912954611fb1a6e3dcb5195882ed4552c652a29ac727ca532662d3 (by decide +kernel))
      )
      (chk 8 3 3 3 5 16 0x02546b19ac721cb118e83232808fa448c6a3083c6535668974548951aec4097a2f49d8ca5a26a08d25e9a694d52d5e8ef1966b0c12a654652d63cc4265413e94504fad4916194e5d89d51cd45e94d4ea8ad380a5a29a4ba2c0c6619f69a9f28c538539cd1669946bd21e4b847c3e6a11f0f459a64c5469d0539c53b2d2c63229c39aec2923dcb5624fb4c3ea8d2abf12ea588d28c815393e10f31ca313b27a6c6487a024f923354c5150a3959454f92298cb57e1134b25ac333c9d54898afc8705fc6516cd5a84394b2d1f4cd58a84255a610a48c55235184ab4c8aa46a35484393f4b25c4b62a91a8d7607b20c8534922a35383592d224ee3e90a1acbe3f87d48cbb4ad2e53a8d8613e974b48a89d24542d328e539121f4798aa8c51aed7ec5 (by decide +kernel))
     )
     (br 149
      (chk 8 4 2 3 5 16 0x04f46b978a54dd1148d469f04bc659a48d468790f465274fa9c3ca844f56d6285da4e8da7e4bb165a989458c92f4f542a928a9ca3e2eca7284a59a85e9c67a152a0a0cc526c50d325ec8d3b5349882653b98a555a2b29562c2e5a26a96a629fcec4ba4698af4a193e3d8b394ea8b14a12b4bd518a528c7b28408f713dab59b4d8c96918a54962538acaf53b9f93f52cb450cc383a773d88b1c4d4ad276320da4e97b353151b15a50850946629f4ad2753e49d7b1913b27c9d2f5498ca668dcb69a18f0f49d2d24e9ac6c147538e256af4c7a6c66628884a97b3327c4f8e6bb2369322cc30c796854ee33d99c460ebf186255625a8bd2323da221a44583e9a5354693a49c657acd2a426c8b5ea542865a8cac54e2364d92f1940420e634586341d26952ed7ecf (by decide +kernel))
      (br 94
       (br 86
        (br 95
         (chk 5 2 2 1 5 9 0x0454911f48712223287cbd3123288cb48cc6d1620e6d20e9125d2753 (by decide +kernel))
         (chk 6 3 2 2 4 10 0x11514588a5a989458c9372c62a9704bc55193ca5e4d88f49d1b48cfca295b29e7a455018f89114f3f534b8c565a0aa4acb632187aca32871329522a9da8e629389ec05194c646c7 (by decide +kernel))
        )
        (br 98
         (chk 7 3 3 2 4 14 0x09b014d2e4ce2a8da3287255a69f135455074384ba1c6b1229541d234faec465a6a684058e6925a9125abb1e62a5250191a8c0e6bb4a9062548551a9c4f93a41d2720e93a7cd60de4293a48cd5463cb0c25e1e445274652d0c715097a9c1d3e4454d4643cc5546bf (by decide +kernel))
         (chk 7 4 2 2 5 14 0x08728c93a868da5e46c97a6b0f2ec5153f46c8d9a1c53120d0e23d621f48351c6463a668da5e545351154090ac7519230cf8da6e99a5e93cf59a4c51947d0f012868889f8391b4d445c3d9e951458ca6238841c8731ea69a838d4cfa4bc6428d2e83a36954f851a552208b25e6b19455271199acc61e085cc66b2747c98c6c136b2988a348c5602bf (by decide +kernel))
        )
       )
       (chk 9 4 3 2 5 19 0x06b21c10e8da629da5aa12ea9a4c93129c974e89318c8b36afc25a875368a46d1143d22224954b532bb12aa5142b120250ad446d0f2d6b20a74ea24449229fb14a1b88aaa7a8928532c313332d3247c8fcb58a0e71f4aa4648e324551911599a3e20c9527e46c528a3147d48a62225328c92abf51811151a251ac94b519091a9aa343d1ac52542026d1f4c65199a4aa654e21e4cb34a33149503ea04974c6328f854e329f8382ea8e0ccf52d1f4918a845a633587afd4225409aa2577194054e4ab348723e4b64699a8d4a10e9b42cafe1cd313641cfca330a9d85f90e8b34c45ceeba4cd4320e7e51cc44ec9dcf47583843b2ca7254cd4f67e57418d3350cda41a1ca34f5718acb4576622c669cf54188859146d38a852ed7530eb1541e5b1f10b96a2b232168ac9c96a7e6692d0cd2965b3fb88a5c1d314fc9fa1d2b195685697f0b2da27e7a8789ea1ca720d5b150a1aab2d4f442c874f65a9556a6b1103990695286da528bb22ca36689394e91cf4fa27a96dc49556c6562c707b19d225390e21c29e8f2d988146639ed7c58b3c9d21c4f85d93f3551a5e9f85ddb562cb1769b8c819d7663a0e1355d98ea2c64d22369ea632d48b2d2a47c4ed3e4a8a305f8aa368c92ad3438c343d2f3d07524e8ccfee24453d464c197117cdb1541d0e04d439471548c4aadb3f32e772d08ca1d3e6586361a758a41d1b4544b9965a98614551a7f154658f4705d234c63a863b4d0e9f0c740845cf62b0f509234c4d307f28e2a4f60f2d23e41e5b1123e91a631912d4652a12a9b22a8ca868343cfd5aa9 (by decide +kernel))
      )
     )
    )
    (br 102
     (br 136
      (br 86
       (br 139
        (chk 5 2 0 3 4 8 0x04b93b63d0c0714acb6a29c825e7e51d695f9c4792968b19 (by decide +kernel))
        (chk 6 4 2 3 4 11 0x10740c87a3e9e88cc3c9b1fc5153d9fc7d2d5585463e9b50c3f9ec6f13ba2a7b19919191614ee7e9bcb616c704ed564bcfd0763a06043aad2b1924d664b52b18e95c6616bf (by decide +kernel))
       )
       (chk 8 4 3 2 5 19 0x006948d667b10f244bb388c2bd07129d9e4d5662570f4b96f8f871638604827191863cfc9718e4bb3d36ab12332d4e8d09b2355608159bf49aa071b4ac409229b1fd9e8382cd8eab2f416566cf91e144ed2a16995a54b14e6da21e2cec73f246a3c0c27eab48d8521d2a42962c71632c67f399e82ee2e95a7232c3c8e2308feb32ec6a951968d2c425672a59689d2e22574f67a724b899da55b4fc87a7e4fe7221d774f5f84393c7b6594e959a87103cb3c7f0971fc8b58d0e49aed664d88bd1d462ad4e9514e8d13538ad4a511733d2b39a2c6441d064fc9aafe5631c255369aafd922542ad2ac730c256cf25c95a54b53884a94ac78c847d2ac7176cf4dacc25632cbb1826ca72ac4d99667d8d7616619e8724d7719a384daccbf64a5440ad464a968b25 (by decide +kernel))
      )
      (br 133
       (chk 8 4 2 3 5 15 0x007e99e3e998acacd4d9f8b1b1ea65d48b53656146bf276b3166b295a5fd1497d362f011539ba8e14a50932fd8fa1e9388fbf67e052b1e1e93d36562a6a6c057a08bb1d75650513794b4d2562f311272e36112a8fcad5a0a595645acc7d3709d956c72fc41e3ecfaca56625e85694463a54bd8bcb45fa7e498a3b1ec64c45f94a51c5ccb0de52b1d2b4a85fd1c935e947294b89719da1e45e62b30b1296a1234a3a38c2cfd319194ac70975f9264da46bda682ab7d1019f94ac714b1734a552b1475f93649af68b19071244994a84e9124ab3c1a52aadb1c3881a672b32ec37a8c934a89b5aab6bf095ba89c9769563a5ecb8c843d8e99043c8b28cc36d5999608b714a8b69964b92b0f63c654335 (by decide +kernel))
       (br 145
        (chk 8 3 2 2 5 17 0x059c1c23ea749d66cb09c9769ac64ad8ba0e119a295a9dc5c5bd930749cfe292a28694a95a9597a9ac669e45c568ff4f969251665da254f24aad04ce92958e542276832ed621392eefa694a84b9164193693d357a9a95b199f84b6c698accad0a359cec0e64bd8d4f26c9cb2ca34f6325693980880a6d3b92a5aab8fb1c14320c8d8cb1d564b9264d8299c52a17725045a252b8ba3698a7b3512d5da6c9cbf45144c507574f51ba3a6a28b579c93595c6444a7a18f1f22d36544fe8cc0566122894ac63c1d1b24a8b93d525172cd3f8dc04a2a668dc654ecf (by decide +kernel))
        (chk 9 4 3 3 5 19 0x01fa8ca7e2328b2ec9b6792e83afc262a72ae6d49e0214e3e9364b92a519269aafe3213651afe3e2ac95a6a8ca4ea78788ca5aa783af449c50cd525092cd5571f5f8bf33e0f0327e18d1610ebb4c9194d5312f492a65464882b6632464a98a32894e8116cf38a748f0458da34c94e2910da995584d47f4b946588262bf2266b0f17e67cad3a2823d9314ed9e95cd54b250c79592e1314969b47097b691335878895d9491954b19119a68ab5a867a32895282064abf4ec05661659a837b3c7b399351bc7b49cc647c9ab3e06ab12d319fa8c8891ee624ba8c92a624ec3c8fe349023d8e2bf4ac53c6f2d9a89f9fd2d27210e379fcab1ee4a96afe4e1766399e17771528df2d49434852d67b4ced3158d4fa3ab7358c8a0a56432ac10ccf40ce449ee3197eacd2a2fc2029a9ed7e649cc5882152a458c646c658e0e23d90a489cd7eab17e19c8f41cbf39aec257358da324661e0478c9fa3fa548cac41bd0f1ec96d2d4a8963acc638972ccde0b2bf3da8c41cab2f48b1ece6870b33f91a969fa26296af4a58c859a74992448d1662963246a8a98a266ac3095224972152d5994626a2958e3bc94a2c045291a5ec658626244922a325cc35fc9d4e24ebf33c468812369ac7098a346308718cab599fd8e30c3fc946192f196789a94a40ade156fdafb1d1b49e56670b3116bf25c6150aab30c8d2947225f4db88b3166c728c49e4aa6afd03011271fe4a7e852a8f4d494958c8a1da42cc9749495b1a9f199a8ae92eb3266630f01c9c4fd5f846b1d869150864a8e5dc9427f256394526251c96a27f06f1564c8f6950da4a84c459b2e14954e56651b1e4b272620b33794a9593cb42cc512c4a5a6896a5e93d3449e9b39b892aa2c655b17 (by decide +kernel))
       )
      )
     )
     (br 82
      (chk 9 4 3 2 5 20 0x0972cc26293ab444a5407b1da245f20c309f5464dca997a4e49d2ac52853f1708ba56c52ccb193a9c4a6164d52d919a64f832566569338fa1d230c9244beab27e7619256c1d0108faccad98856c9e521fc5fe531f15a48a3e770b27c0de67404912b61681aac7ec3c62a464fc4422a87ced665698a244651dd0f26c7ea9b0124e8aab61618a954de2287ac84f8a1494a723d0f59c5c56a1e80c2c4d456ca446495878fe4495d2255a54a1e173111610e25279ae9b64a479031173db4d2a26d5221c950369fcf2224611e52aad10f0f59cee9608cc8d668aa4b1f23e05b3f4f71f95cc4c92440fd98ace3f010ce80a4e6f2ea9599222e028f27c4dc88a6285d748a34c9b49c6f23c308f29f4aab54646469a848ba169192aad1663da325696b4a8ff2521e1169f5084b6ab372872523c27e4a8ca555b3b58b1c8593e2cd35438ad51a2e29c5dd4f1769aec0d33ea7c9b43d62469560ae32c64a108f41cfe951e48709ac944ad3f4ce5b193f52a6711741c69a1c7919cfa44845da62ea0e7f4aa7c8cc3c43c056621e80acc59977292a44a52d216184a97ed64a5cd56608391a3687a53594d5768ba552f98b3c5993621eb3638809424dc6d3e40ca92728c9129aa6e9293a0ce8d41d0f35a7c83a4a3f55d4b52512d679e46b4f89f23c9740a848c90a4e89d1f4a14fa9e5e0c2489ac7705a309f546c3 (by decide +kernel))
      (br 97
       (br 99
        (chk 6 3 2 2 4 10 0x042c92a5a7911241aa44a487acc4b66280d650e11f0f41e7a91a8487a3288a9c549373791e0851f54b8ba228f5393ea3 (by decide +kernel))
        (br 81
         (br 139
          (chk 6 4 2 2 4 10 0x0812147d2744b992a2a632f0a2cbd024ea3c2448ac057a2f47d2752d2029140881648d34647598afc275124b8fa2348517c1dd223ec8c488613e8fe54a5c469223ea258a9f (by decide +kernel))
          (chk 5 3 1 2 5 8 0x04ba4f2f2328aa6a25e1607d4bc651146e5ebd25f03 (by decide +kernel))
         )
         (br 95
          (br 94
           (chk 7 4 2 3 5 12 0x033d1729d2710a20f6d4e92ec511746c839272734ce211738a158a9f08127632752521269d12945d0a9f3889753823d3a15ccf4f9271cd267129e330f11e4fd5345d3534d0a2156a34c19cd34f9327110aa73ecc4096c1cdac538a2255a444ae1e0ee40cd64e4889d2048d92e9114d9acc62e2648da444ac878789d49c9b8da2f310d248a5e5f01 (by decide +kernel))
           (chk 8 3 3 3 5 15 0x02749913a3ea843e93a4ba7ea2a9d2d2440da892154e13693c6c14f314ecb6284c5b1a362533146d1593cd4ce45c4c54e16a71314a19a85ac04a11f4a74962f0f09d2d51536a5683c9ce610a9aa6416e3688a7497a4e2262ea16984e8fa7110a4666a1747d15b9acbd078ba852e9f1263d8a12d49b1369d44438a4a1c5258884385c3cce33d1713e44847a0335a3a4b0f2b63269227c4ed1cc98bc9ce6071263258789ac9d1780a74fe55d2542ca392b93a2242e1e6724e88a6a41e2e24e1e9f023cfd93cd62f014bacc80a4a2860e8d84eedac512249d3550c6ca28da9ac965213b49d3e95a4d358c94d2faa2c9444a3260cd2a488ca522ce029d214c513aa1b6a8a48cd44e922c98b82aea7c3d0726b17495669d04fcf63244936b52462303 (by decide +kernel))
          )
          (chk 9 4 2 3 5 16 0x010e8ca5c8ca0e93a1ea126c97867d24813ea7c35a1e43aec629294bcc521ca14f89746c9ea5292c0c4fa859eab1034b60e4d44ba261e2324fd1d2b23295b3d0f4954212ea2a327ec1c7f629310c52848927a9d81c1c27b0f34d2d50936cf3584de7a92c3c9289d3f61f2f42c9f8914b888a5ebb46c379264da5d0b83b150ea910e4b8a2a320ce4ec0cd627f1143a7e0ebd252448899b91913552e8f1b4dc19e7b0f6787f4644652587a6ecf07fa38b52a59f1142d0e4ed5924a44c444c6529ea4a874b87e90e4fa3329938935650f25aa2a7e62d1cc913e67c8d111598793e648bd2a53f4b55988a168783acc4451546527959314544c65e3d99f2b878456560fa4198a4f0f26296a8a4ea4f074f9275e888a32d31128cc3c1cd3e4c493c6489878711769f25e8983aa410a8c9524ecc61e3989ec3e4ebd10749d0a3facd0ea7050c650129e47a7d665d87f3248f514a794e14e732ed1e9f4389fab62ecd69f1521ad3f56d3f0714540512325192f662839071525e9a73149cd6a712233c97a792da2a621fa5525ca59f52d40a865f17 (by decide +kernel))
         )
        )
       )
       (br 147
        (chk 8 4 3 3 5 18 0x029d8a5895b1718a53c1c284e6499466981d68f154ed0743d7a8189317a808101aaa4cdb3f81c6c24e070f9780fd59d0f631e4e2819cc276025086f6294ea31fc810791ec49531517233fa39494c652d38b85ac3b8b8875eb4c810f622f3125d2a40a8c28ef69385afc13f0f153159a9478188392f034d42629f4ec3e5e25e1691b2c87a5a69a7e83933043cb552a697a5892b1bd5ad31493d8974c65a44a0256a2aa313f19aae162c629763a6a027927e5b65280a4a2f4954d662d30794c529526c69faae2e1e4a4a2f2d12a80a7b3f91b1c6294298a7a8c88a9ed8e18eb313e6495b154667628c4fc990953792f2b3399213a4cbf602b32662054649af4a88954c4b39695a2034b9fb1e16465a612e8383f5554f67f1b81827e7afd9aa16bf9783fa6a4667e9693e9528e469b (by decide +kernel))
        (chk 7 4 2 2 5 12 0x095c551917e8cb1c539358c98f1f27a3249322d7e5994317663cad3367933324939dc1c58ca38acdc458fe4394212925a6e9cd643255a956382ecc983accbd26a9703eacd329a97a64b1d7e056b263e43a5ac751c2c5d97a2ad191018da32bd0d353a0e9f4957e4ac4d54ebd2aca92ed9f2f0955ea6a5da5641d393f5350b32c67b27cc983a7280cf446433c2d2d8fa8d8f23 (by decide +kernel))
       )
      )
     )
    )
   )
  )
    · exact
(br 101
   (chk 9 3 3 2 5 17 0x059c2c9ca3b03256454874e58eff091cac41646a1b1c9f7fa9c2bf1d81ccc9985391644a84b1037cfcc72469fa9c8962895d149147542a916253a7a5790e1133d50646957f87f97e55c442856eb347607130c78f90f1137f93ea795a664ad8693846dfe1f67661a8b2b059a563749a08b324e85b1c6194d8589fa38c39dcae2a192a942caca9a3fe8299a8e85d2418b41535fe85a772b1524f848aa49f20542c396843cbb22ca9629435d05494345539872b2a244d454ed3da09872d9186790e4fabd4149c66a4f4924c5799a14e9f21c934a9525149ea06c323ecd49e92a10955785490b3d6190ec594c1c28a8797654acc4ab1d470cd4f98654cac57a262559aa989f24c66a9c96a8aa5d054d30e57238386690799986b320ea931e162769528253b1c474cf5354e11a5da54a3458afc4d86a9285fe9acc427c50b1e0e1433d818c340cc78588f97f0333cc78e86188b30ccf8ec0c284b361c2e6b010957fa5241c58952ff48ccf0cd2c48727dfe91a9e7e26e54a8e12aa693e4098cb153bfe5623ca74a6921129fbfd0733c7f99f23818938a12a49d8e92794a8e67c0c66c1c3352733e072399822d1d4e87b52542918a1275030321e9199e48e0eb3091a3a98bfd2741e2651aa58719 (by decide +kernel))
   (br 103
    (br 128
     (chk 7 3 2 2 5 13 0x040c5190e4d881a8c9b2b27148af481832af4915180db559aa7b0334c894f936991160decd8b932950cda09072bc9b4c89895e9a8bfa28256b2afaea66160fa4fe069914aa1d063a1e47d2048914193a3a9d8a33e94141d2aa50cd4a93251abe2e06d3c97e9ea64a561acc48d274be0ea7 (by decide +kernel))
     (chk 6 5 3 3 5 12 0x012a274516728ed0e2eff08ba559a22f3949dfe4749f4e5870312a858c38ba062060a952ceccd49e92950948fa44d2576aa81bd2b2387cc4879335da471919a9d8c6aecc38cc5d6707 (by decide +kernel))
    )
    (br 127
     (chk 8 3 2 2 6 15 0x022683ccd4105dc7d062bc972860e89c5c5292a4182957620c895193713a08518a31f4af21d2d8fa0c5d90f1341e2ec712d48d76b70bd8aa624c58e0a39891250b1d178984b52aa4c5d3d12b4a9624f9428bb1e0e25cbd1424a97ac7206143071169727c9512a44aeda7178cafc1174fc1d314d54221ea593f171430308583af6321035d93ea1a6c5369241cac4f9064ea62bf0a95b49f9fa4625a829c6561f48f244bf8bc1c23c2dd3a48943174084991eaf28c9b5e90f0de8354c4d8ac30a31f4a512a9694652c8d8a26d152249911331284429464994252b16264143e91e48c5d1920a9590a2630f20d7a4b4af4ce2f1310a48a8c11341c9762a14995eafd86a7 (by decide +kernel))
     (chk 8 4 4 2 5 16 0x013261ca430e461e64e89a3a48e3e4d51d227278bc044d52b8e88ea253626e9cace260fb178c889c5e0ebf22620e5253989a4e94a962ec503ea5e9dc5d315781f67298859a7f398bb1c16e4ccdd664c65621c996388916f498bafe2622eaf10e4d53f17a50a463a18e7b4ac9545d5e61afc4492a098a54a15f96f134383e92b5d26a8ea771757ace0231c294c38bb14b711780a8695a5e26e9fc5c994be2661afe06216c52cc9590248a931722f23465010c516b4597699c642bca52dd7664cb496cae2e45d494f4b74ae5e29262cb6164b53d466471322e0adcbd2b44d7aaf284a529d3d62851c9350a2c8caf57ec324626ca52fe5248d0b112a530d8e5b84ca82a38712558aaf2dd7a5644cabca509563899504a79594a5dc8cb759cc60ed3 (by decide +kernel))
    )
   )
  )
    · exact
(br 98
   (br 101
    (chk 8 4 3 2 5 16 0x097c1d1f23e90a62486c651a1f2b12a4689faa51e4392d254a924ca34c58f1312183a632307f96a32a28734d4c73588524ca9519014f8bb46c6d1ed0f4a890a5649d1e49a1ea927c958af91a548d1524a93a698292143a9c4151f21d460f23da34875792644d055382b64242974909ac8d9a641a1c44c14263214ad238fa8c8aa563d90e90a0aaf0c68290ea74f83da4641511484875d882c8d4e9f40895c1521027e0e675d90a4893a7b1b5314a9f443d1b90a56829469f83da0e41a7491578a308f20d3a3e94635d347510795a47054fb0c13b194ad8703 (by decide +kernel))
    (br 97
     (br 137
      (chk 6 3 2 2 4 12 0x014b5d2972d12341c9357836aec611fc1ad7657a1e8d091cf61e9d2154e0bb91a34851e52b2451551af43fa1e19d174ad0628493244bb4cc4090a3fc6c33a370f122a353aa42dca12a67e52a4303 (by decide +kernel))
      (chk 8 4 3 3 5 16 0x04b93e5baed5517a8b8528f29b81841a7abb9184b936bd1dca920e1737117479374326226b1b4fa2e05f44a7e06bf0bf14a5491758cbb25d075b146a595213b7152cdc20d0252d269a13a4197f4d2f66a17a549474d28e4dea2a54c65b2b2568792b5f946a71365392e23608988ccd6d46d530513a799f8c914ebb17a11a52a7ca95dccd0b27e9e8bf24c8d2154f1b908931dc529369729c9395e999234857613dadc8511388bb53a7c389761765166e98c84eabd17f1b95890a6647aecbf20b2b2425397f1b8bc1c4cd37516422757e02deb69d90a5f3314d90a0b2326217e83a674d90c6c9b02bd1a3693a8792f212fc8da8e9a2ec8f2860b2b13a4892b8ba47354f86125c14f07ac93a469464dd3426e368792ba586126e433146428c9d9892e48d021b523350d634936409334897d8dc557b01 (by decide +kernel))
     )
     (chk 9 4 3 3 5 20 0x05191e4d88f3b90e9faf481294aba6e4dc9b2f6324c452a629ec863e9f07b2429f274954dca58ca2682c0c2a32f28d364860e13e56a6d0141c3d9364fc7ca56984fe9b1943e5610f5169a52c66060d3258d38a912a328aa589b1c82a369ba864154342d8e1369f09d5e9524fa5c2429aa6d3f270fa90cdc4549b3eb1d1b243038f841c7e5609b56af43d88f21d36a90971cc935d8de2b50124ca16990b255214db1e0e153210a32ed0ebd12f4382b62a52b4c792632d519071f4a34991541439c8536c78991341c8588726ca18aa221431396b1c5e936439022053e508ad2851342cbb4b58f2109f3093a34e3f3524288a16968519be272b40d7e13f90c1d3144ca35bccc8f88ad2443c4d079088a9f45692a2949b25577071a7011014ee0e8fc8c24252c1ca8c050f3e8df2b088a5e96a1d4a419a657926113154b52351890a633b1d4894dc4d8e0ce51c4c1135b26c4ad2e0e9193f0d6c74f626d354d04988839188a92e9094a98c7c4852e5fc1c2a4974194d5194a83cac4152d8fc8c222ad4892a528bf44547135d91f44e0629a98cecbb137a2a6226b3b4cd3726aa2cc51580afc09ac46daa4cee2a91a622bd4b262abafd771f081ab9374b4ad2447b46d5e1ac534b89712aa52b4a95dc1c9185bcd641d2d314ed5e4ed7e0f6af294a95dc4da71713f90a2e1c52158e3e12abf24418a5c8d8383d94a489cc8d20ca39584acf70507b20e5aa39184aa0497a0e8d2945f91a528b59a4a52d883a04932948d90a6c0bf234551a49a8e26a7 (by decide +kernel))
    )
   )
   (br 101
    (br 129
     (chk 7 3 3 3 4 14 0x0419765496e4dcb791cf42829ca24cf2b67b1d12b21047aecad28487a3850a266e9183691627502669468919b3f48c478909c53a4694650b3c4593a22d422855a875a823d16a31122fd1e35a7467916a116e508ea91a7c27cb750aa587190a1a267a28630d6f3d8e843ad4a3b0e3313 (by decide +kernel))
     (br 74
      (chk 8 4 2 3 5 17 0x014f59368bba0c4d2709936a825bc7b504af89cac9da928fa169391349c52d1faca8e9dd7444e628fd0657072ba9ea929884f5329d99aafc1d4342e57231464d85793b2346d2783a16cf08b29c31d32458de9b33497a7685a82af13136a1e273f0a926ccd2b42d75f53aaf3148e262842eebe93a36a72bc9f13d388fab0842a5aaedf6622469f50a643e99a5693a539168783834d5a5389b54a17313682a5775f42d2720c29cce5d9071f67c844489183866aaa5941e5a4fc57e569d90f0710795a7ecf9ec4420e7688a269381f57687cf53991893ac641976cf11f2975f46e7a9393d50c1c52d0f2be7a9ca872395819229d775f2bc5495ed383d2643050a7264bb67a6291cd43499a46936838b16390750c6b284cf4c50e4850f4ad711b4874d42be5687b3d4f19 (by decide +kernel))
      (br 84
       (chk 8 3 2 2 5 15 0x008f9f98e35c4c5a9459598f1f0d62d4a78f8514ec8d4bcc74ac75516273115e1ccd69593d2360a51835a2a82abd1b21e3a94682c4d8611b83b0d1611f0c682cacce41a1f3d5aa848e922afa9a4c4534e246c84a120e0ee914856e50c4c6b28d1622c8d5a8511226b11aa35354e08338cc4775842447b1dd5e3fc4c1c55e6b4cab4262bb46d0f474229a56e4f86b679465891d4ac1cc699099e1ce6a6b10246a8cb15394b43d1b49c4da9b3f08d519633527a4695b215a88e8a1b8a5b3f028d7e3aa38ea968af95c4d351279593ea3045a8d0f678c66b10f27d2b9882aa9a8150c858719 (by decide +kernel))
       (chk 9 4 3 3 5 20 0x0439a4c90875ac0481264b10a298d0e51ab467a8464936518a7262af8083d9fd4556889abd2b4dd0730d428d09b5a89fc1c7b4e871235454f4aaa7a8ac4d010e61c48d438874dcc4aa9e55ab716e5893b44c3d9f49926d5a53d42d31479da465b89d2854f352624688110f5b9315a906714e811a5540d143393f41ee241b353150962113838da91b35452ca228c33156c6483a762b53b4df121863f8c32b603239386d15a9ecec1f69e4cc8c46a3b276982655a5089998b4c455a6a38f93b21c3190ea7098a769ac38c8bb0faaf47d454b4a144488a3a588992c4a12b4afb6a6c618c3579268793151c9c53a46589765195e0634ea9c8b28caf61a77199593148d3b15e43a762748d1b43192361906714cc049d95e439631919a2e91a61a866a9f10a29d2780a3e3e89b282418794da7c5369e5354190a3428c7991a56878799092b24296a63238384847f9da36268b03ea0f234bd1369a56859bc22e8622d432fc6f89a3e871365351a4f8dea756871177211b450e469f8bb268e213d4ae268590e3ca42af28ca73e92329c8736c044c47d0c6bb235461764fafd4e8901ec838fa26d34ac1b53b3d8ee95c9d0b5f86f20d9a09b36cb4f20da0da63aeafc6f1cc8343810ce23f87921e02899f469aa641a2a89c7c57d1f2fc8b69a16468399f64f3190ab53222c45cec4f9d48e92790a2a85a6442e2a8758841c8490cb51515a3ec053108328d13236424097c40a244c8de43899449311a6895f83eb4d620dead27e0e5bd3c1cc63939271fcbe44a6a46a9d4219b714849f23523284b104f91a4da3a515688d508b12847b43d3e32c7 (by decide +kernel))
      )
     )
    )
    (br 86
     (chk 9 4 3 3 5 19 0x007352e6691a2c90a6299025a5633458fa1d4b718ca7419214ca4713083b191716297c551148666242aaa633385a3209b45a2e538cc0ae71b689da36328389853cb53d25ea2a7b1913d96cc646bb136478fe23d3120c98a956e0adcccd65b616972bc46490a326ba686b31a263aa2c459214669a3aa0c1164b3251a528f69b6393331c1dc8f20d6e489368b548bb0de22e8a754c5194a837a5c9123ca78714d94f48d1148a2c455114588b0c2989f4914b8914796f335e853d23644523894f22e62bd02ece3214fe62a910b4cca2a263ecf6428a83dc8662c7136529314f5415791e954c845ae24a9625bcaf47e965da372d53422c7d58c549b8a292a52d2e5b19063dfd479097f51e27318bb4c0e2751e4b72941e4bda5a1c3ea644ca853647d134ac918f295a3e43d7c2f27b9585191a3e43a7b191338f88389936b75d88ca628997c1e4ea439399982851f909e4874ca6c4d93148d4d99a8e1608d1d5362ed1f212dc509221f43dc5e3e2de260da794c87d47c7b2423c8f6994db1c4587b46e3e6383f9e43cb1c6d4da7c15e4b9f42e12e7d83a3e8981ad368fc85133886323d131434c53389a3a93a373d4889bcc445a3d1f1171347424916479ad32bd262484e28c9191c49922491a2a55a701053a62419ee564386313143c4e1622a44e670b51a4e244894548b5048ea3e8dccca2a629991612a7b11699638bda6448a5a8b46d7b0708f3e8508671dcfa4ca2c839323da5642244b12648963c4c359764c5452c49892ebd31cfb192669691b989394ed314cc4893f1b2ec958084b9124ad147d47d1d2873112abb8c945133459769dcc627176984b9461127d45da65ac6606bf (by decide +kernel))
     (br 95
      (br 129
       (chk 7 3 2 2 5 15 0x031cd344408ed6d0b44d12b7618c747475063619168ba046988e9d53d6188b8ba5d423697a588a6a2e93c750f0b2409d49592b45a5d6a22c4782dcb2438fa47a2c934ead4418633ea8c47a92b109da6a6a9e935878939464bd35359585890e8b8ea859e08b4ad621f57651b3c67c5d2b19 (by decide +kernel))
       (br 137
        (chk 8 3 2 1 5 14 0x00a398a74b1132a1099d55625093205ddeefa99276629507d276be27a4d1b49d4c9372649343d42c307d1e63246ca70faaf43e622324dc6d33838a38fb070b745cc48093d8392222e634969af42ba991b41f53b98af444a845048ed7662a494243d0d36262a32c489043a2c7599932a1698a4a5450d474ed4731454891129092d47666a1858bd12d8ad3d318cb1c2369b83a324c57a06d4ccc48928493262449470b4658f2b131465865192d096a3b3345a765dcc5a606928e668b1168fb4d6f17 (by decide +kernel))
        (chk 9 4 3 3 5 20 0x069a545d8a0a669e9322be62d34a8d35091b4fc8448850a46165450b5db1c9884b52b4752d31699771723a5ad419385e5466b285454762e34c8a92e8391541da7531374589d2856e554bd4f5312864e2624ea8c4d8a62ca7c9512a4fa85a72118b5ce2a16ec3284459a71dadcd426b21ada9698845a9248a84954c5a7179984d662a2c5c2f46d47c56761a75315b9ca7aa4851a14b52554998b3c9e9a70709b15041d3ac32856e1074e946bd28495698959ec8499aa293a829c84fb4c69a16624ac5e3604a9b53ed35d9474d53325c509264b90acd1b41a662ada0e61a74526622664c9c4a390897cc461c9d339a85a95e518cfa9cc4974d63abd256161329b2822f48ea866653e2ed314251c2d8f01093c866226d275097613299a54892d42668b9092aa185857a3c634c42bca72869a67c3d1d12e50867a3e72839454d6632724e09799e1d278ea6c8799e535355e92a1476b63c2c8599e5aaec284a71424da6327619771b80cac058c868299a5489285170a14d88e922bd254a1276969d8bd8dc05a6958cf14145d334ab4c27c9599e69c75325a99b015d817a4ecd51d80a64b585c7c33c439312f59f3b277430a6a0542588379163ba8c4ba7d7a284b163a3a7d69a5646ca69774c47108133d467d5eb4e160fa63ac4a35d91b5382de36a32ed6a31c8f4c45e96b9686b4ea6a2d747a693e16da699ea104e9424fd1e9a7d12f1f9da624e686050a2d9f4b25d318e896a5576d38b85353d349f48116e5199e9d2e2408fa87a8441e360ce51a2451a5e569aa7c9581f467519168111e9d678f211b579169d26ca727e0e1f62a12b4f4d23c93e7d4baf41424e906cf27e960a14b94e4fc9d0f11eaf14ea395c5d8719 (by decide +kernel))
       )
      )
      (chk 8 5 2 2 5 20 0x11926c6f0f68304dcac7b41cfa415154e63e98a6b231074752b4851f20d37330c6a308ea72bd132102635e9274329536474a5224954f4a18cc4c064a369b2b50d232754615f4589a3611d32d451920a9a93a40841902bb5ad2735d9c4d9f43f9034321e4655f130be369511b51a44c714ecc443d5e2c68d265764da371512b1ad5e2375f20d195dc1c0615d9f5314687d40936a193a975e824c913599aa51264baf42a29b3ea64294711f51395a858e27a639232260a2ed276692f43d373fd44127b99cd33958fe2da7413b1949d9a3fc6d3ec315146a362ec90c6c9d4fadc4ad435e9438b890af52a53c284932355e31d224b88d485472b12e2aa6c234815ec6d86cf (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 105
   (br 131
    (br 139
     (chk 6 4 2 3 4 13 0x0a6a74a12b48d09937afc950de3d92e4398a4a92229695b151a2967b2355a5bd141027d244af13256b1cbb09948afc2455ab7a2c4c51c8157890a054e4c57ec3 (by decide +kernel))
     (chk 7 4 3 2 4 13 0x04856ea9c9d450af629362569953b0c04aa3cfa4696f458985685692a46d15422434d2f662995785ec84bf61c2c5ad3d53e424a97a12a9929d9e264a72b49b2848d17b909414acf525578579429894f214f5860c790a06678555e8af57d673d938be9163d9862cc8b5bcf62723 (by decide +kernel))
    )
    (chk 8 5 3 3 5 14 0x056a86479668f8875b99e22c4f942912765b96653d3b2459f270a9a7cb748c7d7e24e9da6abf21e2f1d0cc8f29f25c9d26c5096e4ec5d7ec30c78ea7b130a7a6229e9bdad16a12645091e9d5f99613282afc28d7ebd12aad146274bd4d445a857e0c798a8aacafca356c75220ee47a64951124aa1cab2f4aba8aad23a23a50acc9d43afc45c8bcfc8b8e91a4e85255ac720456af522b78984395abd4accf15a5f83dafd7a508731bc8f09d9cafc90ab433c50a42773e92156d75660de98a6ab34aa643da62a6a562f49525d5a0569fc8148932509ec975f840af43ea8489a4298a6a1027d2b46f4d672991023e8f6898e69d28a9aa629559c5d5e2f48e91749c974ea6211e971222452e98a8d7a36afd870b (by decide +kernel))
   )
   (br 103
    (chk 9 4 3 3 5 19 0x097c9cbb049956cd9391949cc38b86d2f5191324495624d43278e8bd2548128d2216a474554ca3c474ba3b9022a91745a84558ca475425e946285169127645a4e8723b1f9a824e5947d9aa32aca15bc0c102a366a3a102a32ac97040c5d3741d164bb0c81a1d42032c5d9a8b1b4814889ac74814c84cb0d1d2dc5b90297a6261922a35e845b352b0b051af46d2049585a6c938b526c952b2a0a8b27958a111950912c3033676819ead4a52549e82f67b312553b4da6495c945467a3cd0450c1cf0f49255419ec9e461ec9923c952367f464b78b8514b792a82cd4d48ca6ac31456697a9ac9c929211e49eb34a58ca6a3356e11b1e4a161cf64f238180f695ce59aa12540fb3961d3490cecab8acabe3e14d3ea06329f8579179fb364212b66c5d2a23eaf4cd14b28a1149509f489264bda6a7f3102aa6244a649b2858657a8a52cd45552b9c92a1619f95e4d9124ad2a3cb368a4c89fafe6b278583e912b50ce3c91242a3e939478b88b46c89618fa4ed1b1ed1f43a8431e4e27a449c50e990da3ca425c4accd5213fa944854ab705550e93ad51726cc319a3cabc1375948eba7d5097a14636a43171f54a5ecaf21c564e2b526a731f49aa2451a6e93c8d330b8eacc5da4e28498a2e42246a1265661054856aa11218e8fa9928e1626aa294d49d251033d27b359785aa6b5927b2724646c312e22c975092751d3222c4f4855992f45a8412c6f2a8ee45a650e28c5fa85225bc7606cb0acb0d278d89e95f279592a0c726d872b9788cacc9b2d68c936c312b26e9aa5057d95491cc919ea832710a39916959194530e2ea7 (by decide +kernel))
    (chk 9 4 3 2 5 17 0x04de2f21023ec6b328e865365f2514b8b96e4dd0456c4dcbe4b274d44ae42a2a4e1fc8f264ab25ca18bb0c9cac648a8297c4c939568991326d5b3d0a3a8a2e8985369e5e8da9b2ad134ae5e22ebb26c972f4998f90b10249a174d2164da5d7e23cbf13daf9565fd44adc7c52ca32ad13449275694b28d1350d424c8995fc5d671d2821fd4d1ee9e9e892a824dd8d66334a34d452ca3ae97aad4bd3d8e82947dacc3c7f4758615a9b27a57e3ab393c8ca2866a9a6295b332be5e14f26d6ecd44c82a9a50b0caf266461234db348db0c91abc578f3271232ee9e2473351d2f53d3d6195f9892b4ce4e4be8b214f890b144ed452be57272dc27d19618fe2de264f519578a4a833d9393323157579318da4e99c2c4cabaa6cfd6626449e66137335b9272f0535214fa6c9e922b74659a8984ca933d93c8c489361b43c8b5d155b214cc2d8e2ac619572715193b1c1573f2cc3f91e99a1c9f27e55c9f4bafe4e1475ad0e4fcfcb38fa42b70a0c9ccd83a7e41d3fa28496a22856e2b4b72d64f072ac839562262693cfe7a494b72ac5f9215bb0e9a55c1950e9b49cc713d4cd43b8956a6840a1cab4852e48ade3b2f24e9f8c34cc4b99b2f4fe9a0bf9f9664bc9c4cb1e3b0b13f9384baaf5349c43922c723e49d5b5fa4245adcc38e8116872456f1d97890a1f2fa6cd42434f4ba0e5b859c1d1947c9996392b1d4102167a9d59a3eb7668a8cbc11f66a449d2d53d284be6193690ade3a2a3334fd410b34f9565b98f3d16b3593c8e06cb (by decide +kernel))
   )
  )
    · exact
(br 98
   (chk 7 3 2 3 5 13 0x012f4ee4a94c1ca30cb53cbf464fa13f1120f2f17eb71bcab92a6d170a15f8a12fe0e4152312f27244485114bc9193add19102274b33592311b2990879484a997c1d96c309b23d864a494ced8e27c9523c059c5d25909474d9db1e32a509ea6e0a94c7c2ed8630d7e5585267e13a4f889665589d2ce5282add964f4052d8e53535b8a597a7725125414f27d1761135b51a724185ba956655c5d8f13 (by decide +kernel))
   (br 137
    (chk 8 4 2 3 5 13 0x02528b4bc94a5f250773f9119fa5e47a455ab70795d9364ed1759b1c4f6eac30ba8fe49a1eb341e76146559e5278b8a1a4e5e252bb4fd2f09d438b3949428fc5c50845a251708f37a4a8eab51f28522b71428eb0da6bf0a12748b5b89995661c751918655c4493899d7d4716aa9a4b1f8e8bb4cca91338e9331fc8792ab42ec8747cf4a197ade7e4a4a3a4a99a7a59826d5a2393a54d544eacc92a66a194adc2ec91284ad4398e09bb288756c9447252a15bcbe0ecb (by decide +kernel))
    (br 131
     (br 97
      (chk 7 3 3 3 5 17 0x02d4a9978d689129aac647d15214ab7035cf49d3890ea926e4a0e265a74a52f451e7a2f4a52a6530f8cacc26cb72ce4a13d49676a291265a7e32bf19e27c972dd96534bf34e5e16e469a75949c274a5939a65b95355243451870e265a469f2449d93952469a62349f5bcf6522dc49c99659a6becbc5b93a27d9a52ca64a1969f13d21cb76597f298ca2ea1 (by decide +kernel))
      (chk 8 5 3 3 4 16 0x0cb155b596e9989949ab4a115a2a4951f4a12b59725049ab64b111114959631d6e5ec27cfe99a7acb34e5e9d82427d2d55b494646594f2dcb5b1cf54591a6c2dc9524499568326521f49ea4a90c8d5a8ca229f2dd362dc4a94317598a127d2b2ec51e32284952de5227e2e10f4312aa2c662221eaac65272de4ab36789124a08d57542994cd1923325948488ada9892a6ef2469f4b388a7c125b1a6c0867922c7f4dab4bb2cc162599776392a671915a59c9d3f2313a48d334f4b594a2227c8d27632448b301d59cad2ca3f2f11fb1c8c181526c65956ca64ab765b3449cb724ecf34e4a242639fc9b2dcd3509252ab4549cd324687b1e322dc6b1dc938a89ecfe5bacc3ea6c97b4d5aa5 (by decide +kernel))
     )
     (chk 9 5 3 3 5 18 0x013a5d9176d1355a96250c948b85508eda5eb1ca794327e2e93b4c2f29aa4b1d43d2b1f53a1169d24d1224c871bca790e7722d171172fa7d421114d67f2522d4f2232721f171bd2a55c33aac4ee4a9313e499468963b34204fa23b25699165aa6c2049ba2e975097a24aa2c452949c9aa731712795c3ca6a7217ee21c57a09f8bd6d2b9ac759ec309b94a0a16e9eacc4f653232259a2fc5fad448b3c3096ab719a4d90e12244b356ead4bc4d6c6668b596ab72a67e26a4527c911f59e29f515ad414e6473d8e92711d4464e4d9a68925c4751193a3ec711247d8e4745092a9fb361eab21e8f91211229666d4e7e185662055f9ec7c668cdaf9430f8e859ab45f8a8a259a21cb51855f9ec74509370593adc1f489285358e90f16e4f45b99254d45131d13e3f84ea063acda6812e9b34d7e5a53d285514a56e54850a7b6950e6b1d0a8c74ad27cff279fcbc34d35284a36396e47c9d142c728d360a12ac811ed3623f1d3f966c713a4f93626f1f2cc9d44add9b2309d88a9a9e96e9a8a11f454c9c54527888a15b89f28c4cacc48a866a878eb3c43ccf4bd1d4e8cf16433c7f8ea6e8f2cca19a95146c13e9d2c91eab0f66492eb51224c93e7d13e2749967acc978cf238f64ba864e0da7d12e94a85364cc43d02cf13d2ea7c4449d4be4e9f92e49c35a7c9787a25524151d25e918df6723a3a93e8f13ab324e25e93a7f338ea856ec3928a12b433e7f332742acad1b45f9567e11e892853ab513a8b09ea3b5137858ade7e4e84ac446f24e9bd4c44adc4a94323928b75a916cd24647cde08ec7d27485232c4dab75a9169b19a908a2d1d271524ec759e0d73d038add66cd19ea925d21878abc74ab92f0f17f4499e94a232711e50a53375fb0e32cb (by decide +kernel))
    )
   )
  )
    · exact
(br 103
   (chk 7 3 2 2 5 15 0x02d448e5620c79095d0d0b4193ea159845d23a4aaa4892b2cd4357829d64918d9218798ea161a4a2429d14d2bd4195c9461a9a5784adb682282af30eb33d04da549f95a464e28f5d08b20c851fd672109b20c7f59d2427493a465b94c959a47f59c959b07 (by decide +kernel))
   (chk 8 4 2 3 5 17 0x00b328caf1f57f1309ca7f2747c24666c7139246931789b1427b1349d2a31d2792845d22a922c4b53346e7e90a564ad4f590bd97a8e85837986af29e562bc9b29d8e17695913418bc4c216a929e7e0a79faa5920af54b0e57276280bbaecfc9d4ac18b4b50549b6cb5335162e5b84eabe47132572726d664844f94e5acac95a469e846d74a92545052549d3e85cac2cd15a584aa1c9f8dd267629e9f21cb4d250b24e5ba16a38d09f6aaa1a2abc5b92f0f685abc26d268594257afe5607d539172b2764da5e931364cc2cb763c4c6493e11b5492f0f4bcbf04bb148bac87993a7c54906469164fabc2a52722d434595893a167d2669791614e7d4694254b14556b6a7d2497a4f2551642c3121225364454d555512264e5b95d10b599164fc849389fa8c946391a2cea34950b359707 (by decide +kernel))
  )
    · exact
(br 103
   (chk 9 4 3 2 5 21 0x048c9d170878a4a747d94c65115e843d16a146e42495312671927e2ec308b999221864da2d2795c2c096c652199a7d9abb1116192d254d3242af8591950d331338cb0c52e62d3a389909991c84534a3c5e3245d494664a22e308fa9512b2198a94226329893322c28b338ca63174947f1165e903234a88948c71204a49f458a53254db344b5194a852c65313e8409272392888a54a9496421f4a903f9947d1e4835291949502958b84ac8532af5d82476396a5448d211e517419232ec8b20d0b45d414a9211068ba829598abc2bc57cc616cd0cd4a889989312ca6caaa6290a7a1526720d8e216a157a36c31a64d9235159b251065495d5052a045a55373d96a2a9894592cee5616499aa3115064e12a44b3466c8c51e46af12a5794a51e4698c6c2b252c6e9290a668893d4b64695c9c9187d1c4995da4e1f49557a6c22e5ad449b5da4e49523485178d9fd3e464954953114b2b49c2a65644893cae4a8cc44909435445bb3438b0d279ea4b2387acc24e54a332342d5e4549549448e7aa492396a2a4f56d92d148792f57a36c31292fe5e2a296a16af4acc44d92698a7b27958aca850f04ac2d5f4521e95c9c46487c9e462ec9585cc642cb (by decide +kernel))
   (br 101
    (br 97
     (chk 7 3 3 3 5 14 0x119314b708350abc99088b347946a4e6293346c3c94323066cf5551f499c9d424eca42853349471939369990a7c4f93a10687a4e4996ea12329d4ae52284c528b494ac335214fc6646247214ad3206f3267e97232236835093a4cabe16b3092a8a9ea5b3f1ae5e18a50c8d1114246c2c990855091b2990846c3c35adc175224e91a4cabe26a9 (by decide +kernel))
     (br 67
      (chk 6 4 2 2 5 12 0x057d335693ab727c4f899ab56f290464e6cd34e669895f2f12e57c2c24e9fced2144c6f5789712e4f9746f668a15b89f083579194959b3b8885092aaf227330ad57926b50ad57a6616b3 (by decide +kernel))
      (chk 9 4 3 3 5 18 0x0091938a931e2631e6659adc22ea69995e9f14e1fc8b037a2e66468fe8ca361fe8ecd08da4b5395abc99c9d3e19a22d252853343e26c704e943135799b212cd6f291924584ad4525464a94186693696b1e661f48ca4ecd265664ac93a5a89b1c972cd2610f4f4b133516c715ab35b89509398a7d4cd3e89926b31124b92a999262bc9524d16c724e54cb349ccd4fcae233b07f2768b89844d16ad1c4a157a661253f8ee44d3345a441fd1f48942af26d8e515319089b49c7f25c25aa4c9d222fd132ed36c7024b5f87a9cc789cac95a4f214992524e931164664293ccd2b07d63a56af4fcbc0bb4f92ea6c648dadd276693b34c94a9b1949d5e59d134b4698a7cf6522629b49ebe59d614cd3d30b31a68cd49c94a9a98a4f4f13124a7d4f8df5f252a094eaf09f2c54f1fa491f27c6252fa2a5a98abc3d89f2bd1a11fafa44b35bb342df1249c4ebb6319a89c3d8e4a4994f51908b2649fbf8af916994a84ec653d2347d2555f3118e5b898a529eb4cb74655e57e1f130932c69f2dcb54d84cdacb557a822c4a72dcb515a27cfa5396aafa687d2cd29a2c9c12e3fab4bb2d536599312b45ad334fcf54593845966715b85153cb54ce32cd9084fa8290a52952d44a8b14869a2bb4994a7a4b5294f54d9884b67a58a9298d4676af10fa590f2ee7a24d3d63a8a968a2b4d2d4f55f13012b2d495769b4f850a3e53a62948bb46a7ea2cd95c8c1424e92aaf5992d484142cd4b85754296c4d264db1ca913f66ace6626c15a6f968a190abc1bc47c6f56dac81aa8af2423686f5f87b4aab456a4439aee6249b1c263230deaf4aaa44552d2552157acd3207b2649d57acd6b0b (by decide +kernel))
     )
    )
    (br 97
     (br 95
      (chk 4 5 2 1 3 6 0x09d1f49912250a5610b4540c5c1c53a4c922bd (by decide +kernel))
      (chk 6 4 2 2 5 13 0x013647a9429c5f2534346d0b2250e25ea71ec8b1d62629c64a04711d48b9083793d97a9c1bd0248abe56a91264e8219d5224dc5f4b848abd1ebd2168da5614d2e25689a428ca054e25ca13b91717 (by decide +kernel))
     )
     (br 139
      (chk 8 5 3 2 5 16 0x00de1bd4e1bd6e8f8ad63c8418e6b2555a5d963a1941456572f0438f252aed2a3151a177254c8832dd4204aab4a19297522255490ee4698b2d29f2917e62cdc35cbe1604b8c98abb15a62942a59ecb7a184a9666294ebb918b5a4650d24c50831f54a5f9632595842c95568ad50cb748d7664c8485cbcb58bd2654da387ba1afd1b25a5fa9a97cae62af0a75d932488b32657a508bb46850d4f48e523ea674914952c64538992fca73788b5fd8f31568a70c537abcbf9587f2bd19149579492bd6631c2deca91282af98ab41237f4ae62a4afc17f491333156a56a112b4589132445aed2b538915f84392a8d4ad5ec5968a72bc7b2fcb716e5f8b797ebfd15495053f4583165b6f2fe96ad088a62ada282ccc53dd069747324132b32a47729c4cafd0e5baec5ae8aa5a8217f45a3cae4b13 (by decide +kernel))
      (br 145
       (br 149
        (chk 6 3 1 2 4 9 0x025abd2653d4a4638c72555a29d66252599bd36282994a497d355f31056966af29cdf1329a949629ea2725 (by decide +kernel))
        (chk 7 5 2 2 4 14 0x0b71bc5358a64932939665384cab45da54a10a13d8deb35784a54d1951657ab56f2126289aa649d134bd1f2163792aaf29c9b5689b23e3facca764b1c57a26a38af5d91602f9f682095988e2969ad32af0484ee995796f1322d5a04c9dc931fd1f25cde3e916ad2ed361324a94919899256ceaf2dd66bd (by decide +kernel))
       )
       (chk 8 5 2 3 5 16 0x0c898a53a62af22d110913d97690859c95212f68e24b4b12548d4e4e57844ca931d226f48489a94a712189a2c2457abf04c5168dab54ab394adc0af8d29163d2c2bca956adc87358c5264ad13354a1d362872109590cc57608aa36c62dc87a5a9516116c78984890e6b0b7488fa8b16549a6c57a26bb5e85d07d9293273044a9e2aa6cc6572f04a932c756976599295b8b743852cac4feb221cbfa4cb51128aa3c8410ebf2eca5af96e5ecc415548b1e8a0a547d14bf95a6f290ad6397e5b97a5c4bd2222557b453e859a3d4a2fc45942b343ccc1f56611e5fcc55a21d429989856a3ca525cbf2448704aab52b5292243cce4e4b5215749692da8cc41664a92c815fa855e44c57852a2c9556c8415d3eaed0e4c82bcfa52aecb7a29212c69ab3059a5e569f55e489165baf69f0b (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 103
   (br 101
    (chk 5 3 3 1 5 7 0x00fb454b454a631d2429998621ec30ba35abd1d5492b19 (by decide +kernel))
    (chk 6 4 2 2 4 12 0x05989aa3aaaad5869d166166c321d3a8917a589f44750e4e98626b1d43caaa424ea1c7d45a848796d1f53a4b946811162cd423a97a368fa449029b0438f73546c09d2e37a6f3313ba5a9e37c5d9a95 (by decide +kernel))
   )
   (chk 8 5 3 2 5 15 0x13f12152c2cd47374ad5f174bc2867ea589d1c4a14d66e2cd2f14625e5e25ca14d5313dc5d5e214711164ba7425e2ea11068961afccb1329892b2a4952cd8a10f3f23c9891245437d553156a640de8f97a8e599399f9152ae88a72bfcdd3f27e8acbe66c56381bd8e915b9394444590e48a233311688a3a969119fa2a0875253f25d6547988bd5bcdc4b67e9893321cbd2de2b2f24253e7e2665ba5ead8aa5a4556b4c52d30e57275f859cfc56a568c93196abc9496eb49424c9219f841af4a12b4b79892213a5995a5096f3f09d34933319685ae96b34c63abf8bc4c2be422f63a2cc5767ead4c48924296a6a8e82b49525b1e6244a9ecb4c83e9219aa5a97abc4d52d464f64c529091becb6261ec972463a9796ebf8b808a831f55e4bc5d4b1f (by decide +kernel))
  )
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 142
   (br 101
    (br 130
     (chk 4 2 2 1 4 7 0x0ada862be5663c0448cb74ec947fa5629e3ed1 (by decide +kernel))
     (chk 6 2 2 2 4 15 0x01fe63853c0e5e0eb2529d31202991f44c91a3da56a927e9891ac77b95e4f84fcca15f278ac064229d2f122c727cff4552158ab43fc9d4de9626f192068ac7d62fd (by decide +kernel))
    )
    (chk 8 4 2 2 5 14 0x02f493a7b05484484a333c8f5ecdc14647af58e23ca16794d3f48f4955f2b0f609275a69fa929250f74dd7a8b42a6c4547d48d2b5eaea12ea7897aaa15ee468a08a793691cfd2b42af52582c7c95845d1663ae48ba35fa415174ea9c3a9766391f15e8a9fec74c93e09f4b94ef71459ba2a53c856e4548ac851726e7fa2ea347c5950af75eab424e06809f209da965f034058e405317f90b09120d5ac72952f14b4597623d4b80bfe6e4e53549d3d14f8295a9ba4243c053652d2114aa331cf925e2e0f24d91aad206a54154e14aa709156a629a93f20636ae5254dc93a6e8ba62a75293791b1e5613527d395152e56e6e9e8265565493e9782bfc49522173234c51a4f93aa70b98290306d4892e5cc14a35e90356adc8296e5185cc153728d1e4d90553a963ed1 (by decide +kernel))
   )
   (br 130
    (br 101
     (chk 7 3 2 1 5 12 0x009d8fa9c973448f27c1239c9327d4a98a504a72644ccd5218f893b144849f4d64e9d80864c9f29d3a41d2b2792abc12a499f54f83a3e2544abdc752148d55883a064590322e3e8d4949d5bae493935346464ed492754749e4209b54895506431548c91b463e50454a64255624cb1c10f455bb460eff (by decide +kernel))
     (br 104
      (chk 8 4 2 3 5 16 0x0a1c8449d4f2346ca7836d0e4f2508f0a590c9d7a5384ba6c4793692a94a75c8a6a5aa5097a4e8f52c852363cac36a9e4fd2f29c52d66425ac5391ea592842c8354a9490a16c308d4b616b70a55190b5b92ebd938a32545b88f28643cfd2f529594a89723ca35ec85255cc1c26a62c8d214d852c7b5248b255525e8aacbd290ba47ccd4752c860eff25a25c9f0614d92eff04dc86b612e1fd3e47c85fe42e4ea55e8908ba3891e52af55625d075d88388d3fd36971ec03ed84d21f51e3daf48d1764292a944853d1c5414baad72202bd054d14914ed1a27b7fa0bfc5057a112a092eab46ae42345d2f97244a5a92a956e4f42dd4f49d1a52ae54f1f (by decide +kernel))
      (chk 9 4 3 3 5 20 0x05bc9c1bc9f4eb0c90a4a14391a36bd247214d98e25c49936cf03ed052593abc4cc91d3c8b5e986c7958ab2149095751d0b4d682bd2744e88b4cd7a90add258f846aa4c753854a3c9993951549aeada5388ad244fc7b6190b4592653c84b0c9d8e2ed49549f49799e9fa3e4d91f7f88723d2747d2f09faec7b22edaa4c8452986539172b5496d28aa7895a9f6d93a5e5254f919f48aa2228299db64e53a9e8f63a3424d4b0fa28b334bd4faddf4f653ca7c9ca4cbca0c7e1605fa2a169724e9323caf958c31c4b711c95a7e485fe91a5e48e9e7d0ff4b9471f25e90a228fa568f4587ba3f611168d2868f91e9109161916309267121536bd1413ea5e478a7a5e95c5451a5657c8d2712e5791f1f09a3d87122d1a42a6d7b3d1fe4f5215052b12788a42c32428b5e9529d14fa292747d2ba09439088f59d4550499c8d4f17b2715d4ce8b2b9c847e83612e84daf445926b121d0a5853a09d23eb2a0af4871368d10a918858fac67a9514d4ad5226cb12952a29452b1e9f2583ae493827d43aba4eff4da567b91548d8e5389cb1c91af4859365198e23d2b99939446822a697a964a3e447a954f27045d3e4a0e33f2bca7548246228f5eb0c11ebd9f852ccd4163bfe0e4b53d1369f1357fa769384466a4dbfd274ad3f330b93797a22b273fd3f4120e8b1562772f1fc9f5454a0a53ea5aa957a0f250714950393a9e3ec5 (by decide +kernel))
     )
    )
    (br 94
     (br 104
      (br 131
       (chk 5 2 2 3 5 10 0x02c68ca5d2342d1f53c4191eb72b297a964ad2e5bc9c4851ec3 (by decide +kernel))
       (chk 7 3 2 2 5 12 0x02565afb26ac326a1748541a951f25e4a92f12e46e63598f8a5c644dc8ca51372549f52a3c13b014bd2a979a8247352553e3692f199e845d2e4c89722d3352bec27d194b91a4bd531329f98c7e42ff10b1ee32052bfe6a96c653626b272e49b95809b23e32a57fcd52d8fbdc1a63229690a7a47c666e26aff03f4d68551a429eae63e4dd2d11e96c7d4ab7 (by decide +kernel))
      )
      (br 98
       (br 123
        (chk 5 2 1 2 5 7 0x04d48f52a4719044683279f9194b51752c7c939419698707 (by decide +kernel))
        (chk 8 3 3 2 5 17 0x04d91a3b8f31546c950958aa7e91c047da5e9ec651111593a461333ec9ca7a672f8c92d09f4a84aa964f15444b2a8f197db1c0955794a499364cd494d45d94a954fc552f7d8a7a6c31e6a4a9278abee3214a96a7ac39b8fb88a46ff1fe1159aa6e29ea4a965aa309f2bca59aa6e1faa54de5a9509ad2d2752c65f614b4f1fc42d0691a2a7cabc5788352a6e389f2918f9565234aa7e5649c4a8f67cabe5f170fa24e9b9073326c49e2a9bbed3e42c1f54685a5e9ed0412b455044ac9e2a49c7b52a5efb578ff26a1dc83acabc7b14a106a54d51557a46a34be2f1f040b1ca9abcc38c87fa8e2250485234294ba931fc8b0b949d8e4da5661a3c30d1e468308fe40974714a93695abe2a2b52f0c34c4a549e564de2ea3034a95460ef171bd2b0e2fb5055e5047b1bd1e23d164da565b07 (by decide +kernel))
       )
       (br 92
        (br 131
         (br 167
          (chk 5 4 3 1 4 10 0x047d1697822d874942d1ea32346390b57a545792a9fa6c51936b1 (by decide +kernel))
          (chk 6 5 2 3 4 10 0x0294529e4b11629b25490adc9e8bdd15591873d978678fb4ddecc398a4e475041c54156825cda98a5ead3c85788b478de3911c56cbd46565454852724d6205923e8b33505274bc298c249cc52b65 (by decide +kernel))
         )
         (chk 8 3 2 3 5 14 0x08525428c954ce329fa6291861cdd3f4ce424c52311699a5499c863e29e95a0c9fc7e2f352422bca31471795890d8428cfa54c7b4a95b59147418f861ddc5690b274dc544b84a88b26c95a9c6511679196392f8b84dd3ac326d1f28c4be32889214bca6c65fe9749d17042cf68b21488a328f528ff4dd2753d46c708349d3a4d87946922478574ba97a748d4b94646d0b4652aaf9a9334ac589354ab1c458a39991a0c4b2ced194bbfc31cff2b4934a94d53d2b5889dc65474709aa832128c9dac52f1f04ba6e7eb383ea5ca353cb1234956389317c3ea8c971ec8d2c4792555f270970ad1ca56a3639262c54f28c9557c5e2afb (by decide +kernel))
        )
        (chk 8 4 2 3 5 14 0x041a5c9515b4f92a4992e4789da7f6b09f3cd34469c4fb1512f96851b1d1f1072745e2a47c5ac3acb642834bd2e564858de9724d2aaf12d9092a25c71255fe5166e9b07b4a90a9111f49c41c5d5e2328aa16954dd8e20c4aa4e4d9853ea51212552f7d9498b932a0955525192c463945a49554666f2f162910825791e48a55fe5252b9384d922a6a8345282489324588d1bc7b4da56622449922c18495264b79889993c2c29aaabfd27a4a328bcbd4a23c8d20cb1126468faa791e1d4715652a56c954cabc11c82468fa9392f235274788d4bc991f55e5052f1c6629b24ea784ac2d2f9887929b0ba4a32a58ac1c4c44c8afa08c71751f48cb52a42824d3e4792efb09facc7c9088b1b49728d1f4f91a7d1273d93e47d1a11a611c48f51847d3e46984714aabc235fe3fe0e29ea0cfd2b54e4e4fa6e2b01 (by decide +kernel))
       )
      )
     )
     (br 98
      (br 143
       (chk 7 3 2 2 5 14 0x00f746a3d294451708928e2e92a22af11a88a9c53a7a20640ca998a9d367f95ec922e2464a55e93a2a3ea045587dcd55e22a97abe2e8d29d2a1fe919228d5184d6028d7b84f52557c549148cf788a7c4a94625692a8e0e0952a4a39aa22ff4953e12b4fd2a4fbec19d460cf634d441c2d2b1726a88c955e20440d2d256fd9892593a551153907464a7a4f254ec2c2c6a766a9fc45eea5 (by decide +kernel))
       (br 131
        (chk 8 3 2 2 5 18 0x04a5110a74fd47224a128c8b7cbdd2f262498b94a5113e4c31317ca56a3478979b4ad0f97ba3d4e29cbb24697aa69b28cfe2f6f959d174fd532e50e2ba4393af90fa47aa55e14e7d4a897aa42a4a74ebe47cb449593a94978a5a5ef945d0398823ca797946a99382764ea74ab243264a94838a1e222628f2bc8b5758e14657bfc52dfe2555e9294ea54bc102a79794645b0e2e565174fc29e5223d4ac318692c9da208f29c959395ea515ec395cb44391e23c478a63dabc8b52986102519264aabc15aa530e9ea78b82548123d5e53a94c39594f2348922c5d11a2ea4a9512a92a8d8f151317c88109d92942f9235873d (by decide +kernel))
        (br 127
         (br 128
          (chk 5 3 1 1 3 9 0x12313f7dc5c47937151271f71748c9b9aa5a68a344aa2e46a5ac9 (by decide +kernel))
          (chk 7 4 3 3 4 12 0x027eada8f354b4296364f64e0c93890a874d552234a92b49512a9495aa563c545269a524525614f8a6d254b3515d534a3a4ca4ad8a85d92a51a7c225464aa94ad96c5c9bab214b3731d4627e7b1125e918c34dc113677da6e25e9bd351561cd5171f50202ed349d9ab0cc70bad145c534a32566a2369da8c8796a4e4d65efb52828d3d9abec4d69a9bc5e2319 (by decide +kernel))
         )
         (chk 8 4 2 3 5 18 0x0a69497ca564fd2b9682ea848d1f493294225f29a8ee4190e9f2a4952b62afb1159a95a95c051146452856cec7c8515464aa965b277d82564e2bc8b12a53c9cad52bed318aa4681a0224a26b3785a062624a9032f48d0353a4e535f6a58c87da1d3708792c9e22c71253e54e14e9f0418bea321c954f87927cad53a964e04716c5343946528befb20c8a9f21f68d27d4aa7618a30fb52a22a75c91142d310a38a92b013e52f102498bb1ec8324ca50f6529f3594388a88c9125f1fd2552a7c2949d92be54610e92a7c819783f5122fd149309ad3d390b72b4968a8ca952afb11543a625192a7ca9d5f1713e0a752c952d8b823c9f4ae4e30e6a4d49acae16a58c85c854d364e8bc6622f7 (by decide +kernel))
        )
       )
      )
      (br 138
       (chk 9 4 3 3 5 24 0x045d3b4c51f101202a14692a58a9c2551f5791f7fb2c2c5352352f6392ab908b2ee0e22d1f505967d845c1c6b3ed8e52cfb47e2e3ed3e2a4cb45c5491e8f8a72a5924ec3ed07a2a35250fb41f16754bd1f2cb311597d95247a6283975321328f29c7520d2632d1f1063fab24fd2f1fd1f49d96949753f2113120c8d27d8ea30469323fc852f659e4468929c43c91a41c8f2e8eb414c926955788f87f29e23214bcc70cbb09fe24e7fc853e113211e4ffa0a64fa14183a327dc8483c5c9f11f466427d588ff107649564694e57894a34b195a541ed2e4794e1ec8f4caa42c64e53a5e9f4d80d641d051ab70b2979f620e9729c759093f3fd2f6389747d2ab15cab4928fd2652523d2a4389721449e4a4b9494952742b1d6220c7b08563a2e33e429726c8f1251e6429f6184c8ba972bc9f4957611707262254ce42c5c4a93f27090cc5771f2c54e1214be0e53aec29c8f8388d14efb5da5422d6251893c948b50e42127478d661264894a88b4854e07ba18992c64b211b49da4e4ccff3d91a1fe7f589129529df6c71213093242d16b70611ec894a94e9f568c746d2b1e4b109591256a54b11128763cfc28d8e163614453b9092a2555aff09515947a1ca32b2ad63c9c25e6a16246a5d9f1f29e4694f2f921255317fa3f170b16390ea723e51a5652e4a9895d9781edf650a35250734b946539f4268c28ca8e2231f5396ead0fa8f9088f29c9325c49e9a3da4249ac42b27d99a6295a5ea30a4a5f4f49e9a929b58e26c8f24c479ccac994890fa4491146a1c44a9eaca8d520693087a498c753d1756d65254ac1d72a5 (by decide +kernel))
       (chk 8 5 2 3 5 16 0x051405544a541134583c855e49d3640c28a9583abe529909927e425191f9d8af27f1f09990a7d0793c442a49512f81a4331838fb24f072632f20e1f71145d2f24f0790aa55ec90a7648b73ed1f4893eb111e558b724e4da9e24cfa29f418fc1c25d2a9dbed62b922e5788ba4e7b2c58e4dd174c5274f90314d9094657937531035d98e9095e64cbc28c8a9787b4be4294a934508f29c6b63a074f2a66495e5ca5453d113ea3e4aac4525214bd8e4ac9e0e5348f24f0710ab92dc9f68a94579862bd5a29d3d5c89f0af28537988b988a4a8cb1c528c728cc95685254aa14fd8614fa5949acb1caf5cc5df62173f09f5794e98c7c4e92a29f038fa82ff6584aca78b96ec323e45d1f4f4875398e4aae425cb78fbfda2fd (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 103
   (br 76
    (br 74
     (chk 6 3 2 1 5 13 0x02354215f3d95c1d03166fd20604dd0576a53248d83a5e40dfa8ac8c83a06ff054c6f95cb5665fa5e10647916a2ace0e41dfb0b (by decide +kernel))
     (chk 7 4 3 2 5 14 0x006d2860e8ea949d2dc7fafc12f1d928ea2bb1d3888e91d5fc95012acb71169097ebb20d422421426d52b0cb72fd4f0304847d53b0cbb13abf81a2a286169f13f9281b53a3c90e284790da50a4a85a68aea7693c94fb1d486067da2a4844ea0d2527a51492d0656908694ec8e0e26aa32fc9cbdc81935428fa1a6564ea0d0141e16b3 (by decide +kernel))
    )
    (chk 9 4 3 2 5 18 0x02841164adae864be564ae3b0516b4d49a9d4934e9420da9a91660d3b59a5e4d5571d27c4865ec352c0c57d2f559771f186fb32453845895c350a4aa4a9b07b4aacc4348f46966a78281ec951339cc35724349153c15290f691acd3a4ac96a549d1061755e4a84da0721255768d4954209d45c150b018cad8e41b0d0310e42d2b49d2921d06b324a8590e9114e3a93641915495035c9051224ec8c95a930b59a14bb52846abc99a1a0d295a54a59284952b3d4b6520f23f8e61252d4cca4d44f695244858593d91acc91a9d930718e8688d1033ee5e43a949d2554e14e99c7cfb04e6b31f4652581a941171f25ea781c757210b5293a8cca453e17232069184e4ce9585c7c2832350d2d4cd4a4e8254c2408f248a949d94c1c2868752c75662757efd03e8a592c150d5998620a9d5f861a352510648a5261820e528159a7490843a2c4aa4a91a526704b458fa8359a944f50d4b47b2563dca44ae4b2359b260e06f4a92d57481254408be639f549091a666f22e5a20cfb073f54a5080a5429f5ee8fce44a86f41c1d3ab325249e6a8e90d50afe16045a77394eafcc77fa8c1ad2145a4a2ac45c7e0611e9d20cc740e0e11e83a748386883a3e90845a46461b60a20c48d1f9ca2e161a48194f7ba2c4ee07254863aa50d21a4b220685a0f051a48148a7566038c2c69282a7a427fa6e86a867ea5f1d45847c8f1c4ae9a6071d4164a9d5f823c8381a0ea550848a2d0d1420db0521d4a47d1a22c874ec0d4eb7 (by decide +kernel))
   )
   (br 97
    (br 131
     (chk 8 3 3 3 5 17 0x02529d294b912f15f134853223441a26a12bcaa90645a76522532127294c4d4ad102fd07295368e53576a90752531352b1c2ce4b6268da7e428bb20c858aa6299688418ead15284fd0610e8d5db4652252af14657932a995889a949b889a86572963a1b0b0a362834c045d20d2b4e93223cb75288d4a44fc8697a5625697abcfa992e485029aa48c51b479bc4ba1656a56894950cbb4fca4a8a5d8992ee669fc85294f5252152f12f11ce24c94e2648d57cad5211b5c95e45ce52f1463a91a4e92f5495e53cac15f7f389724293653c8c95a6691936bb8689ea7249a272b4944da349589726cfa1ad1aa911e9f90aa6853c8672a563c14125a4a953624d2b21423a6c25e993ea9d23548a3256979130515e11a43aa4812254e4dc8e1a1029ccbe06c9 (by decide +kernel))
     (br 123
      (br 146
       (chk 5 2 2 2 5 9 0x09fccd2f14e4fc8c638538ee5493e284a94c57e998185a49f1dc9b4cc0e6b1d (by decide +kernel))
       (chk 6 3 2 2 5 12 0x0be942a750cfb04bdae3a89a522267d8fac752a4668845a6cfb978a5225234fa8c96942102a12663a91896a8652252ffa1898c751301c47345902979ca757e978899ad4eb7 (by decide +kernel))
      )
      (chk 8 5 3 3 5 15 0x044c324764590e358c989c2c284b94965689a6e11ea508d2951e05bbf67f1d4bd2989a8423b3f89a565185192b479d65eb985844d4aa12e494a8df6c701e5a24593f3747a2644d3631d21089a3a8ca6c2427552ae58f3923c9f5184be7313097c7523a1826cab2663a9789b4411d3aa94b928626c727dfa1133ba64b3a9e9f9433eca13b89fc4e068f2a4a30a39e52128df69f8d9212941167720d32428835283390541a94a325c9d5c80c72a6e2759fc752912e9940d43131763583f977038986ba193e8f5bbfc4e4a4a6e9ccbe524a4406628ac6d3909f1b5a281a6b2f4c828e32970daa383a9b4fd50a721d5314eca41ec9f8da2a89a4226e90a5d1381a65fe07754c6d391598d92e9c9030d042cfcdb350754c9424e89f215319a8a5cbd1b90bfc14f3f12f312e65f038e93f0389b53f0b17b22c9b4bbfe0abf (by decide +kernel))
     )
    )
    (br 91
     (br 127
      (br 104
       (chk 7 4 2 2 5 16 0x0137a69751320d43290774393d144894c4ba4dc8321d137e8da9912f4c93f051358ea024884169abb4051d5483990e489dc09e7321d76338ee80a2443843a8698c1c854d48b35a3a830875da0241a3d324f82f9073726f1f41c10f3f8ec4d428d1133381b51f4d235224551b485134185ca266b4dc2ac8b5c9228da168f08d89a0e3a2433720d3ea5 (by decide +kernel))
       (br 76
        (br 80
         (chk 3 2 1 3 0 4 0x006d39c848997f03 (by decide +kernel))
         (chk 6 4 2 2 4 12 0x08d20d350711dcbb988719191241c0c2253b2102bcbb3144a7c488579c4262a9a5c7457d048fa528ea964204799731aebdc52a632123a97a531381ab40ea4fa5d074e84b9b55abf (by decide +kernel))
        )
        (chk 7 3 3 2 5 11 0x020aa09120b3019085d4153e9d08a48a429aa3a82abaa903ace4854e836a163a4d51d5051f2826b20d1a14d8e9d4484da7ea0d4ab904b9d48d1ac47d134a4d6a563814b394bee31d32447d3f4be27418192947c5ca344ecaba0a52a590ab413181a4240a5d074e92141d5abf (by decide +kernel))
       )
      )
      (br 100
       (chk 6 4 2 2 5 12 0x00de475532522c6590e1bd1f4bcca44a645490e4fa1a2266d48c892828fc0d0753a3481a1a42cd65382cd3f2348ba09524cc2c39c0e2653d23264a717deead (by decide +kernel))
       (br 133
        (br 76
         (chk 7 3 2 2 5 14 0x03dd2f2267bcfcbf06b4c49128483a68448ef3128435cbc979227e9468ec7c5d8fe8ea3e97a3d1a1ac914748f05d23e0e89a3a8352b441dda2369121cd064551e1ee7350a7c1a254bdd2f9892f9b84ba757e4bc5053abf8fc0c4894236a0247dfa898a18e86720c44c8a9123d4a05f9b4ee32a449f4eacc3694a378f72bd524f84b9668ea3ebf3de06ad (by decide +kernel))
         (chk 8 3 2 2 5 17 0x00eb0d4fd052a49f10d12f4e4be819a820e97d6d372e906a194b444751f5492f47c8f04fa028f224831ae9a8eaa41471f2f90621e0e89a85a28d023c8b34acd038e8a6b44af46d044b63e988d60be914dc8d4751f4785193f8290f0744d0621d5d4b482a2643d1d1f030a14da4592346d2747d13a3a4449e9e8384667f1341d1f96ce452516fd14f7b8d193a3e27f3989c741a327829ee9f5988f4b42cd134e5376891681a6a22e3e832269ba3f1d5c9074dc830d71f47494c4d42a509a474815997213982a3a83c35410b912c814ba0ebf02ac818f8ad499c90183acd169d0a9ae847984891ad4f5293f94865a6e6b47d0306b52a5246852a5293d54de2ad274a567132fe82ad (by decide +kernel))
        )
        (chk 8 4 2 3 5 14 0x11d0974757f3b31c90a1a50d66535254f8a927c4864a9d04eace3a99819035384fa7450ca781a9f1d52c9c216062450347572151a6c749f6591d40d4e2773f5fcbc13eb37ba5e4bd25265961ee86a7c8c45a4646a7e27a11682aed1e062769f09f5053b01474a593d4fe465dc0e4a40c81c8d3b97c7c0f6b3266b651d96274b35f8bf51e86978d14bd258fc6c56c4e91b4729e4e12e4e9ecbb2ba8d94f478f91f1519dcfe5f13123a692f54a1a07523e914cb449091f1ad32a9272c74351a202a92442e90a4c90252522b308b9cc353a1728f4e46b11e47c7f5994e8da448d27e2832d1b445a368e8352848e9a2528fa46d122d3252a357707 (by decide +kernel))
       )
      )
     )
     (br 85
      (chk 8 4 2 3 5 15 0x097ab44bd5b1d46c97a47050792155a82b1c898b30a781a1a89ab44ca26a58e94d23e25e8f24b1f5ca8ca726429d254b9124c966cb82bdc0957bae6560754cabcf7658c71a291b2c9997a3e3463614aad131224decb10d95a4f2f0a0a2d334bd5ac72bd930b0952e4a590898a5e93a3ec92ee060d697ab491254cb6388fa7c4bd5ac7999312551547431c9750d4144d1a285138ebf436847ae51acb1234c5969d172a568812a775795a7bb2c44d1ebb285321fc892ecc914211aad3f572206891fd927705054a81a86ad3f57264a3d16ff (by decide +kernel))
      (br 100
       (chk 9 4 3 3 5 18 0x0264fd4f814e8fa26ad97c758e4990f030a36296604fcbc934ee060a7a2e9b2f2733b86ab4b38ea2628c0f71f24e06ad44e46f72bc27e86aa43e95e53b1c498de95978331ec438a7a4a4da5ca73f8978f8569269729c8797c0c3f95f2b0875354e3da670d91c1c5752d659160774347f256724ad0d97a5c4ba3d5a2048507d1fcf6cb0f6ad13f4d51e99599333ec991470d2ec27f2f998979f45f56897cccfb2651ea9048d047322628d7c9ca5b05122898399bd2b29478414fa399bd2e09fd9d2a8f4cace0e12928a76458bead08f17d5b2f4f895204892145292a9490b0714689bf451899a5c8b9f9294752b10d378ea9fce47b139a0c1c5b4de9ca551e5049dbecfe116a344c958f8255277dce53e1271f60e8f86b23e269bd040fa6f89cce5ead638252b3a09528683db2d1f4a5f7131224091a3a91f20427d1a56ca5f6a309fa56fb5491f4f98f2f21a4fc143a9454d5664fa655f0b13e43862c1c23a973e93ead9987510735dac24a768f3dc7ba7c97254874c835a5e4f87747ab51644c35a268f18a8727df60faa93f425e93a666f1f49b839154e5312e32f4ed298f9154e5274a5f614153ceb2d287294ed3913383a9e9dcbc22e5a97cfe2628d2f44e3aad6394f097c7c5265e29341949398ec4d2e09dc4e82974d88f996a7cbd3ead132828cb4dd0e4baee06ff (by decide +kernel))
       (br 93
        (chk 5 4 1 2 3 10 0x01f6ad264a091f26c8783a2c44c9b2546b459fa3f50f0308783aa49f (by decide +kernel))
        (chk 7 5 2 2 5 18 0x09127c831f483936c74741f4c52848f839065193e4a9faaf1338ea724a82764219e5b398391d23e242759cb1c83236a925546206479068b7eae425e821b5214a449d154869228d214ccbf0703aa2c12d358fa6345d06e25265222e77131215c92150d3b4a626fb10a369133e8908da7b984f69b638639f48b8192131d3e0de45a5c9b24d030de8987b1acea4c51f3ee52c74aab499 (by decide +kernel))
       )
      )
     )
    )
   )
  )
    · exact
(br 86
   (chk 9 5 2 2 5 19 0x016e4fb44fb938fb9da3225333344991f4598faaace6270b049d542970b2352f7dd15722425c9235511e3f932a514a99add232ae2693c4449d4f8ca568f8b3324a512a166519fc972e54b3989c5ca1a4642d4a8097eff0f6898972454a44d27888a5111464ab9cc4e2e2f51145dfe11a2332f444ab7faf67a226ff2465391e06189a2ca70feb327d4a17a54ccd177fcb592c527a0ea4bd553329e22988514855eaba9fce49994f110b34fe329e9329889eccc276735ba5cb326623135f84d94e46932558ab24e328fcfc974acc916e64a57310fab3658b31fecb8093148429eab1152c74146771b4972cd172ac9312e599948b488a325d1712eab24d724a82fd2f23c7f49ae51326e4ed2242c972ad555c88f4ccab89c448097e4a885a5cab0ab8fe913d9564aace264bd6525573170a7d64938b89b2e62297c757a23a7f2e424f075ca2649cb9588bd14da7c5d3112e368eab98ec2c2267ea6a0e08b22967451073a897a2ae666224b12ad4e28ab928b1327f3b8bc456e12f0b64c340fc8b45e1a4c88f49c83a472f2471d2768b8ea49ac57240c6391690cfd2312351e2693a430727d4b25 (by decide +kernel))
   (br 142
    (chk 8 4 3 2 5 16 0x0256f933d4633d1e5894d4c4f91f23aa456ebf0de26e7518626d9e85888a5a6299c94928854bc4ca747d6e51ae428c7b5893e55917405251119a9334464a915bacc4394e9299285b2c29d6e2dca35c9250b147d22b75990d2e45bacd960b947d970d468cb0855994e9da462acb348d2b92886a42972cd969d80c1489a6a45c655b89b2264d9f4914d622226aed1428c9bad96654e3e9b92747eab114d4214b348adc9ba269a93510aa9a963db0e225bc357e12eb728c9993b5b8932dc9b4452e14f22d0ab7445670d4ac3a83791630a14755b8a09d48530c4346f22c7d42a5d23116b388c4d72266bf80af4519365c4b32f63228c3fd166194e9b133479669baab19889190835b94654b0c8f92a56a5 (by decide +kernel))
    (br 82
     (chk 8 3 2 2 5 15 0x04ae167da6e12f27cb793c2d1f4651796a26d109fc651e032a2d6e6b1368f41c679c885a8e56b927213e26f2f96bed1920e1642e267f9f209f2aedb33107170ada6f619dbec61c64a72664791945ca331ca0a3e26538bd7dcb62218e488cf0b4ac4ce1643a5e53b24c383b14519364194e8389c9067d4ac28e269d27df32509b2657a2824dd844ce6aaaa8253c442dcb94b4a797b463e28c9b2cd2b29c2f54d5152d48a56d115568b0c485069184a923ae8a1d6d2f49d7b619c92342c6894f2795ae60e33d2f4acab0f94be0e68c9c48e0ec309b23d1f68cee4b05 (by decide +kernel))
     (br 94
      (chk 9 3 3 3 5 20 0x117047a5cf999a2e59c348b9353e61691b444359e91a6d19097127859f28bc34714057ec347c17ef98b88bace5a9ea521931f91c4c50e323ea3e89bfc2149586a028fa267f82ad0badc351782895a3f2d41519918a3c2d2347d66b9105505294d8c52fcd116b5fa4e1691811f216782151668d16470525a28cea506561273908f49cae4ea7c2d72126116bf48a8f0b0f948c1448a732310568ca453c67d0d2382c0586095a05230fac985cb627070d14da3e9589745df6146689264da444158a4db0e0e10d95c2c9b47d193fc7dc5c4dc8c8c94f5667225a9094c8f4668e414b1c2e57075ccbca2a6a28c7b09127d869b23d8a4e461cdc8f11793842b0e6ebf86845d8aff4fd238f8bf5045198a31522c38384d50a9f7d9451921f49fa467ac50919e9364793f5fc3626042a461a3ea33332331710b11e86a7ac548c4d660214291e3edfd171fe9da5e8f83fa14619170710a45ace1a2327daa686a2ec59685991f0d2fc4d94545c1e0a910fb28eaa869d573111fe8989f4ad1f01c60b2748c1c953fd136890547cff44d0780a645990d16647c040a385c35668ca0242d1e8fb44404ea3461b1348812d349229780afd137f87544d1f1453ac1c45a221d48d8bc344352329e8fc1d230503aa2dfe5053b48e0a2350d8bc0572b7 (by decide +kernel))
      (br 98
       (chk 8 4 2 3 5 15 0x048d2f05d4a8f246a223aa464351f44ae444a7a27697b2d114dbe4ff056e4abf29c92c8e0a0414632e8eabf4490a4ece5f228c8d204ab29cf9125539521c4873d8434ffa6a4669235469111a4d92e4653b43422c4cf68388829c22d0f2f2fd2311086a849d9c95253be40389bceb274952348c1491c060ec312504ed0b114bd3186be53620c8c91aa73ecbf049d13114c486be57e91a8d8612e51a2e8fc45fe9f23e958fa439f63ed6627d4e9184ad4d86a8e2e0a93ec2d23147171398ba9c88a464462eab89844e7a328ef112ac7da9c44cf63ed0e428913ed4f076184fe7a8fc449da9a82b2c9ea3e47d9697aadfec9 (by decide +kernel))
       (chk 8 4 3 2 5 17 0x12b30c2fd86658b9172cb2ccb7a6d545c96f171175b9a229c53add8667937350fbaaa6a089a4e59c96aa915b849eaab967845a147b17e3da45862dc4d5255fb0d3f1103a9256193689a8d7e5596233cab5981753548ce56ef90fb9a91342c7d65b242cd922fca721cab7c8c98b8b34d8324b13ed965fc2d2545e265ca5412521638c34ad957015ba441e4fa41d2222e83c35924ca5566257250b16793e4896f0d4057e659a221a4352aa7a4f0712b97921a3966cb14f45966a321a1bc9521ab111eb3047cce4a85d3c478468e2429bc7d549672783a22cf20e4063e86962538a7a2d1f24411717a0967014eadc8f81a64b0d4791f658cb23d1aab5c83a96f0720f3920e4fb441532183c041222253eb71164fa8d7e0b744932bf50d2326e0211680afcb983a7586045d6e9d5fa3e485970108fa470127d6e4ab45ff05 (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 82
   (br 125
    (chk 6 4 3 2 4 13 0x01274698ea313a838b0d150711783d744fa75472508d26e9aa57116294242932013f11b0d162e6389f0c551c5eba7d4b64a68c5420e999884cc1d2f27da2888c5226d10fa41c462abd (by decide +kernel))
    (chk 8 4 3 3 5 16 0x02e94f26c892ec834dca0c4451cc5fa8bbfc07544a06a7bf672c711ea718f2522e97a0616f2f46d154e42854320c55a9641bfcb35bc748aa8e260b731d4e419364795f265671d4dd272764ad10bb5791e23c7d2a69186f4a8fafd9885ba6622ea72dd338991e579333e8af4abf52792830c4d292bc875081bd1e59a4424f1b45e96832ba5ea9e46842edb2b938554de4291ebd23527948c314b31e82a8a665a49cb392c15a21292ec4d272264aa4f3929c9996730d4f2276d9ca5e2265399e62272671d652fd44444e2e4986d22d862a4792ec6115b4bc933eabcc73d89526c891a4614bc51cea7d51895cbc88b0d1e938892a5174ec958b07 (by decide +kernel))
   )
   (br 142
    (chk 5 4 2 2 5 15 0x030c5549d5090512f5b92f22a55937434c47d7f946bd2849d68c4c16e619a2bf4ec950d (by decide +kernel))
    (br 127
     (br 98
      (chk 7 4 2 2 5 16 0x01462ee6609bad6a34faaa9fc849bcbcbb9e890a5e9f9ac4494a669ac6c0a99d84ed5f119ba5f2125f2911aa78fb1b4fb2c648a0b24c32f428577317e890a62c965957157158d92f4cc5167e4bd335e9335588f28d873d88c4c2f66248c26d2e1f51ea909d90a62af0bd4a5f644d2361aee7b07 (by decide +kernel))
      (chk 6 3 2 2 5 11 0x02268bac53127d2a28491c4d316584c64642adc2549d5584c4a19cd15155bc4c9f68bf445d134f5152aa13e98c6d17ba9328abed2a48c256464ecc4a196e16f459890b1310a2acb789c55a2bd (by decide +kernel))
     )
     (br 98
      (br 131
       (chk 8 3 2 3 5 15 0x03a9f44b819cfb38a1c45e563a9bd2a549274e91e4ac3ec6f4a91b454c48f498faaf2565d8bb919269b0a38ba964be7a1fd2f92881c953d48d3614f2f272a0a629e94ba6abc98c964e25f054847ea63410accf65f3304c67a7ecbd0ea715e97c9492a631789b2445d055788123d424d90a5e8a122c3c8fa2255e37a8c85146428bf20a37abd1215e5fa05425e99e564e5052a4509452247d578af51d4f575532528a2b6af10a37a8d259cc34ea2bc81a5c9b22418d5e4da74a311240a3c8564844d293897c2052e43926af29c9b0754a49326d4253a3d76c3 (by decide +kernel))
       (chk 7 3 3 3 5 13 0x068a5f0d082ce51151c4c4d5124ea768589f4965efb061cdd27518256a39bb0e1a12b1d49d2f41a5123ea7e4ea37d895b0cfb8182747d5190e88c2c88a061ee4ec389afc85849d5e9f7d8558ce3ece48389b1c9584a5524e8fea37d94e21aa3a621d444a7df6a31ed7e21b2b4bc6492f95a8c26f1108594f4597a230d4e4b5aca3ca532551bed5e037ce4c985c346395657a06fd4448199255c962717 (by decide +kernel))
      )
      (br 94
       (chk 8 4 3 3 5 17 0x05faaa32a9b4514785a7a25a7d26d131bc4acdf232469e85d3e88337abc4acde85a263da631702be8e48d9539a09394a52d4c62ebf83a5413e89c5d2245d5e2469b03d92b458babe0e24e4dd3d20e568db0c49d2228c8f619268896f0b5fc342be2e10b4aabd270aca555e42a4f0d83a2224e2beea4ca54a4a261132edd52b0d28f151131d6ab115fbec8ba5e4797e9889ca5eaf25ebf49e568182fc9393c54a2a4e86cbdf6255273ed1b1317e87597a36bf8984157e46d315151e91a8c2735951e2e91a524c91e1c48f4a49d3a8bbc5d23246fd14f9692d91d15294a9232644ae2e91a534582abc2449d868932832b4e6164e65e4154525e47272469785197695216624cd2b0975991a4a8b35790b2982c4e0e41c177074be8a245330b31fd222464e42ca52f8292f9ea1a8ac4c2968988f5560b0748abd6ed1 (by decide +kernel))
       (chk 8 4 2 2 5 15 0x0263135b9363e9664fa6416548a8a40932b71f6264f8a727d86a1059a849189ac4166a9a8297c94d183832d2758c1d5e24681cf51713d83b24ab898bf2bc64962fb32c2cc753893649d6216648d2f98a6d930716255c4e1a12597c4c9f0b357a0717246859328b857b2c3dcbd0b45e270733dfa95082b1e260b1a2a62fd086abd630583826250d150543626b727da220ebb2c4cb7da344a851e4b310c34bcb79292b135f8142a7a624794fa3c948583a6ac327da20a722e3a93ea37d8428eaa34f60ec32c49293627da289acc285864fa2624a49e6ac307561a7d46bf09f5fa26b78684952307092c9d0d83adc047dae569796f2593823cdea396f25256262dc2de4f0786afe0a9d (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 127
   (br 98
    (chk 8 4 2 2 5 14 0x017e4ba140a99ba7e2246a8c1d55268a430725e9e89f4b8714dc838a843a7c21d3e5c9064ac56364652948418491a6c442890e11a9f88c55462429f2424bc48a5f4d96a5c4693641926518bf28c8d9d88da1851a7c4fa36371556845c474fe5a910a92550ebb11a24cfa48936ad83af4488b94852f44e2209d4492a911478ba0c3f819e6f1146cbe2251946c7f4182ec6d2a9f5189b91241c85131e4489064447f235416393f2d56a9412f4397b119f93f5344f92a3d95a7d2234590851aa454a42519124aa7c7f15240abc524a925546a5152065cdc8390c451b4fab62ac9 (by decide +kernel))
    (br 86
     (chk 8 3 3 3 5 16 0x1114bc388fa41c1c2e48f9f8acd560e754c4236da4584dc84a341a6e145221d4992452f4527e0b190a5c3791aaf0de3aae4630c645a460e951062451985aa61d46f4a894c7caf2ab3f54e5e2553ea513e478752641d4f6952351323c8da7d3613e4c91a89b1c908d63aaa5315787f2be2e26d37202459064ba6e73145325295649724e864c6376526e4aa625c890d54a388c2c8da423c8934aa7a5847150d1b23ce68d0e222c754191e518389cc7928e364aa7d7a17a9f05d838b0aaa2ee0e3da5d16639614fc849890b22c9f9092163a8cd106f858f68b91aa193e8da544fc7ba1c4d4a5552d49d3b4a5192529eb24464b98389ba828b27d294fd3d4ee23211363ea4246e3246572bd2228da8650d1bb0c5d6315 (by decide +kernel))
     (chk 7 3 2 3 4 13 0x012f473242e5066493e8f08331e8e4f992851a2990a941e8ea31615568e5dc44455464291e9a92a1d495265354888ac6d3e22f158084851e4289f264a58ac6c2541dcea8f2655f076892d25d310a498c4b68e48cd51e2450a1370120c3aa3caf1064a90e4b517a7a8e2b1b1174fc7126e96a6315a3c1d7228e4885191f4711e26c5d12e8f28d237b9a841af7558aae622bd (by decide +kernel))
    )
   )
   (br 103
    (chk 8 4 2 3 5 16 0x0131479322e45c9421425cb235995a962a10257af5593261b0717226ebb27cbf9884aa945897a52ae4bf8fbf47e84ac1d3510637bf57a0714faf4b129ca1618a721a257154b57b0715eb094e44857a329125c9351d2f5e93545453e6a48a1562fd49572272b94953b04fcd52f42c97ce541a4a4a8ca542c62a9ca5e9288dd25354954298a149097a97859a552f2864a9952c5c7e94e38859c54456c6fd2352f04ebf51b4e566af08fa7658e628cbf51b4e566a54a816759962fd4aa964a23d4329058a0c912cc9b5c8b30850854bd1d0615e4d89b428e7451d4aea8a97cd5224d51595ae57a2cc4d4e62148712195cdd17869352c52f7eae45c97e43c953a0ea3e90a1068519cbb4852b8a858a0cbb4bdfab916290c954b11 (by decide +kernel))
    (br 136
     (br 97
      (chk 7 3 3 3 5 14 0x0584894652b4953744c86a4a22651b149d4b810b1940bf54a44a2aa72b297a4217c891dc71518894654e9f2e42bd3921c4992e43aec916288f5292b8a89e9764948148946c523c47af68b07041cfc4d91ebd2957244a4ac710720f0d2265e4ec89a3a4a122c54548aced259581c58a819c892a8c5ecbc62a2492c553ebf (by decide +kernel))
      (chk 8 3 3 2 5 17 0x0ad18f0d4544ad196295a15b37638830a525e762fd192b6171f022b214fa6b3b8fcdc8fc1c5454d629358c9154b447d3ec52a30d2971918a86a32bba2c5c56d2e2b54a9e88fa0f374f68b2f5790726ea3a3e90a7e23d0747d7f0b08fd8642246c643937a3c5c4343d91f0b4ad376396f1358ccfcb3295158b89fc5d158fcec9f85141cafa294a9acbd72bd08aac2c512128ca9a7c9356c950d8b93785a7a2965e112672b4112a36285894c6728d2f47d5a095a4aa6a7c44922b351b144f89f3f926ad4355f1723c9b10d455254f427d5792962a556b1e76c913f4de1a059ab64b174f50d117569fa9eb1d9215556897a3cfc85c7ca5096a1b0b9fb1c97a322fe5a86c5d7b13 (by decide +kernel))
     )
     (br 100
      (chk 8 4 2 3 5 16 0x02529abf427e8932d312ce1b274542bc9556857ab4a57eb1ca48aca5eaf86857c56624a5870722a2bc4ed131f54b257e8958684e53f97abc92a95132745e8871bd660fd1274d44abc911fa4892ab300eca62e9fd1222a694192aa54fa8c44a1492c1d8a25644d151320e4564e89b149520e4aa7489a947ea654e24293c949522a93a62141534a72149e4a1123cc952a9f1218aa5e4952f93a9c4ecb6a03154c427cf249c35469088aa824ec84a324c14d4493a53518f29f9290d14a54c94a797abc2254e59814e95a0a5f2552844c352557c4d5b17 (by decide +kernel))
      (br 97
       (chk 8 4 3 2 5 16 0x00256975e84ad2ebd86cbd7e52a2aa326aa3bf4388871dc8325cb908151932bf28e98a3d7a588266572156450ac4bf8a894a5a97af5fa0b19fa5a53d4597a629ba56bd5661b072b20899d49f509733f7e97ac7146838a1057a8c53cbd1350a342657e53a74494934d54253ac4031a1506c758926b97e8a5848d2497ab2817e8429fa8128e2a44e4b29296b3a5eac94692cd58a26a9592183a36af095bf449c1d35578bec526a3892d29b3545531a3931252a3c1d15266563f53180afc418e22629a9066d8da7c62a0e1ad772f048cd52d5f92b838a38d89aafe5eb95e89317c1223aa8d8a3162a265424188984362a05fa92abc689fc5c94248b1c10a8131dfa0f3254ca9c1fb2f4282fc2c931fd25090cdd1562a4a8951a7d4b17 (by decide +kernel))
       (chk 9 4 3 2 5 19 0x032e6a555351b5192cd1524e57c1d2b0d057cd44ac553b31d7218f554554189bf44b572a0a5222693b1c8ba4e59a0ebf09122d2f2f0855cd361a1fac70fd4b92a49ae62a4fab431e4e2c294ab50727dfa57a9455d313d849afc499764aabca58a84c62a51e26c70d125463ae4a59ac7c80a565689ad3cad4552b5f84645dacc95b1cb51f293151664f89fcecbf8084aacd7735162166b3d14b99a945a0cad5e0751a4812c33b96b14b2c644b5195192aad15956ae54a282528bfcfc9525d5a5dcb51989c5c15b1f53d37578526ceacb144aafd190a524edaad8bca5fa27c7b1555c55a4d4994fc9c4c95a29e9715b2721d720f69721d5e51e26bf0935157289a624b53e1fa4cabc57a949acc65625698a2652abd77179788a92a4387b2cd222cd5e0a34192a9f21d4b2710a9aa2a52cc6361ed1f234464ba86a453721c4ca5ebb24c86a5ea48acc3526a0cac23f6323ea0d1c4b95e43d3e5a90a5e15e8fd652f50656b923e868b90de5297e8b56926294931725f97d2f9590e5d843ae68f3114fb19214a67ea5a3e9b9559790d9588f4bcaf171506569323e97a94872c62fd0e97d1c47a829095f4f5c8b912b499765f22ca788b17d4f4795e2ed0e97a9412c875ca9e97d1e620b5d361a9122a96a6224d5e4892159d2f52ab45361b2b93c2e0ebd (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 127
   (br 101
    (chk 6 4 3 2 4 10 0x02b4951634f50531262ab0a127a16e2b1f2530715aae92b19588952b556c716e4ecd44695a82848d318ec4d1f4544ecd40c74fa771f4ac1556d1 (by decide +kernel))
    (br 104
     (chk 8 4 2 2 5 15 0x045c970ea4fb1cb91729eadc9bafc9d04d92e954be465e49d46c8dcd66217e978a9d26e3452e5318aaf423c974a84aa7d8e2258a488972457209f23e8a5cc54915e9152e53d2656f0516e5f95682823667054dd8591a2a1729bcbcbf98c7416e5125491842c8e8a3a92a979c899314852de624c53d274852545d87da29611f4959ca368213d17d76a3aacb78289111f5ba64265564197210eab4da347d0b7a2adaad2842655b312763b132aa8a8af26451487256469791e8faab3927256a3e91aaa8d91b2ee9b315e82473115b1555532b727495a09412bd2382c1c4396e247658989ca8f375f8556cb810af2dea6912e65e44caacbd5a25d2347d3e1732f48d394a8910d2859887511e9ba8a9faaa98af4a29454fd553aab63b19 (by decide +kernel))
     (chk 9 4 3 2 5 18 0x014743a99294dc958184acbcb163a2c4ba06c310a2c55a25d7a4ac5c2c52a4c54a2728ca3a97292a5a789f94b2f1dd316184da1c972724b8ef490979f9bc418428f246ab44291a832456e2450e07742c519ca46ad16b9b93a85a0d2e8b0ee4893f116832452ec35e843a7e2347d2548913f35a96ba8b11a475365094ac36384dd7b654b425eca12f392ed3f969130517a41a949692d82acb49444918969ad4a5092b1914b1d8b91909599c55310bb2f52e475412ee6303131ae93212f5d58b1c5dc5d7f130244bb47af481afc9f20d869b93f2fe2e4fd3113f2ed2ec313d1233161a6f035044ecab9f86b324ad506465fc5c14925c9ba0a94bd56906c78984f937136972fea73331c20e765d8f622aa49dd3b50d2955c5e3ec520a588a9ac506262a50eab12264b68291b240fea52c5164dca445a623d9064d92a52a655a5f889d058a1377b23f390ad2e6f66f0ea5ca72989315bd4c5c95a2e5314d96f3f0912c52a1c46f12a9125a28e528c91e28e62a55693948c15eba9691c2174fa4a731f21629f2f4cd0ba4a3c48d39accc5728b12312d45a728da0c2167296a62915c83acfc9b2ed8ac312f4cd1b2452d252a292a85cc4a556a657a0955e88b949771911a528572352d4e57a52d925c4a19265bca4122572c6cabd8cab428e52e730545a2a03dcb60a8aac433af52a0b745a0d4a2c52d0f6a556915286bd8d8972fc8712d4ce0a9ba5576b91415d95a9491b4a4bb5e9862a6bd64b162f07 (by decide +kernel))
    )
   )
   (br 131
    (br 152
     (br 103
      (chk 5 2 1 2 3 8 0x0b929425606294b35ea1a17280af50da6880976b3a0c8c2952a292b35da8f29 (by decide +kernel))
      (chk 6 3 2 1 4 11 0x06896741166a513252b0c99a9e9784e90aa36195e4c94a51ca5404c52cd2b2a6b3a7e4a94b4f14a619a25995357c8e82bd028a915698aa55e98729 (by decide +kernel))
     )
     (br 137
      (chk 8 3 2 2 5 16 0x016e4e65eb93145b986d131c46d3348acc2e8c752cac9681ed4a95929021733951cbb5b98a10e28e671916e52e721631912b595255b2d267410af96a66bb16b2b6c69c8b75dcbd2b5e82c65e50aed472829797ea3cad87170814ad5e2dc3b8264ad5dd96df3912a56cb49c95b415e81fe5a57c5c48916bd30cb73145da56d10952ccc2966b4cad6297987250c395cf60b23099689724798a50868a6448ae4ad2856e1670112f4ae829c8999692ad115e5191ec513948ab45268e5854996a72b9059d7672202af4b683235e88b89ca82a35e8faad12b4792a3eae4a11395eb154a0b730d592f4a596a2ab9285630b25e0379d499a09715997aad17ac585a46818ad25e25c9121ca35395ec525e62c962ec9 (by decide +kernel))
      (br 92
       (br 130
        (br 146
         (chk 3 2 1 4 0 7 0x13f524c33454729539 (by decide +kernel))
         (chk 6 5 1 2 5 12 0x0524a7cb53d1173442c62ea7a56c230e922934fa3a7a910d12548ba9523a2a7abb14563891a176129ea1d24a2aee2f3902cccea3d85334a85d4e4b0c8d7a25e3794a9fa2d6723d872b (by decide +kernel))
        )
        (chk 7 4 3 1 5 15 0x063cbd2b0b341917273234bd9e61d6495a4a5d859ab30343422d4e4953a528a55d859a6f454552b1767842ada954b42ce9bc5e8aa7c344350a52d34566669795b1521b2b85ac4a29459ca1a9685bd654f4054705ba44a5146428feada2d2c14d4b9c8c5488ce06f1c6cb0d47d4753d5a29b4f80a2ca4a9a61c6d2b8b93948c0a76524d2256a5612259ddd1723e91d3c8745891a8ca561d1616bd (by decide +kernel))
       )
       (chk 7 4 2 2 5 16 0x05245650e9791a58aed4716d34a5e115265891aa4cac4351f2657a58c2c246d15e96252c14264a51ed66cf097a8e958cabd0bd86a53595f90b4148288f4e616a30a795a468d91e23c7d8aa4a9922e91a4a9d6892f1174a4ea92a441175f8de47a457a64a8c46c8f5e90b4ad5e9d26c0ea579c52548c148b92282a9d8a4a4b150903494a72054ac3 (by decide +kernel))
      )
     )
    )
    (chk 9 4 3 3 5 19 0x00a582823aa521ed298b0cbd14f0d5c855c15a20675395a68943135bcbc2ac44d231a31d55a9c14e8514e8d274895c94ab727e0b1f2260ad162cb3167f13a093210eb76894a5c850c4c4762647ae5862cca792a9914f2c55e7d3145ea9ea50bd4156e52ae426e4760a1dd374c626bd57846a8d1312d4895f055bb463e31c133459870d5b98eb90b717a82abe3e0d650adcc789b465f0b0b79793e12f2f27e222746893a86c4cad26668ae42147524e020be3e4b859cdd0e5684cc454722c569a286adc5992a878992f11d9b92a43b4497a2a95d3c9f9498aa63130f668c7d7212b010b32449524d151d4879ba3ed157af41f51525699ae4a18992f29a43d3d151599f90e97a2b132be1ab18591d2564ba63134342446d5261a2c4d12653122a98af6270b61afc21e0247cbd202b72c5725282957262a9c53ac425ec553b24bd092cfca58f829e3a588f652cfd372971f59942b78988ca3ebd22258a6ab91165dc4d7e24a8cc8c9729450a7e5293f62c4c8992ebf6192b2851f2c447e0a28d92b30bd2fcb186a03450af26a4aa2a2b68abf202b32ce979672b25f1f5e8d18289aa8b5929e2153b53e6b4d10a63acd1558ae495a6a8a8ad14b28e6eb32844e94259859cd57abf4ae031d17e10a1469724d7abf86851afe02c3142409325592a58992868c313244adc2de3e3e92a58afc5b9623e992ad17a8284bd14d18eae468962a19f85cac448af48e945474994057a4e94556adcaf3256628e59af4c33258b131392b56e8e894acc2b57a57c4d8aa585c5c4a88d052d4f4f8ea1d3d1358e972bf256022e40b18faed732386851c5c53eb22757eaa88d1c48f44576b91724e562c309530d4f5c84fa44c3254b95fc0616cf (by decide +kernel))
   )
  )
    · exact
(br 101
   (chk 8 3 3 3 5 18 0x01a2908a1d742ad8e2656f3f898b124c9f12f5bb463227a235a3452663e988ab27d1f11f54825f1f9d8da508a321589924fa2c4c49b3686b26c41d42c727c2b345aea831f4c64205152f474d698c856e7326d521567327caf4aa64909f4216734c93e3c8a09218e95e992156ed18aab44490e4c8215724c9dc8b27d6e116aaa4f214e8fa1724fadcb10372ed235891264a549d8f846b1c255a323276260b9a7ac499116b70959c96ec7087a2a5ed183c14a08ee9e89da0a9f21c20a7a534fb4190a0648d354f51f4c556c5 (by decide +kernel))
   (br 98
    (br 131
     (br 100
      (chk 6 3 3 2 4 13 0x00254de6b25b0b26d2e4289b1f53d4789e9f50e4f48712db6d0421e5b3312ec390aa44867a4fe5a25c770669b25e4a91b4450f5315a519d666bd15e619764a92f17 (by decide +kernel))
      (chk 7 4 3 3 5 12 0x02ec489773f0a92448f2360ad10af5d94642c5c2148e31c879190b554be4d937153334c48d4144dd4b90a7e99cb602236a326caaac288ccca3a7ec3237173a899a3d760ea25c8fa79f447b442365b172669b56af447a524dc959692918e4acb5224d88f9025790f175d89728c9b1ec1ac9b89cb430922bd12e49b455aa5 (by decide +kernel))
     )
     (chk 8 3 2 2 5 16 0x09b13e5f936c30ab1f51e4dc7c48993130c39488727cc310ad15e853e868f5293f3454110e998a089f96d5e9e9b098c557aa0afe024b53d55c775045e89093b475290ad11534d447a953e5fcce3e22aa0a3ca327a30e06429a2670549748528ca53ea1e268bc6c3452946a2e1a28d24cab0eb331151371f68a662672d4a446c55312ac9b89cbc4f9a247e6689c6c8dc5d7a50c4551b90c7c5ea431340c8dc5d92242d11368da8663c7c344c797a371345c4cd4131d468c8c74fd2189a2f2d52ab41ed7e4dd4628c5eafe2e1fd5b0a99e89751d86a0cfc23c919ec0c99b1c4fcab96c5e265153d2fc27b3b8a94b2109fb697e9ecd442cde4f40f75bb695a9ea7e434126a9eb1c09aa96765da0cbf8ac5e3f11 (by decide +kernel))
    )
    (br 130
     (br 104
      (chk 7 4 2 2 5 12 0x02fd431495e9439fa4244a9a8f2148e87b25d1a9a90a5fadc638975e94a0a554a3cbf1238e91d2451a52d0d6e0715e96f1517aa58dc7c4f57a5284cc744fc978e92241a3420e3aa50d65dcbd6e13246adca58dc4c4191e06b5bc0547106bb23c8754880a1d5513f90a5297922af5e833485294a85ec9d334a494a448d51d4b07 (by decide +kernel))
      (chk 8 4 2 3 5 16 0x13501164922e85588af2c57b4983907225324fa54117431f67a46c45adc46c974e50652d257a1871b08929516b78193b247392723b906b74458e0bd91a7f2d12f4125426652add2d9cd262e08b63a344b51145af4c3c5c3d916950bd53d2d9fa8217a7d287658b8bd90890d6d17ae88525441ace8d83559d627d25a8dd0c90a3e9252c30e46a5a6697a4e4ce36bd9ece44e9499089527451c856248411b21b0a5425d06a952847c6c8b94b45a0d2f22e8fa66915ed1c22f614f52a2963e30d1ebb83ae48b86199e90a2f1b099deca9c6d5b9c8959691b49e7b075e89125c146a696f3390a2ea0c1d3a2f4c345c46a2e4cc8b2668ba157a23d8707023e7296a7b0746d7aa31212f5178daac26a90ce4854e8750baa691e8d5498e13f42c7489a3e50d394591e8d5eadd7301 (by decide +kernel))
     )
     (br 131
      (chk 9 5 3 2 5 15 0x07d45c9512a549d498aec88a3e948b724d4a2dca1264bf2e47d58851a422432989a945190699b24999552852145906242753eac426d33908ba5f9629963849c848f2662be8b2ab2924d3390ac44da66c90c752962994a88fc842632139a64a084c6427326c7b4cb247d5488d4449918e2e4c74aa948db242945bdacbb46e92b18bab41f438945a4b0e3280849a868b21694a5f332bcb14a8516324aa2d1b8b8952ca12b5d45d333ad1caca624ac062a25e4be661d52fa7d543e9312474999d14a796e9125e14faac8531a2a642450b18c9345891abaaf4ca542ab2f2dcc24bd4999891a2c7d26e9e0a5314ca9418536988572c48d1c48886b47c1ccc4c247a95160c2388f2468988bb454be677b11a234de58d3cfa11e9b4048d1c4af1f5331514b253492cb31a292a8d94a2949724d1b2ec8d254b18ac5d5a17145c05194cd170b11a51f23d168d83ad96668ba16950a6a228f3a89b19c34a0d1b42e720a6d25172f46d0b56a942a4a3458a7a8c85165296929f95e8f47cea27aa7a672f0fa49ac48d46d0b11345a6d5a2bc23cc3a7a8c4a91a9b1164692aad22eaca7aa6a668580c5572bd0a29a69a94a5e98838a547d2655e042ce655a0a9a97a641ac254eb0b1e49957850d13458d72f4baf55a29aa0d848517aa997347252556824b92646555505379792a255722e54189ab54ad1 (by decide +kernel))
      (br 128
       (br 86
        (chk 7 3 3 2 4 11 0x01434aa2c994cc5f82de9e99af4a6a82d145e360974d9528b45c3d98e4aa642dcab8ba3445cd1b28fa4c91727aa6a648f1f51abda1c5498a422fd2145e368f844ca33a932c709fa2eb789946a90ea2468ac4d6ed116ea993322b5d45e2645c7d22c8f51af6871d (by decide +kernel))
        (chk 7 4 2 2 5 11 0x023ebf48e6a22aa9a433330d170956790a9989949d678a826c562ebf09927c958ab46361468b42c8bc4c45a2e9ac7c4e9228f08f43a428f88dc5626d10b9244cf45e6a27699cd51d45e9a8d89f45c991a24ca2f1b8aafd6ebd (by decide +kernel))
       )
       (chk 9 5 3 2 5 18 0x14931d1704a9562eccd4f45d5a25e85a2d175bcfc9c92256cc41d67216e85a2d1756c8c0ea8b5b9035585450a5b95b5516542cc4518a7cfd314cd0a9710b235e9112b44b516b722225d5a5bc0c9cc849684921662a90ea4c55a445212b536c752808b41d0ca19ca942ad7a4e54b318bc7414b3f8e84c6ba51e676527f1d56a82047ccd4126d5b3f978a514799986bd8dc548b9175885191f1d46ca2a064dc97ae8679d65a1474f9a8ad4aa2c9aa5e25e221d636c32629494b8e8852566b175e8b90479d68e56d4f3e92b1b13eb708f5e921574535535765e24e86bd4a516ad8a96545c9909958842a2c7d2657a20690a2ebd98c741324a8e6439372f187495ea431589afc478a1cdd392fd6e27a4dcb99097eb72524e85f4fe6790c6e3e48c9b44c93a6e47a942fcea9a84b9acbf8f8ab2662628603ab1eb6989ac994de3f2f0ea469174fd421948ba35064cc4c5ca632152adc2434b5bc6e3a2049527c262bf4fa145fa86b71371c4954ca36a1a3b1f052d1f8eadd3242c4c46e3e8e84cc7626a58a898aaa8989bc7d13b8cbd1b2868da424dc7d26f4346c1556e4d8fa52c4d334125e4c43dd0d1b89ca42866b1e572a292152a534d28614a638f29b97a7a22a5ccf491a628acbd39179aea2aa2aaa9ba963e0e64b95e4de14a116e1c6ba908a1a6f394652191891a6e8cd0e7f454c48dc54bf96e5c91a18e8f916a0d8e869784c5224b917392f846d2c972bd064c5374d9212be36a589c755ad1 (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 131
   (br 133
    (chk 8 4 2 3 5 17 0x016589d54b34c43e82cb4140a46911a2af898b3916b39887d22d314cd72951964b53a4ac4fc99525024cd6f2d0b3a0a8f3915e9cc8d7a6480b748daec33f09105d48dac932bd7a2f49d5bd052114153d7b39938c2a429d2662db2727e8bd9682a7a42505274cd4f9caf4a7a5acf5c8bd17a54b442349da0a72b961c144e49c92e438e29194713283315357a4e52b4b523048b46c24ce732707b4b95f4f25a1a28f2a68228cbd9cb0e0a4b5414c592c50a6aa5724a9326198b45113344af49c7d5ea8a4c96ead (by decide +kernel))
    (chk 8 3 3 3 4 18 0x013162a4f2d15f2505ae5a9e83da86236932d4e6264f53993af6462428d1d485275414fca389d0bf29cb3489735f968bd9c94f4e647132821415ec6c4e922a1dae7e90c9c24e91b457a46abc4b51f68a4257d156f0524a0f634aa49b31ca70d64eadc22d7253854a34a7265a20a922cf66f5e98f4f0b94ad7a6888d5398e8f2824694f5057a638911234caf5a2af13368a429c9134e8992a491113b5aa68b5eafc4869e5791f4582b0c49d664b49188f95a42b92bc255215ca3448539a7af423ca95ca4653b0e0acf2369589b84aab66295af57261890cfd41272a1a66a7b0c998cbdbd334ac5fb0c5dade73138281435ca26b725699b0d1b052b68a3244ccc5452b64b17 (by decide +kernel))
   )
   (chk 8 4 3 2 5 18 0x029f1b5fa268517f35023aad92b1d3643a2e5bb248ea2e62b0c17e45d671d09dc757e59adc955eb3c2832747c8bc3445e762ce4e61a47355e8ada9e9748ca6a271705993ace0a256af186bf2859e45ccf14b45d7a6490567acc2653a4753114f4c62e7b05993a3a98acd7a12261af4994759ebf059abd315e941678bd4c9931f8d91f0bf042a5d7f4d2cd358e91a6483591623a5cc35274bafc4fe2e22e5d5cacd1f82a7486a5a2647b5349722e3a11d4d5058b916bf47c8f5c88fcfd236885fce482a9b1d1174e60a90ae566345052655e17e5cc149dc353189af56e2caa0a3f2d0d117f412665b3925a4b55f4d47417a85514995f95e89adcc9568af09f2760a2431d56adc5049913b0557b25970b (by decide +kernel))
  )
    · exact
(chk 9 4 2 2 5 17 0x0474a51922ccc532c8555a4646d7305065a543db1425e4d4ca9465972b1829925e9054444be3a0fa98cbd329b91ad161b1c538b9658cb25e4794eb98989e952459064494eb98f88fd544be23251234765e2276164a9cc314e3899629d1314e618ea8f5c822d1e53a46b99784751691ae63f054e8092cfe272f49d971123a22ca788ae55a23a50c0f6b317d231f20e0ad112f5c847d22b320d2f68c4d7a29c47ab4832e71f10b47e3a25f1d24e25e91c764a44c7c53927599131324a8382b454ab7056d3e1a9a8b325cb910a5992e49a560a23327217374bc85c7c9dc4c49a3a9a933315e812271929131314d9294e3a91d5352747e0a85c341a30589a329ba1abd0b3928895ca16ad23b315b92f12746e6a2242dd3993cfe0a25e3a27c93cfc428b79f91e9788c35312268ca1a0fa4da148f88af423c8988a0ac561afc82897a3b052f56e0a70c329e2642e3eb78ea94952742be97c4d1f8ea6ebd6893b2548f85bc4c49a3f198e8b79aaf57e0b927d7f1916e2627f5f9931329c64c955a13f112b51f62c5c3a8759a92a09cc6d4f22d319294e41a74b30754e841a754e2169e16e53a4e2c63f1d445234bc97cae4ab9093a748d4789d53849cb28d83b22d1e9d5fb0c2560d29c9751f2582a46958694acf05eae4a9136bf16b46922a76184ea9a9e97f1125e4c6468b94ec908bcfd2f898add7d2f938934c41ed37232dd92ad9299e15995ae44990e5e862a9e4e25d86c92b49297a678cf19f25938bd09329e5e29c9d47b1426d2223e56bf61c461b07 (by decide +kernel))
    · exact
(br 131
   (br 97
    (chk 8 3 2 2 5 19 0x0ad90d95912a9058936852750648a92bd2462f49d1f6cea190b8b86f25cbf8691e9284dcfc53b1c4d9268b23c34a2e97a4689a7447a2e4852745e66525174be2659e3685a46bd07d23d0b9088f6395b46c8f20d7aa59c845aa49706f45a8c42afe9b21a549363894e8d2ce3a91621abd22eb64e65e9d2861f50a53a943097a8f9588b23ca729576b906f2bece47a8622e1a9283686d1f5334fd0644a96aa24c28cbe38a5c8306508e30946359bd252152f5291a4ca3cbf07323c6f20d4aaf24aa79596114f2f23cbd5db4464a56488ea1bc45cfa3b94c649223aa6cf60da0ee6f959223aaa49d22ce224e959279792bb69c52527a4689eaa4a31ecbd37c4d5e08b225464993b2b0752f48b45ce22729ea7e8b899274e46d92a457e21c791f48d2564e91a9c9c54e2bc2bca548976bd0958eaa517a91274de8b12b37b451ec5 (by decide +kernel))
    (br 137
     (br 91
      (chk 6 2 2 2 5 10 0x059a442453a46a24a3a160fe8b12f45d0e2e6383bd0c3d91685a3c4ce8e46a168ba0d7a24566b928659a1628257ca5234bd25a388d49576d1 (by decide +kernel))
      (chk 7 4 3 2 5 13 0x029406f25acca58581be56cb918352fe2e9512d8ba7a10a7d6384ba549d59ae485a2e21691d256659c43837cbd2345a4445a0c4588b4186f95c5d7228c43a1691a2e916288b4a45797e59916a3a448592e57a832b688af2cc59a3c9934576bd0b348d2f4a8a7cfd8a92858a4a9527292b162ec9 (by decide +kernel))
     )
     (chk 9 4 3 3 5 18 0x025a9ed2d33167250cab1349ad96ea5a5b232876b42c46d5b48c8da46add365a9e8489415b9631b9297b9792f85892c84d12f66747166539364588b505255ba5e2cc2756e5ec861652d25297171495997b1b16e5e99e3ac2d4a25a616371704356f8590c2d3d9fce4588b6a1a7d4b5234ac750599ee2e91a42959749ea5a8687d24d0d42ac5721224a86f24c8523d522448520c8f5389121a851ec8f255361162c8936392a7b14e49a1562b946932688715041a5414aacc99083a590d24e562ec7b24646d114b96a7a99845c5d2f12fb0a3f0b0a324d8e5792e59c8d4748891e5c8f4850b5054f123179c92343445aea42aa417d2e45d475f891d8e5e3fa8c4bacc4aa3c24c8d28e2e47a72a0abe5612a255226f4dae57a0e24cb448910a99a7227a869667b1468b21b0b48845c7d2334485a4699a7b4708f97a4291ce51ab95b84897ad12c21d61699a462c47f152a4a14448e68f95845cd2a0a5ebd42c5e91b499c976b952d14324a9a6cb12445f992598ee2fd225bccc648914a91aa78694a2cc506cebd33cb723685a5e2165bc36664fe822cca553ce5720a79f67e23ece9110b4bcf64385ecbd0b23e664fd4ec96289503e973534a89b99c341669b2e667211622a4cb31d932f166ada5e5494ab792829616aaa1a9112fb096d948b3db6822829791d0d0a585aa683aaaf5a20a5a0ae49993f68af4c92644d93d4e54d5c93d5994a1459cae6822445494ab953856e9a32673535053d92b3e5727 (by decide +kernel))
    )
   )
   (chk 8 4 2 2 5 14 0x05eafc68815e4fce62e0e73993c6c8b848c5e7207f8ba453ab7a785e9724ac9c244835ca3a8516b27ed24d4976199ea323a9797208b49cea4b912b94eadd7e31cbf2bc2c49f8bacccf17f2f95c34a5a6a52cbf9d8b9a28af0af14ab768c9ca79064b68e5dae6371f21a166af2fe2e22431cbd9f93f2ce2eb9044c5e1abf5b86345d2b14a629a2c712e379155e8f6bf1399f91708b9cc34bd5c8bb68ade5e4cc4c0d15797f2b0629d58e689932f898bf2dc5bb44af869412dcd12663ecb (by decide +kernel))
  )
    · exact
(br 134
   (br 136
    (chk 7 3 2 2 5 12 0x00f29294b8b91757adc598a5a3e97d8d395c85f11f3958cb8cbe66bd25e9b33c2ce4da73455e8c5648b92cd6e2759e0cb48adccf5389131c56adccf92c9ca2a564ea4a4ad3919248cfcbb10e4292256d2b9792b51a9c45c87a18bd534878592795abc9590e28c87495226497645a3d8a5ec5166f0b1435ed543298a5ca4e92cad7ec3 (by decide +kernel))
    (chk 8 3 2 2 5 19 0x0012917428eb4510a5bd3d5a0ad2168b174aae4af0751f666689665556e12645afc8f15b2f21c47ce4b726296a72d112e2dc9528d5a9cd3d72204122b722a9393a62d1578acaec49a9b2b2dc1a12eec76549849cad392ec9552537ac8d12cd4d91868ce56f4512f5654ba6851666c5a465f53d5946ca7a629792f48d4ba692d48d374c6b363569452567216b5f963454bcb797e8f96698d6656b98b936bd08522eaa8b9729291b25e419725fcac1c48357aec2fb2f484875787109321d5e4b90b2f28a47a8d8a4192b11e935c9674fca6cc4085b8a4d47455f84bb1495ae6470b5eb0c61aaa8ba4a9182ec854ad7293d65234a92b2749323c830a9a289d255714291e9cae44a91748d5eb326d7acf0a76295a468fa4a97a6792557a661264396ea71f64e26656c9e162a6a342c95cbe2e14e579c4a3147171470b23d86c9 (by decide +kernel))
   )
   (br 146
    (chk 7 4 3 2 5 14 0x011e54a422a55e598294a9afc849931d1714ab3898b34bca956c9993ab45055e0a751849a947b4aab52f918b748c2be5658a5e5dc5e26096a42c52b65ea92ce4ec911e9485292f215925fc5c2bc94a9b3f45cbf33a97cad531162b0c88a5693972cf (by decide +kernel))
    (br 98
     (chk 8 4 3 2 5 15 0x02b51ea502ea9e46ab4be95abc52916872e51115e5cc5c47caf1c66225c8f12e47a9468917238992b29a9cd05722ced14ae4e1763dd2d0b4ac2452b4592e4dd2b578e3311224fe72598e2518a395ae49194b42c8c9d6725d941958979bc519ec1ed2e57a355b138b8adada0fe9796da2dbd418ba671349e232d08f88a2e23ca545c94a85119591359c4bd76a0c8437cfc29a8f5297a4dc715fcac51555978919f9712a4bd95c4428c9720672a39772e4715d9160755ec2d7e8d87195c5e5ac30b954e5ea088b1233f0af5dc843288b2e57a4bd3f235518994f2b61cf427aa094f134ae5e07f9884995a3d9f67a97c852b91898a666f1392525edb6269892f4c6672d859112149094695cb51561853ab48d21442b0c950a3484953f8a32448112a972bc51cbe2661cb62ec9 (by decide +kernel))
     (br 158
      (chk 5 4 1 1 3 10 0x024e98b3d665697226745506220b988a47456182b68a95ae62abd (by decide +kernel))
      (br 138
       (chk 8 3 3 3 5 17 0x04c4478fe678fa959761d4954acbb5c88f4bd1328c36a8eb768c2c12b4a8bb3e90acf988b71d4a690a8db3cc329a51cacbb5c8c368c5c49cbf4a8af30c30e564c4814ac99578af5b85790a834ac95a3d4ad1099504fa2ba7d2554a57acca788f458852356e11c4597e5bd9cea95ae61620cbb26229e98926d15da56af0af28da2c312da7899d868a98a56b98baf44a9460a3d0d414bd17312974f46d2b5c94b2631b4ad5e31c5498e3ca648d2b20d7552658e25b13689318b87f59a94b90ba1a3315144c4ba7d25e90a2638a655e09b8e662216264a9849923d4a093294959888b47a8b655347d0479e56f4f5caf45646f2658e53d411f463c9d4a16572b185ab415259898af4c71d532ad12a28259897369bc6392a9956a961612e2554e5192f57ab62e4d986c9044a656e282c92dcbd9382f6c34514b2b2ec5bab57311 (by decide +kernel))
       (br 104
        (chk 6 3 2 3 4 11 0x02262c92aad51c2dd4a4a9412554535d2c5792abb30c5297e61c6ca095e5f92661cac9896716548e83310af9caca2fece91c9d2a24493ab48305785d274180156adc8f47d4b0b (by decide +kernel))
        (chk 8 5 2 3 5 18 0x005992a529761ed5b4b8ca9291a5717265410aaab65e27f190b2d54918cccd412aa5155599a929ca82ad07d38a66160912eca52bc7d59c643e94a16e1b4e692ad8b8295430764b8deb3569374991c4ca7856d06928cc9c2731b4ad5e5296e24d4523695a944ad41378a2abf655bc4d5a2571346d7e2544e56615e93accc94a9455553351c8b132a556d9457863ab54b4d12a07c6d568b312a52916adb2d06160af4aa641fd2a1d1c4b722651845ecb135268a244af4a936ad91cc40fa758cb0c51565534a6cac484fa1173fb29219183f9f4b7c8e562567252d0423e8a52b0e1623e5994d5ae8e29b6b5055952d23262a0ab31356d1428d1f2ccf64c51f56a540f6839c8ce2dc9320d5aa512a52c6c28313a283fa8cb352cae2e2bab0c4d271479fada2dab09f4b38bd1622b9 (by decide +kernel))
       )
      )
     )
    )
   )
  )
    · exact
(br 101
   (chk 6 3 2 2 4 14 0x00b39fa3f55465156393e1295782ac994c67ec78e96713048d553268c7d6e11589abd92ad0ab9f97e49a6e4e92a44e5e4f848b1d6e689930d096c7e82c5 (by decide +kernel))
   (br 98
    (br 95
     (chk 6 2 2 2 5 11 0x05191e568a6dae230d47c938fa1ed2710695c5c7d455464355a88abc5ea520791f52e8aaf5465153f4bc4de9a97a7e29b3720d130d88b0c5e85e6832d30e2313 (by decide +kernel))
     (chk 7 3 2 2 4 14 0x00a38bab6af0ad24f3957cdc5995b1905999261ab24bc5d2151cad2f1299c898ce62e25f413444bd7b1756c4c5693148c7d4bc4c4894be2e86b244bd922272f96ab49392a3ea9e64c6d5f1f12b256c347e4f1109ba2d0d4793911e8b445178f8a325c8b4fc5697c5190e8f12d45c4626c7 (by decide +kernel))
    )
    (br 104
     (br 134
      (chk 6 3 1 2 4 13 0x011aa30aaa464e57a628e889a3a93acc2fd72167758ea4e90a26b74c6721375189128e4e90acc8a8f6bf12759c7e36256b90b94862b3b1375fcc5272731397af4554ea45420d2691abd132457aad (by decide +kernel))
      (chk 7 3 3 2 5 14 0x0277372fc4c62e8da7209f98afe5f350954e64e4ed2717e2e643392624f97f2f9ac7c12f8bcd53149e732b12f578f62b48321c9fa3eb711f56cbd4b130a35297e047cdd464c498abc1665c91b3f5bb1e2622ea306bc291945cb951adc9f23e3ea508fa8cbf8ccd6728dc749b856adcbf0af2e57e56cac2856e6397f1397853e6e98afcad2963715 (by decide +kernel))
     )
     (chk 9 4 3 3 5 17 0x00ea48adc9f2625962e578519d58607b03f4e4eab744516122851d586b99a826f6b8baa6b2a7f3926f110a352e73358eaf45c84193e7d4c6365b8a6d3cb12bd5b1519e27e2e2228311e5bcdc117375b91e41a742de2e4591ea15f845cd48baf4215625eab49514d225315b91723a97a227d5e81ec9342ac424cb7428934452f2de4ebd5691b2b4b14aafd2207b5e99e47afc45c4ba628aafd7aa3266214954543d92e49d1b4bd26bd5f956ad16601eceb4f58ce44e59e8fc75164d41d69e8fce62e0bf43cdd3909ccdc915fd3d1f1339ccbca582757e45cd673175e858c5d2f1160ea8b588754c63abf22f1f56adc08b56d166e59a57115c8588bd5997ea32b4c917a236bd325665f8955684d6731f5bc5d5e16e518a32063a2dd6223c5191e2dc8f4b9133710a5493f2726b2f88afc454754799e27c8f454831319ba4e4c442a5c919a8974991b8a82ccdd02a31274bd0a51a8a10aa291f374fd2f4bc457ebd61c3445d23579175b94145d3f978c72bd5588821d2ab34fcaaadc2de7f2f02b67f2f4dd272e6ab114c57e15ab8a5616e40d957f2f2cc1455fd645fcbd5a2b56eb10ad5796ec908513f56d1666047af4b79fafd8711868569434527499c4428a63a3eb723d7a25d194c55a27f194854a15b3f2cca547e22b90b35753f8c845adcc35161a16ebd266622aabd1335b97a61c3622bf8e8ad4352b15a263475e98621aad5bafe2b13 (by decide +kernel))
    )
   )
  )

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H1 := by
  intro l r hl0 hr0 hl3
  dsimp only
  intro hallow
  have hr15 : r.val ≤ 15 := by omega
  exact closed_to_case l.val r.val hl0 hr0 hl3 hr15 (closed_all l.val r.val hl0 hr0 hl3 hr15 hallow)

end OMA.W315R1H2R1H1R2H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H1 :=
  OMA.W315R1H2R1H1R2H1.solution_aux
