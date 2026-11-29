import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H1_R2

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H1.R2.H2`

We prove the 84-pair transversal step for left gaps `3 < l` in the blue-endpoint case
of `W(3, 15) ≤ 218`. For each allowed pair `(l, r)`, any 3-AP-free red set `F ∪ X` with
`F = {108 - l, 108, 120, 120 + r}` and `X ⊆ {0..216} \ [108 - l, 120 + r]` hitting every
15-AP in `{0..217}` missed by `F` corresponds to a 2-coloring of `{0..217}` with `c 217 = false`,
`F` red, and `{108 - l..120 + r} \ F` blue.

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315R1H2R1H1R2H2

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

private lemma closed_to_case (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl15 : l ≤ 15) (hr15 : r ≤ 15)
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
private lemma closed_all (l r : Nat) (hl0 : 0 < l) (hr0 : 0 < r) (hl4 : 4 ≤ l) (hl15 : l ≤ 15) (hr15 : r ≤ 15)
    (hallow : let u := min l r; let v := max l r;
      (v ≤ 11 ∧ (u ≤ 7 ∨ v ≤ 9)) ∨ (v = 13 ∧ 2 ≤ u ∧ u ≤ 5) ∨ (14 ≤ v ∧ u = 1)) :
    ClosedState 218 (rootR l r, rootB l r) := by
  rcases (by omega : l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 103
   (br 90
    (chk 8 3 3 3 5 15 0x09729c53a3241a5ea523e9ea6a256a1a4649a347d11aa1a6b1fa290f1f43ed348fa573d12b49c6e4e4f5211f423e4250c1c90cad1b0f625d7614f034cd16506371f7f8ff12b29e9b270b69ff1b42e57354a445c7c46a4e7d52c144a84ec8b1ae5e1b52916619cb741916692ed343f9129d52a8b251270d650a2c9d09f29cd33d4390b51865cd65e07d828219f46d0a72cc8789439c41f6ea5d11e59a960207f27e7e167058d93b2727e176373722c9394d528717fa9c81a0a9388f52820e9a3891f057fa5c49e0a4ba1680912a395812e7daca1c0ba4fa4e7dacc1458e469aaa32f216a31034dd0f4fd3d3e887a768727f3720ab70d33d28cbb750a32f67aaca5f398f90508623c94a84ba4ea1c20cd64590f9b823d0536a1c2a25da5c9d6660e3e24eb38d8a34165643d1b53a9482be64b1d (by decide +kernel))
    (br 82
     (chk 9 4 2 2 5 18 0x10b1169b92a4bbec49e167bc044890228d3a4be3630def192769393b53d2f8da3e2629dc6498add278389b237197d8f741c26707a6a7f3120e7b92a97c9e172d25a287274dd2d9084be873549d2d1f4b391a361868b1173342ca5cbc4be172718e1f48d61a4f2924293cb60e4fc1fe8627ec346d142363f92e9fd7d1eaa942ff17aa694d27c8d285ef270c32ce3691cd4236855758729236216419464bd864f2d9584bc9f42c7d23516b949ca32a25b94e4fcb4b38fc148da6aa19071ef2b16653c6c9b166a8a5e9f98f2d9396e1a5732516e539161754f59a5e0874eeaa46a3c539663514e11c36af2b314e6b9086d224651f50e9906191b2f3fd3b49c18f7546ccb374783ecdd3b4d5275997602122458d4971ac918b322c9729cb91a99c4a60a27e93c852f3392426c8b25ca71ae429918e9b82cd3f22d1e49b1d2782882a6ac797976560459761e2a606a28fe1ae4eb3116a72068f274a88a781a1e4dcbc4d887d756ea186186d59d2d1b29ca19a48916e9ba8c164a42c4ba6c495165e85b59c14819372f8f89712b85a364e917374e480a7222c2ea731946c379123fc066eb312f9597b49e029b047116562ccb74e49d22e6e8318641566418b34e937251324da6e47922459275993b42c8b40d6e92c7d471d (by decide +kernel))
     (br 78
      (chk 6 4 3 1 5 12 0x03fc879fefb04bae67625ca73ddfe98c652712a29d86255372d1318d93587825d7a468ea9b3fc13e9ca557a9eae63e2553153632fd01ec93328ea7926aa35ec74539964191e26c815997325 (by decide +kernel))
      (chk 9 5 2 3 5 21 0x027a5393d1e428a5e9b29caa32cd453a643a85ccd49ac7c9aa9c8f2467d97aa410ea723cca41936a323e20e79484f7599194d93e2054e1214cc74c32e47d11b96a32a2a3aa33287f1dc6b1e47b04799c728d20c979ee21eb3618e67fa643f8b724527359017b9029b29c8094e10253a8d865c9966a093cd45d3dd851aa44831f45b8e69392e4adee3ea6ceabd1fe1370f3fdf61472724f1f3fe0227b1b1725e9468dc0416f599a97a54816e9943d664e7fa7a4bd3d5cc7dfa8512b1e56647c3cacc8f5192e4196d1f53d4dd43287214b421455399471f08da8c8e4ba5b2b4d91b4bd212429aa364592f2b05d1bd0a9691b076188fa344d846c850f45a5647d2b8da9dfe28cfd04f9542a93f8950c4bbf6b2a0a463a5644052b2a92f355053d26a3c9744ad1fbaa360e27e9646b43d1b29f1f21d1650c3fdfa2dc8ba1c7c93405362453d4ac1464f352ce9322d3e8d06f49c7b25c8fa364f435348f69b24d7a2566b1ed0f47c3fd4591a2c5b9411a6029587349a6d1a2ea14428714763e9593e7508d42cfd4f9f57211d3fca746d3706a8fa688ddb50a2872143c7fc8d2d2863ea8a96c9e0e31cb90ba7d07bb2d728f9583fc874b692fd2163e8d5488fbfc7f8cb29e56c323f1d50c1426e4e20c979069b236c34c8499a5495cc940bb4ae0a4caa5fe9387ebfd4e06b42d1e26f2d41a0ea307d1bc83518fe4287ba3ea34b825e3efd4650b98a6c464d249936ff5e89b2464984290637af5365491a11a9f2ec1410a34a6d7a27c4b88d4d9173d82a32fd0697ec957295 (by decide +kernel))
     )
    )
   )
   (br 82
    (br 99
     (br 125
      (chk 6 3 2 2 5 12 0x04fc8b1192567656d4f566272d046cc62e2364293a260b7d249593c5d01484938559667f22e7f0b44e5a28f492b64ac842355643a6e4a9170b3fc90c3e6acd (by decide +kernel))
      (br 83
       (br 142
        (chk 5 2 2 1 4 10 0x00ce87a4a809165348b95a426b1224595a2b435a2cfe1ad0f46c4c4bd27a8a569b91b05 (by decide +kernel))
        (chk 6 3 2 2 4 10 0x1432263dc65271660fe7f99d562ccff3d92f26b0f4587c9b52d23626c5127929231274ca4b1322c7b9690a4b5274ac42c4d1b05 (by decide +kernel))
       )
       (br 137
        (chk 8 4 2 2 5 17 0x04fc136da46a4e4a98a56a5e98ca45269e97853d2faec1d8a4bca14e6b32d12e958978ada88678c9ac50e7e9893252d2d485455455a7f05b61e7fe5cd6b74584486b311f23fe620a379484ee7f11a44922a2939594773393f969ad56224911192a4d68708c95b0f35a2c27e9b9165d809fd663e5460ab339166b27eb34992b54c8b4ed43056942468ee5b9fc6f4594b4dc2ea728759854d747d2347f498b187fb688c914ad573f85c749b8ab87a4e5d499a2848a6445a9249b347d5990f095c2d5b24c7f4ccfd2f4ec9d93f97d445496f458e88b54d3b24f7b0fe1fc8b83a4f4f16e2dc5def70b49d664698b3f20e1f455d84d662cbe5b050b39fa765452797a8e1232f4ac3fb0cf7948c51dc50e9e22e7e93ab5f215b24e7e22e1f310b2cfcadc3d6f3912e43c645b67e56e1e95d4494d163a4be5b25 (by decide +kernel))
        (br 131
         (br 146
          (chk 6 2 2 2 4 11 0x05b8fe9f18a999ed2f20ab919a548f68cb0c1469a54aa21268b94cc44151e628b74665a49862d3529549673b0ada5296a72c54be7661cac3fa664b52727 (by decide +kernel))
          (chk 7 3 2 2 4 14 0x03599c59c8c7f11a5bc852713e1bc9f5689922cfe13f0b1fd3b5b8448d4652849546a469386f23c9d9fd664ec8bb3428e2f590812448d5559b290d72f49c9562cb49995b17e1e9185558662d654f21f3b9b90b48d2b4ec7f5993b4a85593a8a2843dcfa46aa42b33f4cd2f61c2c2659a2851ab728b27909855241349961c852353cb0a9aa8a47272565b05 (by decide +kernel))
         )
         (chk 8 4 2 3 5 16 0x009d8ca909ec9749e0661c942d82a63a334b74b25cf625e6b25d8630e4f0108ed2e5e8b043c764b0f09f90f018ea770b232878405528ba4cb64b5514fc9d896a8e3b198592f12f4756b2564a3ec3c476330b45cdc4164245c7f15b8bcd53722e3a4fe5a4b51d918a5a6eaac75394d52d9388ec150315158d9a50d3781a9e94a6a7c94b4fe3b17206829f296c9c1ed9a56854d6c8b8ea4f0f92820c3c919552d16f40d1747a9e93a8c4d58af748632b3055968ce21696c5d27485053f92745c7ba788ca176f459ee0de9398b051273f90537c2e7e01cced530511aa6c9c9ac640a5524fe4e5ca4a2a53f53d3746497cd49fc9e0249e071d125a6a6a5463b1711a2565a9fa5213f40e772149e0a0b9afcfc57cfe51cdd178ec2d1f2b (by decide +kernel))
        )
       )
      )
     )
     (br 91
      (br 81
       (br 143
        (chk 7 3 2 1 4 13 0x04a49b44c14fabd6e160830b5ecd494a269397a0be5ecde1610b5b1fc811ac894f8bda2c1427e529ac944048949507348ad8fe55b352726d257c89122c812253e2252724f37246172d06b4481dd5d368d09192e415575749cd648896cdd3185a7620469264bd4d9171d (by decide +kernel))
        (chk 6 2 2 2 4 12 0x10342d1724a8087f53dee13f6349cadc752d53e2e14f8bc6616b310542e9e7ba6c96a4a1ef2d4969e82859d6d5f8ec4c5e91a4cc20c894fc2d3b276a79ae5a40cf72966b42c41883358ee7f27d1707 (by decide +kernel))
       )
       (br 137
        (br 142
         (br 141
          (chk 4 2 1 1 3 7 0x054498aa55905b4c2679c9395458598bfd37 (by decide +kernel))
          (chk 6 3 2 3 5 13 0x026e55c7c4c4ce1ce3e1de7e165adaa3390e7310ab2cd1f3fcfcd60967f2a53f9d854cc6b54fd364c5214ed3f2cc3594f465667f1662e48d98a9c92a629da7f1f45c3c4eea64589b1ac8b9fa5d0b (by decide +kernel))
         )
         (chk 6 3 3 2 5 12 0x048a7ea3be51f23e2ae2f29156859364a49b7b93b42d1f06fb2cfc8d4a5168d834af52f2d10f66887b35868d95a47c6727e8dab5f296c943361e93a362151b46a4a2365a4b61705 (by decide +kernel))
        )
        (chk 9 3 3 2 5 18 0x048412790af48d8bcd47fa4e0ba9f127a1a6e8d90a170546c8da4620b372cd4393cb411749c8696aad3b42c938939fd064bcdc9fa368b478ad265364b49b46c8b5391b13256c9c8b59c7414eab52d398e8cd51e369683493f2109f51c7f59c6c7cd3dee5351d08705b599868f6690653a43033e4166ad7c9864fbde2e1ee3b8b3359354a46b8d86955833a7d434db34ad143a88a945a7e0b3329ac19d223baad1b26d9a13f3bd7450ec75182c761f250539368d7b8879ee69204915e9274ee4a3dd279691721e8b4b63b1914994a621163fd27aa8b37baf44c491ada4e1f29b9361e45a2e485fecd9a859d253726c525233549c9aa529d9724dc9aaf64f0b2b63f89125d215ea7c55eaa5ed142e90a8d8295a12246ac24cc150109f2660b274c446d9a545795554993ab30b968b1a1e9d93e9aa0a4db352d2b493a0af9928b94049b216911948b0ab26891569324da9c2ae9b8192e8789b4ec8b5166e1845d55602272915464acd17fad9165c881a7e3f92f7f4c81fc474cc04ba13bc4d755192c163b1f1237b93b2761234fa0cb37bd34262ada5be64a30c2367e27e4b4b11a61866a7d2792cee0a13e1065b48952f724e43a7649d1948517419fc9da5e5a28f3114720e7ea5c853311b1f14f91a3e4067e0d24cb34c3226432d19ac293e5483493c911fc599065cbdcb6c84a7a69f243c94928fe224a74f97229d290c32146c15162b33f4cc7ba929ba6693ca44fd494851947d1656d3b7b8252839f9fca91cd4993cb61707 (by decide +kernel))
       )
      )
      (chk 9 4 3 2 5 18 0x011b33a029092166cd49385f4be5698a331d23695c14486364de3a24f2b66893cae0a11b9b94235a3cb31fd2511b8096c1fc3fa8d8afb23a838b8bd4740d61fedf4b59937253ee1e9f20a0fa3145b3e51240cb4948892152790c15255190b10733459258788d45d2d06f62a428cc950f125515214591a4ee1f0514d49cfb1ac6f9693322e0a1964aa347c1c4ae3a8384794227e93cae3aff41c9291a83c3c9b6683d9424da1e45c752723b254b62641d1d44c9b23d464dc9b93693cad1307fa1a270f2664286d54a4a93c1e0a971432cc8390a2e25a46cd459af63220a06b4b87a3693acca31298d8a1db61e3da6e4a4c49b4ed3749c28c7726c7d2657a41a532d25325898b34d51710a2856641c644de524192720d2196a8a2f633070509ac831de0e0ba9120c851fd6633537254f88b1fc24292d6c5ec4cf67707b82a328303dd0c7d2848582a1e98a3289a6d2ef720e9287f41d0313a83a1f21358929fc2a67f2363b0f25e261fc9925c8ccd420e328ba262447f8d936274833db15ee429250997bcb50f474a6a3493a4a95a26265252361e7f24e559367b8f69708d83a2692a160aa7 (by decide +kernel))
     )
    )
    (br 94
     (br 91
      (chk 9 4 3 3 5 21 0x0a724426e9e6b1367fb147fd0c8ea4224f1d23b174792349d2d45e6e972362aa20a9f4e6ce96c6d214d4b39570b93a2e8eacc90a5a20a973e52dac905a289fcdcab1562cc8f4bcd42ae0a62a172d20b4548897234aa9277c93f485274b9274ec939477f59d05233f41c51a488caaacb458c55c9d4f4ed662ae4685cd481cf45fe8246a2e38a07456684dd2e4ddf28f28c45acc2048d3e5762046d0da8d1d5161ad2e5196a9b2b49a89f93f5950501828a7a0305519379e95a918e84f9573d1763dd173520645c744d8d623c9b90a5dfe0e69b082a2d3d469446d1564293eb32461bd2342d3d42a8c1951a488b30912ba6c7ba828291a6b42a5d731f122aaa8a9693615742a3b550972ac8d7ecd52d5159a2e67a0ab26f3685cd643310f720d1b7f96629a69988b309b93a628fa8dfa43d1b14ec392e8dbfc46d0f28d0b42cc42368a4892ef79a848c9e5a4c4b34d4a32d53d8ec644283a9954549d1f3142458aa2cc5fa1168531449d67019e80f245c8d0f49ecafd4c6321165ad9545908ad17c56a7248a5c28e3e27eff4b9667cd14369f24b838a0d02b546e3a4ec25cb31175187a8a5147f16635a5cab9fc7c2ee7ea88bba28a8c3ca19673f9ec8c499667cc6c2448d215f29f89112e5c9373f9e89ba2c9e0a1bc4d9231f11f22d3b48936b323ea2cc42cd224d8933f06b2652782a5e5b130bb13e8b9093210a25c9320d2251c9c4fc4deda8b49d324b94648c8d1e573218288d26424e3582851a7f1362a465b07 (by decide +kernel))
      (br 97
       (br 131
        (chk 6 1 2 1 5 11 0x00a327d0b21051d8aa38ba4e4f8c54cd43242f749d4e4bcb4564ff4f9273fd434b9214ad3343d2753c14a692f19 (by decide +kernel))
        (chk 7 4 2 2 4 14 0x02154608da290a4e9fe2697bf440c74a4a0298cd42423cace6a4ba7c4d566167214bdf64c4f926b210853cc6442c4d054b80f685989e425d0a82c4d4f0f1fa7d8c53eca72329591953a2e8997e6211f2b29c9b13590a32fb25642c15134bbfc46e9a8b890a2e4b9fd6607b53a5a9727c4d4a74b69e4f92ea2ace321665187f62cb626f7 (by decide +kernel))
       )
       (chk 7 5 2 3 4 13 0x01f41d92a80b3466a3a1dc7d2ce6e4662e9187927ecd16a599171311e4aa6d2f0f08e3389b1163e8f3372f8fb09f9ba3a8bcc51e1169a9fb3711e4c95a6b26e4795a9b09526e6afb4b92326626ff10111ea31dc59d0c9f42d9a2351989c1c4f541919f2909233e63a1bd374853598891c4d2125c90cc61e26c35a3479116ad0d640a643493e9509e92a9aa431f4651334a5c4c92b317fa0ea7 (by decide +kernel))
      )
     )
     (br 97
      (br 98
       (br 124
        (chk 6 2 2 2 5 10 0x0a143c812cc4a67a83a568d8aca062e9f1024d8204fe98c953a9abdc4953e4d8da0e451c4d0750adc409464293aa7 (by decide +kernel))
        (chk 7 4 2 3 5 13 0x016e45e0e89cb44f5fe5ba4a13e3353ab38785ba849d29e0e29c45c1e2621e5ba273d0718394e89cb51a44c5bc94eb29087a366745c8b28d1a494fb3fd314482354f170bb4789d2354eff3ecf64050b22c8ba16f70939fe4a8cc3d673512d8d827c915994e54942f72862a4b7a784f6da8929c79245670f9284491a1773f508fe45946b729e2629d139592f11393cb45091b2914254c9487a9e0f05 (by decide +kernel))
       )
       (chk 9 4 3 3 5 18 0x010b43d139892e3e9f61ac43e4a98a56a727d6611b92a5685cc44962e27e36b31f6979aa6427b3f5ba5e5194e4b93f4d4ff27c979593f12f0f2b6b729c1a5335192c1446e4e9888dc9ca5947170918ba864a95be4262651f501032d2f13a290aa94f6820991952f454c63a6149ea1e7b404439469ea5e6a3fc4bcdc2ec53a5dff1d1131b49c50d5b4b52e035c9e82a1a7a4f542b74b67f1312ea7a6a27ca713653a5dff2b043c86a73784c8e32927f2717645d145b68a50c856e2dc459763daa4a744ca17fc1e0a8d11743d214960e4d86597475073839dc44a0e3ca3c21e8589a4a9b11e10a9b23e62419124b8978b82393c7f0fe45a348310544bfc3c9070f2629789847ca52d13750d3f27e8f9493f22e43054960e995b90b10d3546c82a4a990774c936b7518ff03f9158e831053690f3aa3c9b038a4b3f65882a1e836393e3ed13038cad1e89a5dfe995584fd0f829743fa6c3dc3dd0a697c83fa1e65252854d5029705b8d3052728ea064a1028396c5d428fa9f5996b4c52951d4d08a1ee813fcab35063c963a47994494f79aa14839253dc090d664e5359c1c96a4a93c4cbb0507b55a2642a0e8d50b3426d2e7fa2e3dc9f41c429254d5ee4950f4fa0e81598b30b320c9f409324b8a3215f2a7040a62795990e474874b80f2b340c954e23a97899f30f0989e54e9392e8b840d563289bfdfa9d (by decide +kernel))
      )
      (br 91
       (br 90
        (chk 8 3 2 3 5 15 0x029b05494f915b40cad94a2e8589189b4b9135714544d060a27c0cc51a06824fc164a4f490a4a518a093f1f4ba470580847937352b5554e5f2083b695b2913e51a530514610a41a7c8982c960ecd137909358b8a7c163611ecd09781916a08974fc163e242938879fc160e8cbfc90907526529f833516a9a353f9e9f215aa2be4cd92849c9728d12cd57466ca4a0c941551b3d82c4c898d245e4a545414e63e3fc8793e8fa2e674b88905da6e6d479968703aa3ccb4bc04449169294322e6b4b8832255259d5a50c4c25c8d27d9a828cb9e835a5ca10d6ab89887505171f23e44a269287f927130db1f4688934a6e7e1949fcf424f672f913012b2a889ea355a9cc7c9ea9681a27190bb947518fc964627f4129c9b40d1724f19a689b2357945d1f032c7d2743c95f31d (by decide +kernel))
        (br 98
         (br 124
          (chk 6 3 3 2 5 12 0x059d56a124ca322c8d51445882c7d46419261448f27c8b28c28e8b0715638c4c834695acd27a4f4ad416822354e2b693cc53f21ea7a6e8fbf44a69e9fd15058986d284ad5164a9b (by decide +kernel))
          (chk 7 3 2 2 5 14 0x02b62627e5f80817c4e0f2d1fe8983122e0e0dacd28e4a284236ff47d1343c5198a7e8d9e82359a89c1e5b29046d4b4ddff194683de8a8dc650108d9ef1947dfe5f919664491f9692d225253fd9b3513e2827510683a7c2ea8d9a4eca69670b24ea741c9f21680a26928894fa0e754889f26d0721c915087150491cd52928296a0238a454d2524594d4a4a366c1d1b05 (by decide +kernel))
         )
         (br 86
          (chk 8 4 2 2 5 16 0x11d08fa2635ace3a98820291a1d2e598918e6972ce271d4c4ca83d144f817d662a54547d0f132429b05747cda9192116c832292ecda0821a3646d226d1c41228990e3f9973f36847e073d44d669195443d0e47d3f43e264b9963b250fd47e8a4864a494ff21d0b9491944d1f1064d9764392621d1b3fcc421c9322e26aa85067ecd8f85462647a3f41929b44063e4199632c8b26e4d92738c0531669439089fa86a2bfc9b20292c7c30a4b0f89a5e3a750a2cc626087a1c9b89a5c1fe2033f8fc4c8f4f52f458ea0e8d044d034a67acd4281671741e968f937274f4af92620c8b24e7e938938d8228f22e9fd2708aab438554dc4c2273f8ba6e8fa669ea3693c764af9 (by decide +kernel))
          (br 102
           (chk 9 4 3 3 5 20 0x028c9f09cc7d3698a26349d4504ea5043a99c3aa2d3e0ca5d5192f0514691a0e9292e85065a290a48d21283131414ba4632c7e0a9aa0e8d1564080bf275991e818282ceea94aba9ca631d087a3a94a4ab30b959c7c4045cc7d668f5588f14c8396cb31e53f0529251820c5f3dd66810d42ce82a1c164a98cd4ba043d0540c95015990f65a0e5b16637a26a320c1f2b365a0a9723e7ba1680a1e4ba6d0a11d65a04f94142ce9e9890b19c59c6c8b8fa8cca1c47703525c6d4da140ae9b1ac14654682fa5298b2c9f07ec750b238a0c1438c742fca49720a8ea53131aa6c80a52988ca8f41cea9101793fbe66294a433d4289f937314a52123a90a62949d68a96893d05294b496a53438282fe759fa4ebc933a8a7627f37674ab133a89ee2ecab9fdfe825054f06a2ed74accfe5a9483590c1426ca31fc7324477bf95722e168b91d49d2146dfe286b09124588e98b2c558f2519169b1f2519127726cd44d946428a223c854b882a3a4589a7520a85449294d6634511211e3b9370f46e6aa2cf47c9123e447cfcda0d490d0427f418e83b9fcbf3103b19e82891c422469659fe388be973a83cd044152e893fc5147f3fe6e7742d563e0a9cc5962148b3590511faf9ee279b52e89044d1fa09558e9b662449dc2ee7e878812626d246852b898a1e8da7e939b63a2153e44a6c49e9e9f87f7b93e50c9187a0c2a83b24d4343cc0c5c1aa52b2cc4da1b5124ba3e4a143b990647ca447a8a1dd43aa823e6e99a2c419173f1074390c140f51f2460b2d07794c960e99 (by decide +kernel))
           (chk 8 3 3 3 5 18 0x085acd0529e8fa32a332c40882a8b1f13d5163f314ca6c5146929c7f1258da164ba448fa6241a6d323e50b4c54313099a0a3e8cbfcb909b2e51b3fd019aa32a2a961069126d4619455e3e8ba6e4067f454c41945f25ef2516621317f90f45215529ed04a2be6260972263a9913540d4908b9192e54d15fe5c493880d76669fd453b153454a421d334109b48d3f4a54122d333d8ec7c4b90e091c7e8a3fa1c5186d45a6d322867ccf44f6a294c752d50c4c0ca6b4c8870aa89aba997f943070ffa193d1ff291fd429688b2ba94a3a968968d5329b1764d95645a9c55916969c63e8094d2da96a6496a860e4ba444491d4b8f71448913650c9b2a51d8193e970851952e55a2e3e13d878fd1c67e9393d42a5e2629d992861068f50e4e89a3f4183ae60a8d (by decide +kernel))
          )
         )
        )
       )
       (br 76
        (chk 9 4 3 3 5 18 0x032dfe5192e3d91e8d0978993b4adfefd26a8ea0a12a828e24c5072b06a7f9064a88ecfd0f988e24747716f2b8fe8597d43130ffa08484ae951c47f8b8f955521878950ea95cd616fb668834c50548aac3e46d1c52a262b198f293a8a2a471f28a98bfc554ea27f010fa91c4e8ac78e844ceacd11da2a1c9511d89bfdfa44c8f24ecb07bc4d524bd1d938a949cf741d1363a4422e89d052963a0ecd1234cd0f538ee438937ba4e9b92ab443e3e27e48e4ac75689892efd1c487a06cb08f7ea1621c9a91a9fa5e1f1f07ca6b170f30f48d8efb66892a0b4320a8d1f4fd22c1faad3368a146458fe94926cd21d2a9287d82b1e2609ac753f230ea9726afb44c6586711a3fa5c23646872a63e2a48789c142a5558eab531091a550e56d2e22f5b11a9721c9547845a5d3d15ab397e26fd7f8234aa3e92a8714227d2a4755aff4d9132471d3e4ff06598a7a4da03350546464b942ff8f835c8cc789c14899f24d852e46ff5152d21e0a9503cc4e4a10f91c750e2548d2470f4d8a2c75fead538aaca446a52a1d144b51a13f22d5253ada8d7f8242969f5962fa7c90a86a8a5aa123d9b051296695248c960ebb044c9f8e9ef4511363a0e7b88eb1d0720f133dd0e4fc955a24d0a82936b3 (by decide +kernel))
        (br 89
         (br 79
          (chk 6 3 2 1 4 11 0x010525e4e58d3725c25ec72741c7e8fe11f9ad8e4f2587b340ff2541d9a3ea74ad1fa1766a928912847d8b90b4960e22e438e28112e4762e7d2165cc1d6a03b17d014087d16d1248b358abb (by decide +kernel))
          (chk 5 5 2 2 5 9 0x05a9224e94e56c3c8707912b8e91385a044949aa4e87c14ba916695ac7 (by decide +kernel))
         )
         (br 99
          (chk 8 4 3 3 5 17 0x0a91529594e83846aa53d29e0a1532b7ebfc42e5287a4698a424b52a4d50592a02cd095a7afd9a90b0a990a6a85a4f2b1fe93ab2a0c1d2582ae4469fa96a4a7cab41d5255c906508829fab94651a11e48e56929d4f956c744651a4489ac667a235fa4ad0b2840e290a63358b8fb8592149e1e8d4a59a4a522096a8a6b4a95afd315211634c67a9692f2989844d9a48a064a22e91b341fa876287556923130ad204a124627257c84d123235423a8eecd09122841cad2514245a17133a8ff1197fd151aad8e817d8938c4c0da94a5acd21c46be62648e56a122621d1a92aa41572fc8d2f629424b891a7f2b0c591a524bc4dfe9519a4a828e4f134ad0b50a460aab (by decide +kernel))
          (br 85
           (br 93
            (chk 7 3 3 2 5 11 0x021e3a98c7c66bec1e63a45a4a7e94382c4c6698b1ad0e4b84b5f24ba4acd08f5a9fb1d8b9f69f1fa828a888f2343846ae4829fa954b95a45c8e9fa82a5c7ea66874791d41448e0a8e95a5f0fd414d69789844a1c12f3546b35f6ff087a2df24b51a3f5225c81b48d43ad4a12449291aad8e88709546bf41ed1ac523aad7f91311a6292a48c7c1167a47dfaa6bfe0aa7 (by decide +kernel))
            (chk 6 3 2 2 5 14 0x01f293ab5130fd468a98287f5693a26a8d1d47c9275cbf5252044688d44d19495212756a1d48d56c7423573054b889ad54f0f13540d1a10f1d0fe8d5681fe7e4394f1d5a824f1f2a8ce95ad60aff (by decide +kernel))
           )
           (chk 8 5 3 3 5 15 0x004ac7d1987cd43361f1d05b1f483a361e4b92b0507f25e3a43c43ceb1d2551a475f2ad043c157210eb53f5198e84d4ba4a9dc3ca1d236691d4c64a23a66c7d253ed2e464cd11afd05159b238fa325aa631d04751e899ba3626f61161a29379ec8e3f050fd4a99a7da5dfe334c5085a63354952925af9668ada627cb34b58e86166a7e9adff1f3ee2e1f28e8891fe3e5fb1f21e0a8d2467cad47fa554e12362ca5211fe10bbab365291893116236daff90c142ab299c9512528bb16462447f5b4bb2d105918fe5cc960ebb (by decide +kernel))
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
(br 82
   (br 125
    (chk 6 3 3 2 5 13 0x14d43d2d0ba48421e853f93ef78bc6c8b90343e5e215ee4bc1c9688188522d1a930a0a0687a151ac31eeb3216af83936cf2522da8d4b517908ff4ab1c578fe479678b89cca51513b63a5e8dc5d3ea3 (by decide +kernel))
    (br 103
     (br 77
      (chk 5 3 2 3 5 11 0x00a159c144ddee2cc850b646a2c83286731234d52da1bdd6e49c4323e93a3b0120d464ec2cff (by decide +kernel))
      (chk 8 4 3 3 5 15 0x0b312b4ed667f30c8b0fe23a8b966459867f8192713b52c8b3fc0cc383a3c99063cbc9d3dc22e5eaf085265069ca5625b0580ace0f0b2160fe8fa3e4aab22e19c9d6185ca4c9594345b0c7bc2d0a8d1055988f2546198f3749c63a9643a4e9bc7c5796a24f012749547cbe161fd2305f3e91225642a0c42891a772d37c05661a40ce69419f5015a841acc914ec2c808ba8d2022d912379014790a4e5231bc892028f2151ac3838c323f0111e45c74910feb3034accfe41d1a8381a8c43d1652c8b21dee8e91f5591f0fe41a9649d0750d0f8284c52917d073948d0f7bacc80922338809ac655991749c91a2a4ee5a2ce4e8bc1d3741a8e16094d2e0a90a5e42a2c8d24a13994a630b127a0c169a287052168724243a2e3ab3166a7036c8d170721655892a7297c7429e3a8d45c7c4753b598a5a76b341a8e06b7 (by decide +kernel))
     )
     (chk 8 3 3 3 5 16 0x04a51385893cc49cca51f136a59471d23a97a6e46a9b0581adca1843a3e90a6e0610fb6a341dd41339164e5369fc76264bc8583bfc4da2e41513136675ba0e036c04ee8f26ca70a726c8b91835a6e9b10aa7978a740e42b708ec842366b1726e56235291371da194f1b141aea3a50d39129b6a3446932419364b887a96419ad171d5b8b729e371308b1b69a2e92982882d7626908a78f66725c42a2d1a22c46ca53a1054693a4e6272953637077f84e5297fadc91cbc235315b9330f21690a464fa1e0fe83404af43c9f8dacc4fa024ca1e26a94d3d239ca9c20ca7216373725a42e728dc4c2353f506424047b2665a27e520892fa7c9fa0c9fa149985c1c286a8d9e5a8792d4f90a2753b44d2d8bc95ee0d68d42c9b22e8f0fa56cb9576162872180a724053692a268bbdd46c3 (by decide +kernel))
    )
   )
   (br 142
    (chk 9 4 2 3 5 18 0x00da4b94e13a4c91a9713a4ca9e1ec310b27f0f4c482a872f469223aadc548a6ab689946c332cada9aa1a2641add1ac709d2862626c4d8fa50c4d2e4ad3e44d7f0ce22ea699c48d3a713592e8d5384bd64a10714ba757e2b73109a389064b9f52b22f134dc3c8d626b31878bb27ca5a6a6b2851aa70a7468ee3fa6e45a6d322bc4acfe98a3495a868ba629d0b92654397a5c9a84ae5efd14fa6a7a98a6a4fc6d1aa74dd1e05d9ae468da62a70bb370aca72a8a834b9fa47132269ba6c3da2c47a26975b8811744995e5391e9890e2eaac29a6b5491e484a72a4930bb0aa7f4c899459ac418ee399165d5b8549133f9dc1fcbb030fe3d86b98a3ca75586b2448b1fcbb4f85d8fe48cfc6705936a2cab27d0e8d0a92248d9888f1d67e9186b20487a354e15e771433b927310811d55f2326246a9c91a1d569d07b409321fa774dc27cee9ba648d549f5961562acf622c9ea5e8913989cfd315356e2ac874c5968d63bfc5c96a2655e2349d49d5621c47cab50d1ab708b24532539563e9391f56a2e2874eb2e4607d5fb0cbb998b54865647c4f4cecb2644e5256584392ecb47d1a0e26584747c831dd32bf55a742c6bb4edfa083ac92691a7693bf4cb4eacc2445521dfa0c323d72fd2651aa7284468792ea8d49c8b4c88ba4ebf2cca72353aa303794f3f22d965188b94ea321d3ab50a34485d1cc8710e2d556488874cb2ca111ea728c2e90e29c991751651c7d1ab781856572136b943a344d91624ebf55a744e89d5f91643accaf081a3572598995796a24e5ca7e9ba74b55f88d27c9b82b2c2ec9b8cb4e6b27d13565a464191720d669d22d322349d509395aa8c11687903a58fe992845a9430523e4592d22d36a346ade16cf (by decide +kernel))
    (br 130
     (br 103
      (chk 8 4 2 2 5 16 0x012d4aa462469f5aa570b40c09342e5687c35360ba794b4971fe2868587a6c9f4683deb32b4bc7b92f2072b2be863de4e235ff2115f230a746aa240e4f0f21e4792b51c2d6a27c5789ec9d353593d3ec3c46a4e81c8c9aa4e57c2c24f2385cb52acb0fe544b915153b0c5188350a46bb4684fa56489414acccaf52ca1246256a32448d5088f32ca31252b2d858a69724f92a96b2c27c935a94d50a5ab393c1c5a9fe2849e9428393651a7e7ba3497a14b391847d368d282b509143d0aa14a44da022ed432d8592349d3f47d2f0cb47ca746ae47527aa1a5ea11429181adc508cb2849f48d6a4f52a25699d360e214b3047d6a50cf56f0f2eca1a9b2b81a5b25 (by decide +kernel))
      (chk 9 5 3 3 5 18 0x09f24e9aa5a4fd361ed2d49d470b1222452f0322625e06c748c43d1b2350b19a9ea4e144a92cc0c4bd3740e3692d351243c8315b5364e92a5297c0d134b92149c234998083591a895dd9c129b1b353355093b9a5f0d8385dd9ca2a2c4bd1622e1e59d7657bfc86c0e461068905d9ad454690b230831fc8b46d3248c6b4351a2469942c1d3ecb041a170d42812ec57ba45022e9420e69132d3e40c4fb2d32b32568d88f4f936174a0a5b077b94629c9fa1e89a5e4ba86b714d4fd4f0709f83883c047153bdd1a0f687a46b71fe8f1765391f0714e41cf287a5d435c871534a310720dee0de9748c8343c8b65871535fe41d214a4ea7d20e12ecb3a896c1c7fcac86a568da9c6a8d54824d06f71bd2341d0b4d425c7b1ae1e59c83c3d4e8d21a7b9127517443e7a3dc87a972145c41d972b1518dcd52f48e1a41d231bc41cde41a7cfa4fd1b27c91a0f0f46aa50a27a45bfc6354e20cda4a4b2851597fd348d84dd6f232a32fb891b09f8da5ef79aa0e96a4226a90bfe565d081a161a3e91aa6a5689a52755088d89aa7b1b2bd1246d1744d379f8bb22cb70faaf91848d5e5b917014fd2ba188b135959234fcbd2eff0ff8da5e48d1746c9b1667d80bdc2ab3d485413de7e50c66a1b35236978b7a192e32cb74bd0a3ecf6460a63ebdd670f2aa3e91a8797613e579ef0b09f7ba36b71ff3f27ebb43c862823ea162dcffaaa7c4bcad0f42c1d3203fa830f7ba6416e99286a0a06479433d87a568592b0c4bd6e4a86394f474ac234ce59c3d2f48d965f8a18ee43ca744d1a48c898da64c708dd0d2b26b4d2bd1208d549ad432bc8724ca791b2dfeab (by decide +kernel))
     )
     (br 154
      (chk 9 4 3 2 5 19 0x003da151aa904f44a6432e6243e869b089669422851a9328c508cb4ca1eb348ca5a661069927c59a870f8da76405464684cab641abc44a7e9f21e4fafc41a9252d722bcbfadbf45261ea693195983adcbdf64c44fd3e7ec5c59afc7eb1ca088bcb48d0cb57a6512272fb4de4632d4d21a46d3a87a6566f785b0c14346c2d8e49c1dd123394f1b43d964b849d02448f69d254b921ca7919311319597e7da6f0f05b48395b34bf3d84c9573d9092b08d3ca9cbf08d9489591e4f97c89175329d98c6c13a2252b46c6e6246e5208db3aaa44c6e4213e6722d370992061ea791b2c2352b8d812b33a3481539070f22cbb9192323c53c6ca699b172fcf6fd1f69b97e4ac50c5cbf7ea5d86197234dc32e7a6695743057b2d279781ed1b2948dee132cb6687b5fc2c29e4717090846a7e473d133316593145e861ed7f1b13163c7d6eff125408459747b8cb22e16b31faa709f4be163fa8c919fe25e39a6c7f28cb30ee8385add325c84fe5f174e53352d211864bcbf7ec3c2cd3265bdc30d9630d027d8f6958c38bbfc1ee91a5e5995687b2cbf408bf4dcaf21e479065fb2c61877558f6479172f21d330b0712252b20d1f2cc559124d97e8f94232d6632cfd45d068185a8d3a0ab08fa2ea5a4e7355c2dfa24e91a5e95abc91a4a5fc3d9611f5797e50c2d46810ff8785d8bf2ecbb0b45e5a08385a1e23e2ebb7ea652a08b7d91e418ac92afb4f8399164a9230b3fd3622e91a7afb3fc8f49c8589749d7280c7c1ca455601c461acc2d2a99a7b1f23f0f02ba5a991c49f39c5d76fd0a1a56b92edfe8684aae44aaee16cb24695a9c65a2e8f89920c9128443e472f85adc22e8f922fd25acb1e5760e29b20ca15ba8c85a1e8b94291bdd1acf (by decide +kernel))
      (br 148
       (br 103
        (chk 8 4 2 3 5 20 0x017e8f9224da570b40ca702ea741f4b35ad352d85ce4858fe0bea8cb323ca1858fe8190b93d356a5f42bc834fa730b2cc7f25b274ad3a4883eeda9d4b52b0712d0ba9ca5659a744e57d174874ead48553616cb20e23f03a19372515e5597607d45d46bf2bd1f2ece2139b2a964e53f2beda9d1078f89daaa872d1174ad469f9ee5993e4195e28c7f20c8b42d34a6cbe161fd1727c51c2ca5a86af103659673dd4b85acc2cd3a8faae4e0509074d3e8db0b4da64244419225d4f53227a835aadc28d3383a0614f0712bb3895c0e428fa2ea30a6a472b51c2c41a7291a3e7da7d6a186cb47c992443998663c2c81bfc4cc5d5642c4fe16cb3fd1701751e4c8e29f2852a1a4c721c9347c47e5b23518968cc8b28643075d923116264a72864214f3d8fc0c5587b2ad1f2eca381c5c3dd1f4be725d85f1c450e9a8351c2d6e8d (by decide +kernel))
        (chk 9 4 3 3 5 19 0x00f6a1a56af29e4623c8746a2acb25cbb2628ab1c7b94e44ca720e0e3e9469290b05fa267babce21ac1cbea14a34953a12ebf1f438996214daa90ff9c82be0f0b48412ce37daaa4a9d272cd3a91b27c8da5e3a8bba1bec0cb4dd5f3a9767d4ae9a4ea7a4182a50b474e53d4fd2b33686ff0a5abcb39f9154fc8f958479f57626ef74f90621c7ba7ca69fca342c2c7b86d1f4bb7fa6d3220e46c90aa47f0e2bb4dd3e09d8d99cbb1fc9920e6b5382655266c1d2eff08583a3612e4caed3f21427ea766c6dff170ff5384fa155238b1c20e851ad3e6593945d4ef720e7b891becf78ba8d1ac30f750865ad5174193f4e50747cff31522106599470b30d2332d3e20e9192e1753e8fbfc4d89a3bc2c3fd132ea0c1962ea44c319661a2e89a0dfe122359421975345d074d8590b5345d4fa15321b44e4837f9ee2e996850215967ba2626a6cab85846e0e42d9655a26770cb2fa6c8ba3c2f89a8325d32cd3a8a72364fd3966a5f0725d372728dc4d4311f85a264e51f25c8344d0781b1c286168991341d868fbdc8da262467783a622623ba86cd27f391fc8f2a4a191ebb25e9f85b2d1ab7 (by decide +kernel))
       )
       (br 76
        (chk 9 4 3 2 5 20 0x045e0e8a9154e52767c2c1ad2781812f358f28d95c3d1341d1511e95a631710a7fa632361a9c7f85f43c8a9d61652c1f72fa5c5c43e629fa2e4e65a4be9695c2c29dfe15b8b97df6fd61abc1161070b40d1f4953acf5f8ff1124194e9d61843e4e8abfc6693b0b658989faff45c6791f0b46aac50e0e81a3e4d883083cb481c95372bdfacf8b844e7298a2e8399efd32dfe22695a5a8b8af9bbf47f88b59d1720d2b67c1c3a8f246a5a36b2e16bb0428fafd26c2fcaf206a32edfb176790752c7ea148b2bc2284de54fa2cb314b53acf85acc2065d485fe1066b27e40ceacf7e850c5953650d0644cc61692bdc4f642a1bfd1f6690b10742d167ba7f2316d4f603130add2c9b4f5fe47a06a1c842ed432ae4317065cc54323e163de2f2d085cb53d43d9f1f46adc29e8e9587e8b08e6a352d1abb2cd272065d90696a4eb72be0e0b337bf52f22a9b1768d215f6235ee17657bec7dafc27d0308552e7eb32ae46235372165648cbf978a32cd2b2ae4e2464dcbd5ecf0fe39a5e57847a44bb4e53f8193940c48cfd270679186793a159eb71524e49ccc4988d651c9c4dc8c1233181916830855fa7c8f5b8619f55e24e9ccc47d59841ace56f785857cac57aec8d10bb091b42a7c8304eca11c56752e0e92a8d7640d4e0f2fd1fc2ed464f8e27d5f84ce2afd4c52d4956642e4e52d274dd0157b3c4c53e67a4a80a56f710751a0619d0a57886925598d68523c8d29d017bade2e1865d99657a973108561a0252d2f98c1c0c34690b3d2fe020a73c96e7b952c310b3caecaf2725dafe631b0b74acab98c9c7b96f17041a46b76586b619f61522bd7ec33ec55ff4d (by decide +kernel))
        (br 91
         (chk 6 3 2 1 5 13 0x1032630b21e838cf41d0f459467ba7f230ff4f6031347c5da9b170a1a26f78590767cb4918ff33d0a09ddb5728fbfe7321 (by decide +kernel))
         (chk 7 4 2 2 5 15 0x010a91a4c4fbed0b1392d50743d0b4e9214d93e53b2c242cb9caec4e498c2d6aa301a50b96a8d3d919fefd0afc852d21d234e90f4f92e5384b8f64289747a1e4b5234853eb924687a9e0e45d0b519fac309c93e53bfe1e8992d8598e30c44dfec749dfa42d2d484fd47a2e8f885a3ecf44d46ab (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 146
   (chk 8 4 2 3 5 20 0x1272e4b685d204930ba42ae487a4e9966966cb0638f6cd48c0d232946389b2bcb52442bf2a51c3f94fa3b2d1789ab5275b891a8e97a768b946ad4b54af90c55b9464ed1317e3b94e9aa9acd4c848d1b56d4e448fe3ba263292e25e9a9ab34a35285a56e9127ca146e5216653a64850afad8fea326c43850add0628c9dc1d2324e91a77174f8af3a89d28d1752b15f20a1b6adc44a8c5b9469148ca092e41c5d1ed224d84f9435bd8d3250b345b8ee3da6e97a864fe0e286379369bd343360248ad287ccd03a786f2bd2f1fc9f26d4d939012449f41e76518a750d37287212ce5aa582b0c13f3d938c310a6184daccc336859cae5b275289ec144a93eb90b340c41882c9d665b9b69a4d51949d3aa53e56a0a6cc586991316193695be4b90a332cb77c89f5cad61acf (by decide +kernel))
   (br 86
    (chk 5 2 1 3 2 17 0x012d948c509b89808d3fa162697a1c995359693c35294b5f2b70839f30b96a94bd (by decide +kernel))
    (br 101
     (chk 8 4 3 2 5 17 0x000f69b5b967192652b9a92914eb7265fe14ea2c4c4d52d8f828649ca522852d626b74adf2cd043932b32dc8d2d42bcea2724cabcaa9896acf9a89b21d3b1d453a5a09189a15455ba644b93147d135bad5f30d097052e4f2b22d523a8934d90687a3426e56955c9012847525c3aa555e24f1b090a3c5ca4c9b5494257cadfe20283881869071358fa1a97a530f4cb342a49980bfc47ce620d1f5aabc4d92e2828523e80a6d0346ae56e2644850d26a96d35523fc551f53212e50b3c5b94f0787a358705 (by decide +kernel))
     (br 130
      (br 97
       (chk 8 4 2 3 4 14 0x14313242a5a67829d7a852649f59842acd330915ed5427d676353eb63e47c932b317a51b3e6ea6c6caa9724fa1e43d4e9bcbc5994e3f89b4686520d4a2948d0caa797891a6c48932469123ec6c46932a5518234a5a19331b1224c94a9b2fc6288352932b35bc04556422ce41d8d5516d29f49428e24cca493cb456d274fc86162835512faaa9241ca5019d94110777242a8a9a5c6933710a58df32724e5194f80cb40c65496f552b375428bd38933290934f9524694a5b8bf458f6a4cee362b34d4dd2912dacd244b64f4309fada533b13f459189993341071999379dca49dcbc94b3b2148e1f07 (by decide +kernel))
       (br 89
        (br 91
         (chk 5 3 2 1 3 8 0x09102fa45015eafc45e3663b34b910b4198e80a3ea5 (by decide +kernel))
         (chk 6 4 3 1 4 12 0x09f0b39432152d2d93b3d230b5af49920caa8a595b3e4ea7c2c23cbd4f936245012a6499369f938519724281a48148d0a9b2e57a48850cad0152c9d9f1b (by decide +kernel))
        )
        (br 129
         (chk 4 2 4 1 3 7 0x0093478a551c6e56cf11f58d4d48a8eb7 (by decide +kernel))
         (chk 6 2 2 1 5 12 0x027649df24d8f6bd12748936b7095a0a5a478b72857e4aca54db3c24e0fe42ae4992bd27075e82f52d434a6cad47276798e14d93a865cafc5c98e12748afcc751c1d6f0b (by decide +kernel))
        )
       )
      )
      (chk 9 4 3 3 5 17 0x1170b789a9a97a2e95cc413959ade268f93695ca412361a94556868bca56f1903f8ee44936a53e586232c38d90b46c46df687a028cb3cff22e4da4e9789ca8aa38c814a0fbee2e43c654ccbe02c35e84657a1fe5f96698c65871b6683fd4e63a3414391a9dfe14a38a6e16cd091a6ca323ca585af46697ab347d015bcd440d6e046c650a4cb348cb158604c8b394a14c52f56f134d52b7c861c3d193fd9f3d14a9a899059c1c9b44d4a9aadd2b8584f83d9324ba7641a95456192b074adf22362ccb912a9da57276783e54a918e32723587074646194a9792b7c96f170f94a60e41e565b8a312a33c6552c1c4d57e83cacb793c2c4ae165bc4d7a13e9ca46c30a0d2ca32f58713017d3e4da26a5518a521d1920c29683135b859937272dc95c4ca693b44d46c35ec2d8b2d10a48826506bf234334834c899ad91a538a723453d342253ea3d6e3656cb753c995988ddb4668ca48a244cace16c39a844e72a31671b09929e5e24e14e5fcd50ab38db0c28ca3a7c32abe0e1264cc1c41e4eb716b93a769acdc9cae5135fc2d7a2cca320c1665097f358d94626b1b28d7ac32e4106c321caf9a8812dc16e55b6cd57a4d4b720d6a1d5730b678a313985cdca7264859469f31c4d53a106a35a88528cbd4db3c419466795e33498a4e9b2be16b704c90b3b56ca79383887f41acc48a9d312853b15942a7696943551665399a3350a50cd445a6213eb329ca142b16361279ca5abd13e48afc9b266a7518a726c8d95b29e6aa2a644b93e45c8bc6d42c55bb0c6191a1864da1410e8528d424b9164db148d2f4b55b82dc29d0a51b1587398dc4df30d (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 103
   (chk 8 4 3 3 5 20 0x031c42accb72f44aabdfa15e5197a959696b3112a13a136a34abf66a5ac9c2dcbd939760835199697ad4bd57c34565354c55e93cac4e53a4dd395ea56c301415ea8edaa6c15258d817e9551c16161d54526411f4b5259db2cbb1070b7ea0a93a5449c9386a4a5bad416b1b51a169d578828ea217055794624ea2c141e53e488dea342851994854caf4b2823d475b9290e9d61c1d1d28a2d6275665bbf64a122bd4ac9d10f2516e9391ab58e92b4140bf41ca74c6724e63a9d7ec95870325e46c97cb57a8a88ab2d6afb0aac6c2bcab4cc2f6b29d95f39aaaea2544ac6c489764c93b5350d339aa7b1f7e9031395ab2c65cad3d8e84a97b1b1355abee2aff (by decide +kernel))
   (br 125
    (chk 8 4 2 3 5 21 0x025445d1f43d0344d0d12696a1a4dc6d9a24e86cd53a9910b4c5354aa1aa33151514687849e2a713149b8daf426636455469f04aa465a2461a3fd3f07008986c9cba3eb14a557893b34c55f84e975552153101dc6349dff5b43d3751c856698a49d473508528c57cdd7a52a271503f94638abe4e5fcb63610a10a49b16369385190ac525666a7327a2a630d0bd284ca4e86f52cb60ec32b427d8a3e8ca26e8b90289b354a428316730d21a9f4b49ba86a50a352c555a15e9927cc50265222455b2d66a960ec704d4eaaf03fa3e97155434e247a36913a8aa568578879c4ee4392f354b52a21f3546aad9a4f84893e57ab62a0951fe6a86abd6acb (by decide +kernel))
    (br 101
     (br 127
      (br 90
       (chk 5 3 2 1 4 11 0x0afa522855a117032bd514e63f1d53442a9b15176579433523ea2939534ad8ea2aab (by decide +kernel))
       (chk 7 4 3 3 5 15 0x05bc4d1d4d4515293280f28dafe3e754f52b558351f53e0af8e9d44dcae539434741156e53c6d3d8fcd532cd0875b84393e43c834cadd9a852164dca77e849a469cbf60e1fb358f848bf466cd43f54e3bc6c13d21dfb13ab8fd3babd569509513f1f4ac2a71f46eaa4acc5faa688727c8d132658eab41ac24cbaa1043cfd8e8d8f248aad5a4a8fa21427a5d488fa8eab63f15 (by decide +kernel))
      )
      (chk 8 5 3 3 4 16 0x047d2b48c3390e9120a8d0fd4bcde40a0a9507ea9d2aad091b1d5b2521eb5015a98ca67acd1fb1342a8a131978aad0d594e63f1d5a9411329e942132cd87c4d4510e4a4a1a35325ac760a097d4d5a7ec7c048d4d5f50d5a2b56b634e63e2b65f131164d8a9a7b1f4bd5b1d92adc0b74cc3d9a92b0c25a99c147f859234890b13b21a163794742d1f91946fd0af378757e8fecd4a90a15e3b90e752552d4955a0611a4fd91902954151a0afe152f92ab4b54144b95a11491535294291a4c84a54e42a468a27d0f20e0a4c50d4a48143c832b56acd097cc55aa28975aabd6e13f5696b255148d415261023ac4d050d2a28634a487428ea2bc82a8a41922b74cb358707 (by decide +kernel))
     )
     (br 127
      (chk 8 5 3 2 5 17 0x09910362aac9f29d390ab26d8b3d11a56d9a62cd419b239ac7414f038ea945dc544755a4c421cce9f916a129ccd1f68a262fd4289793611d3aa1c7124556ad8a87e94246adc8513d236628aab58a0669de3a8aaac264ce4891647536b70a12ad3fa184ca6e3aad52c4c262bb7e94b07041b154b5f90a9c88530e2154e93b3455522538bf4e90afd9aa8a2363f6a6a1d5535274a58e84ecd4859e8179359149b52c75153142729113253af47d2868a9ea620bd5394299a8b394284b95f2b2ec672dd47628bb28f334762afd23a429338ac6e26334c59b8a4aaab73144296750ca1a2aaa10b1398bf60ec3 (by decide +kernel))
      (chk 7 4 2 2 5 13 0x014656b352747426246a6539315fa5195b1312349d5b2524e98897b162649c4291362a9a46cc5fa19a48c4e8a1371382882c4d554c4ad8e81671f23c9b8e8156c71f1e6264be4ead11e97b164ab7139132cd83a0a8ea4ac304bccea728c2ad3b4bd5a5180eaad6f138e8ab29d5582a0e2148ba8a97c748ba3ea1843acc8526d5a0ab8fa5eb71ac9b33d8e4aa5 (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 103
   (chk 8 3 2 2 5 17 0x01f4850998d898a655e4d9733512f6192345d454f52f24d1b4a90a0ea4c51b9ab0c9195b20d2f61a1445c4d62e4d662bb57a553205d4c49d4f5560bb2f21d2d46c7d54b0c8b94b43a3620298c8c53d771746d0f97853d77592247946d2ab946bf418626a9da62af4aa65fb151352153e48d0b4b55e2bd3625a5dc5c97c8c2630f9a8972b30f8b89d13f2f91ae499a3e97902968bb25e469b21a45c9342d2a29e98c8caba7f1743e5eaf7e82749591a06b943cbb2c67ea329584c6b2fd4bd2146646297152052f2544becb2385abe0e4549b93798cd4123354558630e63178d841ce2af23c9b7faf40715fb0caf28a4a9218ac1c9b12b2f5eca491a368aa5215f072152f5ead41319ac2c4bc852666b1b1328cc1d7a254c743c958feaf46e2aa5 (by decide +kernel))
   (br 127
    (chk 7 4 2 2 4 14 0x0404776199b35121119224bb47b366a6285e9e62a0899a98a98a2ac309aa7c9505526d868f2648b8aaf57f1b13f2bcbb46586042ccd1b4f95e8b09f5e84c95e9f2ee42c38ac1c4554ac71154c94110b131ba95f411ed4da1c554a46ab457818f239aa3448e6aa2a9a995585aaae2acb (by decide +kernel))
    (chk 9 4 3 3 5 19 0x02361548543c23caa42a6f1750b3428c7b869fa4ba75153144295e4c50748caa90b4d7ea5a1669182247357c9e1a9d31c95a46256af28cbb31d0f44b366a2b69ac353920d1309125e6a9684892f2fe624bcd61a9d14da28488975dd6c97cdd6d9a90acd8b95b20d3d44e2a9908dcbca39a897a5d4b23d1b28c857e8b2a6a28247a6447a965194266cd62efd638436a2a399ab6a6e98cd50b87821682fd3360e20ea311b9aaad8a8d0bf0f68a90b0720ea362ca4236915793a4b8970fd2655e4ba4f2b127505357ea370149840d224ebf55650529029bf68218a8da33573f4f697a44429669aa7693a824b8b949e2b01518b346d2f07d49c7b5192eb94f8fd2ce1e2749928c4ba7f3524e4bcad2d15b9a90617e9da8651cd6022fca34548395abc4553f4b95f0f1064c9223c96628d2e9f018a93435fa9a93a4ca5e0287cbc4790a4c94612659ab735578adcd48524d3e11e42932bf28e2a98c6cac89ba2a8f4fcbf4a52da38566aea3252af958a3c6d3f07618a322697abc24293204874e9324892720546a3c1c27dfb0f1863d93e8993b4c52d5182ccce459370f28c4be8f1323e97abc4d55e22b4b1ed4649a5b171864d9664d5134bd5e0e49526a57c544facd47277e89f19a51ccda5a8c206761036325656af25a5792ab5c9e0ebf85826aa0bf5158089395abc83859a4e369f062c1d5f0b91890abc98a7c7ec3c11e974d51512e9112e99579461073f51a514bc974d53f175daf407d1de164b59aaf02f66b012452d0ce628fb398b84795f176389ac5c25c3ece62ec54fa8c3395e1221230bb093e37906af23c97216c796c1c4f92228d2b45d0f90c5411a48a8d8a548fe314cd9a85f8ac6d86a5 (by decide +kernel))
   )
  )
    · exact
(br 94
   (chk 8 4 3 3 5 17 0x025c98c6d4305f25ccd53c8c4750f53829e368ecc53936836a9e4623c8794d8b93349e3abf3352e82cac2fe6697a320a766c8d0b9ca562334d4be630728a8298a2749ca2aa742a624e4974c4854553313116828a2845a165e51c8c87a4f05619154b461a4f0548d318d851a34812648304a93f594152f91a36af5d8579673548d2d048afd4625e5bd54aaa3d3610b3559c9c30d025ba4624647a8c4b5395dd2257ace4e2cd730725a9c8bf9a88510abf5cc344ed725182fca3b0ad335123494e64f1f0bb49c5f9731f9a92a48e83312629c8bf28e031d858b328c51931275662154546d3153b0c8f8992024ea1d45aa9223ac7425e86a3e859ca32aaa6228e4b24c8d8eae4a0a5505818a72fc9541c9b4dd0b053c0d1657c7c47d368290557aedfecf (by decide +kernel))
   (br 103
    (br 142
     (chk 6 4 2 2 5 12 0x00bf85cd424d7e61a472505fc0eaa0cb4deaabf8f838926bf929d428eb21769cc0ca9a286582821699ae60b594bca3bc84387f51cd42aca9a294703809454bca38ca628d (by decide +kernel))
     (chk 8 4 2 3 5 15 0x0792750120e5552385a2e8d9fe80a1483a031509b30d154f50a20eaf4a88bcb5374f495469555748d48e6211b9895e91aecc32ea8d7f96730d4326cb309d23cb36195e4ac5e4b4108d48a466587b2052312a43a357617e598ad97f1f98a6cff30c262915fa1a9d0bb2fca398a542a45494d4b1fd0e4c440536c349e5e26d460ab28eb254c7c1e49facae52a8d1365982bcb3acc353a46847e4e41abc2bcbbacbfd2a8185cd4087aaa9ba996655947354fe4e8189523446d235595e9126c12f3d348c721c973d8b732c8f2ac9b46aedfe0ff4de92126c33fe82a924e50c0c31ad65761865d22c934f94eb949e5a8d1419993365a16518cb28e4e24f6791a560e14148b0c61c1c20cd2b92065050793a564b05 (by decide +kernel))
    )
    (chk 9 5 3 3 5 19 0x04c5414751f19a93a3a475278f89b4be2612b91b352744cb355c144c889a64b3119a2a363a24e97c4c2ced64be472b82b0c08791a6e1626e06099285770525ea08add167298c76268c84690698aee0e28a954e4aaa2617589a1e91a56628aa9a994651f13f524975165e48d4d27f4195a4e25f234563f050a1a9e4625d4314e50a87232173195cd48f92350897b0b134e5354ad194c4408d51b1d1134ca728a821d1b231d5314563aad55889d144ece53d11795a9ea1aaa9e88d8750858dd3657555166202dcc51a42d162644d3d8aa6412e50a331332818e5bc8c9789a3448c9746e14284a925c8f46c64898f27da284b8754e9732baa8419d6628ac748a93d25d159797613f5396e579165dcf6462a2a0a363a13f3f25c1169759ca7316d257c8c0af8b9ee9a4bd044692f1d959334bc09f5492e859984f92ea92bca795853c6e4f4148e0f050bf5ecb98d98e334a115138c3c9d4752e29ea1ab70503da9c9750e1f3d9188d026922a7555329d46c5fc2c9793a8dc76633561bfc12266ce52db2889cc527a292a1ec448c743c63c8d1aab112102870a8a358eab91c7d159a81952256d54089a5d274e9d48d87b0c4655b9ca4e9b83daac8927c1ec8946a84a91f42f2752ae46ada280489d55650cfc8966cac8747d37aaa6248c91a62ab2ab2b9aa2aff8e81bd2b48c935492e53942850a15053e87a3411a9748e1f0312395a0eff0210ce81186a92e50a24681c7c2a5064fa830746adc48c91893d8d1b1e6564f626ff46aac15f2323f157fa560acb (by decide +kernel))
   )
  )
    · exact
(br 86
   (chk 8 4 2 2 5 18 0x050cab89c5442e3e41850a6c8b25c8308722e86ab89a571d12f55a7c558b248c832ac4dd4241957312547d8a83291923a629326c9f07f1cd0ea114b8c9429ba62831264193e4e86731c5c9fc7343aae3acb24611f8ea6280a26c73a9294a87f0bac742e2a5d81e4bf45136a1a9a8382ecc413789d05213291f5584741c7422caf46e2729091d0e029bd3597150cb4a68acd5ba642ae522ac48e62c71368f94e2dc97c8e2622c2ec8b47d0e7b65d1443ad63a8d23a2852142c485455092946c762644d191438fa569194e4fc368ea8b21c85afe91061948a2a08ee8d89c749f94e8f90b07785a7f4389c555611321c286268fd8e3aab81a94bd (by decide +kernel))
   (br 101
    (chk 9 4 3 3 5 18 0x090c8c8925491d142dd1a8994d5964613e854e4205422456f075368b2922691a3e20eb744c951d68a9912313d256865093d254bb91a36324663e44cd41c499aa9421134c9d68a9a8754d5390754ca6ab74489ea573516e0ea99a186550d16460673daac990ab9584e9ee329bd569a48c7509b3691250a468fa1c1bca42ea733108d24caf2846eaad3423c8d66a428992b40c1ac4cf68f87598898a3f3d24e464490344c89113311274d47d2343aac9894227822e568ca743885d54a4e8d906499a4a15f81d63e9d29ca143b3d6b1d0baa6956a1936429414d41b6374d034a6acf5ca155227cab6692104f54d452be869aa42cf27a3ea6b235a90f1cc7922c44adcbb4c861a9cc719a4595e1e4a72bd56890469c53529f4d8da8a2a6422d4a924c23495559431b26c4aabe4e12693ad4af53b3c2854353c8e5648caf21e91a9acf9b88eadc40eba46d2758c284babb9e89e90346d0e3acf27c099b1ae35150e7a334af9a92f50e3b238f8a4aceab14b9ea522ee8ab723a87d0e260935494257cac4a51b2329b272428d8a0a5e42a64d68faaa50adc4c8a094253c6d1ac383c148f850e1f135593e28624e365bc14625524d94249a9b1d11e1c51247d2aa6aad6b15 (by decide +kernel))
    (br 131
     (chk 8 4 2 2 5 16 0x029a5e8a5065529325da352714ac510b495565248602143a6c8e32c31421532b4dc535533348d9e5e810b498dd8c42cdd274fc8da56aa9c4099b1d154d5d98a9381427b2151aa92aa2f4a9294a1a2a9b27137b1a4e5554d9fb16562f27d1166390a8d080a373aaaadca6c9c5db1666292aaccca6aab3f8dc8499a4257626a18cf27e362674d5b91b1ae4e2427d23c850995494e8ba672b2669fc4d4349c4794f1b46890cad3349c5b91f1b62d05870504155250932cf5d89f25ca928491204850973d8429f436add1627c4fe9b4726f2f859478989390b4d4a5138da942bd7e4b89125cb23788b11945a7d27314a725d0a2ecaf4c5274caf58715 (by decide +kernel))
     (chk 9 4 3 3 5 20 0x041a668b1ccaf2471b4ac85a6626e36bb216a1a661171f81845c0cbb2ad6a484ab528bf29c9b2945d96a5593652cae371d0b517e4dc6d761363ca425fade171511f808bf52c9708d8eaaaab8197614e9312b5aa7a4aa3e13d1d656a1ae51f46aac9b2568f936bb286a7a7aa09765063eb705397a932fe56858dc14ada86858a79184bccd270c64da46bd8a89a9535292f1d23a85a42cd09fa96a7a196948e6b059589ea53051294c57a9ec54528f25fc762607d3ca6cbf19e4bd2782a3c2ce8d4ccf4c503dca4bd62a4e15262c8466d046698aa0d3462cf46688933e7b2708f2bcbfa688566c5e0a0afd3692cd33c5eeb69e83fa34cd27a99215121360cd354a67c166a33c93932cd24e4697a2f536334894fd330513a9093626d32a5155adcd63b2b17a528a6af53d4cc5462a3b31066ca58a2fca72149597ea1af42945ea154e1ee865fb366a14953d7ea1849d7e9f4294ebd2962b1927e414a752a2a414894c4a54550b138d881097405299aa268d20289a9445c8b29aa1c8ca1c6d1a5354a13f97a368d11aa589c142c9364b838a6f3f1772325e264d51b26d1910f35a3607b57d0c90c6c8ba593946c994dc4d4b1d1224853750d4547539528a72444e4855391647a94978c8af06b9ca0a8d8a1d2e3aa58988ed0d32cd5bb0c11d279e84dc7d1a2264aaac9322d0b0ce4a90e9b29d4a1420cf1da19260fe3baae3ea72fc2de46a7b518ea5285c4d9a53c97a42a54041214c4ee1125d4e4d6ab22c1d4a7912679ca024ca6e3a5148508d2acd6a5668a56295d334a2c7462cf60b132462342032f21c6b25e9c81d91a631355844d0326dd4994dc741371d89c554a11a9b2ed8a11d10f013b92eab2ed2366c7d6ec7 (by decide +kernel))
    )
   )
  )
    · exact
(br 103
   (chk 8 4 2 3 5 14 0x02bd525bd3449d8611653552cb2ec855c812596c9e5691accaa9273e92d2351ec35292b0505064eaea47053e91ab5286968c3828aa842cae824ae5b0593af445c1332152ade762db214be4e4bd211ccb35c841cfc57a9626f418d9414d6b2c3041d4a46a16829a93f0a3428a35bd05514d57b2782897a7ea51214fd4a5fadd35155a5852a8cb383a729a8bf978529470746c9fadccb82c9e5a03ba6d0ab908b49d6e579394d546bd09aa049f57ad442a6a998685b9964dd3428d1b1d54d5baf46588f8d91ab50ea328ab25aa32e8b31673727e9ba693f24eb326c5353f4793651cde36a58ec2c21c1c50e8d28e3a1321c56a3ac74915e88f852d1e539168fa665e2572f8d9214951f4bd6e4952b4bc43a2c59a5697a4e5bc6d471d5292b03 (by decide +kernel))
   (chk 6 4 2 3 4 12 0x0075204a7668972a4b91729f4693208b4b5720faa2a7c975494653a35870523a156859252472f8ea72a54358616a4695a5fa9a4c848b35871d65c0cbd (by decide +kernel))
  )
    · exact
(chk 9 4 3 2 5 18 0x00a58c9398fc740a8cbd4b1309998a9b2b8ea7a244a526f0f1234c4b749d3249d2b4bd1328d4b1d929292960e4947586b0c4ed4a1515392a3bc8d1325c9590b8fa965e4bc795185294653cac52c4c246994da4e24c7b1fca3151939368f2454b256188e9415453d93a6626c7b87c94978c521ea592cdc2b74148d3d8ea4e3351d97c7c97c4d6f0500f698a9b55224eacd069235360f71f43912b58e85fd3485acc47d2f494a766a4e959732304bd0e8d8e94143440c948fa1e419450f245c7c834964699668412ce2607544a6c8e8971ed4586a268d5cade0a14e12e4ccfd315f897a4e1d51298afc495361d44fd5b4c57f254cadd9b1d0a74c913151526469bc3d1b0541d86cb2f491842ae45cc2d7a05f97487555964c9d53902463e41add3224d2309943adc4cc6cca3aaf42e893c8d47658bf29c3793a8cb2ca31972f08d0714e52e4e9d59651c7d0eb58e82652f28d271d0979d42849d2ec8b24ca93aa1ca38ead64a4a84694e8fadc5ab2c8e89ed8e4e23a8d5ba3608b516868d15933b3d46b2c93a42aaa7a42c6e1ab911a5e89ec6e4e8ea442f6360a94699c91a5d270aba39262a447aae4e53c6d732b06da091d5c8b5927274ac944ad4632d3f19653a7e9388f29e372b46a4ac382828e53d3c4ac9e372b04eacd4610e97adc22e72a38fa5617237a3c9929d4b8dc7449e0a29b0518f22f5b093e3d66a1d452982c744752661a4e55cbd1e4bcb349d324ac3facc8b8ce835192101b5664591351163a1967418ec1449e3aa311e51cbd6e1662acb321d1e2aaa8a8244c1445a1d6e22cb751c749d49e3f2525251c1d4acf (by decide +kernel))
    · exact
(br 103
   (chk 8 5 2 2 5 16 0x0236bd12213ea32de5a65c9c2948dc2aaa50d2d505971d4bc27e9e0b52bcb94b63665a7e4e4fcb74dc1365cade7e1371b32e6e8d2f63b0d0b52542555e14d2ed848196c9d972b08d4f89f5982456663ccc48d524aaeca594a919525d96e65abe8a2bc91c2d0f14205d3e97aa322d3e19c3da82a2906c722c2ecce562a223c852850daca7c286bea1cae36121a4a66a1aa25d515235d94950d514cd4187a343e88b42863a368f21448d3e1605d3e91ea32146394645cac42a451a41a1ea561827e972318e5785797a52a7c91518a6d55670b05c8fe9f4695e4ab2c13e92d06a71b15e2bd4a53450cfe4aabe4210b32d0fb0db54da08add364a5854da2cac5849fb38b352c9515e52a1646986a332c28d4b4d95856ec32b92cb64f07 (by decide +kernel))
   (chk 6 5 2 2 5 13 0x04b9060f23fa7c770f30f1d4834cb344b85d47c48c468fa7d1ab909713e3aa659a50abc21e4e15e4292e45a7c8325e9dc3d324bc05d549431b3385bc9d2e51a7c4cd0d4f92e4354f0f46b0c95 (by decide +kernel))
  )
    · exact
(chk 8 5 2 2 5 16 0x014189a655b1521a8ab0c4c92146d1748d2f0ca49c51d2d070b52893c8c8ca4ec3a2893841a952385a8d2a2644cd14955d8979f416ea38591705da0e5293cac106b74889da450226e794c92b0b5790b5c92716b5248340c2d86bd1464f890a7695ca5862424aa6445a14978534bc9551d8c13e7d63e764ee9b2b8584890ba592aa38da962a1f48789f28b234588d5d8bb555152154623693a147543d3a4dd192dc24e99a296b2313a455330b578a2c8d0b5caf61a0a35aa942cc9d51933230a55aca64acf (by decide +kernel))
    · exact
(br 134
   (br 142
    (chk 5 4 2 2 5 10 0x046d4d4e45650e90935518565552e57e4dcd63617ecb28e729d091a1c69235965b865a1d46b5 (by decide +kernel))
    (chk 6 6 1 1 4 12 0x042a629190ec3166b2a621273f916bf21c55a8d8609f21cba3cd64a329a99579733504ed3a3285aa3aca5e46ad427d8657a6a93891cbc9b916bf8d86526ebf12159abc9b20d460af41a625da6d6ebd (by decide +kernel))
   )
   (chk 7 5 2 3 4 12 0x02ce28e429788fa8c5b95e619734f4c6324be5628698ce446e4f1f4ae5abd057adc9ba8c244b9a6d3c955e94a9885ca632f95c549aa6e26c195664dd3951a945191e5fad56e6588caba9ba2e55a943ead42b6a32e54a1c56a0a35297e4d9cadc51b2e3e15e51ad6571d (by decide +kernel))
  )
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 13 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 101
   (chk 9 4 3 2 5 18 0x014227a50abd274a9214f53a51527143210a0cacfa4853ab35c84a95e12a8b5d8538de46a5552ff057cad032ce7b2713d50c742e92b42cfa1364aa2c6f13322edaa927d1a40c224714466687a2d214eae63e0fb110b4a829d5496eb914e2bcd24453514259a56535c8a915e7f40cfa09b27c734e8fa4bae428572538d24ae7a3eabc889372d4ac9c112b781c764a26ca129c5c98657a7c45a9e53a4e1ef4d61833578faa980c140fb074d542206879fc50932274a181c9c970aa27697a0a8b25cfa1034d44aa43ed164a08d54c1515808b696294a228b102b32a515236324f48d224127494bb05508204aa3e8ff254e932b320a9a86920e88cad212e84151193c953a4acfa1a47d1218fc151a9510242cfa46be55e25446c64a12a48f963276062353d1f603057f93d4ac7529a909523e8a91f4ba3ac944393a09d33c9d264784ecd47d4589298d0b216694a844525459124b91e7d54c142a4d64aa5623e950f749e56a6aa44ad164ec0e0a8d5c8b90e24696e8b087a18fa93c944384b942872dd1653c0422e871910e5764a80a6a4052b49532256694d632b30aa8fa4b9d48d18699808f74143aa224cb0cb1928509264491a47bdcb18caa45570e2b379576569ec84112872bc7d112a992be63ab50649f2899e89493623662a94a94f4cca72bd6220a9aa7488a6a95054cd5163ea3a8d08b20936b15c845aa4b90b65393ea8972b10b930c5ccd60a091ce63a61a4e54c0d629d105549620d258c15729592808159cf53a54abc46ae4b17d826a9f46ae4a98081d5254e88d589524a4b94c5274ac0e32fd (by decide +kernel))
   (br 125
    (br 80
     (chk 7 4 2 2 5 15 0x010738abd332947f4fc18c7fb68b19e89eb0cff3e9722329a8feb3047c6616465354f8fe1493f9730bac91a8711a277192e89b1fd0a989332109da2c8f20c972e9494850ab12324da6325058c64ba3e85d9253146a4a4c92d85a554b1512147d1b9692a264b90952661f3d4b66a2c4256c64dcd64acd (by decide +kernel))
     (br 83
      (br 90
       (chk 5 3 2 3 3 8 0x04d492c1d2f388f6af4cc4cc8cc844091a52973358aa56ff (by decide +kernel))
       (chk 7 3 2 3 6 14 0x06d1f48d12a672648526c3c84fa2d458aa1e979354449a91a26b154b692ff07110a9b8a89f09354d3697c866b314a8a912390a6d2b09b43e4295cd52f5c89ecc48d92e6b1fe8fa3695808484cea5cb4712363c92b35121256564463e4f64699d152f13538cc632bd4946484a93e8aa8331515195e92f12aa591a9e887af49f97cc48fa6e97d166a1292553d98c3c5ccdd8efd (by decide +kernel))
      )
      (br 92
       (chk 8 3 2 3 5 17 0x017b210b54b936b6c448c89fc450143d4b46d594a9114dd1b3fc5293a59926652341ed2e8795e99a369b14db8c654190826eb3214654f5165e26c892544da9e9586f24d2b116696b3504b93645a552f12f225528d25e2b2954be6abd8f89baf53f0bd2a49598ab24d92f3366ea3cd6361559fc7d238882965ea29554aaf5118c93946d1958bf44ac9f2960e29a9aad461c8f0ce9aa7eb2a52825793e8d43885a32bd11133a9442d4a88a469abf47ea352a08ca0f87a6a9425c93358f242936214798389b4d5194aaf45e8d24aa35419085ea6c4aa828d48d2b13ba6c64fd58c54485454ad6a2cc6966888a7d35152a2a2b212552f5296325 (by decide +kernel))
       (chk 8 4 4 2 5 18 0x027c832b241c550ea52f49d13acd17a12d83af4b55793b13f85817499acc2cfa9a93f3108f22e16bd26d4a3e54510f46df2711ed2d2425aa7219c931c623350f64394b0b668cd4ec22b4f26d4b294b51b13566cf44dd235ea5214b8593f4f26d4a2958f317ea549895107c8f640a566a52c3d2d236fd1457c8c952c2d9a0254cf6387cd56a891454c5212d4875293a20e48a36c9294b145536162cda882941c4cf6387b366a252a511b9aa4698b35452c53b7ec944a84551ba5a941373552a55fa42c5151f85a959a294995a842d9a8fa775727a9a9173751d7b0114b4854d2628fbf54a4e87d4f4954956a43c3eabc3ea945155e9d9864dc8441d5e98a557a10f9d9faa52f56319 (by decide +kernel))
      )
     )
    )
    (br 140
     (chk 7 6 3 2 6 13 0x027b1124214b499489da7a9388acc2eaae9f453a9290d354a49d3b4c57a0f34d25e3893d2c69abd2d5731529253d275ea4a9d93b2d0a55a846d724ed662cdfaa5a68c34f49149c9a94d2429795d5c52b353f5163eae425e4b9aca38a96a1fa6b529714a8ff9aa9d7a2069592b614a992a8a9a83de6b255992f53a940729f22d4a4694e4956654ad497a7a59a6a5aaf63b01 (by decide +kernel))
     (br 92
      (br 131
       (chk 8 4 3 2 5 19 0x011699a229510326e2290d14b50579774342d410a92349d3351611a4ebdd365dcdc6692a0ff47af4b5234cd256da4ecccbea8e66cbe4220c1da862949d2f56e54a2c28aa1a2ca790a7a9b2ee46121459773317a5dcf63e217754cc9b27429d5950597a59455493685abc50c5793723a2bde5626ea18f652d0b5a98715e9b5395999842dee85236832115ec7141908b5ad42d8f7415793b2b4f64f0510f5e9492c53d2554343c58a7a4ab1e663fd3d908256c2bd2c65792a5aa832112a4da9a5a94b494f64e08b1c4f226c8542d2abd98898a945154146a63210855295e4d926bd18f3d978bda668b2bcb544657150f72429592b275456a1ed3b4acb726d9a18eb59374f059a824ad2c9b90c9cbb296a9cae0a07b4db34951f562242b54149d14b5252b2dc9cb726d4b25 (by decide +kernel))
       (br 94
        (chk 7 4 2 2 5 17 0x12b2541251a4aa6ca9214b30b6469266392e3389fa427ba6d6e1a81b63a8aa0aa505b4d83f1bd0342c83a7a1446caa910a5419d4954780858e9a60a53d2b3f4bd211715ba6f1b256a7c0e3e51d1f3dd43575668b027cb38da17414f60aa68932174f5748d8e89f20aa921495c9cb38a9f446e5624297a068da948d479661ed36c31168d92716690c0c45a5e9ba431b35846abc3dc9c3fd4f45c6e0aa7 (by decide +kernel))
        (chk 8 6 3 3 5 14 0x02e290a165bc147526c13e549f5352e885c74a93aad415459a2b2b9ea6a8593695035a6c42a8439c7e0a5a829d1549a3c4d60a8e9753e4545d02e9f69a42a3e5054f478358d48553c1552053a156b1d8189ec14a0c542575d82cd45d26d2a8d0bcd3495468fa2a5211b429d59bc88326cc7a7a145488f20d862156a599763a2342d54f8e88b468a93ea14958a81e8e43dcb38ea0a4d9a406920aa49b8e9b45465ea6cd5212564aa508f29c9726d0a14f26e3a9ca4a6d0a726c8f47e9e61847ea32f92cd426e5ea90fa92a369552830d5d81a6f1d19597cd53d1523da551afd (by decide +kernel))
       )
      )
      (br 89
       (chk 9 5 3 3 5 16 0x013b053349924e53c52e76af09b5e94b2714b2d8a90b4ad1f48e0a1bc9dd0c82853af62a4c96b279e826e9f2d1c438a462bb1148c9b45a4e445234a5275acf59a950959489ca43494ac878acd0e4295b0c9b94f2707f2d64f3d0919ea560a149a7b3485b0c1aa9c999684a8939f692a54f44094a9ead62aa1095a668a528b1a6d0b49d2a48c948a7c2d4a8b10aa294a5eb0d9a09facaca950aeded4f85986564a34f9f52124e8592742d2abd8acc4149c1a8b2366a629582c4c38aa944ed86b5275522a22d495294cd9093d7ca5a506934b0a72bd2a8a8b9a9688abd6a54ca2a974d4449566850d354952cac52d3d5a9654b51166cee4e13a41512cd5b85259a5296c5f53aa330eb7aec336c6af09bdac952964e66a56f70cdb1a57232c65dc3d372509ec9541939fa8e89921437a7e9aa542447d8a8839bca74aa0a7babc0df05287153e8af106914c87b20d4f2704d906853e8de4c88fc55053deba53c757a09327cfa22c1410b1fcfb4182af417449d2b40c960aa11927e88d92726e3f2d4f4fda0846ecb274ad2350e4a95668a9a4715515353f43352abe89b225431219dc569a13f278289f9a9852245455293a6aa2cac9b8ec9493a6a8195e459fa8ea9c1f4837ec2d4a0f2459230522a2569f1bc831fc8f26e4e12182a3ac72561f9171b9b83355e9ba4f214552540e0e49d1b26deea511e2655e8d86f8189aa449926dee41c6f20d16bd618a12a45127a812f49aa2a99049eb2950aa995ea8a24e9ca47054950b3eabc8d8a5c9e42a09071931b565419e8714868a23690d9451d4193c164a13f95c1616cd13952545668fa10a7d2a62a4164a9aa940e2534c8429c4a12a4999594a28250d8690a64a544c756b01 (by decide +kernel))
       (br 90
        (chk 5 3 2 2 6 9 0x01218da344863652d274e54547656ff03d8e3275e9211c51a0e2bd8eabc3e91aa5 (by decide +kernel))
        (br 94
         (chk 7 4 2 2 4 14 0x0b8d2d1b2562a58e4b92b9388b8d9a49793595a2a40a4220b518db0c1960a46d0a1941be3e9ba571b5192e26e6b45a6c28c38c151a08fd448b32a8c1a52f38c150212b32a8d32af1324bc4be4ea38a88aa5e7124e8dce60a1a42a9169b42a067d12e9389990a0a26cfaa506924e4e0faa31549746a6a1463898d1b0e28b57824a5e1c66a90a56af25c8546c4553598a2d362629aa6dfa26d4a95 (by decide +kernel))
         (chk 5 3 1 1 4 8 0x02947b63abc46c6f3f55215e4bcad1b26d4ac3206b7 (by decide +kernel))
        )
       )
      )
     )
    )
   )
  )
    · exact
(br 91
   (br 101
    (chk 8 3 3 3 5 18 0x094d0d5313191898c8e72ff41c08512506458bf4090e39a5d6a5c93104f25c572c8ce3a921263234fdfe1650e23b2f47a2c27269235258ead53a23a21eb5a19dc8f5888504723c658ea7e3a90e48a741ff1d486864790e91a2c8e897c7521a191e6d121a191e814c8911326491b311228f53c0c4ed438ea46838458ee8286d43a342be0a8110f388469c63a9d2c56a27e7123cb690391a2c2c63a9195523d2341c4395e97c2d6a772053210246962479324588b43c0d4f0d04e93248c3e4623aa712958a644154e588914c9169d8188ea648b50dee1624ea6616b3 (by decide +kernel))
    (br 93
     (chk 5 4 2 1 4 9 0x042cb531c0cea5234994fe3e83c0c0a52c60f214589986a4a9b (by decide +kernel))
     (br 133
      (br 90
       (chk 5 3 2 1 4 9 0x10f47c3893a43c7440a1a43ce52f4044a4d240502a310681a2ea1 (by decide +kernel))
       (chk 8 4 3 2 5 18 0x1414bd3922e8f10143532479721a49119448a734922eb92ba8ba5e7fa76714eafc15f2f244c78f837847c15171f5c8458831c5324794217c994ec0c93a070d5faac1328fc0c856689140a1a069819c491434814e9072049950912a30de4584762e45ac54653d1f20241cfc674b4a3022a0cb9526722e483106828da43cfc32bde3a10e9dc74fd2775d87a028b24e988911b444cd63a28d2780c5d4a4fd29204414f71fe3a80a954223a9190e3686548bdc20c6f81a5a9a902a34043dc2e9fa454350623a868e6f72f8bf28e02854c8f74b48ba9e8b10a2028b48a8d9a4747e905466725c9392e63a8b08581a7e7ec5c8c9192c516938df0f15b8ea7287a653ab30348973f3dd5d43c3f4ca91324cba1f01458808be854c8519167baba994761a1133711ab940491324cd0692048952d758e9b (by decide +kernel))
      )
      (chk 9 3 3 3 5 19 0x03f54e7bc5c10e4dd0e1e2c426ece8b82a3214d28ec64ed6c12245264e6ab49d4322e2e43c49e972d3dc20dee123493f61e8b21e9d83acd0d05d4588b04892647a427128e2e94b353222c45a8c23b4345a1a5181a6868b2050d41a656a07120676931329aa0a0d2770852ca42488e627647d751f9c93b979c43990e4d677258ea2d3a47d0d1644ca0c8f11d47a456208f4651f45b3423f174a59a990d24c8772041d481414b28fa2c6f38a75560b52dafc7b23446c1c990ce4ea8c294a38f88fc94de4caad420834285b0979fa5934962139a1ad65982a1abf09d9a4918e8ea8f41d3a07358a729790f1f0b6419fa83a3d4a8b0ee5f820e3a8529466a3516ab5c86691748d1f45a4442a8c4890ab111e3dd22418671465b9d8832442e905a69b487a2e58a3efd06d2590e9087321e4652c6d486771d4581b5171be3b053dd56a522e13b21e4b1d52a8423cb643cf614b25052a7305ada0f0f044c96c71d10a5f378591228ba1ea512587a7239c1439a46a384292c7e9661eb1069176727e9393f5722b69fa8777162730cf2327f3b92c75169d08319dee43a027e836bdd223dc41a3e37a2d462b252bf53d143286e292a1a50525b3c74690e620c5b9da1a45ac50a1622f9dc369032521a9a8be4d52143e4a652253a995980e69d489269f91e41acca308520a9d21d6619d467b0674294a4891a414a5204b12d42948f349022ba0c8299a97b24e604d5faa099eb6a5c7d0f4fc8f7f828c7148c7c32acd0d43a2c8299a2648b23439a9619e5e46c163e2449928481132939029d5faad4f03 (by decide +kernel))
     )
    )
   )
   (br 101
    (br 89
     (chk 9 5 3 2 5 17 0x04aa1a4349d9f84e89d2564b0387ac42933d52e0e13e7d28c33a07634fd2d5893b2750c7da9b1901e60e96c552343d274a84ac352d215ee0bb99cfc3ecad2725691a7e7ba4f0d07da7cba4a8bb9f9ee93cb49d465630b11909d53c3c90c9e0648c48d2babc3c0ba40a729d8ca56f749e17350fe4c53d49d4991a5610349c7ea5aa33eac417539969fa952d45a8fa2145d58a761624e7f41e4249c58bec9da569fa4e64c2cb58a94705b64b474ad3a5356a5d3f633291ee139536eea9aa2b529e4e10d5a94f27908a18f7959fd330b51f4f653c9e1e0a72d6c29cc9e461819294e63d6ab58951029d24c9f9994f91c9e0e151a4a57332744b53994bdc43666a0a9a535515ac9c7ba464ae4f0f85c144d43fa862a9f5625c8a728d6a2865d4e51948c3ec9d2512792cd49abf53a1269c858e164b2713a58c65357b85190a48a6ab12e451ad42e90a2c4a34e6469aa76171d0b127606578b111292a02f78ea52037ad47d5d95e872769595f0715f518e72710d4b47d648c94d63a41bdc7b92a93c3e1699 (by decide +kernel))
     (br 79
      (chk 8 4 2 2 5 20 0x02ecaf22d362e4a793cac519163f95e619725d8b92ecb128e5723136a8ca42345d828939465791699c153a4c8855892723653211294952a21b59468979c426b2198a1aa723c7d023d33358e838cd47d82afd3a12a4e93245a3c539330d04bbba9e24a47c151d4a64e4952753d292c71d7e9f56220a90a329190721d1693a4a9d1054bd8647a3573030bb28d6225696a1a952bc8ea5211541a4e40a0b4d4752d958bb28c6786ac4fa1f4af4687ea1a40ac49721aaf4ea6a2762faeca32bc9a8fa479129d0292b28ec350f40cfab14c9722af0f4fc4d50d57cdc57c1c4348f8290f0772ca5d1ab961c2c8393f4d6328a861972042d84fa4aac4b92761afd4844dd3f29e1b3528e53c6646266b13249f96730e6f3543e16fb (by decide +kernel))
      (br 134
       (br 142
        (br 133
         (chk 5 2 3 1 3 9 0x1354e54d50c99a9a9c83ea6c992bc2bd325aa767e59caf2649b275332c66e77 (by decide +kernel))
         (chk 6 3 2 1 4 12 0x02a2b51325896b330b1a89363265e9ca2c428de1ac87468b532556588a1a469ca2c7d2ac8c91a48cb258ad53a0e258d0c98cd447c9d3226b2f5189d324b12654f03 (by decide +kernel))
        )
        (chk 8 4 3 3 5 16 0x014e43946579362acaf0fb4a936bb43c19c292567aa77e947a18bb4ed2b8c94d14f4793ac4879f68192e5789325c992acaf9383ed5e4992e51a34ab7e8b0a64b12ae862c4af4db245c92b618951374f55ebb275f73507d215624cab229a4dd864e93618681d64ee4aa66b118657cd6561724ca4e40cd67213f4cd2ab12d4a309ba6ab14aa6576176950994aa8cab0814cabc9ca922769c8e657a36b2bead5930b0a1937337ba5e0b52bcb1a1a6af79585a93661d0c12f38d76864d93999a6a6194f2b87858bdc7d064c0ec29c89d87aa2b5192a793855e1f3551c9ea6aa2c9e462432b4b45a946234c328e575f544959695454d4e66727838bb172519624e9675a8589dd872b1624e9515ac9e1705 (by decide +kernel))
       )
       (chk 9 5 3 2 5 17 0x050c16b432648f276da3e87d59d31919394d53193c2c5a9414e4b2272b5214bb2c4fa12f9ed0535276630f0fb2526294c642beae156992d59294c542d4c93889b28cc94a4247254dac491abcb24a66307059cef0b9882caacbb22e0a2aeab9a94e29d622d4b10b54b9562c4b54ad4f050b52e4ab9c932989629ac2e4e29a4c8999ec049d2c48594e939272ee7b054d4192a6d9e167e8b593cc64616261bf52741535064d252b4cc99589561632b6189d535395a84ca55770b9493550c04ad061eb1326469abf44e9562754e4bc9e4a17e9291a9d27e95a4629a8d27616b112b469554e8f72c4952aa835a977298c8a323425cb2266ba5389912f3f3dc5fa5e47886465ee53d74da28e11e7b4b9474329d16b50ee6185f9b54e45946043ae92c8322c595aa74a3a46458468b292ad423d1ac30fd235fe9a8ff43a468b4e88f1ee8d224b524556b913a4c83f52548d169d28cb222d4329c999aac63b032be42a46a188191f2b4ecfb9c8939031bd1a4da253249d19232fb50c83a56255364ee322564eff1652755d87cbd62232fb23220cbb81887a0642ac6c215e469329d9cbfe6a05ca2d032c4bba19072ee668d25616b2730d3555458a2cb2038d74b3031024690e49a468b30e8617da1a4eb529c9a8ba8b3fd1e9d05d4e92b4a84dd9e0e48dff2d8290541cc32bcb51fe8a9432fcb181a0e830c3828166ce8d50edb2b05a956838192a58cf409bd0df7752651a2068d5aaec83cb65212750d6aab28ca714e9a9869d0da419769909d5594e4cac42c66a16a5890f47a1a2e3b21 (by decide +kernel))
      )
     )
    )
    (br 126
     (br 92
      (br 142
       (br 89
        (chk 4 1 3 3 3 4 0x008f81a1c3c9220250ab1 (by decide +kernel))
        (chk 6 3 2 3 5 11 0x0c331c5d956468ab1562acce22d1ea51168d2763e06b4288747956a50da8f8559b51e8d012b1538b104cdfe6923d1649a757f03047a668b30e066391f047b3a42c7e6ab14de2e2749f2064fac57f0b (by decide +kernel))
       )
       (chk 8 5 2 3 5 21 0x004fd45618ba1efb07119c33a44ff1ed1645cdf1f05663e6d81a1a87857c5d0d43df6a7066a5e41c5c4fcce3e19a8b2548b98eaf11797a7df66185c5f7173fd4e4526a11f35464912e88317653906c7045c2cfb5da1e91c341166a2ca3303116914682cd038fa1a47e1e43c7727c9114cd53d4649a8d3254e9151765584193e7b2edf648a661846f22c5d916488de47e1e7b85845c0c99c2dfe40e47354a801052a4b9563cd0d3787c5c55c9d0640cce47e473509ac3e473d10f91a5e4ac5441a47250b33ee6a9142ac4a387311781a748b4f855e6a4392b0b8090722e09f7da671722f3526739456b295055cd60643df62073591cbc8b8accd51981ac4ff33859d3447c7d99e1e08fd0d373ee1eb141853e5f1722f0b80cd4a4c542c62e80c950aa5 (by decide +kernel))
      )
      (br 95
       (chk 8 4 2 2 5 18 0x00795592e05d5194f171f5163b83ed4e4d9f5354f90724f0b45c85092916922a9367d59b2449829eb292a5298b3556419765188b838c5d56cd45824b035d9467d4f814b261a0ce6d1953510d149f5669908b1b42c9a455a7e3a18538aac9301dd1f818834faaca338cd5328693520d0d59a7442cfb29c991fe2e20c4ca9d25819374bca78687fa0c20e066710b495275984199c8f496064fcd441a6f0d4e929045c9a731838ba1645b0cd49f1338ba3e97a4e87a070d42ac45a5394c49f9a84b42ccd5f65d1bc5866a37c0c1175dcb50fac82fc5d3712e3fc9e6a4be2a37c2caca6a2450f466064dbfd622073102ec91858917d9762e7f8999666a2742acce9122c3fcce45aed1981ac65295 (by decide +kernel))
       (br 83
        (chk 8 4 2 2 5 17 0x045cc312328e2eff11721e4aac51d5998610a8e94660c58d3f4cc8c6f0be932dacc80b0e9611a3ea3a4fa1a4aac4f62cc9792a4f9067b4e88710ea51ec4ea04596ba4285c50b619a8834091a43e321f45198e1a4aa3ab1458274ce4cc5d1d1634762e8f025267b19169143c9f235628e9924bc952348f5293b1f55c0c09f59864e45631f466064fd376393d9a8c309f5995e4c91a954bc48b340a5a39cc8d2bd064a8429cd224fac46694a579032be5e46962c98b8a522c27e06c32bc5988d24c892cc8b45d5ec92f24292e57ac646fb (by decide +kernel))
        (chk 9 4 3 3 5 20 0x01065891659d2f7da6661c2c0894cc8d5d6486493e4e92a4cc2d6223e93c2d561929f28c951324aac57615b5893b2361c345292a254a50958faae1620f0b3ed86c7022c9fb1c0c9cc2c28d3f918a327d1f8ba16c90fb27cce47a16524fb42cbb356689d95626e7ecd21ca3428506468ba16519348921a8ba52859f5322af5b41c7d081d0e6a94a1417c8340e524063e2031f20d33878106830191848c0ca1a0e8521639a3e968712d4ce46a4845a73232e2174912b93f1747d27819170992262e40a4e830206cf27a094b50e2f0185a8d4a05d94964478ba7926a16507496528ca4409f9190b1ca0d464d840ca64a7d10d14a6420c9f86a829488b98e33ab7619a8a3929028515d5454141a5296a4a408820ba839aa956210b0c9148f9f622617350878783f90cc748c7da2f354a4f23ec8b4a4de14c6f22d561f442d07a0839a470b879e42ad398590b80a049fac8a0c8c6f0ca3c9020f30137a470b0f23e8c2328df035190120c1e8c29127d1ea509c9065219d011ac8b3093e4497408f1747d7622e1e1146d17602990919ce1e19cfb48817e1f1745833c0c33c3c2447317cba52885c5cfb43e6abb176c709ec3cce63a1441cce4f93b87a4e7f0913391e4c8ae63a0e25a2d062ae8599c56e2e7b41cdeb14a848e7b410fb0a637c2e6a9521683a8c22d231f6069390383935506aa1f53e49c9aa3292c5c2173556d2533c8e1eb11355884119546a52b2a0a7285a5298a6a4362e4d512994e84196d87a940f3432068f529031031f54a794cd2c9a91720c80cd422c22a6b172e92293c0d4aa31469d029465253e891a74b20792ca766a42ac63ab3 (by decide +kernel))
       )
      )
     )
     (br 146
      (chk 9 5 3 3 5 20 0x02433345c09952c7414b1da5a83351470da40d364e4753620d4652ca39ac152995acc5a85993f0528717465472311d2757e2754e958b92fc37aaca730d2b47880a3ac30cd8b898a763abf3252b056d2239a2cab21d7e63c7c2659abb08f8ba3a28e0a2533909ac5d32bb2532f324499565d9465ac757f431394ad1d828d2b93889d94f4ed164e94f50c7b7b90eb31358e97664afc908a322e8ea849d0a0aecc92449d8b836c767e7bd0d7e990c712b1b6baa54ec9798e7bcd63a50ca6cd42a35d529412c5695466b1d093a1aee2e8f3f85aaacb3ceca510253cb34fa65014e42662ec94ac146931326dc288f28c5193aa8d6d3b163b4851e0ea32b9ac764e2c5291665f94e9ac742e9ee9393aa517609f9fcae5224ca54ec3dd2b52963358ea3e330317e9587fa18bf4764e5992309ad5d4391acdef0f14ba682953a166f7a6cad2f2ee329ea3e29773135b9ced8318ec350c12aa50c34eac4cd9ad8c1777baccc350d5158e9aa084a5635897261d2e6b2b07f58aec9aa86c98b84a99240c5c588e2a14845093a156bf05dafcaf29e2ecd21e1771766a54e33521e9b4cbec51e2e9791781864a5297abe562954903ed44cda693aaf94d2754b2b18e5da42254932952d146639865dd7e570514658a8a968bb5352995c8d3612a3faa7412d34d52e4f07 (by decide +kernel))
      (br 131
       (br 129
        (chk 6 3 2 2 4 12 0x02fd5128f210a393b17106489766493d5354271a18bb4ec8730d1a47d4f29176588b15cc8c24eb69d8589455347f599733b91a5727 (by decide +kernel))
        (br 147
         (br 89
          (chk 6 3 3 1 4 10 0x04c480c854d4b427ca3998de4ca6c28294a6e9296cec163554e45ab261a5352d27539a4949808f72c5554cc2c5aa8299a9a12d9cd04516a65ae9aa0ad47d1534ce72a0a9642a9e0b2b (by decide +kernel))
          (chk 5 3 1 1 5 8 0x020e82999469b0b5409335f853563332e4af4dc34c7 (by decide +kernel))
         )
         (br 133
          (br 134
           (br 100
            (chk 6 1 2 1 4 10 0x0525394aa8c4aac420d3e4484ce772d525393dd2a0fa954cacc4e65697a46246bb0fe97abcb34c9614e6669b (by decide +kernel))
            (chk 7 4 2 3 4 12 0x058c26ec691d3422e619765a99c144bd1f4b563550b325a57bec63b0eb20d0a84b92ceb34582cac508a15889bcb42568b2b12d12e7620cfb958c328d579bac6b22c49f2564638aec5f8b52fcb32ec835089d8508f68b22e91a7cb334257a568a12aa14be2b5958a6413713ac3aec14b9aca3f39 (by decide +kernel))
           )
           (chk 8 3 3 2 5 15 0x04c4a6ca4514fa96a664590b232753904dd76825768a9489c8994d97251a5aaf09b1b905294ce283233ec8357a56c62cc1454cd65054a52a12a992d4a559aec12b2d454b5ae93e61a8eae4c428d665bd5e5ccb4132b14d9465044aa6d67297b84b52b59136a292a19b4512a9b30d672999caca787dd64a52e4c3afc8aa5e4be5a5cabec62cc419624aca693a96a0d0159a8c95a822769495e9541aeeae05189547d4963567592957628c225464cacd932da592b164a3146bf14ab9186b30b1254bf0bfb1d64ba2654aa5aec23e7613b335469559b26671709f6494a27d156195e0bb0527229a8d28c9594abc8095e5d92aa550830ca39597737255621627d294668fa58ac240864cb464cad0547d292e90a9ca542966296a73015982ec1bd1a8f2962f2d0b195a5f154e572c7 (by decide +kernel))
          )
          (chk 9 4 3 2 5 16 0x026e572d12b150b16397e2be3f294bc948a157c9b14326ca541a2b292864dc1656bb18e1372b4a63e4fa8c0a54dca58e0c7b193b5f50e1ec308d2950627586267415d895a724f932fb19abb296524cc87a66c32560a126991462b697a352d63b0c4ad8e49861a34bb24cf72765297beebe3ed2b0934694abb0c3468c3528991c5769b2fc45a6643caf0d297cccbf61c1687210a6a366648425ac7af93a1728ba195f2b61c3452d622e686173435792652c529260f72d5cd8c9494a4994b506574326f3b5d8a114a1fe8352c8b4dc7150d424ca366628650e5658a85464dc7110a45a0d05404959457da9c97ae4578715da568090d4848b274715c97f4361c5c43cb52e4b14aca34f89cd5cb943c4f96294a54264c35084a65a9928d37215d8a38685c962f71412c53238aec578b155e566649ec3caf61946129468b12528b4da64715dc842e58628a90a5a995d9470d172a5c5e87230c92963da772b8ba1e21e7b4ec7ba969d85295c811a60242c8e861163790fafcac22c6f95b0c214c9a09012c50d4c9860bb4a9ee9928ebf230a5a69224293a0f69992523214994aca536b3 (by decide +kernel))
         )
        )
       )
       (chk 9 4 3 3 5 20 0x03ec8f85a7c4fabc15e2aa556281aac2bd374fe168b886a4294a050330687a5681a7df64053747b0c49d6a93286948489c44ea3b3581826f0f405871743422e714598733055c5e624aa03038584a93b0393afc07b81a1ac33349512aaf065c958e4ce80c0d8657a366a17e4eaae4ea712387a1a0c927d5e99c35f619b2315e58986246af30cbf2c5339aa7c43a6e7ba4e99c36169b09f82817657c151d86a533731c1415794a64b1d4918699c366e9b09bc761abf85853d7f354ac1fd070d4849ac651d5985561a479364dd7e2d47d4f896abf2b2b73529ebf405495989bd058f0b9395718c25d274a9372b24e9f14f2d54160eb29397eb322d4b08b5796650b1e3e26c12b45d7533505eeb3acc56427d3335aba6f1f9184ad765aa54c712d5da6c2ee66bf7f83eaec9d3dc8b30c53cc94a61613b272873590a320cf978f91f8e81fd3b211f50d29f1d46516bf02ba7d22cba40a842646920506a52d4285ee93a747b93a5a91e160a53ebdcfeb3818a8848a04992351d4e8c923517035385ac15292648d2c42fc0c5a9628f24e5244595b4cd3f634040fe951c53166b262e25ca4c9d378682659a2647d4a922670b593a6a4ca2e8ea742868e8dce209c7512ac9274fe8b81afc58bdc15e8b4ccc303e8ea46a2d5ec7095a359a952fe169b046d2d2b11a42a2c952766a93a9e5ea3 (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 101
   (chk 9 4 2 3 5 17 0x00fe8340415f11a3a0295cec2be8e95a03450fa4ecc430d072703ea06691d50687ae42c4fa162834ad2a9889b2a44c65649676b514d1c5352656a464b37dc2c9d93908b58a0d2a0a397b254708359c9c45cec955ac455e4d44296d9ace40ab354941c493408fa4cad50711054eab3b4c636f92358625441a72232459368303fced3326d279c93d2a106279d56b112352b5cc3414d4c50a88ae45ba6d390651ecea95d751627e85554b146446d7e9ed649b0ea8c936934e4306752c6369ccd458aab1161838cfc8f1f5325a54726a5cafc771115593524cee9b26b2b92851d532b4ec93a629a953324aba791e5b9219da572f11e30c87284b781a424cc6ca5a36b3088b0c872bd2f279262c49921438a6e870e24cabcca15299a4e4e9a421e66938d24795e990af4ecf68d9e93524c99133111ec2a4ea93ae57e2c6a9544a3ced272a293abd3595c34436560bf23e1a7cccd1b40c34cad522649fa56a907d58c0e4e206a7a7aa14041fd328921d2b2be6a22d4f2bd6f251554e94647a025096246898b0caaa56b92848f548a12a4b1163118688f2bc8710e579a567195ac74908a49730b4ce8a09395ae53d93859a1eaac84f9236a96188d4cca3ad495850a6b2b50d6aaf0fa54851eef694e4615c98750cb95ac9c2c4b92a44d8fa9d9989d22c8d21693a7a8f21c3894218d374bcfaaf5ac741ec598f645a7672879534f4acd35394be3ac3868959524d96eb92861034ed05359c841ace8e29a0abb1a4d7257daca096257d1c5b55f3595c9c24d4151d525baa24ac97913034ec764a10628485435728b0b92bd16938b5d0d86478faa90c32be42242a0ae48691aaf9592b525218d890a6a40c9e4a48411eb95495f2b8ead60305 (by decide +kernel))
   (br 125
    (chk 8 5 2 3 5 15 0x0132989110934ca2294888872714fc956a2928dc34714057ac322242d320919ac9486a4b1142d56cd19a26ac3254cd8682b2af26e570d465234a60e4652317a13eb52761ac31368d8d291a82325334dc8326e1a2d44aa73458cb34a58882549b2fc91225022254a58cd427d6a4893652895296524cd148693622f3526d2952cc64ab319a918b54b6b243433b353d26c0e296b34af2462f1b13211e4c962cd19aaf2462f259a822f3592a028cb354a514994ee52a108cd1d3945d2f8895945c4fe424dd2f51499a0e8e2368ba5e4da148f9c89d254b54fc461a09f2a49b24cb35e91926d9b11216a5968cd2144d92aa283fa14a923c9f5a88cd1d0f26d9b112964ab9 (by decide +kernel))
    (br 92
     (br 131
      (chk 7 3 2 2 5 14 0x03e96a5d2c49f242a524cb714a16e93c152d998cd92a822956b230e222d365487d4954b5664e2bc9f504b191cad11048ab71b22d39829239289f5a8598bd4853654a4f054ec889069dc350ac324a26697a770d4962252c0c11ebd505364cc8f50506529052d48f2953e12382d252220c86a6c49e0b412d6570b (by decide +kernel))
      (chk 8 4 2 3 5 16 0x040d1d11b81af488ad427cb182a3a23a9381825a3c4bd334792742cb14757eab095a3d569310b45956c304ec949558855a4ccd2744ad2643c14bd05d3fac42252b8297a58c3d0ab30499be669291a30c55986932350a9b8d841956549162a49512aab85afc2ac938e89341acc3aa4a9b04ed7e8b27e0622d17494b55983942cb5559368f88c340d30520a2a5274dc1ba2e45cae3aa52f5665f91a247254d9174742832704f8fb2b45e4f1b8287f26d572ac9592b55a6f1b8e97ab34bc1172b156b324c8d095aa47352a33258ec0d1f0117a11d52acc8d2f41254497ab38e99a46c0e0211d999068b2ac13a5eafd170316242d3a5eace1ab7 (by decide +kernel))
     )
     (br 128
      (chk 8 4 2 2 5 15 0x10d33486845d04ff265175ea8cb51358e92566c0c4963a4093b0e24dc6d7a24a8ead5322860ec316a0b75364aa566935294c35e84dc6d252dd2d21a14b23d134356e2e08526e7da0c6d392729ac5c31e3dd2e8216b61a3a6b2595c9c8396b450e252b0e0a20e852dc9ca7a619465bc15351872d16f2512d2959b319182ad1e51a9449d4d5442ae8ea928ca0cd54b2b13626aa526d472316a1226323c64ad49912ba8a6ebd939522a5274dc1f5256ae4ea8cad4a17a90a95234dc6c2b74191a2e1124da964a136a58dade3ab3 (by decide +kernel))
      (br 131
       (chk 8 4 2 2 5 16 0x0086899c357a9b85a4a5ac9c4dd2b9992a41b3454ab245832a4a694444450a419338786a3210f4586b4faa494c647142d6a4359a1164e8854d9324987d26c994fc34715eb0c1c6aa0b794a228b6684ed3ec386c0c8c8952664e5298624729091a6cb794cf44d96e4c61691cb44dc9594a4719029745a3c0e331166861ad40c79ca0438d259a19b4949d6a52a844d8c63893d9394a958284f84fa1586579315ac6c27d9a1c4a9619064ac1425502274952d499419452044cd65314f84ab349964c2c4de4ea3ab214351ca9829335d57cac4aa0a6195f87a6c2729522c9d8588326e9f6192757937118696b0a6a1b278284fc156a94a8e26ea4d7d4716f296694b1b20b4b2530314940d9a2666323066a6e8a15e48c14b53354b05982d04a593cae4ab3 (by decide +kernel))
       (chk 9 4 3 3 5 21 0x0a2851bfd2a53cb145cb51468db0e6abd09f14346d2a5a9ee222256ecd2224494212651c0c51a2e61c2c99a6c1d6227d5e866c0c81a169bc456a95c745195d0fb114a4a12559b2523626e99a789ba1e9ac6d255a812a995a89920d6f0313521681c4488c952aab1924fa3a12a7b474b527e160b105b42a1f174d4ce9d2acb50f94d6560e2349168f64a1e952320c6854452a23d129f8d84f93a47c14b109d349631d4464a038a2d354ce3a87a74b15bacc2663a08b82a3b0313e938d84590e4153e5d2164fa0566a16692b53c47656a317a408a323c831ed438891d27e3620d6f0b07d216225b9322765646e1e11d66a631b237252653eb34d8a189d106959c94f45e3626b2b26d4392a8c8d92a5aa4a995787b050926852663656ca7c6e4a0714e88953e3685264bd9c84cd7e86671363e9120ee711f49b17c4f47d5ecdc898d9375ac9b4ca7c0f53126c994dd1d8dc3c1267b22c991330b88a0c1f57a5088ba727507f9bc749b27c1bc771fc6e0de49c14812c49b2f91d26a145ac7f1de6ea1a663629f332674723a4fced431464c8514fa9da14992253ea1cde2211655aa47f24c9b27c811439da36b59369927655936a1c44458ca4fa8c4ed3350d0f5a9ee4a09d85a764993e559364cd434c8f71141afd870d (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 125
   (chk 8 3 3 2 5 18 0x011e11626e37314ca22950955165625483afe3646e5e02aab39dcace29500bab34acaeb34509559c44cb12b1b1272f5790f44429eb25fc6c17e559aa75870d12b07f4d57e1435958c6c9588d8d89397abe1ab514e5796a46caf5091b86c5402a31146e6a71aba2e955584aa656a0813262e95099a561b0b0ca193314350a434851ed2a9b042c1c879ed3643d2b51e6a15e5dcb52b25b3386c444a90a04391e958fd5d470e3379ac6d6610d34886af52643a14908bd86864c4485a2a544788f0a8cf52b110af4aa64e33512a1923da560e4c897c3c9120c9342a6c46d074aa354ecd0c32bc57c9b2633557a561a176a926f3526b1b2bd6b25 (by decide +kernel))
   (chk 9 4 3 3 6 19 0x059b3461a3f0528a8d83aa2c3aa64a70ea42e8a7d6693a5a84eb343350a42e8a7d2d56731042dff2949c2befa5d54594acdfa46d0b49c49d7a4cd9ab396a0a2166f13959850636a32724cacd7b2d2065d8bb40e82272879bc2f5369317566fd98866a2c26d2710f93c1454e66cd59cac26688acd9b039ea5413d4eb0c539872782a841871b25a54e5613f1b09163e9a536a6a5cad394eace4e2372712638b0c9ca744e64e57a5413148992a3c6d3abf7e89f2cc28d1b49d7ea90829eed6af5ac94495365c45aa4a24aa395c9c28c9f4d9fa54a8f1b61895b3576136cd1921534ab250f2ee6229213e9b3e9120ce9d38c144fa148ba5a9c90f378aaaca4dd0d27648c9a3a54b56681be9e95494b557c6c4f925578836387ea4e8327e6616b3b8792713333c3c508e29f51e36c316a8ba4a08792d2a3fd0c5aa672766892c6c7122c93abd860e2a2cdcb5a544ac95372b5995908b45d76639371764fc5ca7cae660f66f2ac0e651c1d174a936c92ec22eab4aa7c4d93f378db342ae2e1431b4f90644656c32361be3e61e2e4d506254649124da8c999b8a7d5e56af1919b90726d2aa494244866cd49bab7050a366ab2b59c9330f251b34a7abc5195eb5649072bc5aa8e572729e95a4e1272d5174a9067b106b71272dd06991064ca2e2dc9b8d89f4ac4aa36b52571793a8d9a52495c444e5fa3fc9c478a499d3f1b13a8d8bea361afe170d020640d4e957fcf44cd2b317e88aabc10f0398c756a23f3d10a1d4932352b3112a90987052d60e20e950aad456a4a816297c1e7698a7eb585abc4ac2bd3715f3f958398dc2d0f5ab0d1d86858b0c7e90d041ac676fd57a541d65657ad411f2fd6e3fa247d30d6a4ac0e4acb (by decide +kernel))
  )
    · exact
(br 82
   (chk 9 4 2 3 5 21 0x01ad867d4648c916cd08a9522480911031404812ba1689669494c49da369893f4f2524fa8285a721bd3920c79216913366292c1c9493f1911741d3346d0fa0a22894aacc18e5e966659188acd431cb34d6629fd644e49facc5d111a52a4445ec7d2514981a7e99a3687a6292cd65eb90fd598678d9194a48d8184ac9f40c818fe751a6228da72b9404899083f4bd8d92e8191695ae65e29c468fa26b61465fab95881f45d8ddd40834faa93f111164892ebd0fe4e5355c90b9888bd3e022cd2f8cbf52a26a44c6c8c9131712b112322553988acd9a2e545162b512acd13e649152564222c691b4950959aa3234acd9a064b1d0359ced63170fd27563290fd5c9372f92a3c8d8b102a5fb314950e58accfa13697c444593628a415e8fa4ae0e2470145d354acb18dc5421c5d2c52fa69524ec9487a024950e16681a4a835889b2f65efd5c8fd090d050b1a566cd44a140c39790f0132a0e4488babcab4a83cb1d3646d2d2024c525439f442d2143a249688b2430b1cd354057a4ec8352c87a7331137017ea55669923263a062449f4648d1fc9b30e3607d1fe9b1507f2cc9b8ac6d0a4d49512166a2b0726b2f4053215e43d34b10814c52366858c5d0f46cff3525258a4297a6a9b19a94c664aa1 (by decide +kernel))
   (br 127
    (br 101
     (chk 5 2 1 1 3 9 0x00bb4467e57821c9546a2258cd5161354c89558a233d0994a9728d1f552b5 (by decide +kernel))
     (chk 7 4 2 2 4 13 0x04867a5c92a8c84aa428d11e554176994acf64335466361c47f12a18e952d52b2c53553c646152a0ea8b24c959aae622cd1425ca2e0fab988880a2ca12e5352daa6c5e37150e6162954650145845a1d364992e4b496992950e31910a90823d17018a8932a49b22e5a24c639a830d26399168f8cc6c23e331153845c54499164dc444d9162553522c9b8da3c22e8e5791b2a49b96c1d72bd (by decide +kernel))
    )
    (br 102
     (br 136
      (br 140
       (br 83
        (chk 2 2 2 0 4 2 0x04e4bd (by decide +kernel))
        (chk 6 3 1 1 5 11 0x03d926b92cc4e8b127441a7e819ed7259d3c172973ead44fe7296a065a85c8e25e96a7b9a8694be7a4f485a4697a7b7505c9d4b53dcd69e95058cd495a3c945597a1567b1d5392ed2a5793745 (by decide +kernel))
       )
       (chk 8 3 3 3 5 15 0x02d5264d53a4dacc9c841a15fa9588513d4ae86715166a51536a70fd42d564b97626ac925657a0463a6e695990726b2b5384cc2d1b4bc4ad4e59a367b4d8a71fcaf2cc2f65e428648e6a74c9022752d17b2b14f2f46cf69b3f4478e28d94f21f773d926a0a5f359ea5451d39b29220bd4fd0648a14752be8a42e5603aa2e870d42d6a256878a7a5645d0d068511650d069d2363188a9114745c915593a7517e9da56939a8bd1d47f0eb3510bba82f4f7715466aaecacb28fd13a2ccf70b5edb52a10d1ecc73acd4655145ea144d61e96a5612e7b8687f3aa5536b91922c4c72bc1ed2130e9a214b9b29c495a1864afcb94ac4a88b92a9922ce2256715992b5cd8e6a106b14bc9916657962c914d91a443e932bb12a599723ec3d3725 (by decide +kernel))
      )
      (chk 8 4 3 3 5 18 0x0080cf51aa72cc92a1a9b09b5e9561925ea375330d4159880af44063e86b254e1f562fd09b2be87598954348691b53d0c2eb5998bf45169b194b57a1fca158c1c2cb256389b25e8dcd61a236064a903095cd4e2325370d10d41c9b63c9433a554e99029cbb5ea723f963438689911b479328d9694f2fd652b6a7c34273734ae1a5c97e0d62cd0a1ecc338c345895eb9b189599271486631b9a8489761dc958854253d0d412544c95e3fb24b11565f9929888927461922103618f6a12ccab246c68147887976c3176ab9872f1ec5fa452b1427f4c93b58cd64a28abd4e54105ea9cb32acbf4a84aacc5f91264a9cb986cd45390250593251355cac5fa12b929fb4d4d633170956490a5893a48c9b2468a96826a9586a62b3057cd57a55ae421572b17e942254bd0ab4ac349a93968c852c61a83a85330b (by decide +kernel))
     )
     (br 90
      (chk 8 4 3 3 5 15 0x15146c65a564d6060d6995da1e21e362ec50c5d234d5630d4a49fa0e5641264c9fd7f172332923637152da4d51b1319a8fe54c5d320da7108f4f68a9aa065258c948d8875997e13f454d64a041a067e9297a5493f3b24a9aa97458c90d44c444a542539264692a48d3d2c4a1234932552f868b327e97a6e2c64ee7ec9256470d6584090191c34954a485acc28685885cbd3d9a9633f868ba94a85320cb45e867f4644347f32caa32c9598cd4b19284188b388fa4ac3424377859258ca6ab317a9a9398c92aa788abc8a8a8a2b318d8ba0fa872552513b566ee21c954193f0d12520e43c3434a4d52478454fa86aa53e57921022e8b47afe6b0d4e9d44d543ae89f4ae9a29b5da297622b9 (by decide +kernel))
      (br 94
       (chk 9 4 3 3 5 17 0x04ad642ed2afd031a2e2a176874666a9ec6c25d7e83c2c83a5a9a84fa55fa11696c1c4fbf567232524a54f2f11b94a5a91a1697825e562564ea9c9791c0c50ca2cdd474fe228bb1cbb0a797c3c8793e4ad0f538a74457e4dc6e1a09f38a449b0ea9d25c3293548acc9a838a7d234ae8aa78c85f897a8a5b352629193197a7696bf51b80b0c4d90d1f50b0ca8a9367b88825b31a5c2c418e291c660e20299244aaa024668a4352355480ced31aca55fa0fd91c0425f358b9fa25efd46e473144441d111ed3545c136991ed932f8692b8cd14a1895c1d2f21e45e5f354c897a83017e907a2a229553abc17f1f4cc98c3d2f9a82feb2a889580963a4ac209f2448d2bec76158cd441926293354a8cb2d464151a7cd6032f8b90127c9111a4fa32952c422e9e4da332f9189fd554d2142555b9fc84fd4cc589035fa668c899a8e5b4752553f19a589f4dd619089f2430b544599071f4ac5fa7f3311f465624ad7f47a7cd49fa8e9ba561943d9d49126e9e51c3ac2c1d58e4b8fb37aa88ca168322c7526c632aa4de152b2d0b161d474ae9e4b44de9f214aeab1505fa45525388b4a875103478f69127e819f49712e954f83e8ca7b48d5e2549719420eaa854dd1425a4fa073b20657d3eaa155a8c0ca3cccaf9a825eaa512be8b2f88886c44515fa90a5b232152b13e4883ca7d1627d2a10a954db1c0fdaccc442d14a2c461b0303ca2a7ed8d3e243459592a97abd0f8391507527eaa4a9368ad3d3510d25a549d495b2857d0ca98a82449f5f8ca468cf634c52b2566b171014292a7e9598aa5a9ac8e36b9 (by decide +kernel))
       (chk 9 5 3 3 5 21 0x04fa1654a4a9c92546d2f0f24394c7719692a36a94cabc65ae49f92343d962cb0749485a469ad3c9b5cac42a67628a9f93c4f916559665483f974759da3c83a2ea392663890cad664f88943833cac9f1152e16297419ec55a364b8d21fc8b5890e85083638834ba3642a6d73110798392522e46c913e539521a4991d48d4a891a221666a9fa32955889321e5e26a9f43c9ac94b1232589368d6183e8bf4d8b326a85a6c754aa64194856189565a36625750b52d1b45c27d124592d27cafa79372f0af2288b996651ed15a793e3c9124da54868da548972e8871ec8f2142a50d20d0e19c794f926454dc48a8e9b88faee7b12e48a7d0b4dd2fa289f20e6a5d4ac44839368c896c451711f88845d06459ee1b354541b62255e2e4da0e8aced2308a2ec652a92860cc30f695a7a0e8309dd3e7e8d8b35566a914950ab15cbf41659fa2f1153447d2f88a068ba47355c82455f35041d3d40a549957acc5489cc4606a4a2e2c5239aa4ab99d84a5529ab0c9b2e4b3256622c417c7126d0a41c4488a5f3512fb28459ec9b08322cf6389d422d629790e3aa1622468b148c17cba2a87b3a87e974751ec8b119aae4c90484e2cb348fa41942478bf2852f818832144aa5e5fa2d2524a9ca4297c0d3305fc0cbaaaaca918fd9287f3a88b1d50ab12357248c419971126449622b35789fa67114d8b10b988a2e91cfd3d247034ce6a879234fd2164cec9f8a24da7a1d50f1673526aaf4c83eb2c9b2fd924acc61a9d (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 101
   (chk 8 3 3 4 5 15 0x119405252824384ea44fa2a6022aa43a76331d20a9493f8e8444ca9d8c8a380b0c1c47528cc38e8a346894c95354ecc44953a232273352163a9d58845a744b93524f395253b25829351631d06545c151a88ae48ca46889351169a85d48e4b0502b115ca549e94ea7819158d3c24562a79ea544a953310bf2a44592ab1a7ae6064741d53a5892710f53ca52b038cbfc11aa9948a9255055ca62236030b13a139a7ae442b0e0a6489514e99ca42365258b0c4aae6070713a589575c92524ec92560e4c458ae44093958b0c958589526ac326661c0e230d (by decide +kernel))
   (br 95
    (chk 8 3 3 3 6 15 0x015959a5636bd0b3a4c14399294963628eada2c406b31b61c5c92837b3525948bd334c32e602254156672ee5e93ae44fb0e1a28abd2542554593c4449d2b298c8bd2ed19988910a992a74bd1722449914649d2c2e48729d16599271b1635caad0a46c29f3faacc52f0a325c99adcd57b018ec0c8d8bb0b15dae62e30c2f4b13a89491eb154d2b038cbfc292ff5ea2e45d722f43a81f53aa3998a34cc9c3289aa25321333509fb88699cc452acd14f45aaa1ed3e0f6b15dae44fa925c93f45c2f52f2741b0e1a08b1731742c74122cd26b3126e26c91aec7516bd13149e6a95041a6cca1929b4292a99012f4f8b851d8e4f355eb0e030b (by decide +kernel))
    (br 128
     (chk 8 5 2 3 5 15 0x083cbc21c8f4ad6422c97c5e3e23e22a34173a7cbe3e4792f2554b1730e173523614f4c63e45e0e8b81986bd08523cbb45a2e618ab22c4d51a5286b16e47a949f4589ac5c44c95571f81c744a89b2548b5758e27c496973b2771b30e2e2949f0a5cc60e66a7f4149c9ab0c107a093f3b528a0c959a465590aba0d9e4e61c5e06192852f4147352db4108151a651221c526828ba8cfaa509396749d1283814cf2735191f41528a29679aa2e0aa9b28b07a0a95325ea5616214bd0a9448faa510a528cdb98a528ccd44917494bd8cc0e3ab322e2943264acd17a29f2f9aae492a6ac328214a4ca6b4b14a4c9755ea6b6398935262bd10aa3a78a54d5864c53d2ae4f2301ccf74325f4f0bd9786497a46cfcf61e46547a2ca3a597314648d4b61d3e36235851c452c648955c7606a7 (by decide +kernel))
     (chk 9 5 4 3 5 15 0x02c493c444fab6c308fa7d4e156495675724a43d0aa75889f4657a27293acc2152e4f9274188555a9e22b90a9ac899cd410e8b45d2abd2259a4549558840af59226c4392b59266cd26661d540fab330cee448954da7c0f68bac52a114b146aed730b0a35286494b492bf031c64a0faa52a49d206b18c8495024e49f52a4f030ba4894a14e81264a53c94937c6d2a206950a5a0aa60fa5052aa5818a527ca2a73535ecc45292b1918627c66b0c989874112ab1276c9818c9a9c9412a4da7c4fb0d7a589930d9184ac645892b2510a8c8244fb29929492f44fa952acd12a2ae9f66892a8c94b3636af14a2673958b0e2e16391a66cd49cc3828a50834e54b3b14b2719a4c9152556264c345e83e8cf492b33952cc61619b490a54fc5c54c9f82939254338fe9f5e887a2c9e8de92c6c9b58c8c5280ff41ccd173922e9143d6221f4945c6390f45c8c9293d4fa1f1b82b0c91a4e578619752322ea54f8524b345986bd45d230b12a4688ba932524632858a0cc77fa5448c41d262e8d8284152591b1c3284aa4ab14150697c5d4abb14b23e4aa0e72928a592b5d1459c859a44a7b2ac44ee1a9888725672bd91c0d7307 (by decide +kernel))
    )
   )
  )
    · exact
(chk 9 4 3 3 6 19 0x020685af45aa171d2062068b07585a559a0ea5a92b0342c61a164aa8d7b1121e44a9e5a85e9d433447511229c516b581adc5e85c92abd96817b55a3b0ec39a8186a3a3af62b1b08ba4ec3958b52f6162f54e090a6e168b272bf22ea75b8179b1a86ab30cbd95a3d1f1165b92a42a6c20b4352d214592a61898d4d1f50c9692308f9957a4a96a8ba7c844552aa1c5c0fa69215718292a27b054756b2b51a9c2559a5a80eea6098d3d164cd4cd2858a9d3e3a47a8c98ab6c35e817b052d51d51c9e5624ecd13151af48aa562ebf8dc042560a5548f45d7a5556a236bd0bd82b34a56184c517172f41a60a668b5335864cc136a1a63535189b50d16c35e8415522856ea38bc6c5159a16a93a8c96c6c262a34accd7b0b0cd5193120aa149d861368b11e96905389054da8e372b082a548cad6428b811fa49ed114ac1552bb5f91514a14ea911e0e34323cd22b72b4e6668b49c5493693b1e0a11e8bc6cc78ab0c2a454a3e0a24228280a7a7b82aa56a52aed73070b9163194053f1f48c91f163199da472113a50cb74593154855c61cad4646e429faa602142b128c55cee2dc8745afc0ba46a4e37519629faa6331d5a829cb58085ca5b1b8fa349d02ecfab927aa195855caca128691ae63e4753d28a7d11d2e4720d53d1416195f2ba691b22c734285391f2b3482ed0f2ed34fa8d80aa493a928daaa5b53d24f55286560b55dc854308314ba0a8e0e2bd4e0b541abc2867aa393cac95c8e3e9505491a95a48b116a589165ba0d1d08d4aaee7a2a427487a396e8b5cc0e0acb (by decide +kernel))
    · exact
(br 131
   (chk 8 4 3 2 5 13 0x14d2343e9724aaa4b7192b50c314d92acd4acd2365d8a961af428c1676b53a142cd9240ad57a0a52be9530e62a7a7693af65a063a76b353592cd92c8c9092a09da0d2a30d7e5caf65b0b14d4788d8af9583590a7d1a07b50e7238a6c8d5e8aac6c2cd4e1c5872b25650d951f62e15f2b48ebb3908b45e36958bb5c861e4a2f4a548d869b246b759d8d9a02a69b7161c6c22e8f2a58657ae446b2cc7a78af15f4326c29aa95c93657aec564a526d724ad6696c2c57b2c14a58e430b14aa9958b3a1b0e8a059829586cdaa94f1b9caf4187599e8a7969599c84994a9f0b3b5ad496ce48da145ab2e8205296b41599875f54e4b2b2b29c8c34e55e2ccc3858c34e64665c864f05 (by decide +kernel))
   (chk 9 5 4 2 5 16 0x04688f12645a36995f8389128da65661168da6422c8f12f9aa4e998eafd8608d8ec6d72b50a70bf97c5d8646c2474f8da1c46c8de551626a8da658613e712153548afc50d0e488855bace3a05397ea92cd0b1d1521063da154eb75caf42974349d4e085146bd4354f230915394229c34a3ca117e4fa8cb3938b546c763648c25546c992817e3ad75225ac748d23a1168559a8c22d0a4899246d431ed7a47d1aa75bb3412bb190f2f8e821d1f1d8d88fa2d6e23ca949c2328f668cd8ec944651d8b91b9388da3244c7552a32465e917495218eadd6633421e6b1d1278ec6c8ea642431d335560ca7321d16b753a94435364145a92b5908790a2e81a94bd478334a58faac26a82af4329214d52f4157a2f61b4f45a6d6e22ecd26a8caf445e8a93c14334af8b8a4917454c66e2bd2b93ad42d5925e8c3283278284cc9d37968296864c4ef1749ca09732262f378ec6c11290b34aba7e8da4ea0c754a1329b20d7ab7598b326c48a8c1671747522b718645d1626e87a2d0a1368b5b93708b037429231b66a4f170754886540b0d461944be4e09f2acbd87354b4216371d4caf44bd9a45d2d4163624ec9262bd4ca549c97a4159a12712d465c987058d882a8d6e10d97cd5322b37d4dcb78ead57f0b025d86b94f90f215522e408936a64a14391f135618a750d0e1c4b91f51a5bcbd1610f47086a16b25f8999ec9cb78d88d112468a1a2d2e5082a9b45da2c774ca1e7f1d10e518995f92128d9249c9ca831b236b9093cae1aaf8282cd0e57cfcb195f2727f1b8ec2d6acb (by decide +kernel))
  )
    · exact
(br 101
   (br 130
    (br 97
     (chk 6 4 2 2 5 11 0x08ea2d1b09eae45ca847d4e64e8ea7422e8a4f55907b474754e91b392c247ae69f1423d9394cd67a695f9ea8b2b938598fa9d2349f04d4eaa29713aa722e1f0d (by decide +kernel))
     (br 92
      (chk 6 3 2 2 5 11 0x02154f9e89da09f42751b9390e4bad4234a94d4722a5359191d5ba2c95a6655559a19339e9472de7216b63a289d272888eab593c344fa3e1555853b112aa5aa8286cd53d4e64e8e94149d6f25 (by decide +kernel))
      (chk 5 3 2 2 3 7 0x022ca72853a4f4bf274a15ac3448d625b94249d6b25 (by decide +kernel))
     )
    )
    (chk 8 4 2 3 6 17 0x1314a51149c1fca9a7a4eb912f21c955a9629292524ab14d4b513f1f5459296b278881634d9fcac3e893ce5621475b2572f2b73f9aa7458a6a93893a4a43ac49394f354ec8c25e9f4e5354ec45870d07547d160ee50a2c7d99842afd234d5192854e2229caba8b5c821ccb4748ca3a462a52f216a8e1eea8510b554e51132a14f5951d2b978991c6229ccd586116b926461aaa4ccd4c90b99ac44595632dea22dd6749d5732672b115da1a62aaa9a95cbca39283a91a9726a51d1c196e628e565fc9c25f535489e9673593c94509163684ca6a5890a6511b4fd323e91a4d53a509173d13f4d47d3b91698942bf869110ee890baa11f42ec9e4a870b30773aa3d3a49d425583d93a694b82e8ee9d2850e21ca39d5164e44ea249ec352b46ae49a916274a728c8b285474388b28d5229c50add275f8a91428758c656b1d (by decide +kernel))
   )
   (br 131
    (chk 8 4 3 2 5 13 0x00fe5ba33294445b8e22563288acc8c9325b8958882547f93a325bca44a96f1159cf428a5dc8e42254b512a5d93e93d1622b925250962222bf5487d4654a5b844add1925295858c8d5543e3244529324b15bacd9a12a9d166a2b364e116939531117658d2b2548b12abb88b3573251274f99258a4a4ad8614e8549413dafdd50a5d68a4aaf4bb5c93b22c8caec544a7918712de4227e4e1c656277272de4ab30bba784e9d44ea14a91529545945928854952b5385ae67772722d2156ab906738952458b55c82a527b5a7c93cad7e5db0e230d (by decide +kernel))
    (br 134
     (chk 9 4 3 3 6 18 0x029e58db4a7053d3e364ca4ab520a859621c59229c718e89d071a3a2c1fe8e939f44fad43c8d24085d66a909ed929512a0d295a0cc938a9e220fe13e95cd5435964f054ec23d269ac74c9071a1a6a2543fa764f111233e942b19284ea668b10f4e962a723a409629dc9440a256ecd24e02dd5529a868b4ececbb9289fa62b5275062dc935385dcbc9f1a43394e45a8c24cab92c6c49d354ee4a8dc742552f3f94e2ac952b29aa6627ea32b938a2c9ca78cc4425449d2a99888ab8d91b2369520c9951c2c49434c750f4e96a02cc750a3ca2c895390b4cadd9abf0bd8294f8e85b17a53a0b4f4f8b10ab93c16562753f22c2a42b53832c64a9a39394ac42aae4e670992d4e23ea7e2215611b4e99d1e2ac9f889052c4a12663b2792a1e03496255c9d1e5189d8a395c9e3a4741268f28e4e97cae23251468dd244ad5220415a56a9428bd20546a75fb0c4754795815982c9d865d08f2cebe5584beea9ca2e0b47a787721c939398e9d4438bb2ae6a4992a8d047aacbf24cea2ac9346a156a0938e8bf24cce8553867467539271d91859ea3451054e92a549764bd3c2ac4a9dc3ba0e8e18c47aa4714b8b343a2c4f95238893a46b312742afd3ac312e559069396609d3a92b354782ab2b559d50ab52568d9162a882a5c833d849e46932c4871ec9720d0a2156a2148955a9e2226b2b474a72c427297c9c95aa25fc75262fc08475c489ca74a3059a81d53a4acd5628f0a7a195d9598129c4ef03551635d9f8c0d3d65157559392f49ca7a28bf29d2b2aabbabe4acab29f0727a8c44a8a37239289ca1ebf272a1acc832731f2343a91b5d08fafc87458f61267b87956116732348741a9c2226953962089adc748ec8d2f44422d7f3b4ec956eb9 (by decide +kernel))
     (chk 6 4 2 2 5 9 0x0b14a488af424f114953ecd16a332bd2a4ab9391126a36ad4a992c744459a04aa764f114a64a2445aa4f250b537c463aa3069928733a9120934890e5c906755e96ab7 (by decide +kernel))
    )
   )
  )
    · exact
(br 131
   (br 101
    (br 97
     (chk 6 3 3 2 5 11 0x043c59a84a322c2161a95a1641818e1b274f9362b30f2bc730e6935484cc9b34d651b45a7421f495084fa3636916a11434509354c9e5646d331451d56baca6693cac9f4e61a8d (by decide +kernel))
     (chk 7 4 3 2 5 12 0x04e43a8ce4f89b48c99c2c4ad2345a344ad2354a16b55d941141286568d434a70952ce56b557d1457851c953a468af4bd5b54c8d5ac9ca9b2507b54d454e6f64f82369b0f5cccc57aa2a2ad61a21653a74a10a951ac427cb322295928835a9594449399ae454d4e5dd6b2844acf64a2da9ea9b6b5aabe5727 (by decide +kernel))
    )
    (br 147
     (chk 8 4 2 2 5 15 0x028209d26e1a48ccd4185a8c86942548a313aa720d7ac316e2673729d0229cb75292a1635e6b3332bc224af4ad04b52b238b0e7a4dc9550c8342d390a385a564f9233249f4dccc1ee7295a8a99a464ad235792aa709f29c7b6753a26c9d58912274b150952c31424e59aa28c948d5eb586acc5353916bbb9633d16b454b49693e9c96a57d065611e96b1c9c9ec2b67b4b58f2b61899db50d27295a5ab31524b58ec385824cb79cc354116aa094161cae36b92b628cb9057d56722768218fa6ad7632566663cb5d34c952e7a52d4d96ace560aaaa2b32e6a7395345544496b414f5662cd5b28caf61cae3725 (by decide +kernel))
     (br 97
      (chk 7 4 2 3 5 14 0x0152b5222bda293d1d6b33302a70e7d28491acc6c2143aa86b30f09d42c4fa6c87aa61a2bcc743d1b2c4a550acc5487d435114783793763389454283794a8f236720e248d8caf8a554cad3910d245459587148d3e0e2aca2e730b6388b0ce24d1e52a7c2864dac248a3d3dacce4ad8469a5172b8d8152a122d260859753f5947a352326ca55d9374e54327b23292a1ccc236a942cae1eb929f25 (by decide +kernel))
      (chk 8 4 2 2 5 17 0x0214859669d2165d899a6d676310b1765f1c5020a733106aac2c711027f59a84ac96346d6e4d88d26d7626d5985ae407b8759a5e5d8a3294b7242afaa29ca5286987a9c6c07a5893f8759c8d2b4bd3725136127432949b5c83daa6b5abc7f294a195ea92829b598a121a25486af4a52d55eb312b5984aaccbf20cb1a3d412d4a55dae6160a1a859a5e9725494a5b9518b895d2d635a936b30b7a5a9e4642c8588b2ec9f59c3491a569693926c2de46859368b5990b24c46aa5110c747cba49a8e2d6227b26d76b999d144593e2368f9c8b70b92bec69b27a64d2c4da7c2c53644a4a26ca1488ce4f83da2e4a8ba912949f5cc6c5090d6688d95f395cc2d674f (by decide +kernel))
     )
    )
   )
   (br 134
    (chk 7 4 3 3 5 13 0x017217b3927d86bf11749e3a4a8cd30d3eb30fa4f9669b13717f178ea4e0a12aeb31d2ec9f61a3c224956497649e3a0aca9f2b46e6ecd0af958e64dc9c44c767252497186237598ecdc9bc9c832557ea313643819d274cd3acd19293a6d665788ea34475169b2cc4e516835c96ab726e2727d938a2a4e4bae423495157a2d7656af5a91b28caf27d2b266a2ad627ec2133b195f4d958b39cc9c95cbd86cb (by decide +kernel))
    (chk 4 4 1 2 2 7 0x01412d4b357d15271731d (by decide +kernel))
   )
  )
    · exact
(br 101
   (chk 7 2 2 2 4 13 0x0222468508fab324295a22955783ac457228a1534d93cac99c864ab524a2bd6a4d81f69b551523ba56b5254ac899b2a4a4cd254a96b23589272664ec2c5aabd924ec051d6ecf3b4be4a9cc9c51e4b33099a167b5da5608b4967685d8d5e2fd232e4af93a543b96b28e66254254b3b1abe4e5dad6230d (by decide +kernel))
   (br 92
    (chk 8 4 2 3 5 18 0x028a43d2b86a144ce1a954b54128a4aa3216f0d4b5195ec5c5149566a1a4f8a0dd52795c449189127d0f12b2b88a832514324f115ec54a093e19a2e92b2795ad4495274e52b88a1e46ca283749d0b230a9a293a93c4445d2b48e8b2d13b4ae23155e88788b4e93e47c456ac303aa3d164cd666180ea4fccd1658d115495e3cd144da1442a744cc8b418854da561a13e95ccc9593eb366895af62a07586c456b0b1598b8418f27b88a4642c08f999d5254ad3e266599067b4952a1c5371148d9a21a5d48d1aa0a2a25685895c95522162e9ed2a2a61b115aaec95a4a23e2a4548f61861c5e3612b8aa3c8585976a5 (by decide +kernel))
    (br 89
     (chk 9 3 3 3 5 17 0x05251702be9998a6d27918505329ccc616889234c67615f318ba5429b0b98986939339dc64262bd4a942588a70ba4092a5bd244cd274294a50cc652324bd28491a8e9da5699931859318ba565a324b14b411695285365264e5bca67a194176521a51250a942f6e2958c9651fc3da6c9f544a2a5a1234ad162f1988b3449c286630b948718ca223243fa33292868cc467ab50fa152a32e8859745e9c55e42e4e968b0a824ad330b14aa09334da4e132a526caf85af42ee92959752655d948832ec9f152958b89f1365dd0d2745c52c2d7a4a56a7d98893a5aae96e9893785a2e16f4da490b4aa95429e84096ebd294b3aeb298cc54a4a421365bb349dac7754f49d95ea896e3138766c5e361fc204a951a945268e9c8712c49f4d96e292b1237474e632cd918274cd94a468891b52c6428a819496288a2a9b6189524619aa6d4652a0d142956a4dcee5614d5a95f4ed9b2b93c949093a579764d95343d2b26c2164e4da7c939368cb0cbb5e85391661a149b04d976cdb2c9495588389364ca4a952d5922d47d176116832ed025c4a7abcc32649b49e465baf5590836184cd06856692ab10991f4a7a5b274a8aaa66956695e26299a42b8b356ac9858246674650b5e992a309fb28852ed255890b10bbead4b749592cd0bf5e8832751b58b0e2e2a292a549d0832730b4ad0a1e4389a4c9067a2a052b4a845977234ad2792838a2c85a575758d275ab3442eaa48cbb27c8349d2a14d85a475749d6a5452792abc38a569292715593abcc7419274fb0e230d (by decide +kernel))
     (br 93
      (chk 5 4 2 2 4 12 0x0021a954ca8d174959225492c5c4ac86520a2ccd2b22d2a42d6b0d45c22f4599c6499c9622cd (by decide +kernel))
      (chk 7 4 2 2 5 12 0x0454cd2d52510d4c56f170cd16aa99591546d7a8c8e2051c9e57254649289b2a68a958a393c36221314349e4b6ae8d91b92922a9088c352d2c66692c662ec30bd20511276989432d222ac8aaa6e41ccd1764c359a16f31256117214ac81a293ecd263151112763c93ac916e98a2e66117338dc35361462627d5ecb44597b150bd2c6d637945889111bd470d0a12449a4f8e32724227e1a2b68b8bc6d870b (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 101
   (chk 7 4 3 2 5 14 0x098952172a9456324aad488a62121aaabd3a17e2bc9c87b58146bf938de589355ca56661dca328422290cfe3a4e92a438ea1dd2b49d1ab91324647d12e25ebb2b4084cac49721d372572f3b89ccd493c44994aabd6a46c9b90e4744c55240afc874bcfc12f3f95cbc1fca8a8caf95c9c15f2b9383aa5e814b85b6f7394381c52f938719f92b9bcd53e27e972c45fa724dc9c38a8c878ea75870d (by decide +kernel))
   (chk 9 4 2 3 5 20 0x05cddc0559ab0d7a8f46c25a88a6b3346d7a4444ea3698cd56aa304e50f4d9068baf4ea5aadc172b728c95458fa5ac540f651af49f94695a66b588845952752d56f1d16a5e8ac9c422d9a93a559247d2719a839a8854649b225358e8b1254ac8cd58933352f4334999a9351e57a58a7c5799a58aec4fa6e2259a4d57a21ccd28d375ac741469b8fa994cc8b4d93745d2766b263604cabd4617d36459944c9864da1457986214fa45a749a83ea749b27d0acd17f083bed650e1599babd460cb592747d938a1ab23ecdd2727d9ab507d1e53221cc710e5d93942cfcaccdd9a564a32bccd2569aad53393a56224849d20c4753a648b119cc93290644b356e1369394d3708f9b92a2553620c2f52b9bb0c954b89721c4392e50c8f61cdd2f998c32648308361a5e4e132cd5dc44668991669990d3693853214b38b88e81d53a5e91f1d3fcdd871b10a4493245c2654fb68a7aa3714e52b2a3698894f97c9d1b4a9394189cc9e6e4446f20488a6e40a5f3325a8d8968f32b93a5e9922d3649d3508b27e6e992731d1bc27c7d22e6f1120586a3042883408b544a8c97102996689922c834dadd7e1168b9d44e85da1d1ab51152673558a549a92abd1362fcab0bd30a6e3a59a140f6831cd234a96625c10cab2ce7e850e6599ed16214478fb4312a93acc3e84ec767e93afc4750a5e5365dcdd2b99825c8749d2f4ea158620c20d667b2fc23d564e95e755ac4407545a6cb38e88b45c8d41add730d (by decide +kernel))
  )
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 125
   (br 99
    (br 98
     (chk 6 3 2 2 5 11 0x02464fd234947588a54f924643cee446568d2847e92320549968fd26ea4a032d43e9a7c840ac32d48c2065aa6cae2211a8bab691a932d43c4de5a9592b119a848a2e4460e7b2264aa5 (by decide +kernel))
     (chk 8 4 2 3 5 16 0x02aa2485a2691a0f310ff251134448d42d2a80aacbb2c493a6a42885a049f8aa3f9114848949d0f9aa16c94a8a2a9b0b4d47f3f4318fe7ec941fcf685a2234a54256163f9fa92a5b0152962b307128cea9e8a37c9224a8752143f9fa8f24e1ed279ea559212198aaa1c531a29d498a7a38a5a88a5425662fd4c821689d54eb2d3f5620a9d0cfe4fc4c9164a90eaf85c8511226a383c9124ecff3f2268babe1693a032d3f54a0fe49d2ac908912a3fa2e91aa26d11321a094388a6457a763da4e7ea94a085467ea0a431341cfe2a27f93ac64aad0a4a0240cb531032cc6175952846a172d3f5622da83a46a6a1eb12664a24ac326461a948d4cc205254c5864c51b1709fb1b6d90a570b9aa844450712b0b5192e3f562b9 (by decide +kernel))
    )
    (chk 8 4 3 2 4 17 0x1250b99aa4a4bd4151e273f04c91a953167a0b32e6af3153e6a929774d44453552a5443833a55679a94a2955af90194de772ae3292a3fa1d4ab30974a8de9aaf63e13f85a6b31405250fd2625d4954a4c962a12e411a7729e891945d52a4ac524a4bd2d4c4a6c2cf952ab62eaf12d25a91a5ec52844acc549579924f4a12e5623e427a542965aa14c899324b19297b0713a1ed4a92a0e11a3da94ee24f357c8888fb251f2891354064e88a4a4d52523d014c62e0ff171254c62e87a242262f011130b5290e11295c5d0f4babc93a1662c1d660672248f5792ea55644955f3521e49441a955eb350b0c9a972568af6289acb4c5405865ebfc1dc8741d5e4784452f0f2623babd563fd3541d1621f214b525444ab2c5664d46289ec866a0a799c874a933354b4ad8fabc2629eabd3258c1df2cb (by decide +kernel))
   )
   (br 128
    (chk 9 4 3 3 5 20 0x01fd8e4793e38aac8b2ec224975b95e9d2d413d45a5c895b93e22e55adcaf224559b4ea5aae416e9193ecb81a42122b72bd029b0ab9290a5aa8412bc2c5d0a5764a2dc9127ca11365b9123dcc749d1f508c72dc5ba4e7e87726a3e4526d23251fa2688b96f8542d15022256ab304fa5c918ef035b98e13ec72d4da2acac92e44ade42ad040abc9722d336581553a9f2d449cb74949b4fae64249c92a0ebb0815aaac0839be42af1fe4e7bb0c2052215b7b8fe37a372510a274852e90740a2e7e90add66156a088f618fab312742cfa116915bae499a4a5d9022572312b9facd5661a858f051053fc57c1d965a84ea3ab711d5bae427453666b982a8a5aa7e4223acb0894c63a5c98ab741e06474c52862e514c54aa349398e31d4581895a8aa4ce62e54440ec640ef34d12763e651792848a567f23c9088f6391d5247b23d5f2715e4f91e81c1c81bdca69fa10bc2a848949c1ee449fcaf49d8f2b8ec5c2693e508a89133f4aca8aaaa19365bc744acb74dea2c2d350231cb720e4d9434d90c94475125dad5662a2166614284c459cfd278b92799aa2c736c754911ba4cb416759535430af5b53f30d162f2118e14643255689cd152aa513611291a172140d161464ac1d1723c224668b1434c6a659545256823e8834787723e5f1305c643455062683c2d8e112a510a92844a4ac34fd23529414952ac724e4da1615e47a95870708f569214954a495074ac5c8ba8261bdd1f10a92add66c910b828ea4a9317e90a1224ce47050de2673d26d2e8508590a7b0745c755b88b2ecc309f9ea3a5dad51722e3793e9e93683a148ea948ba5566bd (by decide +kernel))
    (br 131
     (br 92
      (chk 7 4 3 2 5 13 0x04fcb547d5d48493a3e90db42868d45adab716a4ad45266952d51a11f46a2d6f3d11721721a2ac446a4e85842d498bd16421168ba43455baf42436d9992b5753f514888b5b0ce45b56a22d3f99c8424323566bf494f93342d7a5b54918450e428b5bc14a2cc431c1152a4593a48b16224d8a329a90a7427cc728c156e0f7112561965988a429b045a4485c2a923cadd17063889f56325 (by decide +kernel))
      (br 98
       (br 146
        (chk 7 3 3 3 5 13 0x027c618c357845c0c45c5d6e9d1663d8be35ad44f98ea11231bd3f4f89f31d6f050b54f95a0da3ea7c6181669b0329b175ba74b540c441e4a19fa562ed4b8b822c6f36a44358ee6913148936439444ac7b459311146b489362ed0e790bb6395ea1ae84fc447b1dc6b0f647b0c9b0793b936bb20a8925254e72a140a942288b96abb4ac81888bb09f2bc875dca54a95 (by decide +kernel))
        (chk 8 4 3 2 5 16 0x009b4fd27b6adc5b8cb4dcb744a7c16645c5e26b0845d0e72a50bb4fa54458c393a3e48c5d96e57a4ef92cc48e66c7b0c444083eb2ca326d1a16e594895a528a54a99125479272a52b6aa3e4952466291ca448d965ba266192a266f90ad99c8d2b206b52665aadcc3888c72ed23123aea2ca12d445adc43d6b81aba9589f2bdf2c394cf4129aeadc7b45837c4529618555234fd742472944d16a513e27ca52566711638ac914814e4204fe2340a576599169f30e6e27457a7eb7110b2a7e2218e952f294a0489529390bb4f8595bc451a0e257a05876d4c62e1595362e99a94cb13e57b0e572d16e2236196a3e9481a6524495db0a4f39535f2045a7f374f95ec39582467296a9ea527c22d6f331394a51a7d2858f05 (by decide +kernel))
       )
       (br 86
        (chk 8 5 2 3 5 18 0x00529869238d654d16e3c92a50c9b2dd0b29298d753312a50d51a4c5d4a08a52d252158850d2a5bcc5214cca5111213e4ea8884bd478596ea7d556208f3eb1d921bc7ca5648d1348545988ac9fe4fa2648d1331e9e7f51533a4889a92c797a2d4a085cdca32ecfe89a95450f95293e6487c93e59a956f498b83e43e66e89907653fa95450a51d43b8e2c727e4220c790fe4d8e2379d5f3554c825cc785a4e4da949886f48c3caed277ca529944437932c94acb410a8b5b95122c9b2dd2712122d6e93ccd6208563ccd924c8939f238a22a187cd0d76993252a1515d88b5b93e995acf431d11224b5a232726c4890625a909853e44add4a18e4dd44486f25d98f1112532284508ca1f48a5907da8a9a1139fc5d3b51448cb56e93d2422c995b94d4be4f215889925ea492b27166819628badd9325 (by decide +kernel))
        (chk 8 4 3 2 5 16 0x090acc4891aa681f345274eaaf3e80ba42adc9fa293a24ed8ce42dd0b8bd154af922ec909f488855ea52649f567311218289f2644f80c26d1ee22a49034d589329b1112053e2058e23e9f5796b273e89b1362bdef1151c919272ec9b88a7c274d230c912248182adc5d88148b242ed37290874f94627e4e4dd0f1fc9f48d36b110f1fd1f2ed47908bb18ea4a8ea8d3502a559c9423536858f924e216f949e629924f25579114956a2d46f45c9f0f6348c64d93e85af442e2ea52224dc9566951652d6522c65a2429f1322655e2048b58b1c48ea3498292b20648503afa6c40c9e4a14c93a164a5764da7a49d2d49586810f661a929395545c5798e7f26d279687f1363f9774d4a64aa525a2e91661a2e32c871ed2b1769b12e4da763d93f2792ac566a1 (by decide +kernel))
       )
      )
     )
     (br 101
      (br 146
       (chk 9 3 3 3 5 20 0x0091369024e9429884eb14ad28566f7091ca4815095a4bb1caf059b15ee578639367b2bc9740a541224ea246384eb14892f8615793614e4e26cfa8187859c9d2300779f9b69ec526e6e5695e93c3c2550256b1c9788826e6e4bc3c144a13e90a40b1c2748188942498a12e4b32be6b2782a7c0af598b325c7d26c894fc3c49d6713408f743c0d257c3d13352860a069244feb32d49b0b34e95e4f922c588b0c0a150d67137ba6e978f74be061025088f81e15490fa1fc8f59a7ec7938b311e3e53c3d8f3278784ad428122687a4d477e81b4819fc448f4d83e9ec4fdfa2ce4f0f4f92726c9098f3f5783ea8626f2b505fac718eaf91ac420b1348d274458e8781426d225ef3f31d31137238193f31c9715b274c64243cf721ec74ac6393e899a895bdc36b1cb28bb9acc463c8c4fa24af4aa6443d6294832972b18891140836c3c8144829836a455a2b62687ac48122487a22994158e16653c7f87ac45898f05a48b30938e65330c9b6296a8112e4489f8fa470505861e93a7566166695cc442761e999a858ab48ea7c8f26c8126414c872148b5c8ca106458fe43ac55a2453d40acc4e90f49e0a2049d8e8a0d0d1f4ca2413b1f2f91f4389d9b8a2a3b1f4d9332313544cc606264c2c1456e0b1f29a2b48904fd6d1299206c70f08b275130305ccfe23134c642b7 (by decide +kernel))
       (chk 9 4 3 3 5 18 0x0256fd14124eab1d1425792622d6e558ad4cc8c2ac99569729723a4ca242056a22294b1440a85863144fe7b1d415494a4ad5b845ab445b1cb70fa8f58acc948516532b5a9294ca5487a4e30c5ba2c952aaa4d04a4b1e7e21f4326c5aadd2791c840d6852448d5b95e116b72ac992d55a08d4f61f294ad8a2d49ea652a23aad254c597be427e93b1e5a598952b41f68a9d95656a6427aa2d050a11a45d058ab716657956c37c8aec3d2f49c575322bdee5ba4e59d165250431d5a5c9d63b3115a8292a7f95e01a47957a5b4137a54046d3d03354458ab52b4917c8b5102959f242c9b3f4de954b838a26938ad252957bad5662ecb32e45d93b87cdc2355e9714f2ccad9489fd0527889232cd275060a29e4450543abdf243d054b9f42892e509127fa2c81a4e9a93b334f875266879169888f26645a24ada6cab7c882ccd2981966c50475054da2e062234159845a350590ae4195664492e9d04591222b2b3d474914b5f23aab4136f922d8a4b8f956ad56e4844f90e47916b33e5621fe47521429215a825d0f4f8da45adcaf98a24253354fa424feaa0bbaccd6624ba848196a90a8aad1ee1369aa1e56a865d9573d4b5f22bd0f25af744a55331f (by decide +kernel))
      )
      (chk 9 4 3 3 5 20 0x10b2c45248d4c49557c5cb31174944bd163e91e8d28a9592f2742d62c70514870a3388523c8959847e8a2167b111669b858cfc939ec748fa86aec848ea833123e44c151611d4e912499a4b12bb051374114558d24244851b5622448582b1c889132192853c48d1d45a74893488b58c962eb71171118ba945291220471274897c89ca4a88c9d1707b4ae4e8ba956612947be4b34c516c357896a4a4da6e171a59574f8bc44989319ebe5ee0c37bc4493c1487ca4a32228b0814d9564794656852c8f9ea745da369b28d865156a49847a7f3146d16f90fd5264e1165995b112265a2b52d94a625049fa2cb32b48992c5d6e089a79fea32b40b29a69e958eb114a88b468a356aac1e66227f3982a5220b2d4a52ba794f9793128a9ba929891f291f2bc91b118ba94829024155652a5f256388bbe43b945225314b53512a778ba4aa507d3b8f94fd1e1663b9bc8b49487578f914a59a5a7ca474f1f2898ba7cff099a4a7743d76419258da4649533445454d8bb98a165a91610244c3ca30a0aae6a26c558df418295b94855cfe2251a372515350622103419aa0a1294152d37a233f85a2d664cc99c14293597e95a48d6b29169295314893d295319489182c960620cbb26cab2b40dcca5691244446d767a82a6a524894c5134f6828b1064c682107575053128cc250482a834345cccb0a5211e532249b9aad5f22b5110ab2fa6e88a9244cd49c9299f8ad7c9124dd39a4bf49896644a8256cb4229664fa83258bade3ec5 (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 127
   (chk 9 3 3 2 5 17 0x0cb2fc4bc80a0e5d93255506569ac449648f65adc58c6442c8dcacfd24294c1c46c83959054860ea125611294c860e2250750a3c83851c2e6abf25622523256998d847c6d6e46c4f51995c8dfa46d2183a9d8625262a331b0a75058a58a4e8cc8c4e8f24188d539325592358cac48d1b459122254e22444a75864ccd5969f1f64fa0e09d2d657294d423695ca60e7ea7c5791641d1b2ca1e809073f53ea112e4f8525374f993294b60ebf0a4a14994ac8f8d9fa83a9d862368f047cde0e509fa4c8fd23d1b53a7cfb5dc5c27d2948cad11a44a9c06d5da354eb511291a645a95a4893208d53b149991aac9a90291ac5960c91de363f61e8ca9cb732c9594e132a72367ea84cb36cfc45d1b2866a46e428ca242ec991f485224a1324315964c9fa5ba7d4f236197f0316e4998650821f4122d62cb29c64becc30cb4894e619925b8c9569734d3d8ab11aa1b0c3e92d464a745e9aa30c929d564a5214b5627dab450c8b30e26b74b85696ec944885224a72342354ebb3ec4692d4a4ad485760a7a8c4d967da16b10970ad5dc5e2685adc3251a10a53907294152150912c383b1c0da8195ecb9182360e28cfb56956c712d4a51783afd9295 (by decide +kernel))
   (br 125
    (chk 8 3 3 2 5 14 0x026a4b48759b2c167357e84d5669128d9607b86d646f2049183b1c9a97e43cfd41d662858e1355055e8129cb331c2ce322048d9a96446c8d3f66a3f5372364d5fa5958850912814cc3c519627511b9a89758856e6aa74caee2ec318e02b4e3592ad8f3917e166bf4e68b2717f2f86883c9c0ea952358e7ba832b4be6215b7eacd319a8264a381b0c9291ac706b26485a1426a718d9b662bf09531e6221d12ad122a4a8224e9514993d345891261cd64a49e36b304febb5142c36a366292c1e2e08bcd4b3539464db0e46c9 (by decide +kernel))
    (chk 9 4 2 3 5 18 0x01fa89a34b316683ac424c9528d660e2fd4c4a3538b3224a356b244c55a45e5e45d6e22e3e8deb35881b48946a6c5bacd870b16e1862456e519432559c1413647acc998d8b313e41845a45670322624e2e4f9431333181881185670b5b859c6c5993e22c86a5339569034cc9f4d4b38da0f0b2629a849a6485ab68624c9491e6d12a5691eb38dc5d9214f0308fa572541d670544c2cd924393e4d845acc9b5ba0f0b6390321c415669ba7c59a9c59a630d1294c56653c5c21e12c814bac446d1387a029d13a9f598b344c9f4d882a757e13a44acc2251a94a7d4eb714d53d17538a753d6f2f1360164a2894e963052056f25026c9f2de1b1b4a45bc95232360a0b394cfc58c36170714e4950b50826ac98da9c8dafd0744d2581844a0b1b44e1a1c41c49f98c6c4fc944d606225234fa4a87a9d138ba6586f718e0a0a9b314cc9d194a6065989710a3faa685acc63adc89234991324954124b4d4489d24e53add670382899a52b311b4ae9a59c0d1310226a815991a13f354650f4ad292ce070b6189aa87032bea387d9392b26695c3deeb31294d6063de1a43cc709d618833e9355061ef759c2d621666392b2926627c7f1bd6663851a8ac386ac44ac87978208fa8151d3e2d49985837a568b0c5aca7c9ca1658acd8608159d244dd3b8da4e97c348797656e8f215bc160e24e92c142632f6196a4c53f5154120532948b7cbd454a53749e0ab709d49e1e5da9c29c9f599622ce9f5145da8f0d12eb35b89cc864e30c61861a6705a2a630d85c1e46cb (by decide +kernel))
   )
  )
    · exact
(br 101
   (br 127
    (chk 6 2 2 2 5 12 0x00ab2b49d8191719264c309a8469b56aab11636a6ab130e3216255c65132658f3f08ca3eb78ea0a2648d63a244694e89a5a95056ca67a4f63a628ad12aab2d4b109591eab9ab163ef9 (by decide +kernel))
    (br 97
     (chk 8 4 3 2 5 16 0x027697c75111224c9dc5f91d4465e8b44c4666a1ed3522c5a6664ca4e9dc944da76accbe3a24583097b397f3b29c13a7b24502ab09138a66233f28a1dd274bd0f8284968e5a9368313f4e56e53a462307050a64489dd258ecc42acdea388c9c4436b6a7a264364a5085f94e4cc34a136cfc2756e538d650a5e8914d8ca4a4be6b318e8474872867e6d226161132582c0c434a143d624f4878ff2513a48c343fc04274872c8874dd135084967e879961ab18e9352740fe9120cd2c51228ec947d0fe8126aaf13350e4a1434e92ec59ac3c23a55cfd0f92a6ab11354bad62243d1d284579422be6587c35074060ab30a74296a26c8b4d4851d429cc61fd0e9d9563aa4426e3698ad448956538ea578fa998682d47598c4d122251b29d8af9 (by decide +kernel))
     (br 124
      (chk 8 4 3 3 5 16 0x02664538a147525a57a642050ab526a99895cd6069682ce5638dad3316a99a6e1a26b3b2730d8895110288d7c938990d4b616262a2ad53d46a549aa064e6222360a12b20c6942a22b54e61a4448d4c626c52168f98a314931154e5a886a552b47c3fad532ad10250d1b0a743957334891d24532226a2a649110a0a28548cf5121439996a2668d53a270f20d8a226a3a9a97cc446d4e2ae262ad1b98c3429c8b42c75292d455e3a994b55ab70409dd114d94e4889b2dc49ad443d1d5ba9cca29c1de7288a6cfa2c3454c87d1d410f0d5ba5285a155ab1 (by decide +kernel))
      (chk 8 4 2 2 5 15 0x04089b135499dcfe2b4a10fa5c942934d58e26a9b466073f26663c1c4b51daa87da28a19aacc8989b4082993c47a2eb63063dad49d264475474e6262b71d4bd399d84747d0e8b9f89cd4c910a3a5f3b45a7333838911942c4cf25173410912c4ad99a4a869ec22d254d933076384da864593d475415348ccd458cce97c94db3f28a9e83167a912b65e94820522c592c1e06045cd53ac54348ea8e49c947909d628e232a04b909d51e4a9aac41952992ab56627e49ad4990489be661d4ad22532c709936836a66622666d8cc0c87ace16b7097a8f0d42e0e4990b5987b22c992670720e49b1c8911b459011c48953a16b3026513254363aa3c0d6e0999587324cee9740c204a747a1e51e9e4ad4f8facd5705 (by decide +kernel))
     )
    )
   )
   (br 97
    (br 76
     (br 80
      (chk 4 2 3 2 3 8 0x02731d13e3bc164b0d41c4966a1031787bec83 (by decide +kernel))
      (chk 6 2 2 2 5 12 0x0819258697b1145c63a1a5e9f443e2e8902d5f28bcc52d415353ed123ec7d22c8ec0c9f928973e4a2c1d1b4c488c944193e64a0a3682aa048b18cf62364ec14f92371d53a261abf (by decide +kernel))
     )
     (chk 9 4 2 3 5 17 0x04da7a8cc3c7720c24512509029f1314161a8cafc13e4194ef94be1a8ca4ac51314954f8bbec2b24dc6d2912227299acc7186a7f2704dd0c9f49d672314a97a469dc948d07b86b160a26caf1369f122224e2bf13a2d536538abcdca74f94ac57c84a67f4513993a628cc345ab142fcaf325664356a2cd7a509c6170715e8793e113a3cfcaf27e4a25ac72f42be462965a87acc4f567350576329ad1c29b5d4d4a58c9370f2bd67257d842a44bd274649364748329d39428f62744d89faf63a41a14be12748a2e89ce4bf8cf1d156831927b3f8b541d5e4face1a1075e92e8527409f26d7b45429f44da3a4fad44894e29c489ec246724189145ccab324f0742c34869228e84d666b38793f255f83da748d07ca1a851ecd22acbf41d02418a746ce408ccd5254eaccf94291b0f20610d21d0a3d9a44952e3d90e8159a4411b20e6a695992e24434a9e1a40c8721697a4a45cfc634ee0e9f08241a4a48a958b1127e44c93a5d0f46d620f63899c6920491117414ca8dc3d3a162672450f4d846d3a4dc3c81325124f84e94d4d54ab321e27f0b4b93e0831d50297ce50f4dc344e62e20c86a2f3988854e1b0f20df3136290513e38c0c4f8e2f912e21c868a68ca6d298790646c6b42c834face0e13f1b02d8e30f488fe4f8654753a46d1d44c348d8f64190e4360a2370f27df21354883fc8a8b9a53f1926d075289f46b154e262f9445054a42d475989114b58b1309ac5d922275f13ea296a48c5df246c9dc9e0a44d314e63a135349029d13689a462211736a4442a3a8953c34224911c63a1030745c9dc36229490d82c94a6862a4a38a74b588a53195f84c5131d17f0d098b469c9657f1720ea731c8e90f45c1aa4f2346e0a52ace02b7 (by decide +kernel))
    )
    (chk 9 4 3 3 5 17 0x018a86a3a7cadc46df221b3f2bef94a56ebf01849983a1a8997b1109f2b58af94d9072627c91921b05445074c494a6a8ebe516b723a4760286a2283b24499f2bd10d5b8a6ade2227d1d24df29b5fc0c14b2326d13568ad15a92c7c0614dadca71f2ad8fc8c234954b456a962292c4d2b62919494c524a45c869224298b11496273f26b3123623b1146e2649c4d96e62ce4b38994d96e22cad628b72666b1b2372b86be57eab099a6c998687ca4d3350d1d07b26d434b8ad53c7b50df3111353c856932932adf31b07b2d51b5ec657e13e81a229489b2d57a09f2ac9745882a4c9b5a8914ca0c2246d9fa62b986afd6e14345e627c899cc4ff3e55650c8111d9cc344651d9faf42873186be56e4fc50c7b0bd8ea6c4aaae7f0d31c2d68af988afc2bd361397caad7ec589896ab49189f45932b72f42e457667392057a16a4cc356ebf83c2c50d9242d620a57cb144588b8594e8bc35198881564dc4e2285a0ac52264491e12647c4d164dc3482c056e08152b150d1014764695c164a14a58a9d33494a6a524592392a0ab716e99c2e0e4049d136a1085c5e1a83822d2b112b556f909b42e1a8c825485389038b89543cfa5ac64255222553e8ec362245e0251c86c2e0ebd156252ad8588eab62e0f71122ead86a0224f0b83b24466225e90d2628dc4c8d9370b2268ca9a80c748695a62c44326267ca33294585ea2285314a4c351f15a2b5313261a96a3b134062e435074060a44cad4151b92add7eb321a4c97250a6a2233d0919ed5b432342555a88c2c86cd59241c8f45c32622a75e893acc389354b6163a93f4f5415653b534b987c4496a228cc1c888f64e545255074d51185b257efb (by decide +kernel))
   )
  )
    · exact
(br 125
   (chk 9 5 3 3 5 17 0x02464c9370d4d4892948baac4488688a91a284d8fe87cc48b98e93a1f0d0d243a4e4dc6d0a112852766a4d54ac3057c9c9b8d84795c21c9caf42c428c6a7839552152d4d438c443eac483a94ab63acc26c8f1c555093d150d519d52228d3a21a4d956754c891224a79a851947a4c9d354ac992369acc41a49986af56abf0e2324909929a9c444d3d93a3e8b9fe49d3547c86c2c49e168fc5d57390ab9aa2e4dc6d461fe37dd43d90e21e729393b9eb260e25b454e4ab4d44d94326d3b1368fa8d9226d562ad3f9acf6223fc49c3c4d49b338714be1e9389b43d351be6226d2786aad329520e538436164ca6b39578b52bc42a6aa78792325b0b4bd0f4d5624692d48c4d4ee9ec3cbf5582aea3244e285afc4891aa708d4f55744d2342e72af14e970a747c932cc972bc8da3e9d98d339a89994f3546a170f4ab2c28b07444484bb83a6a894b84f60eb321d3a2229746d36107a29357fa2495a6a8d98d275190d45d394d490a2e635384198e12e53b0d0b110459a41bcff47cee4351f1be2e93a557e4198ea307763a5e2ab4f5842569f65057cfd1a4ba773d26b1b4cd2f8785789731e1eaad3c4ec7f8790643cf4a78fb2d562252b0ea41a571109bd86221a5372266a61906a352b142561693955638a1a4e3ca5e9507b21c7f42b1e7a14346eca53afc21686c712e264915f93149d8f3914325d3b879fe114792557e21e7f9c451b2499638ff4be4f3d2ca28639afcff2291746d2747ca31cc4fd2786aaa8fb1ca1bfceb2d55853a5a3a9fc3a90a9081d65b558592d93b1d6226f0b41c85d554aad (by decide +kernel))
   (chk 9 4 3 3 5 18 0x05153d88a528d827d2b1124f94e47aee4294d142148f29a89959773d83a6ac504ce161faa50a320e5b554f577075693d20c16f3d4693d569131309f29d7707628ab146319fe499364cd6e53c852b55613efd28cb745c46a6a51aae3ec509114ab3266622aa5bcc42c50b3d568a2a9445cbe19d4e9f62c1e06c7186589324c44aaad7e15b2f639314144c52987b141fa854d91248932ad5b851a44af23425255a9c6f428ea4996a3e932ad1564ad6a24d5a44b1442cee4a52143d1b53a55fe0991f485988a74a894a9c8b6292929c53a46a3cf51d56a7c136a719d1a0bf1149b3791aa74a93223aa719d4111d288cea0c8d5aab11d4c88522c919ea0a2c3054a5312acb51169993e98a258a21408b42a9c91becf51d504b52655ab71225793d0755887e9d53e29d564cd555a50488a473d2b47e8fe46a46a710e2b49ac0c8d53aad2a5a819c7ec6e5656aac48e8213734c0d4e9f62bfe3e25a91234176a33a91a1454f9d45155e539f5325acc414eb1b289cd547e8458f2874a4635b91f1f4a724697ccd3f3d42840e9e91a662175596a229f3a84fd55325aab422c89a246f57921081a2a252e4d94e1dc4690e31a6c97246a5a2c9e853a34814cd361e53f1fd2f0f07922c899eab56e2248d11aa7a568b091d451246a7e8d9173330c2c37f10318e7e33a36829851aa74fb1455e465983c967594b44a5666f1f6663142e294a5aa7c8d3321d768d53891a6648e62bb25aad0faaf28d329583b2c9995e4387ec8d4e15e5685697723b5a644a87d0fa950419e52e51ab6160ad3a9f5fa62ccc9993226c694a98a82a9d3e14ebf26453cfd3327e9f0b113e998598a38abc48d2e4d95e4f9330f61853a66ad0a718e8a2631b42a44b52656f0d (by decide +kernel))
  )
    · exact
(br 127
   (chk 8 3 2 2 5 18 0x042e42894f445aac535354c91a23241a7ec5096d84eaad27a56a3295888254a1c4d2745d1f96a42ad083a9e42242ad80890ab65b4d4d426a95922a329d8a4e5212c28cc4c488c29556c454a24693ab53d0f611a959ec4501649192aa2955a8c93250cb488cd562c72463d8314a12551b352429909fcb5213dc458e4d5192b496a228c88cc8c7b9ab1d62cb25a14b0762a021948510aa1294295428cc1ca2a569ac458ec31274b5194a9061ce2228c4ba4652c653561831c049513d38a164b4918cc1d355f856e233512b0712e83b1d72bd (by decide +kernel))
   (br 94
    (chk 8 4 3 2 4 14 0x04d411b86a332b4062e85abc8890657a462be170721e0974be5687c340e2859a94b198ba02a70a326d1f2be4610a518af3dc4495c1c88c3e161fa83a8e2e15e7b0869733595a3229298c35214652d83c5c2168a9a837c8c3d8df194352a1954b1153b1c2be3625f2d404e24d63225cb34ad51097b4aa25984ba54b9a4cd54d465417e9194852d8385ca0249e624050d4c52b4ba8c879224bc489673586a82173355049526662fd08b2cc99a8c95a390243593078587b6143252b244979f9662772b42e0f0d10a2ac438f68dacd2a41c973a96a12d9acee571908b29e7e28e0e4b8954d656b905a8999ecb35369f358c98524d199ec3e22bf (by decide +kernel))
    (br 100
     (br 133
      (br 95
       (chk 6 2 2 2 5 10 0x09c89597c8428e7249d45226999654ccfe5f0d0da28ab386bf44fe8a86c442629586cd41665d89ca626751a561b07 (by decide +kernel))
       (chk 5 3 2 3 4 9 0x004ace55a44d378884c9364de22ad7e855a54116754c9374d89c9bc7b4aab61a4c66ac7 (by decide +kernel))
      )
      (chk 8 4 2 3 5 17 0x09b2642fe6a711668392547c714fc8fa5611f30a6c4ecf65992aad8ead03d93fa1a6d5653d134ec26d569d89b4d64ab341d7e9509ba2a76147559869acfd8e1874383c345183ba64a38188d090a6471618de7e9168911aa36388d838652d426ac346d12a5032a458652912fd2142254a4890a38a8c495fb0759855c94a341c8d4a84ccbd11089256864c4ab2cc9098e409674d93c94fd12a80c341867108b4c9464790a5448793a76899282565e61c96621468986cd57e1212ce6345121a0a9b2524b0d131a2a4a3f4ae2872549cfd1b68249d6286b1d5b17057c5d07599024d814e9bd1622899074867aad524a2cc50112215e9fd94eb0d117a2a762ac8726e9b5791126421aa7a294d5053b20cfead9fc9429e7e2b426cb39f8b39394e7b3f91a9524aaca629e9134068246c7c3892a2632528c9553cd58f23 (by decide +kernel))
     )
     (chk 9 5 2 3 5 17 0x05653502b4eb2d24e95c3481466aa0da90ab54a508a31964c94695a866ac70409125fc9e6a1faaf2fcb12956612152a6a87a858e18e1c41faaf8692f92a8486850a3e4a48afc2bc9728d6a4ea24c540cd49aa36839fa31c891dd07465350fe8553831c95191024954f9aa32fd08f63c1c47ab219d0285508206675383d90d2efd4d4a362a944098e469760634b94a8f2161e49535434855388cbf51b41d66b107141e4a21ec7448ee1133586877225312952511b4be1a4be4b2b15e3f48d47aec86a9a92c3d4216340923250919294f0d5fa662e0b532c7729d2f3f062a1d024cabc958c597a330323c858918c88781895a748f21d5eb304e5254d4ce29656815788d8fe910e29924a48a33035391e08c98b4748cfd2b41c95abd671716697a362cc41eae9fa9f2b4e88bacc9a98a92a05224cafc274e23f407fa7cfd6340acd2e578b32354e29caf25c878396152852c9db694e5894b354ae320c52954f032a615d9f8a79a94b19a3936b392c3c26b4742d224653511932ac4494da992354e52b1e22c3 (by decide +kernel))
    )
   )
  )
    · exact
(chk 8 3 2 2 5 14 0x05396701092ab452a9e032314f1104be4aa550627050fb0b0c92f453a3e0216249acd412262614355acd7f1726414e94c951764c1c284695291741d66c30f2216469f9124a856a24bd464ab1ed7e049c0cbb27d4ea520c2b4a32254a5bc4c5b94b1f62895ce53d52d3b42d2904b97f2f2c71f45d239ca322b452b154994aee0e20e8ca52a12f53520609153a941154a9f8c82954e9f83b1586ff14ea0a6a4091a4588fade1609b946c72568ea9e472504764b234d94e46adc91a2648e4aab8283ca7cb12347f23cbf2840e31d445221f5624148150c3d8621b3918658943292542e58e2472518592cad6261c160e1571d4dcc748c4691640d861b5631913d589571f0a16189ca7e53a32b163c1c8913d91cd453a55fecb (by decide +kernel))
    · exact
(chk 9 6 3 3 6 16 0x091a8c42d2651add114148cafc256a78883090356a46a75296e14aad14f2f4463e14a5bca453cbc10236aae7e1acad29d4b1189b14a6a46628176a791a16bd9c94a11f969435063a50c77a6a9410a4aaae86c95692311212f8eaad5b135bc048c98a468c55b858a47194cc11333359064cadc8d09f8b81ed4d29c5c25c8d3da9d4ac55d8bf0bf458792fc88ab68b330bf5155a9911615a8b0ea5e93220355a68c5aea572d99a8e170709f0de0af46a5f0538af60e24414391a0e8d82af54646c2cc5d6e40d074d427e0ea112e21616b3d8d8889c522bd27e0e50913190c649d1e224a120a4153a50a2e424e423d2744c6c45993078b88290248c1d7b015f84856e2571b47a7c4f6364ae224ac14b42e9b37528694be52b725694a7a29e6b1b029cc73552c453f1909fcb6224a488a06071325696893c84a312d45d77331470b17e3ba02485114a48147cac9ea7e95c6c2532b9ea153f0762b0c9098e234b52768b08b81b0e3215ab70c59e9434ae3b0331c19c5b8ad53a2e061bca74f94f29d8e4d42bb3546962a7046aacb181ad4db190ab8ec067e06da49511b67a2ad8ac70416bac79691d9e8b12dc6da483160b614f66b1f0a7c148b908b763c04a794e5a8aea9d561ed8627cc78e84f98e8d948aed14b5145a4abb2914f50cd563199182825a9026304fc0e32809d51f8ea0a8b20246a0aa7080a04851d63a828699ab0c4f491c7d6e99449190bb89a4641adc8cb0c5150a8280eeaf28d1a4490ac3628a722294a0a4a4a129d8ac395a7c48d3e4c896d845398590d249690b50d54216533d46562c7839210a788c644666b23033a46a78c9ed2acb (by decide +kernel))
    · exact
(chk 7 3 2 2 5 11 0x023ab326c2956e8391d53b0c0b786c945ba5e4dc74599471714697c2d5a24a93c5c56c2d2ac916e83af41bc4dad4535315b94e166b793b0e3a2bc13b5990a469f1421a53a2753eb3053d8b2325f3313a4690a9f10293ace4263ade0ecb (by decide +kernel))
    · exact
(chk 9 4 3 3 5 19 0x082adcbd0a758a4a5b828c98c75922dd3b49d512aca182c950b053d44f24a843abeb14ed0b122c39bc45664cc344749792f859670d6497a32622bf0a89bc48d3b1ee0b2511e8fa2698913175bb1429d1f1f64a5183f96f2559826d5a59c945caf43789b2ed3b92932b7888bd13b3256f258b888c3c8f45d87070991c4892351953891cfc9f23c8923286867929330f4bd6e296a11c44d4b71424ea064a3aa245447597cc5195f8b3162a726459c640874e8ce378f2912c41b54562a349953c1c9596aa2afc494c523e4e27a9a93593a6f0d11699c642ac8720447339332524e2d4c58ca6a2b49127cbb14f278689d20493b14ad929ee7e021e7f4597a4e4c8815ac345be5e879332591813f4891646b0d339eb1486a66618b1994b12354f452d42dec5b197609d2ca069a4355b250ea9983843956912041c4d224a619a4fe30d0247a748b0a241d274ea7cad59ade2208d4fc3c4d4db0d0a2a6b0d464a0acd4d63ac4a2a6a43d8626d6a136b58f8c32d53186890ab45d9223a9064c55b0d4cade164d537172a0a3a49ca1a831d92adc47d3e29c9f2750b55a4a1429f61892a829d13b1d21c830853ba7c8122c8e94e107251bd3e895bacc4e8b3266894f98e5f856cbbb184be870f27c8120e4e9ba256f4d1569b8a2c9c9951d6e4cd3587855b1e56132c726ca70996389b538ce43aac97912b0932b78f8a71024c9351f562c74dc8f967979328ea6eb792c8e0acb (by decide +kernel))
    · exact
(chk 7 5 3 2 5 12 0x01239294f0d11a234f6c74ac91acc2375313b4ae4b2313bb6ccd360f32b4cc99a0486c8e4e9f1664352d2e54f4fc2c6290613a3091291b14b94f89b27c45ae5252658e1334f90ab11169d2d4a727241a661a1bc1129d2c61ea722d66b711b9ca56998b72bc5fa5e57c351610e41942af4cd665354f565494eca187855485aca4699a848908d2248b62aaaa2cac50d244c843d2b2ed65421bcb7aac353ec3 (by decide +kernel))
    · exact
(br 97
   (chk 6 3 1 2 5 11 0x06f2c45552d214a14c6528ca7d0d1252d422d8a9d16e5894e912661a1029725641a7491598811f45d09762893c94fa418f29d096cacb729d8a8d2653e12ec54642673d62a768ca7e1f11 (by decide +kernel))
   (chk 7 4 2 3 5 14 0x14509f21d19a2a421d61b332434f2d44865a31c56a332d948ad4c96a868ad2ed1f099cb51ac509fa533346a8a929329f18a09f2768b4865ac518a8fd166623e912064a4cb1c22e8a0452fe8a8b274a2a6666538af9234ce764cd1e4a1d4712653b49d6b0d10222d0f4e840c953e22caca74790cab153ace22b7 (by decide +kernel))
  )
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 142
   (br 140
    (chk 6 3 2 2 5 11 0x091966b14bcf706d2d67a2b5332d4a296b1f16aff588b8ad64e404a72dd452c44b96654a9ab57bc0c494a929d0a14ea2a3432a4a42ac55ac70972cdee8790f9795f35 (by decide +kernel))
    (br 146
     (chk 8 3 3 2 5 17 0x01428157c9d331ee4093e539519185cc3d2748d1f5bc0c8298e8991349cc7548695c8509534f4acb95456209389aa40ee5cc3ca749e0a58c0d2b4d53afd1524d86d49c93acc978b928440a267ea91622a6d72b0fe2a53629eb4acd0f357b843a24b1539271ef01112a95b8f726b271fd5e0afc45454da6af72d24489ca263eb72bdf2b511163a1ea8a4e578f74d9662bc6b04bb5bdc91c4d27445522643fbdc0fd3faa29ecfe2628a3fcfdeec7054cfd1f7ba7b0311321d32b35b81375d36bdcb729c4c5321d50ec713243acd5608749d3244d2f26d533f498548d693cbc4cd3763a3e97a1d3e07b2aa44a124c9f1428b09159a7440ed2a68b9a09ee6d1ee5b8285667f166b7122c729ccb5d5882627fa19529ec4c7d4dc13d9fa53435bc7c63cbc1624cd7e224995227e98c4d3347d6ef716e44e7e97abdf2ad (by decide +kernel))
     (chk 9 4 3 3 5 17 0x00c32c61e7fa56136f92cd2b7b98e18e752cc1119fa1d2f6387d1aca92ccc7879fe9921e9798e59aac08b4da174f7b8a143cab6396e3e48b53ac55a25ea92ccc75cd548a85bad4ad8782def2b57b8b52b45a95b213dd6607d3de9e9795ead7c8b9286579232ad511454cadc8da7a82ad63cf43e4a92cd6e4ac9d2d5622bc36d64ff4c87d4f850be4578af2dcab9fc4c2bcde7fcbc3e56e59952f71fe0b3112ddf221d66b1568a19565a5238196eb501373fb8a47035aa2a4fa842cd324687d2153e2d64fa56b31630336ab422c4c8a750d6e4fd545649f5b94f152bd5af9089103444a143acd6b359e86d2d42dd3a5aacc1169d82a7c2d5569fa2a4f89f0d6b7aaaa42bd6b355cc7c7b94e53491bfd6e24e5dbfc9589b12ec3136991f56af70ab26656449fa3dd1a9fabc4855e7bab445857ab63e7b96a9aa0a226ff49d4390add5213a18d2725c8f95c14fd21422dfe4b95e8f90ead4f8870819f9862be9390254cfd322fa6f56bdc4395a152b52b64e91a8615af78fade0624e61cacfd023d3f9ec9d1347d2b7b87b83d438de9957ad447d5e2d5eead598549423e87fc85272cc4bcff3e91648974f716649d5d4cd2f1b62a874cab50563c045d5212a49f1558f9164f926f90f7b2a5e10f558f84c956c78990f1654cc4df275141899136385b9533f59a561432a5330f09fa6626ff4be4250617155685cc7c1d573a094e7c8a72a55661c4dfb31 (by decide +kernel))
    )
   )
   (br 90
    (chk 9 4 3 3 5 18 0x04945ba3f0510e56a648d24ab11ee5896112533b24fa56aa433891883c952ec92c53a9f841d1192ac48fa648d7ba541f4ab599f25892b2c424b3f4bd9245a5e0e24a54b247c93aa723c829f224aa7589f61e4644a88f4c9622873f252a0acc5b55af943921136f92a4fb257b883a6c2248f2c5371511a0d3234a62a05543ab64aa2be4a95bc4c414a189927928698c80a9c0c469e07d22703111673d89840d123e9fd2f9387d4f68b2510590c049aa9a4d4876291b197b85496d81a8b2524293c0492c64285531524af95b8142c592be52f13250c0cb312f80a7a3e50351489a5e1133d9f68aa99281764a50aa454a1eb38aa3297125819f2494a14fd528aade0ec314e4684688d4c963158f8ad2350148d6e7b8b7235011f60e2c63206946c549ec9424a4b2b0434ac8783ac421cf74ad122163b83a652a21e89a4f2513b110959a53a14d430510743d2111f2725cfa2e95ac912b82921204950959e9a64e1126920218e4a9d9aa169959840a8483a3e8aa221ee9b929f48a9569aafa1a47d41d8a8d0ea9296e4c91a4aab5f2af127579ee9fa3248c2b53d93a6a2c63214db69633d16ead11b192847d45c564220f2148cc553422e029fc551918a8091aa6cd5520958cb148781bfc485054596643c87c9492a56939523ea270510144e0a8d4b9fe3fc752351e0ce235054bc3c870448eb252362212f1f494b382bdd562345d4955eb9 (by decide +kernel))
    (br 86
     (br 124
      (br 137
       (chk 7 4 2 3 5 13 0x026c89284ab1568d14e932627d0871d48d2655e3144c8333ea5c9ea5297a9e1e27e2a9229ea64ab6384f5230f2bc87c84aca8654891a0c7d295bc549e8fa888ac91a3ecf46292b118fa562ae62fd1323dd6e4992129ef726c7bc7ca63dcfd26ca7087a1a0e8f94352d3f7ba645989192f434395eb709b9fa4cfe0fe54bdcaf25d2a0cd1f12294bdd56152a1cfe5f25 (by decide +kernel))
       (chk 6 3 2 2 5 14 0x0234871fcf710e53bf5214b44bc9927c938396e264932ddef25043887a462ea5f0798a233d6292a968873dc4c90e648a910e64db663071323cade4a0874f9331f24a97b1e2aaf (by decide +kernel))
      )
      (br 88
       (chk 8 3 2 3 5 15 0x07ba93254550f222a4853c1d193ed2f8aa1ec70a72ccb75264b030b3929ee8794e950611956622c3b9562ccff256384c916b35b88ab1d4e22ca70da4c885a648b2fa5ec70b33fa3ef743822d3f0ff238a93f5452992a5e87b1c3fbdcfb1324649cb2a56f74a81fca78886d5bc952381a6c3e8ea968b69f18e49a4640d6e20c872751f12328a0e8fa2c931f53e10e8590b4aa4a8ca4ec74ad2f47c3a8fa1f5169f8a892b1d1f4adfab908b8ca5a9f8992ac93bec45c64a0942116b789a3e27e277d9458cc862aff (by decide +kernel))
       (br 76
        (chk 8 4 2 3 5 15 0x042d132266d12757a5420e8f916879fe2456e3fd062641d314aaa44b42cd0b2ed06261b50e27aa1a269492998916af0a19173f7da1d2ac728247c97d542a74388a833d4055e153114a52f504a2a52a0a35fe585015953647d3d4a54128254a34fa13b5793697d96632110757815e9faa6630794a222bd1193cac31e4e262c73f92a97843d2ea9079a090ec73dcfa16527d114be4e5d5415b93b4be63210ca3b82e8cc9f15cfa3f8f67baa42a8ca3c8de9557836c0c4c6cb2144cb2aa44f95e9522290bdd363264d9b494a3e7baa454cbd2325 (by decide +kernel))
        (chk 8 4 3 2 5 17 0x049492c4cff2e43e8f2458b0a7b151532506695578a7c9ca95ca7c6396e1251e65e85a328f92a93abd3e12e592550e13f2549e060b2873e89f0954f9fe558ab22e2612a9f5cb1c2553f2b09f92c0c7d889d44443de5a911f58e446064451f5053127a4f4fe9489e9f4b9a0a7c4bd132c943909134bd2d4f45cc84459f68288b1c20eaf1273cc453f2b12f4651f578b93591329d6ea98a863a1ca087fa2257d154122cf45594e3ec4ca97e84d9729722228294abc9b21e2a1f6af4ba7d2a8d0974d85babcff21e3fa6c57cbe2a24a971259f84bd173f8981ed3b49cfb259091aaf089abe7e23642ff24a14e4bd947589a6c9fbdd5214e9b1124ba1c06f83a1e974dc952a3dd0f0e23792e4490eaf598214951523b9ec3d90f2797c9606c9 (by decide +kernel))
       )
      )
     )
     (br 78
      (chk 9 4 3 2 5 18 0x12541caf25a92a2612b92c4cff3dc8b3d83de6a95906af256a76189fc94444f644a6289abd5649aa405b7b9fc9aa9cd224f350f220deeaf41c9aa9d024785ccd49abdc1fd864943fb0cf28144d6e49844cfef755acc92952496568c90b3fc8f8c392c3d1910f4064e7fa466a0ce952a44a90e9d90f47dfe4964f350fa53cae229f0c3938b727c8cb0e6a7f841e7a41a7cf729c07f7bb0e4aab13593adc4494eff88861a4e9196f253fd930308cc3d2711693cbcaf08957916879a90708c9373148e6a4f622a70d62ea2e068d11f465255c893cf586325252cc811ac954b858c9cb912521d728b24a4d51987a7ec35b880a32813248d26c4d61ec34c54e1f692cf49ea4a952a44092ab35789ec9c53a4e92abe562630312981963194fd357f85bcb44bc9531222b30c312a98c9cb357cae26fd48455a4683892bdd624956e121c0c0453956c5284a6a4644422c9d23959f4890d24c893cacfa9f07d29e4e0fa9f4b91295093cacfa079c387d92a7b274cacd5e24e95c847b95e1f535878a6c9e4295c9493a66458534fa80b0e50c9d2f90c1d860b1264af9ec8c57857c8c89549170124e6185bc064245c1dfe1fe59a4f2148c1664b8f69f13556d3f4f8789f5789f918a7c3c93c84b7c0d235bc9413f239ea4a206b745a431f13e27d5e186bea9aa0c9c8b3fe43075c8839664a95691abd2f2beff22e2705 (by decide +kernel))
      (br 126
       (br 88
        (chk 7 4 2 2 4 15 0x09f0b32ac8d4558e11a8b9f95e7c8f94fc53a76af8f8c77d882956c721e82c9c8fa1e93abe4a951f218e95b688ab1cf93e90f619361f414e9dc7df2955793f455fea1012a8baec8d8e414b395859a2c7d8f863d3df60b36395e9592ae420695a15723a8c724eb31228a967292bd2b19 (by decide +kernel))
        (chk 8 4 3 2 4 16 0x00b389a2422681a4e9b5b98e27c29f1f7ca5693c155e7f8a703ca27498790e8f844c8740c9d0f57acc4090e9f48b145b94e6387c91e45912af12b64926a731d8a47d2549c4dcb4959564acab4d9124953eaf2268b30c27cfa8582aa44281f2c59edb5023e4ea47cb729c8b30e264a4851164490a550855ba4e15f2522ca72aa0475828faa120218eaecd4f927a7ca1d1350822556618fb31465521139e8fa61a860a8d0874f913449225492543c5498f631e492abc8b2269292e349169598e858284f9e481845c7e6a63cf463c4c22c7d8f98f0546ae45398e08963bed2b20a8fc940e71392be55e43ca74d475235fe176539ecb34450511947d2788a4a3a92582abc4c63ef912941449ca725464fb579fea11f618e9aa32fb889338286992ae53e95 (by decide +kernel))
       )
       (br 98
        (br 150
         (br 152
          (chk 4 2 2 1 5 7 0x041d0b48913548f73fd0b4a91ac9 (by decide +kernel))
          (chk 7 4 2 2 5 12 0x13f0834a952899f441d8e751565789f13eb3226a925457aae7e1d51330e57111121b5024a84d90e6dac87f9bcfa09f3a9172b61c147ba3e97848d02a7444638814dd3efb7f897c2d0548d154464e24e88a328161cd441c2290243abd221223ac4c899231f27eff22648916f712249c1d5214e5590ef713548d4f2714eff4ab24256565058e22ca110e938ff21d8e95a7d220f69520ec72ecfa8d (by decide +kernel))
         )
         (chk 9 4 3 3 5 19 0x02a49888283fb0dee40c95529b2548720a7b9054aa3298bfc64a44b924a8c9f28a93b3fd1922d59889074c4ff648b7a0e978ce9f24c92820cd50220eaf7ca841029f3248f57986a92e4ba0da98c648881fd36a90a7206229161a625c8bb257b8929029aabcff136619b423d5e41d2b618a714e95bfc26cfec336aa418e56069619b64a89092cad12b982d34205137c8f216e7f9a48131d563fcc33e48b4c53e10aab2cd2a037c948b4d9868150893c3d1913f4f98630e27114887ba448b226559fe956489f254ab5c8852bc7d8f92158623e33c451941d2f43d05578af45a7c3edfe9315610afb1cc877f89fa244d523889f255a4a318f918d291dcde41a7d5e45a54464829488b30e0a13eaf15ec3187597c833abc8798a844f9262229f4a89340cf25090ab92ecf47f936227253dc9ea62929f29524a24f2540a454e2268397493c14f722485a2254a448757887abc1527b2047557a448f26c870f640c8991e81455224390aa761926111155223f9f26b1153e4863d8da1023fc1d665ca544adfe5c92320f2547d5f0520a4148b2993643a0d3e7d15622ca10184d33d27e8ac4df64c51553aac7d638bb30cb7abc639f4b9088bfcb99e92f0ff4dccf194066a6b0bb1fe97a4eaf7d94e45889117191f53142d8e83a1c9f8672e5763f93627b07112fb5784a58e3fc1cfa951768098e958a7c1d1f49d23578c74ad17054f830e9e7fc652b0b1bfd275390722d87291192445da5e4aa6d4e255165c8989131961cd43fe470581883a7c83d1432a719ea2a5251125f15a2c4c21e0e7b8a094f0f48d5e2dcab898c2dd4baa16af9acc412a43a229593b8aa0aaf4f9f5f28d (by decide +kernel))
        )
        (chk 8 5 2 3 4 14 0x04b492ac449d4e4f4f98784b64e2da46b125c9392e8763c4c4d89ec9c90a067ba6d62558ab54bfc2733d1747d4c9251274ad23a7a4a7d4f92526552256990833ea7a27a831ac1c96a7af958abc1355798cba18c9f2573d20f0b25ca93e916b912d9c95253c96bfc7f987072da3e9871350823ebea1a2aff25b2706aaf132899127c98683893a27393ea867a0f29f2a4af9525ba2c54a56c3049a16792ed3e4589f549f453e925c6ba31c9f9ea840634499ca94f90722291a7cfa25681a7c1e68ab745c7c52eba2727d22d8f135c8b929c9e88bb69763e8972bc95a428fa2d729f05cadc9745a4e8994e1434ce424bd35860ff4fd34fa1ee83a563557841d23046d6a89f4554caa6028d (by decide +kernel))
       )
      )
     )
    )
   )
  )
    · exact
(br 130
   (br 127
    (chk 8 4 3 3 5 16 0x01524db0cab0fa4c8ce93a7cbb04f2760622c854f885549214cadc4ca9c4689516f03af9374864e95853c3caf2aeb0a722cd754f2ee6a0792a7135d1894ecd5292344d52b38cb48dcf43ca429aa5b6162a872311b62a4e91850e3a939415bcb4d0c7d44a46b50815ab16060a75949f5464f3d4bd372d65588b1d50f30cf629d3791cad524e42e4a950e1e29e472ba484fb14a9272314a991d3c91d74999ad345792a4f98a9391629e61a8f2d4e6362ed27061cb54d57d52939f55508db0d3e53b1657070b127e0ec7 (by decide +kernel))
    (br 131
     (br 91
      (chk 6 3 2 2 4 13 0x03fa7429cc34de3626caf4ed1b11657d2d2d5144d95ebb9190f555392cca727e4f0d2965d8b1234af53c9fa390f2729728aa5abc4395ebb2732791c8444d294851692952c7 (by decide +kernel))
      (chk 8 3 3 3 5 16 0x02d52d1275fccd2324699aa245a9c91a4e97c842467d5790f5394786cac8793349449c7d4961ea8cbd264ae16c72164ecfe91893c8e1e42d3ab3042d0a929374912d4da4e5910b31cdea924a811332124e3caa2458429327999c34fa1764c9f50d4a890a1a7d1063cc94994ea7c2be5641a4699857897a34af90b1496d45162032114eb5a672b2430f146879068d9164a53d5155f232028792f43c8d4ba4d5226cc50fa4e91aa90a92e6b291cac1bd525650f31a670d12b46e16af4f85492e9dc3c9f15291a16af59b0c24c855492d4cc8585843d52970619f55262a9c449322166192e7d54abd2f09697699aa50b15f273e90f4ec894a58a9f0fa96a7227caec2d66959592d5a533099d6d2f1aa5a938979e9f430d5e5d96656c7f5a52f54a64b11614ca66a48e2576729512757ec29791ba4a7257ad61ac9 (by decide +kernel))
     )
     (chk 9 4 3 3 5 21 0x015b324b199a761576929d532de4e45c35250e64994924d2f4356213246aa5572b08d1f493495625b98ac725e458a7a1ca707555a3c8b495ee08522cfab12ed3e0bb214fa23e4ab16383dd6aa0c9d255bc0c9998a50d5e4990e2aa3ccbe0625f2b02691f1d4bd2d8688ecbe4295ccc26b2f95a8c54a4c5a932264b5a6c0d5612f8ec342a6be5f96b4d53b50e5f211334de1e155afc7537325297b8f71e65f03618a92424bca961c341ce8661936106b5494675444ca764e4a52530d4d49e6e264a997c0d6e15eab2dcc311a428b750d2f4a56a5c8b74ec0c49e6a9687d8ea524748d30cbf43cb72649d81aa47b8b5253694b592951525c97e4e893d6d6e9f31e16152c32dd2789a5c2356e2158610f5ad3425e978ea6a22c92cd61ec3079558ab7bb2461956a713211e8d8b26d4756a49d2f29c871749946927628469651b4eade0624e4d933030978f68b2a5eec324cab29e423dc2adef5b4a89d1f4538f2c918a47a4ab74fa24265564f5776194749d2530d3e0763398a4eaad4e09d8ece53549427d3211e4f90f4753c9d6e2acb76383e9328f11e4bc3c4290e2c28f4c84aa3c9724c4b92a42a64b564c2c0ba40a3d6a539321fc39c2e1eab0e624c9d1934f2be364d5779993314f50e6b254752187b0c21532538459267f2648f8d84cd3c8f8585b50a4e94f1b42e1eb77bacc256b32a53d619564d53929e92a73574f442cf7470b12acf6abc9d3e1870d26c4f89fa7b144f53b2753949136605873d494858c59e836a6e9e93f61496de187494dd254f5532f0832649f9ea8a9bc9d6f23 (by decide +kernel))
    )
   )
   (br 127
    (br 99
     (chk 7 3 2 2 5 15 0x020451d0f46898cd55256887a364289bed1d03c8d33124d13224912551a40a9c43d1950d060ee94d05265392d2a61be7ea49fa93d048b29c13b89947572a65a8ca4e94bec9f91651e5a505574fe525055d2a63b438a9270a0cfc833aa772d29e93856d06aa7da7f2913b8986f2351394aaa53cac4992b44e532183ac410f414683590e3da355a1071541d62b7 (by decide +kernel))
     (br 154
      (chk 8 3 3 3 5 17 0x00673f88799d4e5b9768d244a30852ecaf112a321d1a48a7c468429fb315591b4f862a62b70cea723cbf21e62a625181ad4e98aac75369129f6188913151e3649d5e51a1eab7da7448c91ce4fd2834346c895ba2c1d6e26195611e2827f4fb0c53cc391a868b13f49d3efb46ae4879fa8eaba0f644a14318f74867e7ea04a38f695ca42dc91a629f3591251a35861868d3154e1acbf28c13f23b1a1ea3aadf6a9021cdb31225235b97e30c8305f98a47030da7f2bca31ec5ba253e04f9c4da44add161b44c586519f65f9341d44d3584a662a19f671558ca479065fa741347b35a35529913143df64c94e951327e926979868188757d293ec99a184fbf5612648510fa7d0c9513e5dbee46b1 (by decide +kernel))
      (br 144
       (chk 8 4 3 2 5 14 0x00d73b45a06afadc5393e81aac24eab11e42adc7d26d129923629f1b55ebe4f89f205576296b9385498b1b08d54abc53e365d91baaa4e62ade0e57c2daaf61c1e7e0b398a9fb1a8e5da362b29272358fa132a94a44c90e2a7392a62694adcabad75f49e7e5e4aba735f26e9ec9c7d9184fc9c55a7b1322e2a1c54b574ab1a453d538da96b70a7d6d658dd7e631d21e8c8ad28eb2d862609d2147d549f64ad7ca4a7b27466461fcbb2bca325e3ea2c5253d938ad8ca5446a7a8eaa62a2524e9328b0aaca55a419324fadc9513e95c9c2edf6b3d7c07db0aed2b27d3294aa60eb1 (by decide +kernel))
       (chk 9 4 3 3 5 20 0x013298c75291438e94e87b0c4c9168794e52646c90b7268fa48ca69331b648c31bc0cab74ca163a16f1b27c9330d0794cf44be2a30d4f9687522c8d11a5aadcc9101235795ba663b1321e53d318e96150e262dd318c853e86619ee52f7046a0d1e5392d8992d4a646950fd4554796a7a8c80b4bb2ca344e88dcf4fa850b3c8d1653a864985961a8efd9482dd86ae94efd2163a04990691aed479690b50c9ec8e3b594a532b111e3251d23c93208a590723d92a7518348af8e91a8f0a9d34f698a9ca37b8a32524c532f755820efd6188ede532af252a71fa9da3d622764c9f4ab2149d4a4b92165c95a8c9294651d46cbb2f20e8da6e5da4ea3085d9e4687a4e8d896c8d3f49d1b83ac53e2629929c8f2868d92741c91a375998b243d91ea1a368cac489a469e93183ca52b2b12321d9255a9a1ed2f0ad7b95197cac4da4e5588954cf43f50e85a8f431275446b5393e44d765455226c992a49f0a9a6932a76188f4bc1eea947cf56e216b7a1cfc186a726cb77b93e5fd6c95ab69ec8e3a2b487aa422e1f5d01bc8b56d96364ca1eac82ac9f5b97ea1aa254c6d27a6aba14d2d6372722e46c9099534264b5326cf0f4f64e49cc9264b716e43c2e47412365955bac85590e4796ef727ca7aa64fa8c36afe161b4ae91aad7e8aea76a20bf85adc26616a3aae8630cab2653d0a726d865b91e5ed5155bdc1d4c33269a55932a1afc55912a354c76621565696b394ad2315a28d525a97f310bf5ad0e3224e9795f266861530b4bd2b0b3412f33d919031d588548f25ba34b51529d2644751629d4749cb74f552a4dac1c93ea491741141a1aaa50ca99888726458d061652cb1162a727e324ac58c7586899ec5194916319b5a829ec8e5303 (by decide +kernel))
      )
     )
    )
    (br 142
     (br 133
      (br 99
       (chk 3 1 1 2 4 5 0x0266938b37ba2ab1 (by decide +kernel))
       (chk 7 3 2 2 4 17 0x00672464cd5e9e9f50c262c32c4abb39435bafc2d4975fc9ca30995b94f4dcb1a6a620bf44d5b265629c8995b939275873f0779ca5c4e53b6496e9fcc61a13a4cce453d3faca8f312629f92ec923c9ca3294a62a0adc29a8fa7ab6b181853d6e58a733f25d319a81563aa3cafa6ac65627457906991394992247932579514b93587b244d50a29e833e8879f51e2150e568874cac412f3f43c8f4cadd66f7 (by decide +kernel))
      )
      (chk 9 5 3 2 5 17 0x05c9521fd2e53cfc53cc41ee8e2fe4fe5d479f94791a622748d2c54eb70ce44c9b2cc4dad4b92a52e25d7e5883a93247e5c11ea5dcc672e963475b88d22446ac448c8d4ea654f0f17f97a76a58ac96f5f4ec75265471025893325898b596e8904093246d7e669714e4c835d7ece2a458d7cfa57d6eaacfc4fd3a3e9525883fd35564cd1c27f7f4067a92a9f2f8191b4bc9712f0307b1647d89a7299a5f3f9090f04ea5f3f42d54b12666a2b7334e53b2763da5e204a72e6733f2d6a39329c9334fd5b97a6e545399da2697868274e21b47b4290392aa48920645a824e88554a3427f0f5493f868a953e069917f97a4a2a499234898d89fa6677359885b95e8ca7427f4b4d64a2ad0aa924a2266546c8b24c834cc87428fab108192c835496e9959bdc101439534d2a24b92254aac92a6329979512acb727c53aa24f956a19ac10a7d2049122d3e53956a191ab112e25d565b89997c4e1e0fe93cbc48adcc30a950d3597cc44890e2147f5b87d61a5d7e0c3978b724cadc3e76a944ca6a729494d2cd565b861956aed466253ca8a9eaecc65f032260b3a1552a8a774f2bd562a22ae06a95765f2b099d358643a4e5596e25e711864fd5f97956a92deb29d9674ecb70f64ba36722649fcecab2b42646bd1a769fadc4cf029fa775f98c344c81554f0d28caf2a6b2588a7a033114f5066258c0c8790e80a72b342cd5eec9 (by decide +kernel))
     )
     (br 133
      (br 99
       (chk 7 3 3 3 5 14 0x006b46c4d033dc838a1a56f70adaa91b0727eb3949278693f8c93f1462ea594996eaac1c41cde55acc59c95a927d0deb383cb6824bd3712f569bc3e90b5513e27e7f338a93f29a4f844ee2a6a773f4de5b1528e59e9b2729a216aa468955d85190293a667d2553e2873f56ca44a5434ed47a6c65f613f27e325361e93bec49d294b4bb7dace6ab1 (by decide +kernel))
       (br 91
        (br 89
         (chk 5 2 1 1 3 8 0x0589524eb0c12789cfc73838214ad4bcfc8f7ba1e99 (by decide +kernel))
         (chk 7 3 2 3 5 12 0x08d16294b0c21a6494a624ccd45344c9072d3588d4b662187312ee53071622bd2346cbb4c843abc97618a6b0c9908d61932817bc3429a6d5766213a47a661a948b524ea1a65410a1cfd2e98ca5ee2754113536a65290894ea050e13ac310647a828d8a920652990569b532b55f87709d5a9ec9958c0c127979629986898a65414a53725e93afc4cac6069f (by decide +kernel))
        )
        (chk 9 3 3 3 5 20 0x02fc466ba46932f79a84bbde52147292be56a9094ce57e2fe1f0313209d9aa0c7f265ee87acc5685f225461f4c35984cd32ad0f74cad48127e4b5298992d07f9dc34994a54624e95c3499a5f2d4d49aa57297baa427e948fc575a889c1d2912b1dd3f83ab4de951262a4de0dea33f93224529265eeb34b84c90ab310d4a676b5479232044690224f454553520532fb1eec32fab51074a6261330d4a5357b93546aa44b95a3c94644922135c9bdc7bd1532b357816a5995e56d7656f7878975f4fd57483cb44c97d49d52264a325d2a0ee994cc9556c34132a94acd57e2632f04ca4f0d12b56ca52e1fd3f1ed66f709794a4ebf81b24102a94c84cd524ea8e523ee1e1529aca4b907d54a657e4ed594e485264435673e9f6bb2b4428b34a93256a8c12e4328d5b2f12e5da5a939f61f49586a6a49c5f81afc27f2948c94a5e4ca8e0eaf25e5f9f68ac3d929f04bcd48cc0d292cc53e724352d4a65e435354a52d3f83796a4cc352d4795ec97b93e3ec2cc979abdc4ac910799793e7d9eead98a2a7eb261e0434da96a54ad64cc5155faac3ecb0a862650d7da3c47a1c46936428a8ad493214ee1047d548878195b4d7b93e11905adfe4f4d86bdd7e29a5aa071949e1e2be4615f2743e2a1fd0321a4e92a20cfa958852741f696a5283a69f4ab479324384fdf67f4cc995684ecd61ef75983ed348d0c389a4e7dcb43257e4f8fb57a9a5dca409d264fac3578a49f53f49d330fa994f89f4acac4f851cb52f48df6a882be369fcb52f48ca2a7f2b6194d5a81769f236c2a8a574d99c3425296a8efb3f88d97695cec94a36871f64ca47274face0eb1 (by decide +kernel))
       )
      )
      (chk 8 5 3 3 5 19 0x053cc32ac991572bab6a7d1c13528a7d4f30e9a1fc91559324aa9c6195a4f9525592a7ea5c98b0e25ecf2704695a48c342636786a6e874965e4d48d4a562b709f29d2d9396e578b104a91b3d8795e6307d2367a97d3451a1c20636b72d6ae95e9e8b725e57d665a9913187a5e57ad48d8af25e1ec312e06da6cf4a3264954fa5e43a5b33869334e4af9fb2529b312822be5bac4a34c4c52553f2981886a54b1098c053da694b46a5250529629297e9e455c974fcb421e96ac453a8dfaa5abe570715e2bd2d95c4c27ca721e1a44c87598c59a87b1294dd3d8d9039c93b21e6621b3d2a64e9f2eb2f043cf54986abe0efb (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 127
   (chk 8 4 2 3 5 19 0x05485760690a2cc75b95518f194ad6231c6d55921243014c91f4acab27a2e4ad2ae4213d47af2aeaa297a52a98ca0224e573f11e2a45586d43db494c649981a5e458a98d89795aab9585bc7d2f46e6a46c0adaf932a9abc4e433112b23d534d5a889846eda99555123ea9b3127a9ca564fc45adc851d4ab26295a52a3a6eb526626ad7cc7414f194045a94e81a066a4d52d44d1f8892125a22255c4e7ea6aa5036485aa6b035b8444f7194c49fc4c89c0d8650c2a6822431153c4c53aac87adcc32565bcd5f2c516a4692b50cce91a4ae9a3ea25526382e516b729c95234ab2663f05 (by decide +kernel))
   (br 130
    (chk 9 4 2 2 5 17 0x04bc97c1c9d90197aac80adc1d483494fa42c3d9d49d508283392660f0b4a84493a7321a4edf28704bad61a44c2d9213a5a91a8316b5322486854a5a8392a8af91252665685a5d5622441d8ea2d8c5161a435274969b433e56e59abc13d46be4972569796e2dcb12569ba763ead5f225eb72a52e9b163959f24b96eaf15eb386897cf51221c5a846d355e43aac22d2e44952b731cb380824d36f910124e5e43a8e57aac3e5034d95eb72cc225039396240caf22ca95b9669d92c7421b3baf8954cd4f8589393886c2d661bc4687520e0e44a2cc708b4bc0c22d3ab35b88d42ca90d7cad0b2e91a9540c14f379751d23552236068904951e87d1d0b5aacd56b9045ce454b250f9089ca7a9db15f20c64686337d7cbf1d48312f4b9464998a4c8498fea922c974eb2422d2f4ba0e2bd67552729ba7a9d88d378f95f93b5789797c749d93b41d2f8da660ab54917334ed2f8e9335dd670f86889284869269aa7450512508b740c44cd53b391432766a90c3c5ba8294852d33afa5eb74e827667694e61a7cc764a25e8d89d2369a4cd395152f8388d50c972250754c844e88b2a65165e234aad0cee4d4bc345255324e368392187a6a99ace02c3 (by decide +kernel))
    (br 98
     (br 124
      (chk 7 3 2 3 5 13 0x018e768742d4515a4ce7a4aa8a85c4c8fa4a2433b2730b0b529d5a2b5399e93b92a1e2611186a26b54955eab13350e1e9283691a7956906262ad26c266ad4e54743cf456c962616a9c8ad9ec4d2557adc53e665b54543cab2849b4e45d4a1afa7255a7731899391d4509369cc6e1a1164daa4a19a83fa8c9728450ce53d20e4ac3 (by decide +kernel))
      (chk 8 4 2 3 5 16 0x021a489dc8c91926e1a8161cd4514b943c834692508a97a2c99ce489ab61a44c1128b5ca269b0eaad638afc94b529c49523132e6060fe116263da164ea4429d2548a1e419a5661bc518c643a342dd3a538de811173b21a4349d45912195664355221a6f2cca9369190a92ce7e514c74d097868da874ed024f441d4e3f92e4d94625d5f0d46a441364ecfcaf868971f440a75665348925c7f54a0c4ce4a2366a9dc3d862265cc0c46b1c5cacc378892cd0624b4f87b0d571104ba0e7d8c654966af04f20e3babc6f488814e8972bca346b0e1a4e533093a26975496644b0e5a4d4b324254abc5995a4a93f9dc344b44bced870704391aa712f4ed224e91ac32be1b270a9434b357c7c15291514ab9696d28a3ea773d90a060ab9e95b3f12ab386c4e22c9 (by decide +kernel))
     )
     (br 97
      (chk 9 4 2 3 5 19 0x00b34cd03abcfc1fc9b2fc9940cb3abcc4276aa5084495694cfd2f25d112074d54a621032f93f8795e8159c6454a064b9034d66255caf4d5670102150355588974c5922fd31136974dd1b4666a2333f2bd6606d5891a4ca0c389329ab256a5a5391594d5369ea322cf6b0f6859ccfc4b88b1eca942d344d8a92650a0db1b9acc413299da5599fa6e4f6622a6322642fc9b277674f5199fa624f15e4cefe7ba6a36b503fa049942a6a5796ab38e88ccfc972cc4f493d85199f8aa9952e49d665fcd449d3b4867e2049d2e47daa9274cd3712e41a6e872ac22d373b0e24392e9ba64af0f6bf27f2f8e82a63a9921c8d10e939f42667e2bd666564ad6230d0b1326aa24eb30cb119acb4206aa28721435350da3ed556a0f655cfc9dcbd6351caf2fd222661e4dc4c666a5cfd1b44c5f9365496e2a64e2bf5b9a87d2a4a6d3e5e98c0c21d024ca662a6060fe87a04999a95eb303dd7d3b12eab2a250ad299162509024ca1d379f827cfc7ba685493c994d4b7989662ca89da54b4e44d9024c90a9715f4d4724ccc4cbabe53a267b132b34ec363b251424d9322da554a1accd5334c6361124d8fb311315fa6a428589f4851d53628b794c9430d8e83e912690ee88a0c2ce2699a062c47522444e7e934d90353c899a95f53d6e2247d88c764af9 (by decide +kernel))
      (br 100
       (br 142
        (chk 7 2 3 2 5 14 0x021e6b3f4c49721694844cf64bc34f92cd5e22731097cfc9acc47d81967010ca468e215697cfcb34c53b5367b0d43ad45393205bc35215a8b7234ca8b262899dc2d56e46be45156eb302cade2680a150e5490d11af94ac7742cb32a55ead (by decide +kernel))
        (chk 7 3 2 2 4 11 0x006d3282fcf6599570b29d2a1163ba5d0713226afb4e92e18d6b0b17d5aacc0ec7d2b56af957847accbf13f4392259adc5992aab0b7a2cec4cd3ba19525596ef91393ecb34a8952b4b33e8752a4b357898966af5ac2e270d (by decide +kernel))
       )
       (br 124
        (chk 8 4 3 2 4 21 0x0b705bcc448d548b99885538fa4cc4c1275543844c9136917554d91a0de49a9d560e2aba668da5e454a41626d53858a1d16855b90d4cc744450e1dc244ab1155926a19522ab031fcab2644dabf292ca2ce7b471564ce9a4c9362229ca3689962949bc5d26433a1c9baf93346e8e24e5f1d23a97cc56f2503d1fe26af055ac626578146ab9dc94499228584ed6249a6c49a22a942d57132a649a6b3186a54a48536172ba29564c96e2dd45898979269b564872b4156ad89ade6212b444ad4daac41ade4a4344bd2586abe6a04d65f378691a9312626a49a9b314495aab1134be621326d5091a5693386adc4d881cc512568b726cad50a1c4496e56abc57d518890a4bc932a64a509f63ab5 (by decide +kernel))
        (chk 8 4 2 3 5 16 0x040cb324a10e8fa5c7b2ce3a11e5f9373f2ce268b1229ca3a99049e4b55488651663aa70aacfe262a6c78f81ee671d49c25c1e4ea499ec914584ba2d334511d2e4eb5528aa78683173f99c751307b3a9124cb1c4caa41ed3b31d632109b49cb923a549132f3a93303929250389968a9959ab422d5a126539030d40e3a4491d10d225038ea2d3608120d2e83c355eb5166554b38c9320429de4ead2bc23b3336888bed35264439224d9ed3a091899ed354acfc4cd22a292a5c843d555f071325087f569354aace1a07ba6abc95c4c57c870a69b4994d93743cfcaf8686d50c756a17f352142ce3286883952369670d4cab415a9b0f683a061a54ad56f0b (by decide +kernel))
       )
      )
     )
    )
   )
  )
    · exact
(br 142
   (chk 8 4 2 3 5 17 0x010f1f5bad48f90f27f1f55a8e25eb5ccd4725f291434fd0f1f5b93e95ab4338fa43ae22dc9b30694a8e991331f4d56a256fd4a4990a72c91650a6c2c49953926b725ec91324a54e95aac16b4b55c999ba8e95a5a2a655ac688b1c55a8e871f56bfc52d6a9aa560ab51d5a6496f554d49914e5bab25f8fab581a1e14ea8dac7510e3e986087a8a8ea1a6416e892a6ca15eb7264ab8fa8ead1264a56ea108d2a5927d7fad42850afd89cc444d42264979564f845c4ca75ba145395e272ba885b8d0caba782068ba195f53a14a1c54af8fbfd5b3d1561fa54a7b23538892fc22ea62f2448ce42a468726e7e2c4bf9ca86ad08b27ebe44a46a9cf56e1171f131449525fadc5f8afa864ccfc8b27a29ca126686871329b5bab65e135b493d4c44f96e5599d5b1f63c950d (by decide +kernel))
   (br 127
    (chk 9 3 3 3 5 21 0x0146a921cb7324ab0aab1112538a722c7d21d421f43ecf562850122874a50f45cf56211f9eac51318c932ad4ea0a544f8ab234938992a48813ea0d5549ac9d52911faca1427c93aacc49108d43a55161624693e9509fc4d5646d4143a154e29d31096d3d62499d4fa2ac4f5414a6868b32a94aaaa1956a728448a6490a369485d208ea7d0fd3250e4c84fbf4a5831d1a8b7ecf5559da5e29c999ba5a14b4594e8d918469228727a9929c4ccdd6ea08c74dc912dc96a36991467d29e862771b28d571f09f254939e93294af62647d27e559632d4a49094657a8e9bd861615555cb5230ab43ca686fb8aab40ad31902afa0877020ab57b1dd1b2150efb519135492a14647cfb414788f07d90a2a8d1211a51f5c67a952044551b469024aa1c5da3e87cc54e20f2340c59e5248457c8d299ea3645457c8d1b8fd04485154a55e42952498bb4dc4f5358f94d94abd2f5189ea6aaf20ebb28c8aab6462ab2929aaacd636fb11b2370791a3e81a9d3e27a18e8756c4c31d1b368af28c6743d1a129a691a9ea1d5afb4ac87a361fb0f89a3e0ff1f9589b21d5aa75584567f131faa6a6b1b2270327e31c3d6e4c41b4a998c4c14e57946fb2ae4244428caf98d7cab8989f91a533d15e51a522ad2346d2989c543495e8d9473561b14176b78fa5615e4a8fa89b1490a5e94a6e3eab49d8b0d66822ae6a3ec7e2ab5 (by decide +kernel))
    (br 97
     (chk 8 4 3 2 5 17 0x020a7d09f51c355213e87cf492c148128c75508414873ea9d630710359833a9d422271b4143393b4a6263aa0a9754894a46a911b25e9a459234a53f4ce7b2121c22c895492f054f83a8711a529428973e9129f29d460fa408ea970fa3aa2c3c82ad150245a84a3895c869a246874ad3b9e91b4e60a89579474a450a725353b27caf26c123379ad3e9d84f4b8692055ea92867a13e8b25c93121b6a24a182c1c26f214f9261f52e53bed0d87b1401f52ec590a5246e62fb87a4a26690a529cb154529e2bb139f92b4c4831269b5f836a0d6e1467d284b757c94a2a361398d94595a8ebf9fa6687c360eb5 (by decide +kernel))
     (br 129
      (br 137
       (chk 7 3 2 3 5 18 0x01ed2513156b24a28131caa52a19524cd4c4490a999522449b25d164cd7e3e1fcb19331f57e7e1433da45313265ead0428da44a1d5ab5928a125e9b82818e7a828f26d3f442ab48d62adc18e9b08721453a44998f89e9565eb75689e91b2f21e0a4f4a9a5e46add0f31d8a05b92ead326a699c7d0f29dfaab (by decide +kernel))
       (chk 6 4 2 3 4 14 0x012aaea34a327297a5248e0f3d0ad0794859556add358fa6e9f97e129a9d8d4327d3597a4725092ab4c52a53712554e3eab91a1608d3cab4a12fd6efd (by decide +kernel))
      )
      (chk 9 5 2 3 5 19 0x02ad3b4a523a18bf85ab42ec979faae8d8b524497a76b12ae1e2ad8f0d18e17e7b24cab54c9421d2f2ad925fd391d41bd111ad5a3fcfd8e87b145392f87a4610d9ba169f22a6491a324aac44ab9e853956c989c7c0a69f2ad139da5f0f62887c352532444c8987aad6a113539472f45492a2b2342c56c7f9ba162a49ea4aaa98f1142e3e2cc7f2550d87a5e2552598a7d5aaf0f642cde4397e48d4e4cc91a9c53c356a12a92a66ad17e54bf44cd0e184a74ab153e10d46916c50998691ab512591ab56e0c6ad12ea9244928a925e972248762cc412331cf6628d08925cfa43c1429ea14360a518fd1769e9124948b7e8fd4144de7a893e843cf5294151b232827d912a36281f502fd3ec9189e4f4fd27a7e9027da08379f64a7db152a27a7d22c8d1413f4fa17517310fb869fa7507f7e93654a5e28e919fd2f98c941d4de9556a7c56a6413b7ea860a29f0b27c85bf50d13795813f6992bf64620b4f85cec874aac44688d988950811ee164392ba294591c352558ad422d8a4348d5a88b265252d68ab75795d0a7a66959eada4f64a4f5922356f0509721c8926ca311240abc859e8af46925126539173d0af43cc99ea356ec512f5788b24c31916a74cd6e254af4bcb1051d4f8da7e3ca1caf3f93197ade4aad14148e7248d9d929234e53317e91a7e9d8204df2357c95624f4ad46c629425f9525782c50e7f56c956e15a8798bf62707 (by decide +kernel))
     )
    )
   )
  )
    · exact
(chk 9 5 2 3 6 16 0x05fc345fab44fd8e18f3f09a2feab357e8aaa2a9ab1cbf20e5fa6b2786ae44b576a08f68a8599fb5526e091568952af0b599fc558f13088a6b0d4e821c1d2a1070d5aabc147074f90d5fa4625ebf2cc48c2c59c8e262cd0d043c7d07436769f2ac9fa26a2a6b2f27a21c7f2a67e4f66a838870773faac162a73b956a913243acc4358a9a85492246b14ad8aa7e4f231fa11aad8a863cee1564c9dec25f83ba767b56c9c91a5e37c1e1a135434ad93a8d3e28cb51214fab49959c2d5ec90754ecb3868758a812757c358afd4960e2cd0d1fa838970439de4e2c4994bc879fc1e1a12144d022d5332759abc7e88a9151dd47272bc275329786afc2764e2647e92162ca44ca42a383890a5f3f13b5658a4e8c597c9d5e9f062cd5155496602ad034f2e66ac590c3e1612111221d224e90d4689096143a7c914bcfca314f90835a9c97979470362859abd035ac1c0b99ac849aa433b6285482253e6491b4f62c862a92c3e22c32524a5236486b2224eabd561f4a2d94af8c32ae7e30e0f1103eb248d2860f295048790f9392741c8348d5e1f5461f5774d9081573d628a2c4d5ac9445292c4324ce629624c8af56827b4544b2419cafa28ab5ca34949f443c933f8675192743d5ead4f9110f64c956468d243b248c93f56ac52a2c517218a855846a7ca6a7eab90b165a1112c52a29d52b51464095e3a88d1d5294f8a921c1754749c873f8909b4ce115a3c6d2751a7c4fa9d56c59a88d2632d4844a90e89cfc2429ecd5024d42d1a4a2c550f4689da9b2113b50d0689cfe22c52ba9f894e4e3293851d764fd4c89a873f8582e9f48b90ac58eff (by decide +kernel))
    · exact
(br 127
   (chk 8 4 3 2 5 17 0x048d1341c9ea2a9f891a7ec783ac41ac874691354a061e4bf21c3c90e81a355a4e84aa9f0312aa7c4c9327a50a32256ba6d0a987daeb1d2b9e8a798e95cf63e5155d256332323210f9ed753f4652963c549fa4707588ad64a2c113b5a04a2a348fc1606574ae92a8d12a62a2b1113e2572389c142aa815095b1d559050cac8d8a8ea9a44e7ea90c591a270364847c9f464ad91a7ec7048e8a4ac65079484a90b3d82cac9e8951b63215b3d12b1991c0d62a7018f55455622a59255ab45592d2ad92c59f8c92ad3d316464b4aacacb731cb10aacae7a958388d08946c4c54aacc525663412220ab9ae533d246a32fe061ecc548e56085509eca958843d6e5387755cfc156a75065698c0e2644cb11295098a14729988a12e4c514294a47054fcae0ec31055c90a4e9424f4ae89129eb92867b235895735 (by decide +kernel))
   (br 131
    (br 130
     (br 97
      (chk 5 3 2 2 5 11 0x09d94d4521e4690f4b97e494c5324a14ec8b48d3e2348b5784fa368b2b (by decide +kernel))
      (chk 6 3 2 2 5 12 0x0af12a46ae45393e585230793e97f2515524b614a9024da862609f92a82955782772351d2b255ccac5c8a11734963adc42c5894954c4c57cee56c9 (by decide +kernel))
     )
     (chk 6 3 2 1 5 11 0x1594a452c21d4e21e91275873d62a4b0d157929872b0af59c4c5498e05fcc4c595966c39492a4e4a6ccc11546c355ec3505295893b25a94aa45055e61acc0ee4ba8cbf61c35930b (by decide +kernel))
    )
    (br 97
     (br 95
      (chk 5 4 1 1 5 10 0x007d58c944ec2c464a18ea161198ecfc10cea4951d4a4fa414da4fa764e9710b2163b31 (by decide +kernel))
      (chk 6 3 2 1 4 10 0x0b123b2531549405314653d44c4650d11942a9d62988a72ce262fea3a74b92848d4ba7a166b928458cb725c7d5994e4e4539534f91c960b0f (by decide +kernel))
     )
     (chk 7 4 3 2 6 12 0x014f2704bafe6e29e4f132e4c5063ae49b29d2791892c75474acb955845a4ab911f92c756e10e6722c2e56eb389c1499a9f0b26688a825150191a529aa0a9282dcab4e89d2a4895695349cfb251461554ea8a46a6b1f43c063a4441664b9224dc7e3a82ade26c9 (by decide +kernel))
    )
   )
  )
    · exact
(br 98
   (chk 8 5 3 4 6 15 0x11f22313222ad12a819361113ba255e43ad44d92b348639ec2266936c3d2a10e8d4153e57421633351359fc450581a9c8289a9e5058192144d055aadc0ce8f12d31a9e26236a728c2632353a7c8d92d13e12576579f49ecc64627d47070a38392f8a92d98c7c1f51e53844492a721d2b139087b2272d29a96a0a8f20a51a9c89896d45712ad294150f53a5441d2da0887c8d4e29e0a58d469f95a06c91121ec8941d3a44d220814d522938510fe63879aca309d44cfe49c154e41c83a043f91915f0790974579152265e325294d53f919ac9188d446320eb2d4a446c860ea320e91c153e112a34840f251a3652226233d12298c4e06c3 (by decide +kernel))
   (chk 9 5 3 3 5 17 0x02065890331d19057d7545ade064c513639d6aa47d191199f88b2ad1291b1c4ad5d80a329f27e1125580c845393227a7b64aa68a1168d0fa2dd161b52143b24aaa42b14288ca832f11b1322657a64a711357b24276a6a528b4682c28b899aca147d314c89955907554abc4c24f594c9173125e89c7d920b745c4c89c7d1958c84234ba8994b438488e641974112a1908da874c84aa7e90a655608b266869192d4fcb789a1c4fc9989c2c4394f1958b1e2aad16e2cb1b98a461365bc6e0207d2867f3d0b7afa5255933312631f2369097eb88b73a828ce3314fd3224eb755c0408589cfd6e27a8f55963195496d2dc2acff4308d27f3955d47b685b932a957687312464d48b2a6631f2625184e8a79fa6245a1ca3a192714daa94d45a62b75f8a148d63198183693147d5a80adc97a3f351631916e8f96255a3211f191631f9a8b747d19227870bb5bcd4b14598746636324508d2b729cb19faa44651f232b127a98b264247c8cac66a958aad40919b5333d1491b58e5262b13186a6858cae7b075088191f40d6e4fa2c7d30d7217657a7c5b8618fa7f2bc5ba2d3eb90594d516558a0853964d244d35862dd322272b3eaa6021922356f011231432b9e92328b211239ecd602a909ec8e3f035a815181a873d91c7c46d6e21eb71215ba4ec30e242a9c2be46991f55211b6192b2e69a8903ccf6ce8fc8c7d4fc045489f5b9012368b27e4646c2fe375f0a147e7aaac9e57074e809e9b562bb176a727caf08d1b562c78fc8cb1a46a192f46c5dc8d435899289c5493a36a49679089ec9ca494b49e569b036d8656a4821cb3415ca3495a92a958c1d2b05 (by decide +kernel))
  )
    · exact
(chk 8 4 2 2 5 17 0x01365ccd45fa431d21a1168f93e7926b2791a3a5197e49c569560cb2f47c0f70d25ee698a3eb522497ab56e0daad2257f1d438b593698adc10eab5b8ad5fcbe26c91274954d4c65e4c57749d7e5ae1e25c21d2591967555318e9319ecbc13a8dd6d318eafc92a170f5a8494f29722c9f24ab714f12f2f2de6b0b62b0c026cff4d596632d18695c945492f4f94646c2d15649134f52725f2124c2d55eb3095a755e9f12399a724b65e4e55e5544f97e4ecceb2938b5a2853a92a0a9aa2a5ea91922fe8d29cf29f11a4f916af9584e92e9dc3c4ea7c8b2569dabd4559b0c0f28d2743caaaacb0c9cc9c5ad1642b731e0b07 (by decide +kernel))
    · exact
(br 130
   (chk 8 3 3 3 5 19 0x027c3392ba6aacb1266a08978696d92adc9ba7a2de665aa8b2315629e466393e07b5a91a4cc3450a46284892053b255b8c727ca72fcb312f919671f16e17e4fd45234ec950f1d0959191a25cbf55845a748f8978ea356eb91162e56e29d5612a871f5671309f5c96da6a7a57e3a2747b5461a898a92cd2324f0d13a509520fe9a9429d05a9f46d4493a508eac527a42ae4246a6aaa9d998fea9929235344e9fe1a971514f6468ea4e536669b9374764a2beb34de26b712b2254fa68acd2d2b49646a78780fa3693f27ad92b4dca7868e289a74b28b2993275353a89a257e29e8b23a2dc45a5e1b4d1518e893aa5455ba6e95c8e5ec3 (by decide +kernel))
   (br 142
    (chk 8 4 3 3 5 14 0x0a7494bf2865fa7a4d87b5392591cbc87a4e43a42898a72eca99784ca5d7ead22658ab25f8a197e9295b2f2251943ad4464ad8b9a1a631f5f827e5fd161a8cab48697eb558c2c54843adc5a936ab2be94a97434be3e4bc2a63eb54d6622ad2f48c53a6627e875a89b2b65e1169b8fadc15699a6297a6d6a4fc3c5692e98afe1a2d497a4655912ad1364891226c4daa32f4b93f0f12e44afc27298a3e9d8690a1122263e42a1ca956adc2dece27f695465f2792b24438536b33d26e5e2329ea9a4c91eb726c27d395367a8c9134da5c0d72f51e7a8ca9e1e2dc992169aa1c40a9caf932538752169a9716e9aa5f315f89fc4d1904dcfd4d24a98a573597a3209d4bc351921e4ebf099cfd42266a3a5d3d28e549ed2356e1a22497a4eadafe4a2fd278c93351c8d4f52f98add6ac3 (by decide +kernel))
    (chk 8 5 2 2 5 16 0x043d1fa5a5ead2a4a301e64a9d62a1b350b51469a96b31928b53145bc845be5f354c47d8690da2b0c0f3490c0a6cb15a8a75aca36295a4fd34589739794d87cd4b294e5aa6b3f5161b271254ba1e5f9564350f2a48d4fa4621a55cbd22494ab899551225cc9535075151aac967f1314599945939455c8750b14d9224c967270b349ebe05597e7f432a65e5fc4e4aad10e5897e8c8ad13d2ec714cc9b9fc3626b509128a8b09140cf497a7a4f67f2523626c55b893a324504fec2995352f2ae4f254d44bd3a4884f1748d2452e08b9091b4d4a4914f894c4c892356e4bc496434f8789d22c8d5189ec9556c524a24ea2c35255b85f91e2764e4596f2587ad587110b75a98615a2de6609d3dadd6b2702b522992d56f31087aca424f92325c2469d48d654513264cc65e16e43933274ac9aa9a971333113f4c656b55fb0e1b0b (by decide +kernel))
   )
  )
    · exact
(chk 9 5 3 2 5 18 0x04aa4c91a9c9f15321e5e515274ae46246a383fa0c6f18c867d4344aa753e1554a93ea143616af0f628424e6ea715585abd2a24c24f2b43c8d4991642d0f57a558e0c737c8d0b21c9d59c4c3e8de3f95e1f50a4b64a09393c94af86916024e4a634f885859f48b4e83ea6645906c74351ab927a1254eac4a72661a48d2b42c935492b07b4bd0b86a56975a8c51e4854f9234ad0b097cae4a4941f64a85c34894e96b3b578af0953c8bf25c3ecbe7a2fe5a0f6b512562aa55f2b21e26c909f1598793e11a5a97f51276670d44c8b4d9211252d6470d11b13578c727c8b10f484832a51618f3322d3e8d2429d01e51aacc3c831d4854e44fd15164e44e53b3b2164b0d5cadc0973ea36c55259287a5a2255e46826cfaa9284890794b94251a348518a92a669d0c585abd3e2fd4f2bd0f1a52f458b92d68a0698785c91245a74a15f862ab7251c4892148d2854ea28a797aa40fb252e48393a1609722cf2b9468a92349d22c896288d508a1a2a7c4b8972253aa291a41844b153e45abe56029a4d334b8aca929d53a770f07d20c790f3874ea7c22c9f6290f27d0b20d3aaf15f455984e89d45afc64a5645cbc4aca78d91642d3b15b9594f274beaa99a7c22d6e2ccb8d652f4ed2e2aa99a748d4f92327d2b11a9bd654f0f0a9a9e5691a5e27c8b9d93925f495561611131a3523a2abe1ac3 (by decide +kernel))
    · exact
(chk 9 5 2 3 5 16 0x029299b1c525729f264488a6d144f97f279995f0d0bc93f5e477a6abe1ab506fa08af1314caa4236664c962c7122b318ec58a828b4d56a661a15f0d5a863a425983ca2623e9158932c713a4cc8448ace4aad13d274d2639132bc0c2bb43a3642c5133a2a4a4cd25938a2cec992744ee472557c3415b25898af86952b588adc27d391318995f2113f24426d2e950e2a989c44245521134bccc99ace1648d2715e91c4c4f8df3b958b72173190cb58a4fc5493b959332be432725e908911f5524ec6f2bd671309795f2b89c8c5aabf319289f4fc5493b5792b48c9c16a974a8ad4f86f488ad2624f966992d55f0b8a955454585525698a91c9459ad44e42465f5b9d939536662924f8a35fcccb52be1625421c48ab34d53b140ef81a695eb591c9c12a62a9cb72d61e4b946254534f2c515eb5ad64e09b8a8bf4aa6457ad6173186b2443cb09319ec8414721468a911a64c841d5932b96c2c4f50e093449be264e82ea7b2f44d4d5494d21c9d12e2253e1f552c913e8115e51a3427e94ccd3e8b43e4224b2727f1313b44e7b2f09d234634fa8e571162814d9fa5cbf85824a7d4bb245fcac4ee570f88aa42661691a5227f11898274d71142d5e42c88a16af43acd6a12d4bc9c4852f0f27caf16a1d451b1451ae2b56495915e5190e07d409d69b550afa6ad5630b2ca4ad2f09f25eb73b9289dc9c8b27c2448708b1770e8d31abc90848ccd0e0654bcbe773f62851642974bc4ee5625c8b41afc42cfa5193a46932af5ac461ac3 (by decide +kernel))
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 86
   (chk 8 4 3 3 5 15 0x012e8d2c447d278aa2e98a4a83be411a4ba2c459ccab8a88762a0eff1fe46a160a68b25d7a4c44c61e9fa4a93c4d077c89721e8b59858c96069b11722d7a1278ac4d317c87cc4e4a11e8b22a92aa47711f898f29b42e0224a831dc9b83abc4bc8722ca38a893a2f2126223cb393c548abf52d528a1c55fe14a97cb47fa9e4fd27a0a5f15898a0898a2c7d5ecb6160a2c8d5e52c45274a424f4789a663f90b49c12a6d4c91246cc5015282347f54dfe7ea1c21f0b2366280a951623c49d324791a8993c46974899068724e46a62858e2ada8d5f150572c4f9a388f3e4fa49d0f3f54a21c53889a09f31714590a26439463dc9d0f57c95f6146a50793da549d818a3c9da2696acca728d4a0ff274c5134bc2261653a8d5f1508f2643e9ed2f28d5e039484953dc9ca352c960ec7 (by decide +kernel))
   (br 98
    (chk 9 5 3 3 5 19 0x00549f43ead67e1532d2362f1310f4f4bb7c902c32067c91a83a1e23e6923492cbc1ba0e7b43d4a0f63791ebd2349b0817e91a98a7af91f227b154c52938a4b0f41c91a4a7c94a468afa5f2d83c5e261028d2a4a7a74a314643a5efb44c39828cd298a74a51f5f2979664ce2e81c1c819f647833a62f989c3d86a713925f154c529496261f28aa4a4553d494bb2f4144791b131f222c9123c9b89a0aa7122528989dd52978894f5f246a1e3e1414be4a46a7aa79f4fb0a79ea4af98384d69644bec8f91f53cbd2540447d255865e44cc5070fd4b5164891e4684956647bf52d4c48d4492d83c4e2e23c77043bf52252a162943890e3da462680acc4050e1224ea5a53d3d2b89aa4a59465984693b4b28df6273270a64496632f6d56e572513b294c48d08959a6254cb627170459030122454a63138bcbc9ea5e1fe4a53898be4a989c3c1029123c87599051f6adc95317c853a75530761abc4b626839f615348d2a1b51aa74fc53a3d075e88fa627ed3d2d05396c4c9890ea58a88ea8f14e43a8e5b072262e25b131074547b53aa58681bfc2ce2e96827662f9057a262e2a67f2d8989ebe50383bdc3dc44a2e3e4b529113252624b4da46a2e2611353aec938382bcde8b8859dd464f5171f091a0a2f1313a46a9c29cbe45a6c2bd318a86f9f851a272d8bc1d7a2372520a1dd469b10a92cc422e897e89cdb5054e91a29ea0c7d2730e7a29d419893d274a32bc2253b171564dc9e4b1309ec9d1f2260a9891309b52d3a49db41fd3b3192c1df21314d9ff1f03ba75470781844cbe4591341d4e910919285e9131f45a6c4db0d66b7 (by decide +kernel))
    (chk 8 4 2 2 5 18 0x044c235363e94f5048d0fb534850745e26bd2d43d87d5ea06a516a1534cc153113154933152357a8bbfc3e8828ca9aa62a94ea0652b0c49d137ea0a5aa621a465234204ae349164e91a9b5eadc409321ec8b5784bc7b91c14fa4d47d22489bf54ac70bcc9c894549b92893a0e7bb0c3f8daa726b2506193532929072bca7a6c56022ec226bb3ea7a3f95f25093a2e7d579ee5dc056a1f426ac729d12a57e857857c4d312960e8b88b5bc057ab30e24c543a991390952818a58b8bd9aa4a4b4558fe93a0aff2952563913054a3c9711f0b21e9b8994b0706942d4a9e892a928bcb442e2624b2d4f49294e9193c160ec759a54a68952254e9293613d92a6aa715e3fb0d6a4e863a547fa628b98e4c94a2947fa1e9b49d2b1526ab35e8af1f43f87d28c872c54b250ff3d117468fa4e94a8f87d2764a0af46b1cb344a9dfafb (by decide +kernel))
   )
  )
    · exact
(br 123
   (br 97
    (chk 7 3 3 3 5 13 0x014654a371327c7720c8521a97a464c607071034fd529a88d4fe1a13598a34a548df61522266a8d296362369493291aa48d838868d683917639528d5184feb68391789a356ea706d4f405954cc6369cc750a04c9163da155253cc4fa42e0ebf07d968ca94a3a9e88385a6a07d45aa4931267f22687083aba7d0a46d2342e0e10543d0791a2e85a264d481164898ea156eb3 (by decide +kernel))
    (chk 8 4 3 2 5 17 0x016246ca53b4c4518fe255664a50f3dc2c51bfc5394325256e6296c2c8591b1d56ce429cab2569bc2d5b2f0979bc95bec89ace17071165691ab70720f64c87d9fca5312532d8584c6068b15c7b7f91326262c2c2632785c351d1274b5298580f70d40d32428e30b49e3aad9c81b53542d34ad47d0d0e62633942c744c50a8695a0932f92e48947174b6870b2168b9035250d9cc4d6e4349f3ec24e1529f24ea34d4b62e4352d8590d2a63a0859490b4a93b254fb4fa8c4fa2c8ba169da4cbe29f0b3d84353e8e9324ac5e6b311323e93e435354ce3a26294d3c86cce16027e9b8123c9548cc52926294a4f1d29a4ca9e5baaf2d29a4a90a8ecd62eb38d89994f0d0b328d3396aba5693212b3312a5994641c9e1b0b40e0ebf (by decide +kernel))
   )
   (br 125
    (chk 9 4 3 2 5 20 0x0a343c8992a558516929aa4e8fa350d2554607e954a48516244a26fd24e86a8d664348aa4e8f854cde52a305994a1ab125694a4f3922a9891e8f8ea0f63cacc9f4cca39487f4fc8fa194b1c5294fe729507edc64e8fa5255c4d5ac70daa482bc8f24c9f22cc77e95b3f093aa6a97ed26521221173f31d0afd27e93ab62a12aad5266207d7e92a4c95a9cc9c15b074e52b318689fbf66abf04368e93cfc9f93f075fcbc7e94610b2f4d4468e24551242a8d3e0a59799c988a2cbc389b51544d1a52a6489081a64862be5e58c1c2263ca35028f07f2048946a8d4e2a5351254d55f4b2c51359810e8f2151352912fd2544ac1c1127923c857ea1a4aa8c0b144d1a5293e8f19dfa4a834a1a3fac49583857aa294c1c9551a9d8e252914d42695241c6d11e45aa4e253531435327d02991e48a36fd598b3838549264face4a1497ea44991498d916a98a827dfab39a89998a144344d1d5229a8599274968697a8227e6afd42a62a30da10a4ccc52f28d298393151d358da4a955f94d5052714a294aba194659a9a28caf83ca4a6a4f0d14654d41234a3a1cc4a19415885196495a5953250952a64a86c4c14ec2a2c9341ca249531598a786846cfe2b9cc794a9315448aa0f2946d2f0e253a6293a5f4d36afd5b1721e5184c90b3f54853ca5318b82a62b290a956a9b31147275f84287d115c392a8d4d91f11a489124a9c44551aa34e54f0708b9985b4ff0b11b179492b20d172bd3f9893304a966e2998db290fe4fd2b3183927217299ca26ad63bfc7e90a1471b6289944d254d4b114546a8d4e27a51a7c204a72a6369c96658abc9ccbe0e2a49ea7dff23 (by decide +kernel))
    (chk 9 5 2 3 5 17 0x029e50e771d16d3392e499131706f49c9c4492f1f044cd63a3e9529b152bf23425e9b5292a30d1aa310a5193b4c51f4cd295991b070ce4493646adc25e939e5465b82567ba6a632f47cb727d362fc8344d564c5372fc4ba6e5f9f497cce1642c85a868f90e7908aab1297e95299a629393b4396e154891e5564a4954c616b38bab4448b14bc7d53cf64686d4341f65e9b2355a2532f519294c44bcce55bf49392aad1314695aa38ba0aa71064282d60e9746d3644c89a528dc1cb71073ea6531538a8c1cfd214838fe45a1e8da6c8da9ca8a8c43c8b3d812e7d4d9c48d8386b4c8a75190aa99584ad3346d3ea312b4fc145496e51c4c2dc8f8291a20ea92de2658820e6b46d0244a3546a711e57854a15464bafc988973e8da8b8b9132dd310a34b8971f6269ba6c07d2a6572f11a9cc4cb17e96e23546a71fa9ca5e2a20be858eaa662bf81885a267d08b4aa8cfd13b4688b45dfa9586f5484aa02999bc89a568b47e1609ca552f28e565fa2c2834345a56253438bc4d562266f47c50d133ca3ea31f606ad04f8f641ab67e113a4ab489294952ec8117625f0b44d5b333e8b72149107989ab48915aa50a585d74526268fccc4494aa30a1a728fc4d5a9545a6c4291a2267d528a4a9442aa60e2266b5b844a94a4a3a40a2a8d51b0c1527b999861f62622ec320cab11a5887d19d494e54b0322411b2d8b957137e89b096bf6d683a5e54c4d5a22e8aa3e25d15226264c54d2251781a3441d154e65247e2e9551a9d8eff (by decide +kernel))
   )
  )
    · exact
(br 97
   (br 95
    (chk 7 3 3 3 4 16 0x0045cd5137ca0e98922408ea09a8bf3932913494044151145c814c636a744d6e0aa40923351d5330d1f425c8b1a4814e93920d2246c7b538a71179ca762680817cd28b05f4dd1b8684ea2e26892a44b8f67da26915188911232a8ca720ca91ec9b8f6911124e923131224f93afb1f6221ec9d09f518e2898f6892168107b86a069183b14486229aa6283a0a8508094e8da9ab71f2a38690a98a271d (by decide +kernel))
    (chk 8 3 2 2 5 18 0x009982a744ca9411a22246a2e439029d2456e2349151c354e274a5234914b48922c1ac1adf33d4b48b4e92253adc4489da2e9c90e5f45952a305194ef9869119ec6c8889d2ac7d7c9528da162648d054352f12f99d3c96c4c12f3f88a4616d89c850548d317c8a7d6e1a536067b20a24693cf5f215f274b4632b73f27e1a81cec13e912261a21d0d7ca071b139448fa48921969314e44f92e48adc4f91aa386c2c7ca46978ee4b93e9da160ec522e14f4e91b112431b053e7ea988cf42748d224913dc344862253a470762bec8795e4f826b1d4c93f0d8890a10f388f70d8388b22425c9f42d2289a02b713d889112de2685082a16b71ed2227d0a4bc1d8a2030744d3120a98a64854754ab3 (by decide +kernel))
   )
   (chk 8 4 2 2 5 17 0x02165bd148b88f85a5429c16e51c755b0323e5ea196689c049dc1c2168bab40895791ead85a2f134d61afb0b728cab166bd2665382a51e39aac9f8ba561a46c20f0d99c2c3e96eb314d5c54717628519264ca6b0b4a5f63ec126b386a02434c57dc5c2744493220d37a1ab496a4e9da6f11286a79331b8692d2b4994160f0b18a28c62a0c9986841c366280aad5e1561333eab6168b96e80885a2e9113385a2eb32ad8b2d0915584869eaf2a407e9548aac9d1f63e92a55ab4a786293a5ece522a3097225312468a4aa66161469122256d1411f397ca6248b162e09fa2e22c52f4995bc362642c51a74ab206519565ea44a2ab421b452153185a365bc4d018e89ea5b1b1532ad2b4b58a21651952ad8ec4c4c498c749892aa38dc05febf (by decide +kernel))
  )
    · exact
(chk 8 4 3 2 6 14 0x009da94bf14a1634f9f536ad92c1c4553d475311f4227397ec1d5a1157e8fd156224ab95c467a27e1f53390a6293a473d83b1586ff09dc7c99d0c09b9fd66873d56898aaa8aab61a9a89d81fe7691957314d89b5793f2daa950e262771f27c89cfc3fabe4ead9291108dacaa942e268f136a307d459fe5789395e7b838af15f0d51b1421d360893fabc2560e9b1fec551a7413f97d162207b9f947134c51b28a4892b278680e295a4a571b8aaf4484fa127438fb138691b27aff236af8a8a949c5493a2a52b6d043a751649a5e7d11621e2e4c65e45c8b49d26af92ab57e15e7d13a09d51c5c51afc2fca3a68bf1475b9dc1e4ac50112a32eb169b1502755e24c893890b0710a4ea8d8b3d08f438448e3070ea18d1311357d1512a36291123c8d92593a2e6294ea34ec3586fb (by decide +kernel))
    · exact
(br 127
   (chk 7 5 2 2 4 15 0x0274af4a60e44caca2c8446d0f959372da539532b88851a7d0f46e42c327e4488fa669b28c9493d08b234a5aecc529ba94d27a91a4e107331fd0f5917742d53accc5299f91321ca2a8d5f4356841a529da3ea189fa87459eab62211b4d95c9f49c83c2c93c0413f1b26d0a2544fa4489518f6c510a13e3daa50b4584799c712148946d4621638a2d5ead5f8548c9c851783a36c54058715 (by decide +kernel))
   (br 97
    (chk 8 3 2 2 5 17 0x0af41c4790ea6a229ac851316a80c5421d132c43ea964afd11742d5e8892742e0e87c341f62e18f230b7b27452fc5d1543e1a8390120e147358ba230d4e892c05152254aa710d4f9614f45193e4ec35fa0774fa8cb38589f16657a442965e4393e670771c49d10d2e8358ec71468631fd3a894f8912748d53a8c8d87f43a5e51a162e2cd1511359a2a91274a512188a5e44a4a8da161e1e4494d65361a8bcbd2128c3885667e712150f49e5e4f5259089127486a428aa3490a3693a248551a7c1c57651a3692a4e4dc8b9c55e8710d4849ca5290a2b17aca9e0ec511b54a6a24511049552a6c1d3d1fa6d4d522712040dd263490e40894a2a92bf53d54a141b5354f50a86a2483a367b10a454a940c9f4889f0c70d44d12a362892a529ea4f0740451e1a42a1688a242a66a85cc53abf (by decide +kernel))
    (chk 9 4 3 3 5 16 0x11510eaf2951322a15a28d4e58c35015794a27e4fe7b1543626fd09ecfe2739047d4b159da1a988abd4c2b565aba873f89c941274ac35365794a2953192c1c5294614698a34a55782a7257e9624aa950d598a31438091a98c544ed274394390947250ae5882c6425594725939257e91aa5568a2a630d11253921254a956a1b2589c5c06750e4a9b234fd5690d2aa13f1f165868419ec8c86c5e8aad294112a19663dd15232955b255785289fd153d91ab491a2f0d02ba82ada292252c9627111fa44d118684ed378fd1414b1336aab3949d2909528c8944c9f52a4e0df135789528d132bc51c1e631513749d134d8a2a62a3484a2a2e93889454df1357c355b0b1124a8955e8a34e8b30934f9528512637a8d8a22b0120e1168941cb351b144be1a7e98a9d02b8fe8754d669794622486a6293acd26ad5782a4a32255a54d412a5fb252f497a8e929470d8984a8fa44c9526e630d00e64ebd256621274a93b0d9ca8c22c3dabe264aab48ba5e13629f0d4a5414d55eb314b049c9a3c6759cfe4e2ccad08b0732731d335167f0d89bf44e58a17695a544aaca5698a4ec9c2ab27a4a62af86c1c2f44c97a9b4a98a18abd57828c3791254abe4e89b15fa4a449d0c26c1d5b1585822b6d62854ab64a86c5d2f42c48a1a21a7b5489094354c950d42d5a0e248b150d5e93b3b10e51d3b869fa5e8ab3f427eab62c963e10b3161a32256bf44593657c3486af4f73f9782255a4ec950d8bc4e22bf (by decide +kernel))
   )
  )
    · exact
(chk 7 4 2 3 4 11 0x1174ed29051a962ead1135294626a8bc752744d662262f54597c755b0114f26e3a838bb20f2f2ae26bf123a7a26929870d1154f52d4ac7d0969f499898a0a2f1351a47075691b0a93894f2b10a4b8972153e40c5c29c4d9069725a9ea8b2b25a33947172155281c4d86ff (by decide +kernel))
    · exact
(br 97
   (chk 7 4 3 3 5 17 0x0195329d12f195324fa949581572d4553e8f8d846a7d6e29c5f095c152e7128c852364284d9124eccc7d21480c2c91c6e4227f512a238cb529416569f048d1238aed2b46d3e4090b17838257511d49ea5b113d94642aa62681b1422ca98089d0409123e90b1b4f8a8cf52d2a24ba7e5625e2f070a31d488a5f2b45d531340d8abf (by decide +kernel))
   (chk 7 4 2 2 4 13 0x013197a229515685952ad1525da160bda8aec52aac2f52aa35383c9464394a8fd0c2ca1ae2aa0a3a9b136aba1c4cb29455763a132a597c2d5a0458ea6b4dc4c8ec2d6f0112a538a32945691a7d265361329b859764ec5e85291aa71d4995697e9b0579bc9956c2c5faee2a29b334fd2b0954d94b1307b26d134aafe0b07 (by decide +kernel))
  )
    · exact
(chk 6 4 2 2 4 9 0x012791a644da4a59946a5049d1d4d89952cbd4ebd12f5353624e8fd0c518854dcbe3a1562632f2ad3652c745763e4753652c8e4aad (by decide +kernel))
    · exact
(chk 5 4 2 2 5 8 0x088a64a3055d8e3a07f4d9e6464ce16ad15a146952b61abf0a512f98c8d362472730e1b07 (by decide +kernel))
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 125
   (br 98
    (chk 9 4 3 2 5 19 0x04fb3e9aa7294a4b4b29743106598bd3e6974f1464a94aa721c4f85e9024f92b1796a4b07107445674acfc85a324ad2346453c8244a0e8cacd2a4f8b32b5374650e1224490e46c452313e4a8bf07465460832ce5685a554b09528e5a92c1d5e10eb32b4af87cec2a448cba957e88b091d162292a6a9524692a3227d0f338f687095cdd3b7ea4a9aa8d4a4648ca1f3513e4195e41d3351c557a1128399c536328ad2d1ab913e14a53abc17d3e46a1c14a929553e468f2953d8f91a43da541e52d859f256a1d665bca542c3c942a68871fd4a56d655648d070831ec26a355f1505f20d5e9f08d224ae85aac25b65a793e26aaca5243c2d5e92a94224ad41d5ef951c9c528bd2350f4651109f2d8469063d9129f2ae7e1c55f1513e3d90620488aac83a46bdaccb52a25ab3a3244a4642a54a69111b65a3e91a4d53b4b6322355a9f296a54391944429e462349127e0e44cb41a47d13e46af65a12d5ea6b2748d294ed5f1524693a660d7174ed23968a6a9244cb4af8a92b4ce22a551bfc0f2a34fd7a4ac8aa569f9f29ac9c235464092a4893f0743d5e0a7358fb4d2143e899aecce57a345790656a6a53c44256694694d4fd2b88aac3ca225695e1565790b1541d2a1a4465112fa553e489072b2a491a9ac551151af5ff3d0da42d163a95a0af91c5c0e32d4952b3f8893d1d422e468aa7f454688d4f44f51aaf7c843e529fdd493a32a4bf488a720d246d3e7e4fd772366e7f91245c8ba9243d3cff225472d089968af8591a7ca8aad27e1e4897cc954a15f150ad8a93f4467b2311a9391722d49918af2a455ab67e2b49529d4b2d14a9ea762348b91c657b13 (by decide +kernel))
    (br 94
     (br 92
      (chk 7 4 3 2 5 13 0x12b254294af93a4719079a585290a4ac4eb33113f3590b2352a518a1d6485a873f4ee422554f2c438a2ca399851d3559958a32c48d2564611f13254b10a7a292a47abe4e4c495d3523262ae923a692aaf8cc545394a14b7ec5d1110a95c542be97195187fa9445946236c26504595e4692e4f9a62e9991587c664222a91bf51115e9fa630b217214644fa352b35 (by decide +kernel))
      (br 86
       (chk 7 3 2 2 5 16 0x05644bd148b0a7e167e45a471504f9c4992c47d45a4e1158ca2c9525c9949c752a44ba2a8d0834f9624591a8c9f65aff2324793e3d88f264ba22c7523e2625a8a9c5461ec3a8cb2d3c842e2a3890c834aabc9ba261ed2a2329395e834043d92a469c44795f0b8a90a9108f27e169381ee7e57922558f21ad3f0b067199687923d0122731465faa5 (by decide +kernel))
       (chk 7 3 3 3 4 11 0x01326528693a831548c1f4b8a226596a465348529a718a89092338bfcaf9ac648ba6e28c8b7f95e28d0a071459331523caf89c0487846a2d2724e8c91a88cb498a2a4bcd5fe49c37a229197d070e28b578f69511324289c64ca464fa2ee4fbf5194452aa5 (by decide +kernel))
      )
     )
     (br 86
      (br 146
       (chk 7 4 2 2 5 12 0x03fc44f949c7b13f35ae4479f23f9233e4fa0f941cfe8b49c88a467b5783685d54c4c3fc9d229909fa1e9189aac51ca3dbc1f4913fcfd0f89825522a89fcab2e41225cd052a7cd1e4eb11314ee96255462771990919588539fcfd2861fe7e9492987ac6261235967f134edf22551927f4d2bc55be64ea5 (by decide +kernel))
       (chk 8 4 2 3 5 16 0x028c042267f311fc7d247112ac8ca463eac4445123d8651d488a5532af0b188ae448e222ca6d2541e4db5996a5694853d2c43e5217230c2d139f913a9d6662a51f2132872c4959f8889227b10e48a3493827b2d93d051a889169f0fa4592250c8b43a64465162347520d0eb17f92d4fcf924410e3f8fb3f486822473f7ca643fe4291947484ff0913fc8e7e1fd1923d2796ac6262872907b27eb33110fa1cec87c4c50cfd12a49c8e4f92744d3b90db6b28882393ea5a5652a6cfc50d194a9fe27e4fa56622b33f8993b93cb44fe2693be54a12e12e4d3d93ea529a93ac423246c848591a955288d465628b5c89891a2eca429a7a41c449524ef909585894c4d011fa468e285a5516404a73d89eaaa7129d137ca6444d194064242d2a539557ca955f15 (by decide +kernel))
      )
      (chk 9 4 3 3 5 17 0x024a264811a4b14646f96a554d25a98a4e89a245169b0111e7c8c63d925224f9254fe21627f292197692aa44a90a349fc893e4de45927464ca7d085d250149519599563fd3b49d1949485a4e8c9f6421f244c2d25252a7a8f2725b198983fc9c42c6493c95621f45d4949942d2a1165890e559744ed278c8da8f1f2baa53134c426a141dcba47a551aa11162652527c5da35114a87b1f4855891949c93cb48989a9c21d5246516a6842cfd0b49c8ca4e58d34fa162494448546ae4255324088ca4a6189ca9a3ccc5294ae163d9f451a2289a24495194c4fe4392b1fc8921e161279d9fcf6955281e632a514a95588c327c4c50f27d2a4c49544626a512b4a5138c8a52bd2ab15381f56251c553526a9502aa0475949629a817cfb1546b0c8593e14ec3a584a8bb1958a942367a1468d6188ca57295354b3114a42c4d422329507b23d2a42917131aca270f3386744d2b2168992a95cdc98a3292a270f458872249527d23464aea6b311124392b274ad253c92b29e9591288a54ac8f20f75932912a7a1c8791e88c4e7ea50a4cd511a58a2a96268d046ce5152731923d4a43d0a2b257ce52a1b48592ac572fd (by decide +kernel))
     )
    )
   )
   (br 131
    (br 98
     (br 146
      (chk 7 5 2 2 5 14 0x1270fab909e975720ba9517d5e56c44988bf290be568faf9129899464a848ced2725a94a54f71f488ab44a8faa34f82053bae9534d0a7aeab65da6e9dca4a6a5289cae5e0d651d352920a448c251acc369021f46d24e0a224957b96c4ecb936a4e4095a793d86f29ca11e49311249916538f27d11293942ad7ca9427d4a8292606d1452305296ba27d021b6822952724df2b7 (by decide +kernel))
      (chk 9 4 3 3 5 19 0x11309f9c45b5e903594644054a49ca722cd64ec8ba9e53cbd274cd474d15d3e95a28d2f24c8b12a5b5ecc4b8a8a4cd2b111162e8af08dbaa22a54a8a53fd2711a45c8b52dcd4628a53a86a7a96272924e88a669d91aad95d2f52a1728d1594fa9ebd978bd89d0491a564cd2b1014a902468bd4ad7948c8d529225b811b5d45af54f1353c99c9e7253c5cab7334ad278a84fe272b4bc24d5e5494f2707b9f94f27f275c85f579154adfe9f24e45ade820899b672a52dcff13b53d161bc8b9994ea0db653050af454b2c4d5927d1694846a9e988fa56a7cb712a8b56c22d5a5496713a09313fcb74de662dc93246b0a6ea5115b6a6eb0a3491a768589bd35154ec51c8d4aa0cc44e5595189ba4697a8c91ab5161f5595397925e2bd4f48c35cbd464a51a8b29d4a2bc8f5b89fab52fa0c4c46a46a0851d3c56a9446a7cfa2549f11abb24ca353bfeba15f51cec42d4646c4c15e8b2854a2848b4fa9c57a265694e15e6f22ca74fd04545ff3395829d7aa311aada56954bc2a3375145195a9cd654a2eb39146bca5f595e82294f28c8f46a9429f4b4ad5146abd3f888b7a0c4c0e34b4a8a59aca75181c4d246d2d418995950453d3656ff14555e262a25ea9ea3aca9a16f1325683318bcb45180fd16498dea725ea314f5051648d4649a462625697a2c464f27b079a791689a561a51e97a8d7229e95a8c23576a9a56a77f8a723c48cd27c90f1f856d752b978ba1c49140895bdc7f37a2c234f921a4c24ca7378f214e569e6467b5792d4fc9f8ce398be24cad15135a8cde508b6ff11a27f2b2ec7b82a3288ae446a2c7b8a09bca1254a6af4f8505466f2ec6b07cd15132048d5788d5ca2d6f3d (by decide +kernel))
     )
     (br 94
      (chk 8 4 2 2 4 14 0x014b4bbe9bc9720c52889cb6328b0ff3e838a45063d94a464978e289a169110b4a94689a5e8ca95164ac4645d4bcfe8b1eca30f6a714b2351651c2d5e2836b56497c8c27d065d91646a3297bfc20d1a478a28ea8c9e51656d2b22d4e18c7d48c2aa2d320f237a2c834aabc117178c88b988459e46f5b94f45d31505334187fa2d0b4c5131c4b78a8989bc7b4aa441fcde0f93b8d65ba2c4589e7d0f6a73c86f045c2c7d2faec1b4fe7b14f274ca965aad0934fa465389f45847c85525b85727a934cc3da9e4e294242b595e9d9f5265bd053385853d195794fad9ed3b4cca1a269da5e9892a4bd21536328b08d4589fd7d272bc8b4fcac61a6212e8f4bc9f4591757c2e2ab9 (by decide +kernel))
      (chk 9 4 3 2 5 17 0x024e8590b2bd32b321654ae4a6a0a12a8cc4c4eef6a78a942eba1fc3fa166f286527d22624f31284b7aca4a28e2245d3b22c7d58cb4808fa58a7649d474d24e9d8c324e7d4fd2580829c9d0b276939fd421ed2708baec2d2b055991153485952ae88b49d3fa69f449d1e54966498a19288a8c390c2d5d255252a4fb055ca941f56223e22256c324c8b2ec4ed4528b61afa1653ca79384f93f2be8a99c8438c549fc9eda27cb19e9f44994a2947b378a54ac7b6187b2ed4e8f24685a2a908a523c935753d979394aa860a8d08b42ed64fc8b11a85abe525548f29d3d888af08b89a7a8d4456e0ba6d22e27f174cdfe9897293c844ad3b50d3f2352f53d171311923246c851696a8c13b44cda35c2c48c6430a351650c22c6f9895f0b8b88b59a5427d163da4ea7528505594be7a5d1165792708f1ee630b06f85acd4a41a55324f485841a1f6b3ec4c93bfc5983399a2e11a8b53a9445c6449d065d88d255194bd16b958857be4751665d95e12cbb22d22991ec4aa223d96e2cd191ad272ca2eaa6319fc8c9f52189ac424ef9445069f0ea5d8f608b5ba3c7d49d6298ae498a265881ed1eb94a458a5f1314d1f6925792a96cee3212989a76b127d6e2a7317c8b30a190d3499cec28e9b2f2de99be4a793a964aad (by decide +kernel))
     )
    )
    (br 98
     (br 137
      (chk 9 3 3 2 5 19 0x02b65e9fbf497a7f2d11e87852cb67e9ea2a4fd0f988a30be8d9190b14a9ea2a8f48e5ebd12b5293d2472b9fa1e12b9ca95234565f050a54793d2b61e0a147a965f29123528418ca8d2867a0e6919ee9fcc51556be422234a94ab06952af51596869918529fd53958a543cab4ad1594923256a520a94c551a2948aca4af7ca5f4f12322e9e22d5e24448d2f3e53145a56af1469186d95aa57a2545f2044aa2c9eacc9e9fe7ca248d5588b2444592d45522bd10eab05f489434b51644a355b410a311657a5e46d3d41216ad8a83990a9ed06624ec56a2cbb10fa087146a0c939185067aa32b54f2a5f22e4811a4f71752311ea3a5f2b46495ca4979e4f90be8d0f28aa52ad2b294a5e12c891668f07fbba5e8b3486b23cad4692925e1e50e8b7cd3d4a7d25a51cbe9583c83ea835d2fa2c1f8debb91856cb48b5062a09ba9f234bcfa8b2edf2082ce51146aed2b082a227cdbe6e7ba2d0f2ca37887a2c6b4de5e88850a2df246a3c46898a472d45516ad52836a566925a7e91a8ca222355aa555a9c49d2ba092725ea5049a94af28ccabd0af2946245aac88cae7248c851392a6caa2c463215a2ad7a88cfc54d4e9792721695a8c8b47885d2d494beb6069a7d667e4683f91e8b2ed3f2ae22a50ab888889a4ad2570b2254ab30bda0891468fa52941a4c8c7ba7211e9bd957aa0cc65b171418288b2bdf22dc2b9031113d2ac14454a356a7af91132f089144aa9884ad0450be4be95abd564a53f20a4495a95cbc14c4945852d0e6b23cb329dfa3e95605189f39b6a2afd4bd12262a4a4e891e4a756be54b25 (by decide +kernel))
      (br 140
       (chk 8 3 3 3 5 15 0x07b2dc8d14d4955e2bdef4506945a66948bd8bcc53b24a15ea52f62e9dc9c9d9fe2627ba2c9314a53d1710152bde8e8f117519168328a9da4f25a69454c4a2c2cff4953b9a90b4bd3b29aff948bca9b273fe232b14d247354f57a2569f12b41c8e2211a9589aa2c8da7842d167bcd66228d2f25f259da3d4a4cc27d4b2593cdc284837f842bfcb917c8b468952362243d2f48d151ec95c9c45656938f6af2629588d25576ff5e92f3dca5845a3e1e8aa5a17daecbc2f65f4d7ecc422def450bb979ee1e55a9588d3dc9511a793dbfc0aa3c95e7ba5c9d4a10681262428f6889a47ea5a7ba6a12f1ef2b45cce697f8ad93a9556a70aecd52d494515354b69698c5c9d94fa5c9c534d29dc3c36a5a92bdc4b62e9dc2d4a4552d3f4ad03dc94a7a5c9d56b3 (by decide +kernel))
       (chk 7 5 2 2 5 12 0x012a9284c4db2f9aa95411725792a2e498a4f2b1fe25f4d1ed4aa7173379aaf45c95e1434b9794b9385297a55d3c5e8454954a9510645a8d4e2a6a5598a549c5ea6a950a6a968a98cbe571513e55a664594a22e4612d93a9b1595a6e59a4b0512b4dd3593a5b0b (by decide +kernel))
      )
     )
     (br 128
      (br 89
       (br 86
        (chk 6 3 2 2 5 10 0x00b7909531d0af49e3a90c94244872be3b1506f57a5422c8723e3a8a85593f90a4e9586d28d219bc741b63b158b84af331d2552149e4aa5 (by decide +kernel))
        (chk 7 3 2 3 5 16 0x010f1d2e46182e68a93cd62e91a32899271ee90a4ea707f23c4ce166e52d8593855c9d5f95dac95cfc5466a57e622466e9389ad6d314dcfd49f0a2c6afcdd432bd278c9514d48b23c37abd5f95c5e3a3f4a126b2d2ad3f1124394695c5e2a23b3709bb0cee2be569cc9c95cfe0a23b3f23caf1ec4ad19174b91f4898e9e43da8c8ca6e5153f95bdd214164aa510507d95aa5322d692c148b927acbf54a95 (by decide +kernel))
       )
       (br 86
        (chk 8 3 2 2 5 15 0x1214dc870de8f3fc2172145adcab0a912e9b9212a67f1da287b95e23d0f1d4864a0fa369525d2bc45a1c438368fa8717553418a889c55254aa6425e2647885952288f60971ed234c516b9b28ab48c750a4bd3f49c51bfc958e29127e9693f8e88b97a83132263d8911c546af8a88c871578755cc552d25a85a452abd1fe0fe939471d147153f69e24248686256f716f214592153d471d23a8ba16fd25e9388b1faa395c551e06a4795650c23e872f4ac9fcc43e942a2a424fe63378b92b4de9f1d15650e9f2d097a5b1d51549a7c56260f21ec89266421b4891e6a24dd2d5d479516322ae4f1d2b211661264891e63afd09f1ed2a89c554e6152b535212564aa5 (by decide +kernel))
        (br 83
         (chk 8 4 3 2 5 16 0x03f43ea4f054d6461fc713fd274844c8db3522c3f5163d956859892d2bc99256832141b56b7fa2c42aae2a4d5052462c87f1ac7b3ecb48b1fa854baf482836cac7b5494127c7d1165593f31022ce2ab7f95f1525c7b5ea548e9120a14ac8b4965f1522b171254b6872110397a461f46d95a6a908972ac4948aa69e450a2f21a1c745ea3b3723a42882cb51d216a3133f88a92abd1f52d49496a6a25e7fd36560bda5d36863de464d52d5166e516271d8c8429547912692a3a11f2d9ba432b12d4a8f2829ec1427f22a42ab938970ee96d2cab1379a9172b256559163da6e7913148d254665e58d313d93e950b6d65458ba564dc98a972b8ec4dfaa5 (by decide +kernel))
         (chk 7 4 3 3 5 13 0x0152519161527ea8caf105549fa839591522a8ea0a85a444ae2a499f4851d51e14f9ac644d62efd1170b4a897454850a24ba8c4acfd8aabe26bd0bba071d49e4a1172f6188ba788524c971548b7f87b30c3d9870b1fa3692a8b3dc5e83ba2c893de3a117177ea4b3722e9392182a2a9294d1174aa4f35495fa3de3b2b4789caeabd515311fa4592f2252b8ba7e4fc8b23d2ba7c749f91e959871541626a5 (by decide +kernel))
        )
       )
      )
      (chk 9 5 3 3 5 20 0x09c8a59795e47c644292aaa85295d91d95558caf45292a4beab59139478a7a3caf255665167e0b325516af91c4454d0a55ca7aca5629cc388cf430eaa25f5d5292b311394ed3753d45053a2d63554c50a2969b91f194ac234ff9f937978b3878ff4b91947b0c52d5b23eba516564ec87aa4b7aad3c3fc8f9ca5e959392252b98c5c5146d4c5764991665e564495511a6d4291e90a9d4a42c52caf54cac2dd4b4f12f4fe57310aaaca8b45ca72a35b5296598897a282dd4b5d91c657a50d3b27691d144494a27685a2d6f552ca5b9ee214a1ad65da954e0bbb2cfd378b955a0cc55a116b710a4c5214ad3f4baf67b1d14597a4e908ae91ea7a5e8b116a75e8851f442d2f45ab4af097a2d3f7e95aa7a94254ad988c353e5e90a5693af6b24ad3b1fb2f0fd2270a95a5e29d5b310ad5bcf63a42c45adca188b5ba4e2cb3f4be16bda0c54429ee25ea79524492e2a34321f2f4ec4492e49cfc8fcc88b11e6d53854de656a502a28b36a7ea57e88bda5514c56e54ab63a4a93f14a91962ad888a3a8aadadca9a0c9491a5e9289ccac3e90a59d544acb39cd245992e61cf4588a3cfca4a56a7cbd4b257e8195fb255b84e54b2f4744ad2f5ed061627b4130ca7058a552f7ec964f05 (by decide +kernel))
     )
    )
   )
  )
    · exact
(br 91
   (br 129
    (chk 6 3 2 2 5 12 0x02cc2ed1e89887d0d274a51f415671741c24c673dd1f598a12cd3723d4b2506d30a6c2a850a1d3623b39495174a492a3d374be2611f1743d661560ec3 (by decide +kernel))
    (chk 7 4 2 2 5 13 0x04950f8382867e4d86f2854a06d50cfc50a9452ace731d89b0c8793656943474a1a84ad4a44c61eab59a0e4e46294659d0457ca44fd8628cdf1d2ae270b20225c8d5696247d720ce909948d09752890a6d1ab906b4b8975284d9574146962ad898a1ca5214745dcb53f8b90f4e529474979630720a9086d1dc7f21487a3446a0c41a5d724749691d4be7e909d497a5b0525b17508a194c4d86ff (by decide +kernel))
   )
   (br 130
    (chk 7 3 3 3 4 12 0x026c23d4a50b0d270ff08d549ecb1a690b49cc51fe9b2551f52cbcb32161ec8b25e9b4ec9cc2d86314a7266a34e426d3951c4c5da5ab12be1c44fa155212ea3215214db0dff0712b27c9388bacca53ea3e064ec9d89da9537070fa5093e294a147c0d872504591b2f62942ab (by decide +kernel))
    (br 97
     (br 131
      (chk 7 3 2 3 5 15 0x042c8f22a90c5c25d1548536486be4be9a13e8195299a87214be2e44c8f45e16a5046a3d7681850cb52f21454c85fe4cc2951e42a827fcae16b10e2428ea1fe7d468a309b49546899ee909d43a9ee85053cad394b546909069e9ee42d1723c854ae268d5087e9520ce2ca851a42cacbb1fa929d5624c48bbf44ac9f7f9ee92a729b2cc5351a36a729688ba9dfa92a854b29 (by decide +kernel))
      (chk 8 4 2 3 5 16 0x03a9128992e9bc75292e48991e2388e87589bfd3694a9450a2a869038984f2964b91aff3dd3628531478812c44adfe1527b33a35134548553cbc2a3134d5394c63a0a6c054253454a9e3a589732b44e5e14297d3d132b62974f9aa52b38b8754a52b27d0f147588a3a84b394853ac656296a12e4a925ca327c1e4670f2339149f5c9428d9a8959763aac51328c9f52c5df64753905f52811a6d94cc48125cb1295420f628846c74ee41d35175ccac252558ab52cbc19d4b8ea1e7945c19d4a4bac42851a42a8e56a71625c825ea29ca5b1d5082ae829b29c0ba40dc63aa152c4dfefd1427b8a11f6fd23e5240d134bc89a568f3dca3529214bcf744d7211efb08f25ca57dc3cbb28ebacad6252c8f13b079a7d2d6689c5d2f14a9ba764dbde3b25 (by decide +kernel))
     )
     (chk 9 5 3 3 5 18 0x0a6a2a96a7e5d21ca50bad1d292e94b030f60f27b2949559946f7028d5b5b15b3f27d4d9682293f4a9464093f2d4de8215aa350cb58f6a1d4d3f2cc59cae5250c952ec5da5c5c9eca3176b39a87347d3726e93d0606fd05ca954681a3e5fa272f02852659cce528687510a46a1a912ec28485459469f2565d93e9508f93e479cc7d246e25661a1bd2aad7dc1c2254262917142a711550c4d417e88bc0d0b454fb11585a831326c7ea5ea18a0bf543899371d29a44c83458954ad2d4e54d7d8792448953a355a282a32ac3f85c92a97a8e82272ad99c2c262a3a088bae5312ae0612a8cab445bf5771f17655a820d694aec3f445d06d20f228a2cee2554946aad5a3149ca5afd4848b8fd42c7d122971e48d56c74484955255b2951c4c3dc9556851bf444d1a22749405213cab4404f72728ea43135692b333e80f3434acf785879286264652f908574aab40f2ad4ae96a345a6c49e661273c94637ab4b90a39da56824ce5215a9b4ec90c5c25d5b298984a91741117a591751cac8ba9b3312999917210ad28e768b9261f48b24e53135dc1c99a0689a4e2ad0349e5e08eaad2947d4997a9e2b6970325611aab97a7e2ad174b683137e899a26bb83a9c22c913d896d0d3912a8b90e9cd2c83c851329699a2690ca425a795c94f4d569151729d95b074e495a42a5a72a4ca4a492d5c9034d4d546fb528a0c2c830978b8fb0314a419565050b1309781a9c44c794b412da19fa8b89c5556282a7ca52d5dab445c79214837e889a52b4a42a512d2362715568975094ea32528a9299f9154a65afb1fa548468fe8328c4187f45ab5f645529284ad14189a9250972a314293858a31138bbf47e8963d8fe9f92b41a66ad153215dc1d62ff (by decide +kernel))
    )
   )
  )
    · exact
(chk 9 4 3 2 5 21 0x0ad494808ff5163e538af88b143e535146a7c1525223196291d80a1a14eb905ba9a4ccc53649a7af983c0c246a3439117f9313fc4da7691c456e26620c8d485f2a0a4711558559d426d72a51465ba0323122aac1c47a467f8a7a0e919bc48ce22956e348ea4490e8b8893627f1155b165a2b403aa2d6e9b28dfeb90bd48c9314e23e32a55cc463a2225681471f9da1c45e72ab51d8af908baac9b7c97a4cade1a136ad3141d4aeab15a11748d5aa52ae2b6da5384d94ead52a82ab0ad52d1d8af992c4c1ed7a4a93322e99a6f354458a0bf3e57a58a8c9317a9b2ac47adc9b95a4aa6299868559164d91eb7123458fa0e299ab42954655ce5116297ebd16e589265ec3445d4a8897f1d15a99898750ea9b24428caf4a9411131e49151a2d8a2574114699a2d72bd12b4cd729dc1425698a76b999c34990995ea1a226bd43448d7a86ccd46ad83c2c2b58a8e882a551d01fd0f0d85a4692ab56215a52b152d08b569370d474021d5ac5436968b26e2628ead8ec4489845e968f62a3a87c2c52c156e10d85a444ca6c4db14954143e50f89a0295a9556b32aa227554a8f69a84fc7b52a8e91cb517055d565a4b6460732aa463ad14f624485a4637956478f6ad2e4a726c9f52c4418aaacb53d9da465ad3b12327d5e29495ae6772d85c1c13e1236d9da958a53cd57a92bec21b1148499a5f0b0919e94e9cc8e0e2425493646ae426d4e5992d91c0498a2292a2e2642634f97a9d1380c754a7d8232714fc448694626e0f0147452a1a7d852c4cfb4354643443537052721c47d4ed3f0b83ae57ac3 (by decide +kernel))
    · exact
(chk 9 4 3 3 5 18 0x02c7255889155ab44993644c58c9b92adc4c8fa9f5691a4c539494bb0a72651328e622eca327c4c93e9b22eb749e4aad52850c3d865ec1c1e4a354e4a29cb74d533157254d85696e9b5464e24a5464e91a7c92adc9794645d4b49c97ced3992a960e0cf390526a3398bbf4568569e46728d2f4494e4991f2525e07997aad4ea7a669da6c28d25499f626c505047daabf44890b50516578fb15568455334c5071726c859f45f8bb5193e88a9c4bc26e873d56842902a71f45588527eab51ca553cc5fa45d6e155a0cbc5d95a2157a5bcf6231362891828e8691a668b266161460be8b1f555a09330b20c2965e5542ba8b1bc9985a9663137eab448e622dc53926bb9eb14c383bfd0d17e444bf868ff07d4c6aa750a1c4e6212398d0c91a229b222afb2aab0d051a9c837f90b48c48848a2eb696bfd2722621dfeb113d25a449323ad55fe93aae87155689bab41375507fa2d3f4b53baad0d2756c554a9a89ea4655c4c4fe2aff15a11a6751856cf6265782150f3d27e518712367aff0ea46a8aaf5ec44868af5190d56ce428d0d20d2345c7d5784867b630bf9ed0653ccca31069b8086771f51851cde46af88a7c9385d90aff22c4cdfe919165193b48d5e9f9ec1c4494e2b622222a39aa0ea56292707b28d5e9f0918b89ca5b179384fe864fd2218b1f4dc4c4fd23275593e4ed5b48c7f57ab411291a39761467d629134ec4590e48d1747d031675d4494224641116a11418ba2626c50af8b9472756808199d433fab676874d849d8a3c8fe48d36ad4f845d439d83a8f244a82c516d9fd0e264fd4393ab52d28d56a514293b0e4afb (by decide +kernel))
    · exact
(br 127
   (chk 9 4 3 3 5 17 0x099284b928c908955193b4fd414b53d589294fd5d22e2a71352e82a6946a5155a0a522832d465292ab3f20d0eb1a1ab428d4396a3e909874b44a9073f0a5d552a5564251a9446854d1655cb52985a4251906b156c440a9b8a8b134667e1466214b52c669a1465c626a2a630b2c64694895515192b2a6d4c144e24393d516b24f53fa6a528d23294906b108b256a65567e54d3fa6a530b8a845a7c8c86f13e9b22d2b2d119a294a28d2350c9f4a89f17719254a38aa9c4688b071a9a9cc6484952c52741857a18af2350b18d4628d6d099d16daa19628314345a9c9188d5189b41a5419cfa4d922529295cd434ac665aad0a71d49b5295928d2a8aae60e2b226ca708297a2922ad0979fae44893320cb983a5442c85ddc2ac8785a549f29c9b5689092a89a2ca35ca94a184cd2a539468d11a58d0c2368aa904a68651a56ab0b5682565a8fd55731588af428d6d23252852c64950952154aa345572bd88cd44640c67e91cb4858874a51b155e91944d2914715528b6a6a968bf53d344ccbccb7222554e2b6273f1475567e3d95a4b4892bd47150e20b497469221559fc54974292d25a57c5546bd0ea4f9224541d5154a90e4491a48cb48aabd135191356a9622242ad01d6232d5052aa687d45572a3063428a72149111a9d8af2b0e2a7824cb46718cfa1ad1a42a7d4618c96a7a99a56a325b235daf60ec5 (by decide +kernel))
   (br 97
    (br 94
     (chk 6 3 3 2 5 11 0x04ac89c6501123538854b9464fa2a28d1352ae448c812954f0711e5290a8792b1469f83c2c48e8a5282ad142aa153586a1e12232d149fa4686a144b9219f93f3510f42a941e91ace921a2c557311 (by decide +kernel))
     (chk 7 3 3 2 5 14 0x042d414a48cac4a307d52852d2d1350962226a510ab15c89ad2d1305dac46528d1352c6451c042c44b6b3135281954a46d654b5266ab98bbf4a6962519294d4b909923c9fa58bb89946a57ec9428d72214a2a6a4ad3542ae44ec654fc9ac3d72a54f5fb1105153150a34b99a89ec5535215622a49a90ab92ce230d (by decide +kernel))
    )
    (br 94
     (br 136
      (br 137
       (chk 6 2 2 2 4 11 0x01724d9225dc2c8312243a331713648aac4b6aa9e9b42bd5a4dd3f5da3e434a34f543a3c8c141a29736191a32314504dead2e485a3e5aa5 (by decide +kernel))
       (chk 8 4 3 2 5 17 0x041a7c14707b6845c65a28ea6b47c27f1735a3ec5419eca195328c21eb248ab6aa0dc8f9e88fa169bd553da2c543163e4dcc0a3295a2c8c0f72347d3756a9c42e56909194ad354862e999174b66e22c58e3e1358f94e7b23d3e52d214d62e59d53a3a0ca98b3c65354367659d2185ccc54d168bd0e7e4855918a4a85b55a4fd1616a78a78bcb60e0a65552b5328d171554d52b3b28e0974fc7eab458a84fd1d334642c6c599a8f4f14ea7a6685896a8d21b0a868cd14a3a8b150a2d862b1f91ae42553e2173756a462ce91a563228c2b462a3ea33591e42d37370612058a9512d4d52b199d91748d0b17445d2d5185545824d552a479d456536479b4459468508785a464f91f48c631d546795c94ea5 (by decide +kernel))
      )
      (chk 8 3 3 3 5 16 0x1194a40d7453d9622be2a5d2945192d01ec75bb90f3f96a3d0f529154b68f0b1155c92d9d93528c50ca39aafcad2566217256a824389726d312965a57a8e4e4545254a40cb51f14b3189858a0c62d349d95aa2c54968aca0e7e146852369a25c41cfe6a4d4203590e66aa9a0ca38aae425546968ca25a959cc95a8d725383c92a4ccb55a53632a512d2ca41956979f92d52a83138b89da4ec54c4ad146257452b51957c5e52fd15e4acad465012028ca949a8ad15a4fd1d01acae453eca58e5a51632a0c4dfa09aae68a26ea0ab66228aa8cfd414c626fd85c8c51890c8ca5a629094e8fa0c4893e4b63ea3b19595365614662cb451a324aab52306b4c6de48cf72b07ea575951a469f57858e7647d72276989ac8f56a8d4a5d823ea39da429384f91ea3568ad04a9f5ca9457a049089f4355f524bb93f21a289f93c8e1707 (by decide +kernel))
     )
     (br 137
      (chk 5 3 2 2 5 10 0x025a5ca955502467e9bce54327f1151eab0d12d4a55b15 (by decide +kernel))
      (chk 6 4 2 2 4 10 0x1072ccaaa7e23290a828b8aab44ad2daaa2a9abf418e0e2b52b23e220cb555251959919518b0a6ab97ea944555a7e8fd52c9c45a465194aaf (by decide +kernel))
     )
    )
   )
  )
    · exact
(chk 9 4 2 3 5 18 0x04348c94a898475394d49549e0249ca8c4c7947d2962a94bf0919e6a29a91923cbf41d26b98baf428d2f2b49b09b136bf4caf60286c2c938519269594e47a947d1492ed4ab92fc5596e4ca82b389c149a889da5235354a938a58b811f2f8ea2ea543419d0f23d4a136a3c3e63135c90d12b49e26a5598bb4ecb383b0c2c64652d2b4ed4112b5897a58d4abb26e264c55909497651d243aa546f52d045553699282b1859234c420e2eb125a2caadaa3392871907d2849ca160b3d4c646c322a42c2c11d37a954621ca3146b125443a0aa4a943890e95a1e4552351af42544aa8c935e9151b4975884ae0b3917695c644560b494c54b5d45822a879c4854d8975189721526bd1365da954e4748321e3896e459365092e25d0a12f4accf4952c142163a87916968794ac8b25d06bd618b2a868fce5490b2a969dd85495d95a8fcb43e9432b0a19ad4b1d8bc4d720ad20e56bb095aeaf48392f8a897c555624c2b6ab074557a4744a90a3a95a8eaf66313097455624552b4c4214a319c715346d53c0d7b195f88891256844ab54b130bb9595b25a8cc8ca58f896a532b8382cb0748c8722576419572d4fc20f6d524ad96d042f511a99072ac83a0cae271706795a060ea9524e1615a05f43aed2b525475192741899f44d8711ecd225c348c640a6c428ce83a4c978d241a8c41aec4a8858fa0e9f5e840ce6ab0c69b24c9f0bb4aa0a3c9ecad52a9d8aff (by decide +kernel))
    · exact
(br 98
   (br 131
    (chk 7 3 2 3 4 19 0x07d23435ab44ad4f9690a3caf4b722e5e94b25d2d4a521096d362e988a38aa52535154b6424555a8891aa507d244d62f88bcb696bd998ad07925a8c93146a506b8b8e649ade261f64627c5f11a519a48a9234acf6a553aec499290a6c852b519bc518cebd2de5a2b44ac53518fb2d2de830b10b4f5051d48d1ee7e2b48993f99af4fa2b4958ce42af49327d4e9b (by decide +kernel))
    (chk 7 4 2 2 5 12 0x0bf50d2b1152fc9f3ec7d1914f2ae2a989129185d52c4c468bb8a8bb4b90aa7133505298f90105ecf4f32353a0628c9b4c44693643912ab1415265aa589a5626d034ad2342c11a9b53a2eab22e3da3e538794ac7b156a796a9686ad25653a7a2d33342e3e14e4d9559fcb44cd5b3d89c449f88aa7b2f4c5214462648e3e52d0344496c4e2eb7 (by decide +kernel))
   )
   (chk 9 5 3 2 5 18 0x01b47d0c32ac5b3f9371d49c0cabb5ea5424e4aa2a9952869186811131953695176995e90b0712f41c48d0782a9a0932f4662a7d0fa25a97898de9512640a2c855ea8c3b94d2553626c8cc86565390a26d1f9c885a951f5b87527288a94950809d48324516b710a10a975b84ba16221393a939b8a2ea3136618fe1b4794592e0793aa2d7a8ba16b752c742a5191c50b5e96247420c974bd16bd5bc5426c4b84bce6929ea34525394451622d1aa55bc1626222a694689aec2c70a0ea3e8ce4da8d4a4a850eb3135362abd14996a7a9c8a19981ed5241a4e459f44bd1aa19585bdec8b8987b5dc160eb90809164ac4c566268e842e5a97c4d2e136bda17138aa8c4bc4450ce254a560faa74cc4b67271122992153612a17e26a1a8c9f12a27cfb332644fc5617075eafc8583a90646a468b4d8bb28d432a4b73121e497236868ca429b2670b8e9191c50b012f5908d5ec750e85a2ca750537438a811663a1a5e8aa8cb1088a1c9985aac10b42af4b18e92a17b0b8ac657e2272123e43936ab12f5da1626c4be43155592a9912f8f936539152a697897a1e3a9b13f97aae260a72649b97c552b5d93326616bd07b4862a26ca747d418e81f642978f243a6c11997d3d1f254794dc8c8ecad7625733506162ac2f56e17b315c545a1a431d5048c9411f499a1a4315898a098c308f29b51a960203e9c51a97a6c0cc4da5e261f47919d4628a4aa323a95d064bc8d3182cb5f4d9068d2c646bb1224a890a9298d2cbf48c7d999132549b4cc2c5296e588458fa1cd2a9b2c4a09164a97a58a86a385894a2c217334ba9e59506538acdfd1a37af446a820fa971be16a521651ac42fe16469369989c560ead (by decide +kernel))
  )
    · exact
(chk 5 4 2 2 5 8 0x01733149c56852e5f515397f1d1438e893cd423eada1c757b0b04ac9b4ca9e5e5b8a341d7ac3 (by decide +kernel))
    · exact
(chk 7 5 3 2 4 15 0x0a292b0d2942a30d999328b8155370d09b86ae6220f24da6297afe3a4454a1731789af426488d44a74742f6229cae61a52888a9499222b389c145c94a24695295568ec9449e2e88a5e4da7a92a0a26493c444464ac52e61a10592a6c2964a88a2ec507988ace26b709b44d0d2e4a8b1456a942e6c618aa2ae4994ce1a52af6230711104dadcf30523b250975ea4b0d41d72c3 (by decide +kernel))
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 91
   (br 137
    (chk 9 4 2 2 5 19 0x09491687a95410912e4c387947050fe4553910234cb516052de586a0cb48dcf49e84d9a4a5cc95b258883fb0c5c9228b82cfc9ca2a2ecf792a6229d2522c176674fe4a5792645a2485272989269ba85fa08947ca19caf226ca122662fd14ba08f79fa3628ef713727338a5bdd27a1927254e925116af30c36916a2a6c28c4c52949d373f9474b618890d2651e429e1e9fcc5360bd5618c18c93348e2652ad169d09b2bcc6a19e89288aa72cc8d98c318f28b116af2627ea2a92a6c455434a4f24492792a955a295452a626d4e23f4319ca2a629b2bc9345a7f3d4151af905da448a1ac1651a408d298a6c8f2ad3a2ed0f4fe6e598a98794693759e164052da0cfc54eb296a831b0348c6a7a832d9fa47072929f8b341c10265a98f2a596bdc91a6245505a19270f14f8f8606628a9a4711d8a54c68649be51649c8b4b42e68323282b2cc4b32948ca3e294b39693149d2d8ad4c4591e418f29891b11fa1a2c9d4d926f953af448c814de8228cab27e519771f48e722732349e32094a94a123d76418bb55d3c5b6228928a94c642bc93285770714b2bd3f839074fd124fc9fa9e4494f075293f5246d54d4198a2c11a7f23c832eeca20c8f22d5e2eca320c83a2d22037a7e6b459224191f654454abd020e225e95af7112ab3f92247d3f458459126b21c9142d46b39687e88b4e9414fc2f2875591652a75454480df3f45a760e0635067f5349d5af90a52a256a5ab69b7322b5f31115da5ca64b17 (by decide +kernel))
    (br 124
     (chk 7 4 2 2 4 18 0x02db4f51429d3661cc5110bb22ede8b8af2949b4fcf7988a324d8d4f68a0291e427e59a6a82a2dbdee3995e5195a49a6ca593c949495e45ab22e252cdc7129d251fe4f05146111b6bdc26ca5b6a766a14b6182949293337e89b29543414a32a6a3bf4ad92853a8229d0a2527e9a54657881db64a9b9e8ae94e42912a30a722d3a28d59aecd48b92322f417bc9409d53907034dcf6631f (by decide +kernel))
     (br 94
      (chk 8 5 2 3 5 15 0x049caf4c52d14e2748b52a0e53e2e29d179390710649976a77f91757c6457859d9d4f26ca7938a74ddfe2951148c5da16459dc8da7693acc46cff4291aa7045a94b3a99114568240c8b46a169b8f89b20d3152c1bd727fa4e98c5c1fd6628a9da2ab94c4af8fa2c0be4d9fe69428ff46a9e324cca745c1adfe57cb60ea308d8a841d4d238896611a47922a0917153ca062668795e9fc552349d2d8385119d314b48da6e83a4e083348de85235460695ca14ad3ca9c0d2791b46b5ca2caf8ccf449d669194a968a4a9ca2cd49122c3fe6aa509149d72b38c89da4f3509b2048b9aa94b3808a7c64af49d2d83bdc919fe9b9154fe4e20c22d728d42c48a7e245155c95f418f89ccecff49e0f05 (by decide +kernel))
      (chk 9 4 2 3 5 17 0x0236ff3dca32228c931295364593a968830da4694e9294a9b22cb92760a4b42d5fe5297283275471f04ec7c8d52a2a2771f49c29a6e0a1371f7bc044f49ecc42954eff49c9ba8c8da661068f29c8ba1bde324cc494aecc48b7b9314967aaccd429d2551ca63e16a2d53eff82c0c918b59e65211624e9da0622f74a4a392c1c408a7cd5ee1dca7518a5145a68ff51cdc24eab30d025d93e45a9c07b97651a366aff27d4e57a4f2308b27dee1b65b318c8ff14e8b11613f5b85a8c08cd75fe814c48b27e6a96bde3e4b45c9ff4b085d2cbb1123f9ad3e1aca745a8e0f1708742828e6ab94ed3a48a4e968489b49fcb49d83851a75178f82873545e9e9dc3ca4c9c09648d34d285c1c8ba1623efd445071170baca1c80a0e8f9270a761c65019a95d26293cd64af7103515154b63e8391f2028fcd5152068aa373149e2e4652913b352074992a8d4a08cbde2e5b29c9f42c458890ba1e5229d22e3280b0c275ee3dd169b14f48e321fc46e7759438a7a746d20e8c9ad4d64b277ba950227f2712253a162444fd3ab9a0c7c5c5ee459273fc1e0ab3 (by decide +kernel))
     )
    )
   )
   (br 89
    (br 93
     (chk 7 3 2 2 5 12 0x022f1322e83907093968de47c5e262460a232988d317232794aabc1f46f1e6264aa62a703da24ce44c9dc2cf9112ad1ed0e12a92a1e1e1f280d2c96a4b1305b33a562e42c7b0f24a92589c5cf98387e861438d682836c8c473c9ed0f1bd4ea506d40cf920461172fb10388ad60e0b69541487878488dc3f902af21e2e9f (by decide +kernel))
     (chk 8 5 3 3 5 16 0x03ee26439fc2d4fe9f22c24e9d244a77da020a7a74897da232d317251519687b52d1e59c711ed2244a4b278991923ca6cd49a89146c8b8bc44f943853c54275f294c4d199e892caca59f244a7a8586f95c4e0aaf14e4494a4d82acfe9f26ca7438a5a9c19c8f3fa162f4a5539e488a6a878ca0a05b3f99c8723c8b08f246fa1f33da3a3223d314954aa789c3c828f2226175170b51c4391ea75789ed1c6b494a7878a714e7981c1ca4a4a96a621432066a778b89d5149e8fa4ea4e4d65b1128a1c93153ca9a624fa766a06b8bd3c9f4c52796a940f34f49cfe2455e4de1e49c7d4faf63227b2743d3115e4fc952d83855a7519237111072833d26df20faaf45c9e90f3f88c94ad9165589b21cab2a67e0fe9d29c9b5e81126b8b9367f22eaf52cb626f7 (by decide +kernel))
    )
    (br 97
     (br 123
      (br 137
       (chk 6 2 3 2 5 13 0x013f888a7ce429caf22d0236953115282a6b64b67f1192c5ca2956518ab0814467e4594a9b28cfe2955d10231a755e2834f5254550d4e17c832733149cab29e7af90a726c2f8a73f41e5abd (by decide +kernel))
       (chk 7 2 2 2 4 15 0x096af4535439ac5c515435382f5039a93e9b0ffad856e9f358189ba375b26d3e1e57a22e812f4f6a75285291a40a6d17448143ba90a6946cd6631915927f394453d9384453f038c87b2765a53349c3ed14a12a4ada8aa54f8298f29b56d455393b57be4408b514b3b7c93b8882b69ba6a5f3753c0e4a1bd371ec88af65b07 (by decide +kernel))
      )
      (br 67
       (chk 7 5 3 2 4 14 0x09da5f0f4b513414152891edf60899b94e8aa7c2773f4553e53bee1f3507b7d8968ee4946d17e2a24b1144bed194f9155388c9168d989114c48f29e27170586925d4962a4e94e27ca74a4a2c962e9b82bca7286533d8784e9fca327a11e8144abe26f91051c48bbfa6214d5e217594a5115142671134893a8cbb4cd3d29e8b2527b317c90b09fa7d773714697bee2f07 (by decide +kernel))
       (br 137
        (chk 7 2 2 2 5 15 0x0a121e8da2abd216a3850be4bd5d946939313e61f071060ae9fc9c5f1ed7a22a9ed1c47907277c91611ea2a0443cfa8b11e3d8debd2a60e29f2d2972523c88a24a783eeb2a0d3e5a4492d8891192cfc958894ae4af924a45cc5078babcbd8a549d0720f0f5e87b3ec23d4657c1c4e9524294a93a6e988fd8dc3df224a9895e5da6ea526f0712b2ae4e5dbe62ea7 (by decide +kernel))
        (chk 9 4 2 3 5 21 0x08aaf48d893a36a3959764ac44cdc9d0ce4ea9606146bd2ec818bc648c9194ad37978958bf1913752bed463ed2f8a877464ac91252bed2b089295153e51e101529dc294fa8d1c47f2745f2148a88ad3cff5da244ebe5f6a320e2e9f26a8c84dd31809f6bb8ba5652e0614a8c8489148f4dca7a748540c5c22a4e94aff8caf4f22063dc652b9e88baf446a627f9ec45d2b5ec55467ca9c5e8fd0eeff496562b685c65257d823c7b20e9e2ea047ea1622f2f9585d1c47b7daf444a7af93c91522ca6a16116a580912889dc3b8be0de7fa223e8e2915ebec0ef2744be5460f68a84bd3b193caf4a93e54eaf0793fc3fe6a9ecdd1e1e536176bd2954e0a722cf2bd27e2a091339297ca7c5ea4a1f33d2954e7917a24aa54fd3e53cbdf70f08f22ec622d5e4ad31ba8af14f4f2c73715b9bccca289caf4a927eb32b9688bca4a992975818af5d5f22bca743d3f13fafc5d2b14e4dec69995e56c8b9fcb42a3032bd2bae8af54881a2f7d51e52a0c965e222a349caf035a68ba4291615b95a8e228793343ca72be32bd1029b8f25188d232b5033cdd3ea388857d4626e6b4fc657a08d889465ecdd0f53c0c2864a4457a06f5064e50c941e6530f5395ef99ec1c52a6a0a6cd54e93c55fe9b8af1364595e43caf49e7ebd29c14a3ba7d2f3fc8f2f5469f827f714fd651642ca757cac9ca524f429d37278788b49d5b92be60f05 (by decide +kernel))
       )
      )
     )
     (br 137
      (chk 7 4 2 2 5 12 0x01ff2d11157a9422d5a9e87dd5c8f43d5e1253f6c643a1ea7529255160ef915e9b88b50445a3c57be60e15a4c6a67d03dd8d16a526ca9cdca39029194b0f3fc9ec1d4ebd0a748e7256e3223256a1c2251eaf29d3111a55946066459573d9f54e4c4a5c1c4ac8d5ebd05499d075788b08b889ec45ab54ea59688f25a8ca9cad14b839070f9444f6358df6321cad53a964b17 (by decide +kernel))
      (br 127
       (chk 8 4 2 3 5 16 0x014b96a371553d3d3704554d9aa634f53c5c26d7a23696a7c163b3cdd4f9a9372b4a3a980fa674a9a53ebd1234de7a5194b0353853e6a9ba7d6a02f69a57d2e6a98a5a51a9e2f1926e13f37478a9a6a9889b91af44aa0682a9419c7f1ecab23a6e9193782a7d4e27ca526d0e22a8f504a797a56d64a38bc7c44a0233a324d8449371143e6e19d4e13e25a8ca7e9656a1ca3156294a625b4b44a32958b87d0a34dd3e1d54b2d2b55245d234bc52a46232958ba7c979463c8791c52aa75ebec1f7154fa5e23446c55314bd7a13f4fa63294cd4b0949d4a50e26d12a2a3115069653a34a14f857a3411ea39b9614452a755ecb62f07 (by decide +kernel))
       (chk 8 4 3 2 5 17 0x0294f92252514b4d48948d2da7a32951565295a8703395a774954a7ccbc8ca3c4a97aa7101454bd9a887a0a521529a9dcad09f42cee4da56b245d694d44d6c71548e5e4467b1f0ca21c810ba91a5425e91a548746a7e2e0958bcb57a9e89197b3d7cc1c4d51e4f49a9f2a089fac9013e50b978f99e852a2d252549f1f48f43abc4a9564f8952b47ca1d4aa78f9254552d1394969e56a067ca1ea708f2f497c2cf98f852cbd4eaf8b88aa7a97af5290254ad28d4b5996c5d031234d926f90793485465e54946a594829d5aa57ca832583cc410e4a8ba9ea7e6a0de4a94b53d571740c8d14687cf453e9647e7b3588a0a0a31b90f1707997a0a43a9c83a2e7dc3d4ab905ca3d191054c52f5c94a5e92f17294cf60624aa57cc1d3e08f5e93e294bd235f30721d5f3b (by decide +kernel))
      )
     )
    )
   )
  )
    · exact
(br 130
   (chk 7 4 2 2 5 12 0x02cd1f1b1465589c9229781845d2293a0566b70bf29e724f850afd2313ea70651ed41448dab35b89cc6cac886a7672968ac93ea0e253999c8497a1e4fa73238385dadc8d9dc9f94a25b231372f29e44c6d6e25f2b48d460ea50a2f2b26c28d4a94a7b2327f1b83a7c4f69a1129f1a475389761a49f0f48951aa5fec3 (by decide +kernel))
   (br 127
    (chk 7 4 3 2 6 16 0x04790a4d6422dcfd898b77b86b1071215da6e4648636b7090a35764ea3c2de6a2745ba345d1d6428511b5bbdc2368f115ba91b90c1d1a41cfb25f2b46d2952a8c295469ebf53e0ef2b1219ba26b72529a8a5d1c9f07955a9e571b12f28e624083c9472b94a7a89bf6061fa1c4854f90612b46d3ea32152144ceb292267ba429a89f22546a554b0c12d9aa7d2140d8656899a2ec340c488c34bcd502bf (by decide +kernel))
    (chk 7 5 2 2 4 14 0x14105dca52b2cd0d83a6a878ba8bf21c7bbb977205fa29e9617e418eb474ad0b2909799dfa4fa949f96691913350975483aa064ea369f2bd4a4bd1b1f4839c48546a8e2e04d90f7f5b8b746cd48189ccd546a50538c246cd51303f8db4d2756696a26a55b8a551c5deec3 (by decide +kernel))
   )
  )
    · exact
(br 97
   (br 131
    (br 130
     (chk 7 3 2 1 5 11 0x07754ca9afc4da7c3e4b3a6837d6ea6485554365f4f05fc044da7e429fa5b591253d92f4fd0f5e89127e92ce50f869f33b13e14f3896652cfe72aa85067e99d645288b25c9d5cce6430b045afc38a7caf2725dac87b29d4a3e52123486d6d6f1b2a29ea9a4042f54645a7d2d4f491aca7723 (by decide +kernel))
     (chk 8 4 2 2 5 16 0x04f84fd157aa0c84514a2c852da3a7240c34388bd4b50d235461363dafd660a34698c99af49d5394a22d3b14e5fc0c7da6f3f0e2599365396f2d0a99d9664fd3b4b8b326d6e5f89d98d5e53c342955213a6f2fc52cee061bcaf4ed4786c952242c9b8b39fc85330bd9f90f2713926eb2a2cbc27efb90a6697ab21c6473d28e40a8a2d663868719fa4e29646439372d1364388695f4da2a472524a9fa5ab4a1b3b4f9334ed234961f110f60893197abf518635088146d4e5288698129445d168f253a9274c53751c496d6a3ccc224a5152579c48526e4a86a633b2730b14d93a76a389895e6386c6c52c8d3e277314361ef9 (by decide +kernel))
    )
    (br 91
     (br 137
      (chk 6 3 3 3 4 10 0x052e2f391399691b41041cfd1620d6645e462748326c8693b81a2e91408a2a7a25d1681ce51a0a5c5e7290cb54b1117e2249729c36a6ca5419474f61ef9 (by decide +kernel))
      (chk 7 4 3 2 5 12 0x0494a79452447b5f8a5c5c1ee2e815390b59cd410b49e9a9d5991a1274e91b4d81899cd52d8bc445255b2cc59a864694f17409391064fe4abf29c9f8adcfe8e1075b122814face220755f94e59ce60a53c8da77054bd31878828c69f907390815fa668d9129f14f8dc3df30d08b94e8126e6a22e0a2427fa6d4a4d43d92252c156701 (by decide +kernel))
     )
     (br 81
      (br 79
       (chk 6 3 2 1 5 11 0x10b1374352588a24f94c42228baf4ee3891a3e890a6a48c45124d5392429bc464649c40525489dc46a254afb (by decide +kernel))
       (chk 7 3 2 3 5 13 0x020297a329c90b4051722f3944d2e40477273354f646bd4948b889869f68988ca1abf26c26d3b44d7a972248ba4b2348c4418e720faa910d4d97e9da5c8b15245c8e030501e66a7725e971bd7a2229754919079909fe81c053617b1726d2149626a5092afc752f672136692842ea242e90a37892afc77a39d61af9 (by decide +kernel))
      )
      (chk 8 4 3 2 5 20 0x025c8ba94204de898fe4ea9c4397c44afc54854a2e7d4b91229c7c9f53a4687da267cabc54a5d4a83029aa4a5225f64191721aa95f93625c7f2cc58e2e86abc22eaf4ea0636a9440aaabf9281bacc5e89ec4cfa26afc8d45a4445d6617e45d6644c3448c648ccc66a9ea2610e5ea6e4de8a9dc844e67ea2a772328e9ca8aa7a772f26697a6e919332a3239f899a6f4f3fe07191174be9e45d2fa2848d3cbd161a69229b97b458ccd44692e2e5372fc9f97eb31668ba9c839c8bf29c46e72b34884866e9fa2e4de4e41a8ab325cbfa2454966914bc59a9d3f0d1664fd56538b3234a94189ddf52225c91097a78832467e174bd21c9159ce61b138894548c25ca2ce453a7e4e43c771fca7139ad85f9ba7e370d7c8868faf90d25f94e4b8b5ccd1945d2f52c869f240d141a66b3b4f82cec2449370d2fc36a052287c464a85 (by decide +kernel))
     )
    )
   )
   (chk 8 5 2 3 5 15 0x10b04ad1b598aba4546af0abacd221673996c4cf62229aa8c8383d91e911c622111969ed5b4510725566519f72722209fd55222667b56c465b138591742c59c6d072668b90d41d1f59c448191185a6d3ebd11e24f1142889c6c26b1b24b137ca8c87a4a7dc455eab13a8697a22f1b42d664b40d3034351622c3dc5d6711096a82b35ec2e262cc9f24a829f3032b62d53986c2c2047509ecfd22bd4362243c837cc4d3698adc0f98da169f047e6a82d560647df280a6d6e42d133e51b5e88944cf94c556ff (by decide +kernel))
  )
    · exact
(br 125
   (chk 8 4 2 3 5 18 0x04341ff2b4ea8c22889115fe3aab49b0a31ed5e1cdfe878ea15e9325c8b44c25e88c4d16107ada5eaf3fd273d4355abd093127154d449d358d893cf51b4ea8dfe9f25620d2b8b8a11432526ca7274a527a5f85095235c349d53cac28e49936bf2964a75152868a11cc6b2fd262ed0e13d4345b450fa4a4879ea1aa94b8f221b4544827caf0591bd7e6940db49084fafc6b9e8a6ca5251ad267d29c4a67a971e53a718384ae4227d398ba06970a790a6b0f09f43a4287a2629dff1b20613b034fa362369f43827d27a2a1c794ba1f0742892afcff4d424a6746c7924a7d2f50d5f8a15395f2b06746cc621d5f390ff4b90ebb23693894abd1b928751f51b5482d867a29747d4487d1fe1f42a7c46d3e25e4a5ea941fe53cacc645d3526a9297e9ea0f2727aff125949f53e52a7546c3 (by decide +kernel))
   (chk 7 5 2 2 4 13 0x014b87cf443cbb99a8e2a72b0cebb5544b97e57d1e62fd05daab3151d2b7ea531b266112539572b9ec4446e5650d4614d8da7ea9aa299cac4991ebb12b89a465dd166226c26f6d90a5258e7e11e4ba8e665364f2b08f28a9795a6625c9f22646bb9ec1d35 (by decide +kernel))
  )
    · exact
(br 97
   (br 81
    (chk 8 4 3 3 5 14 0x02428a91217a972257f2705da4e4665b0d2564fc857a94c1c54891d252520e4ba4d3e17e9d1f48708aafe5685123b18f207786a4d7e910514890e428fa9f12d4bcfa3c90a1d4931f522975e84d54f2f12b538beaf0714ba368a8b0a1a711ae0e17c2fd047144a7d1b171014f8752e5218380ea3c9dd22af03b9d5220ba4ecd5122ee674d52e2361265a7d13a6b46a7e2ea517637a062a3039788517c928bf1517696a5c9aa5648a2a890ee44a4aa50b253c9d81c1d3e23440e0f2f53838a4a4e9132b22634a4445696456369f5f81c51348af4928be388a54486f17c37a948983a7d5f1105d888488fa93cb54a46c2ec9196c1c06a7748a9426b012465a9088d1e4915d8969dd0793a5c4890b155e891cb52924f19089a683e9123bddca591246cd54a4de2b110779189aa354a17e2b1b0ce57921939614553d8dc1d3eff (by decide +kernel))
    (chk 9 4 2 3 5 14 0x09f43d1725e2c2bb43d3e2a481579ac2bd3f4950fa6c84539124b82ca052627b0343d3e48afc5794f5d8912bcbb97a1e8706fb6846caca909d1be424853f10e2d54945598bf1526f81c467a1173ed164b2910f579763c8144495da1ea746857a353e27d0f4e89da1f112460b53e3b8df2d4352243c5da4f4543af4a28af2fc57903179694724e96cbc25c205775997c5cce21e5fd245165e5f4bf17759bb89fd2697179487125e5793e2052e5f8bbc4c4bcbccf170979796d9e8599c497a7c3e2215b14f7721c5c45d3f4ad5e4d93f0b0bb90e2e5de231352bf417e5e274fe4380b2819ca572f24e52a731357848af57e585214bc57afe0e22641ce52b08153ca6db67295abc90857cee564890f070679584364aaf46d22bf888a909fcac9154c45fe7b2269c9132f88722643ce4fe4354d97a560ff1b0a69752c8dc8453a572f4f8bd095a5d7a253391027f8dc5c1ee7e29c9f4b88192e912069f8bc457e12fa6a8251d4f94bf44193d4393e13d59a2b6d5f947454489127122a9b9069f07d2e6425fa5e9e53c4427c5f93f4f9a893afd2f7ec2e1e09ba333f5e88ccfe529709f12594ce4acd1d2e4a607172561f53ea285e8873b48829e7267244276429f0b34fa5648afe0687c460e2fc8aa9c5397e2464494e9f246bd9e89f8ac6c09f3894f3d8dc1c27e7a44c1065d9097f0f88a5dfe85 (by decide +kernel))
   )
   (chk 8 4 2 2 4 12 0x026b5b88a2417623150a756848a57074be1616651ab5352ae499672b8b859926ad1158ba8c54f2286838ab52b85a2f079d8a305b49946ad03d8e2937e89f1ec6f5187b56a4424c49abc9b7e859abe0e1269126d470b939494fd1f50c2b67f2f145504b1cb5fa232436033f97c5c4f425c919fcbc9fc5d5a0ad439233fa3c46260734fc6c2bd26ad13ea31261f4910ce88a7d46970715793e1f46905f19d1b3ea7c915189f4dc1dfebd (by decide +kernel))
  )
    · exact
(br 131
   (chk 6 3 2 3 4 10 0x057a449f25c4891b4fcfc5060a4083a9c4a7948a7246b94f89f48cada26755ecac5eaec505434a5478d92e505514a6560d6751ec8f5d90317 (by decide +kernel))
   (chk 7 4 2 3 5 11 0x00a723e2e8114e9592252af4149579dc3da9c9795cbc25d7a549514f894aa32b25693a6d15a48bd53a8c3ca233d25625e06091274854be56974557a1ee22bf13d5060aa389712e9ea4705446564ac9faac27f2f4ae7b05222a54c60628b1927e5dcb499a931548ca3cc57a1412bd4595d6c46577234fe2f13 (by decide +kernel))
  )
    · exact
(br 131
   (chk 8 5 3 3 5 17 0x04f6229494282cac91121a6a7e2e513969d4bb1054b545959223a976710fa528ba9ea6214d2860aa8a8a6714b2d46e56a312288a2a8501d6c2bb2b65c901146b91c52996c2c1770552ab2a0a8a9ea53232149b90824f4d52a2238a8cbf018e669fd46233d24e998579c67f0527b2922294a16565053d04dd36b6a0c141433d5060b2b4fe369f15e0671ae6e4bccc0d4712065b2323d7617e4b84bccd3e40cb65612295c149fa2a9f2044ad4f4fa8e40cb63642c5c172b3a8aa3cb53f858968389bd3e91abc5354756523519d4979584ae5a4ea8d3609f3e8f28ba569729c409368f0518b53e11d1e979334ae7a710e3235d89f2bca70915f8933b94e4da8c4d89b5fa3e362369f08d8cece2fcf50abd (by decide +kernel))
   (br 137
    (chk 6 4 2 2 5 11 0x095882a2a859e52d4baf452a0610a8a946a75ec6d1708181adc94a56176a3c0c5d952a3a433f0a755cae7a4fc9faa65a17648a3c90a0a1068f4ac919fa5c4b51ea2a957b11 (by decide +kernel))
    (chk 7 4 2 2 5 12 0x03b90a4baf49f48d294ac8a92b2fc9597f959a8a927cbf17f2b948a310a51a9c9fd0c51cacbf5ec6c2fd290eb2346e6a2fc1e66e5fa7e2ee3735818a72fd434b62eb71122452e5368a2754a5ea7e26d1707d5e9172f5455fd353f968a692e558f69fc0cbd9ec441f60a17f0b14f234c44da465fa6f155e93e25d51516561235ea56a727cbf14aa08a5051d354a5faf65a45e2a8f8d8a889b4693a8da7d6f01 (by decide +kernel))
   )
  )
  · have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact
(br 125
   (br 126
    (chk 7 3 2 1 5 12 0x0972263ca95152c44d52b8a90f98aa48aa6214532a5ca2a95154c632bd0a58ba7c5354a92a6aa7a262149709129d314ae5ea54f84ba1ca312f469025192f3554a844d53a4c5274d57a24e9aa5e49d314d61ebd5384dcbc87051a951195a4a176a58cc5d3eb90fe49c4c942464a14962eaf43e2621e40a269d9e887a5d6229d0eb3 (by decide +kernel))
    (chk 8 4 3 2 5 18 0x02cc9f93a7f0f07d4f68a16252d352f93c1c529f24652721c439fd66af0862267e4fd3e8d87d2255e25321839321030f3fcb15644a52e19d1b4f9f4af5084867e9aa37115c8284a757c9cff45c10a7d4f8791352e0fa9f2655e9291708912792a628c9f4baaf41d6624e6711743d43214993e91a795384fcf29f23c975cc8414ef950a3229d665cac412e549f53f2361e7fc4c46d274fa8d4b1509b42e2a27c4d62e83a4eaf26a978c84d64eaf808a527d154bc444ca1254a4f50f4bc1ee6245d66719a842a7b4d8ac6428d219a8535fe8b9f62b0153843cf242a762156243e26972629da56a313e53c6c1e54628d1b4fd3e2571b3fc42a8d4e4fc97bfd2e26253cbc8c89726e172187cd572bd (by decide +kernel))
   )
   (br 131
    (br 94
     (chk 7 4 2 3 5 13 0x005f3ea942fa4f050de5192f154ac8310b8a8e2216af22cf740e0229e8babd274ec2bcfb158cacc9f813f3357d1e9b2a49fa1ea2d0c9fa5f0b9084b93e47a6d3b14b0b4f64e27e93a5e4fa1659a5ca329c8f958bee144d8f226c7d3daca3111c9f0988f223ded2e5393f0f2ca3d8fa42a164cc4bc2d191e51e4fa2c3e93eba8f245a8e2ab9 (by decide +kernel))
     (chk 8 5 3 2 5 15 0x00dea92dc2ec9fa92a927e99a86979428b908a927ca129e563fd1eb913e81847a2c85abc5c54280a4e15e7d4b653132c42be9a969162bc8b4e5375252b8083914d4992c15665749f91e5989290a889f51610a7d3cc851307d45ac433916a308d1852e5b892d244692742cfa92c853e25c4b9f55222d67055ca944f8ff12795a7c5fc88a42a09f4a192aa5727c89b2a50b10b4b95e8794c4ac7b22d7280e1d669d13e47a7a528a922d3d889213dc4f91649d1947c464a09746d14939363fd1195a7c27e9743cbb3dc833e84b9773f3dcbaa9828b6a023d91e57c9d3d2d693a7a88cac9eca440d4f103b5dbcae35a8e25d0f27dee579114f5294ee3325021c2c9b4f67e878549369ecfd191368ca3d1657c5566b5 (by decide +kernel))
    )
    (br 128
     (chk 8 4 2 3 5 15 0x05e96a8f10625d154bd319a8bdaccac14a5edd426ca925d2152d363a1338ea372b12e56e6f2113952c9d35828bd4851727e2aff0bd4653150d034d85d89bdca1a264860a7e8a945e2ab704ba0454a649f1151469744e2e4556e8d7e8a294299a6e4bd21224f7a6c753524295a4b1508f97a4216e794866e7ba7c3dd4d4c5358ea569bc0d4a25b210ff2b046dfea78d51a4caa60a05f989ee650f6263133dd35329193ea94485495a54b050a7a8c997f81acfb4328e2e95c557aa713a528a52f4fe2d4bd0b640d1b90a953e1213793229e6b051029a871474814cad4256a1c852d82a6a4d5218e9faa511d90a0a9aa56bd0494998e9faa53c90e5ec5d5e2268289ac154b275b9450b2578714f8af4c94b4b46aeb73515f2726b3752c7426ea58e91749d199aaf490a925ba869ac15eeb3 (by decide +kernel))
     (chk 7 3 2 2 4 13 0x07f9fa88a4a970ff225164badc2963af712e41547504b14fd1d8788e94b3f7bacc27ea189fa1f599894ea58e88d23a4fdfe53a4a93a962b211532b04fe6259952a54963a12b7fa2cb37ec5c4195682a7a8aa3651a1e08d26d1e9bcfc7ea7a82a2a51e324dc3d0b4b81ee1e9746d4e0fa51a5deebd (by decide +kernel))
    )
   )
  )
    · exact
(br 125
   (chk 9 3 3 2 5 19 0x12928cb30a32569b2e5524bcf710611a40cb54d50ac4b98684a50af72c52b59c1c26b3f4b9299c84a60e97cfca34fafc12f2b7ec3c0db253f49d1c50216290cfd2f0e2929068f8389928dee4d458aec469fa28d2f4947195a055e43c94abc4ae529754897d6411e8d2c9323dd2f42ca428e4f4ae3692cd418c8d42a94fd4f84c93f4d4648682973fa8cd54d7e9328510343cf7429135d9468d1769587b28c994bd1a4f91b28cf7428fd20c4c92e3d8d621dfa519128d9aaa4a58a320e5609fa629954cd4909ee97a061e2364d65e990999aa3cfd41d3e9d21e0993390a4bc9923c85359ef0f2967ba0d023f48f4fa948ca2a5487f2144690aa92048f41ac54e0fd54a9c25c9fcbdfa90a7d411fa1354ea3cf711e44a8d3e4d48554a94b15c821d531b0812a67e9703dc6c9d408a92050d4842a64b154c8a998c3c24e8e41ca34bd1b4092f2a51b49442bf5322648da148f1333128c979aa7d7e2c44fa2658a945f91e4b47d5493e991629589f14723cb391f4b165a5e4e1e4f9fd2b9a82766a215630f4b52b54c6c5893227442ac4a52666a9d85061eb125caf9593efd13e95c1d671728e2bc51a4258a9cbf8d890c3c4e96a52a2e294b527517429354c97f1b242a892e57a170717297a6ea34f8b127cbf2424d841a9cbf8da642ec9f8da8c5d871214a304c9f5764196242a8e9f93ea71764f92e9b13ebf94c1d52ff (by decide +kernel))
   (br 89
    (br 131
     (chk 5 4 2 2 5 8 0x01264f94a9fa6c5f93eb72424f95f232521324ea0d7e57929294b948d3f0b (by decide +kernel))
     (chk 8 5 3 2 5 15 0x11d0b14c63a80a1e2fd56a923a87867438b54fa6c525259aa7a9889b295234d5318e91d20a529ee7214a82a7493418b14148110282a7445c6540a0a3da84932be9b5f824c812fc3c508ff4f44d0e1529a8989fe2e53e0a91c3c835388ba16814143ba6285a32a54f9614d47d204418fa409270b26c4dc044193544e1e87152a72bc858fa4da7d331b0b12e92145d3186850ce491c3e7a24aa10ca29d423f92e8108148e9a9a88192ac44c51748eb68593f819312590644a663a48c2063a82acf1b42d3e4e51b27e91a26a19358dc5c589030b0818e885a053f29087c945d1b4fe175391446327d0a2c4a13d81ecba92c3c9f44c148da1612f0b25889a4a6545a024091b42d134493e994e8852248b112818214f65f22c2d9fc9b8ea16671394c69e91a2685c3c50c04a1a260998ea14be23a891b4fe8310a3f91241a7d4ab7 (by decide +kernel))
    )
    (br 127
     (br 131
      (br 144
       (chk 6 3 1 2 5 13 0x017c5290a468694ea2c4d9495652b5153f2be0a26ca34ae5214e991c47b2bd7659edaa917bad88b5d8acdee264e5554b5314f4bf8dadc292a3c6ca312644936bb4c5535f (by decide +kernel))
       (br 139
        (chk 6 3 2 1 5 12 0x0b0882a649f204fb7923c2f35195ac494cc426e53ca52d95976898a88b60a4ac205fa8b58a84284a996a2a4b562b90a3a028b998b10a4bf457d6e8f2913b2d4c636bf (by decide +kernel))
        (chk 5 4 2 1 4 9 0x0414b151d131139993258905579514a494a5aa1133315388297253c8d3316d94a0b1b28d3f2b (by decide +kernel))
       )
      )
      (br 83
       (br 79
        (br 126
         (chk 5 3 2 1 4 9 0x026a39a747f97cac07f4e9b6567906b23c8595a9445532bf (by decide +kernel))
         (chk 6 2 2 2 4 10 0x01f421f314fd3a44943350a59a8a52a4fa509024684d6629d2848d1f5320ab959067947c6c5da064d90a4e812cda40a847ba942da748f23636b7 (by decide +kernel))
        )
        (chk 8 4 2 2 4 15 0x0256a11f5622be2651bf44fd2d274a3a793f526b69a8a395c6c2ae364c8d61fa9b92ea53e94210aa15b89d2fc2848d4293a4ad325fc6c29f1d978994e4a1898995fbf47ba269b97eb73684b8fa518ec45c8d18c99508fa7b1fa6b29a28646ab4093751c1fc8f558c629b6753c9f903132fcce58bf43d8feb7878fd2dd77030d250a6227e98a564b1234ad3f98cd426c718e90680a569e8bf9891b1b4c91d4d50344c536a32b08d1136f98a468ac6ca69428ba154606aa314636a849921e5da266b040a848d933318ea14266623591b87a029d5b82dc672151735946810c68b8194f6bb475468d08d16d4b8ea1e9ea26419350971d20d7e1941a51d2f9f48551a640bf1d43c833eac5faa9 (by decide +kernel))
       )
       (br 95
        (chk 7 4 2 2 4 14 0x046c08556e86a4ca4a1cd52d8dc5c5a61625f0b16985a753e14d4a5fa87ccc4649d5bcdc8ecbe061fb5b8b92f1f6429710a4fa5e47420eb62fa7e3612e459354cc7497aaeb3ca42663a9ac6c0bea98ea669cd6d494de060998dcd64213294a8640d439a94d54c6e2f3108ba1853553435241164fa14a3549325bca454cc52d8da4315 (by decide +kernel))
        (chk 8 4 3 3 5 15 0x028c9746c40cce3f55e1fa909532f2c52e20685a5d46a102363aa9294a30fd8ea5a8ba426b5b8aabf52e475294b47e92f2731b4a4972ed6f03052c77adc0d6e8cc840e3054a56e43d0a7eaa5431305dc8c8ba5a9ca36908a950c4d6e0bb4b95f170a94bcac9f7ea0c1133523a8ad0e360d236a947926a857e858932fd508b74d6422ac750972fdb44e5464694a3696e8bcdc1265d9633f296e290c4c36a8299a6a4ba6e4acb746d354de7eb9819191325b88d28e37171269f94d9b91a1271d89c0d0217251c0d3328e52a4282a6e8b91706f52a8cfd5ccad3e8f099a8d1b4780b5b3964bc9ae7247c4d6e4b80f73aa9696a98979fce452cab9ca531b27f2f14a98a9a4fca34bcac5351e13a40ce5462c56f37818a1c6c81a5623aa37ea5d5201ad772340d6e3ccdd3e9b (by decide +kernel))
       )
      )
     )
     (chk 9 5 3 3 5 17 0x09a8998da8443c8eaa44955286a0d6e14a7f0a525d233f9dd4607b40adc9909981c94106b7adc6c4e61b0b02667e57c764a80c5d431325e27a060fe87cdd1343833a2ca940c8123a1355244e060ee54a94b13e93f44e1a7f4c92350c971134b9bc8184860a85a0737459fc8da730d5184e63b1309e8e90b4be1a8b13922e7f035b9214d452a463916a3ea653e9b07d54833a6d42a189f10d40a74b909f35a2686a643f906a9031a153e27526a15b87723692aa4a09b44353e8790627602434276061b637358e829eb2c754d3cc6d3985a64494998e8a4a9f1b50e17299894326a54a2c4fcb594d9dc760629b3b8b84d906b52e481a5286ce61623b3989896c2c43e169dc5e86b708ba6b1d27e4aa1a72a34b880a649292546e2e908832651386c7450a3b354a48ea1e99845aa49326c998dc14f6bf0296a3052c60620a4166f232954213f032a6624c453513052c48186887cc42951a54a84811030d8b813b0d4050291cd49b2b686a365fa6f03123ada6e0cf3148e361c531929132631b4bd238796d4d51b4194d4d53180aa40358ecc498c34894e9422a49b3ea7d3252d2f04c6bf5352d0313e52c148317e106a54fc5eb62630d41498c5d292969f1b04da7e072309c9373f102a548e3b135b840a2e534892049b4693a435132242c49dada052325c7446a0a8b93b0151a9c43d3b928a08f626ca14395e5fd0c91adc3ea1e4bd01a4ab29f933aaaa410a9b14eb72a646525398da7e421434854954666526769cc6d2f2732d86894cb54d4c44e60a2aa8358c361707 (by decide +kernel))
    )
   )
  )
    · exact
(br 125
   (chk 7 4 2 2 5 14 0x028c992cca7a6222725236bf1319aa9d3251c5c4194e20d25245662fd3f111328386301dc9e9928e6a5ccbc20c9f0a3cc6eb0d09f5fd35325cd191451ee8e87afe5258c962e1320ff472be4ab326c9f43e22b51462e50f27e22a507d3a826e1f119a92e4292149d1744513868514e28dcd4445173e92287c3566083a153586c450f53845d228510a7506551cb5724d602bd (by decide +kernel))
   (br 128
    (chk 8 5 2 2 5 13 0x086ce421d165ea0686a6c11291c150d40d1689adc9a8a6933254d63a13216f4d46aa49f8289a882a8e8689c8d4d5e83fa270326abd0fa9b2dd4aa71339a84cc95358e85550398a2f1d04bd6d31819334ed319a84ccec8152d1b8bc956a12f5b24e21a5d5b93222c994ba760a1134ba3aa35eafc52c9b8e91d4f5412f47d1129d8294a22e2b7515063a0ba54c76624768ab52964a4749b282a1ab20f645c8c1eeb6a18f31b2e845cd533050d64fa324da1ea55bacc2ab4f2da5fa8a8b1335b93693a8a9f04da76b29996aa2ace420a1a6c8dacc6d2d14f99a87274bc4f6869ca4f235ea7707 (by decide +kernel))
    (br 131
     (chk 8 4 3 2 5 16 0x008cafeaab10b92dc8b1eca721c994ed0a2aa9127d4714d5ccee4b1111b42a4aadbe420eb6348c643c895493b1a5164950d42d3e26c9ca2c24f0d1f67e3ca7d7208b48afc830a68885396f1b0d29bacc3c2445aaf2169f5989ccfc87a2c87aa44d906458f25fce29f46c141f53e27d472dd277c91b03ec45369f59a1e27c8da4e49d7ef917e469364fc452f86849e4a9ea1a59a7e0a1254fa1f1113f055cad427d665094510f1469f9089f54ae60aa5038a23455f94a328af12e9f43c8da6654a4e1464c8ca93204a2d1e162731b0eaa4c9df20573ea7ca2aa6aca77378884450a9f43c8153afe1a514a50a33a8754289f88c3446e7688a4697893ced0b46d3f296722368598caca46889c53f0504dc6c614ec3793e459c52f82c3d72bd (by decide +kernel))
     (br 137
      (chk 8 3 2 2 5 19 0x1170a3929538dc7414655c748d9474792be423b3f4b9227cc44318aace49c9312ac9b8ec6c4c9568bc450a14b7c9574705fd2d6e589371d1564dc464ab323a888b14291a3a946b91478894f1369bc44af46e3a1f31b8787ca374723675252152a37c90d13a868fb1741c94388b4a5d3f2653181a2e16e891f5f252d3b86966243311535466292be42a4b798c344cace361127c979225330d4f51988c741f30d8da4b0f5f84c6369191b1d08e9fd5643a2e51c4572b50599b5212a453c6d171211d552819664c44bc962eb708a54a428ba8e3aa505996aaac463a1393a922a328a9908548cfc1f29142838a4622b38685fd2e59916a894b1d09ca471d4b87f52a8c8e91d59c6d72bd (by decide +kernel))
      (chk 9 4 2 3 5 21 0x0495315b8f618e231d46c1f42d74b8eacc2d4e27b88a36bd14308d5b926348b2a5c89246228528d3608d215130528d4e11142a6d7a40d432433b2061b5129d0975893229253cd62e98a4a4e481c963a0ea32a5c910912e93289829497c935414f9083266db4d266a6a8ea1a768bc956ab724a5a8d228693c143fc94b520df23a81164fbe56b6b4ca631b044a0cca204349028ea24f94e84756d9aa4a8913f2bb1d32ad49f245331110350e4a8d9f482a3aa694d42d25414a6c756e20c8927e2213f112642dd16222a1a9ab785936974e89922e9d246362764963a0895bc753a85a651b98a144f902318639883f9363718c2fc2df21449f017e368bbe5318e9956aa30838d8a6d0d2546e2e29b1b4960a5348da0c9dc963a0aad0e768da0e227b10b132a698d2e8b9177c84749f1f47f2466e5cc2c42a3a8b10248a6c4fa3a48be450c91999ee2229ea707d51932f92e636bd5f8489fcaf05baf9564c4a3d3c934de1e4197e408815393e09e8bcfc269472fa2e929fc2fa7e34a2ea71052aefe2c48941afc938fa8ca169f88a1453d17af92e5fa62045ebe5b8da167f11145e4a40afd2212c8952ca7a66f90ca1ec4b18d0a4e64ab12063a47517494414f945e9f1b878409724bd6d3eb70adcfc92c3cca44911494ab5f87d4f848abca72fc831129f8d8a791d2fcfc49d1192afc2267e9f818651f425e9e5fc749127e4ba0c41a24af11241a7e169909b4d63a4fa068ba86879351fc4da4c32a043395e41a649f8d8329a47b2645e49f9c4892bd3246d332fcf71d27e22b515e5f83ecfc1c4a79f8ff1d0fe912fc4889b42cab38a2e9f13a4d8f94894f4d53745e1e5f85acdc19a6e879c53f1b428710b5216164da6b1d244318e29f21e5f93f1b4caf5670d (by decide +kernel))
     )
    )
   )
  )
    · exact
(chk 8 4 2 2 5 18 0x0126132b72a543448fb318ead4bd12750d7a5ac1c2bc7f27c83a56a71650ce53acb4793952bf0bf3aaca9b92851c1d0a11e28ca3c94a75fc9e6a262854d61e089c9d2b5f82853e3f936872c4a31365249f93a5611749d46629aafe3628c2054551e92bf83895a6ab388c349589395251a860e10e4992f272a49b28c9d0ea0b64e4d8fe670fa939364ea7d355f8ada564f8bf3fa6b2757c956a2740a73e92d50c5c9b9294715528a553449d0f43851a154e4fd0f24f4929d7e2bc9f11328d0a8aa9c53afe3622e42a9cbf88c357afb (by decide +kernel))
    · exact
(br 127
   (chk 7 3 2 2 4 12 0x027cbf8d97211ab98888da8411b509e50a2427d51a7ca952c54ac8a746e2a978838fa75242a993f154d41c5113294a4451b2966a28e2aa78c9354542bc912752e96826c5636bf80848a3c554ea52883a2e754793648a8c23c8352a5c1214b97f4f8793e11e5f99e3612f0b4444fc6d473512e8784dc6d112147951c5572bd (by decide +kernel))
   (br 136
    (chk 8 4 3 2 5 15 0x05852b2245289ad3dfa23ca38a96a9f0af14b5942eb91faa7528a909f53966bd13e47946a5a28a72ed3f4be6a5ac644be6aa59124bca352c854ac9c92f352249d538b5122428ff4b272a5c4c48ac5670d226528466769f5ac942449f5c97640caf1434289f64ca3a2a9c4852f42a5a51ae42cc9f4294e9d24228c8f27d72b58685da5a95ae62a1064fad52f4353b92c1c0bd9edb6329b92f27c4381050a52a32b14bd2efd2d414b212c52e16a52a3d3e4857b155c91553a4b0f03eaa4bd4291756ca79ed459a84d53f87946bd0a7cd5454b57a9727d075c9122f4892cc974fc0991952e9aaf49d4ee7f2f27e4ec1e1a4350f5a84ac9dd551b5eae62a13e89a8ab543e4abf (by decide +kernel))
    (br 139
     (chk 9 3 3 2 5 17 0x10d27f1920c7d102515254a532a112992a3248d429aac44891549453cd566b92325884fe6a94cbc40a8cb144d4212b53e5e3c963355ca344650a0a980963414a64a5c9014ed4f1224ba8453e5e58966b99a8b3098cbca353844a657e4797259cd42457e5791b8394641c9747ac61a9d2a2868a5a4327b685fdb417e8f1c61b598d88dafd464e81fc8138912bf24a4489f25e5e5183fc952f24b1b5fc3443d024f86d5092b24335598550aa8728cb30552264abf86a2b4d4c8152a32746d2648150a2627ca3aa57e9ac965246889c35250bf318aaa158ad423e0e1628797c1332f44dfa2a91aaf15e25d6289a3d020f2899417ea0eaf59897bf459953075c84864f2541c419220ef2741c50a065e4b480d05198988324562fd53892cd47d2425384bdfa3e9e48d509128522a2d65e0aaa112f9a99cd68f4f8a688da5a7d8a84b9f46b23dfa9f51a9496a3687a5e428bb27d2f14697cac979630743e1a3f44ba7e91a0f454bc3f4caa54d63225e9894b35456024554709a8fa91a494e1952d1571b41d31a38515fa4fa9c8f95832bf52f4c61f0d1c451e0e0e2850a325e8f457ea6b190af27447a666a15b4bcd5fa8d815f354ad224cbf62b015f82fe1a1c6032710e4acca514a58c823c7b4564ebf44ca580bf486a3307599354b42fc9fa285f9227319c97a92acaa24bd3f32a5ca31223ca7e6a12e96a9c9f19ca3528accfc5f93e7319ca38abf43a92b07b39afc3aa7ca39a89f19ca38a87928d4b1b0a346d03a391b95c1d72bd (by decide +kernel))
     (br 135
      (chk 5 4 2 2 4 9 0x05284d663272cca5808c2cd48714ab317e4baa54212f9aaf4b117a4b9672717a25d0b1529572fd (by decide +kernel))
      (chk 7 5 2 2 5 11 0x11529426626b322a5a886ad5294c96252806f93a8d3ea52c44ac914293e2ef2751af57209d4c89f4ad7a2bd4b21047af49d4652eb159c1c2850d524b90a94b9669d122a4843a5cb38085191e975caf5fa13e49d2942a56fd2d42270d2e44d65a40c044ccfd2e25d5ebd97886a748c89a5c8b95264ebd2925c8e2b51325ea8c5484c4673ecac875e93f59abe0ebf (by decide +kernel))
     )
    )
   )
  )
    · exact
(chk 8 5 2 3 5 18 0x01331310a8b8b1265171628ba76269aa842c6aa1f422e8aa9284b142885098d4d298dc1d7a8ac644ad174b95298a2a10a6d0714284d91e9fa2d3a97153a48daa514b3101ec97879425bcf60a8ea624762a4c47d2dd4aa913f4288518523b0b42cfd2d4c52e11e83528a39190b4c48f11ea38aaf42940ef3f45977239ca66a4905476565244e976a596c5e26414a49238c88f5265a11641c4d0b48e7298af45266627d4796a7317097d354a29296af4a94f499a7e9f82cac4ce0a588a309f46c14b19591ebb83a6ab9 (by decide +kernel))
    · exact
(chk 9 4 3 3 5 19 0x10345d2b10340a24889ed3108510b3ea8d2e8daf4153534a9945355c94f1b5ec541133d4c6428c89ea5d312224ec66064e62e09ca8d1b3ecc57a40c95857e0650a253b5b2f60a46e5a2f62a206445528b9310889b5314e6a28c95f5bc0c5baa44c6731752c742dec208b4693a9eade062dd1b0b7a1cf51154c144450a4751123646d0682a1e8f52a462868528d2ebd0a55b8c7c6d7a90c557313051932a909b13689a2d6eb92729084b91d175f88b29d1306b53a648326c7d54844afca314eb725693a3d3e9d829314544e52126d352760aa323a08badcce6a4c6562435b9c8909531d13295a2f3145636bf5a843e428b06f9088f46d3e4d952a310b4ce6ea1a2646e2eb7026d1b46a2a8eadd3ea752890a3a82a95150911bd1e4ad0b26d2e1f4caa3098a9a8aaed3349d322473512b0fa45d6ba1a4f3991c151b11a8d9031551a9c488ca2173598a2a13689a564d672972271551845d1e98c5636bf5ec0446cbb09946aa449c50a4ea99e90148441912a915580a7d3abf080a567b26d2e44ca551899a74a1a5e97286b72423ea3d1628c51c6c5b91e8b11a9b4f853aa576b98284cd0b265315a94a27c16f4d99a2ca311623d3ebb215732105b9464790a8b2ed7256d435f841506b94c4bf8dc5e2a28c89902418e2bb22b1b4ac26c8b46e2a2666b4c4999318da6caac2c8aa624ae5b2780844caac6ce2a1a4e750a9a631b3ec5632bf22e3288ca4e85a7c9b09722d3337a168f528a34fd2b04fd6c9308f49a6d43b3c6ca192e4f8596669b47a2e0a13f0b23453e8e8526c97a369394985936a38aae57b07 (by decide +kernel))
  · exfalso; dsimp only at hallow; omega
  · have hr : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by dsimp only at hallow; omega
    rcases hr with rfl | rfl | rfl | rfl
    · exact
(br 125
   (br 127
    (chk 5 4 1 1 3 8 0x096a65154e4a6a140ce999aa829d28690932ad1524ba0e0935dc1c4f90b1b0aaad90a6ab1 (by decide +kernel))
    (chk 6 4 3 3 4 11 0x0a389fd0d654d4cc4b6832713ea197649ca4998b32a4954352225c999268b4f87f1d48712a995dc1c948938b8b383a8686ab49489fa4ead43e2ea494986cbc29e9528621572ad88549a5cadacdfb35 (by decide +kernel))
   )
   (chk 8 5 3 3 5 18 0x00a91fc45e4e9327e36b326c8b94322c4ea656626c8345c8b1432444b20d261cd161633b2d536970854c93645d1641ace06b7129458fe4b5594a4954989b09ad2499939364cd27a7ace3629b450b32e6672d1672928f41838a92e451916435294748b5894350973170b9a6d0413552509369908ea5d074c52953c51a52b323a94c4d164c4b494694a63438b825b61476b64d24c519c496a3b134ca7429e91458de3a859a4532ad1435192686a261066d2270d4dad56f0b15554893a2e49d252669a4a8994e9371b5982dd06a92649b2b42751602699d0635d3d324a84e92b4f34a2644d36b322e8e932a0cc616ab156a1a6a85829b3b4749b81a16b74b955464a094d2d4752663b0311d50606a4c2c23a4cc5d21524954d6369c9333daae62ff (by decide +kernel))
  )
    · exact
(br 127
   (chk 6 3 3 2 3 15 0x0156752c44da22b581a5604ca263608f47d31265170356a2eb711998a167caae2616f1b80c748fa569a94616b0b49881c44b74d888a6e267ca02bd04eaad1305 (by decide +kernel))
   (br 130
    (br 133
     (chk 6 2 3 2 4 12 0x015e8e972bd2ac28df211f172149926f4d2d64e1569d2f63a5cc6c869422665ac364e26c3e9364589127e82bd5cc1c5b549868bd0754ec3572b7 (by decide +kernel))
     (br 129
      (chk 5 3 2 1 3 8 0x027e5ecec49d539f97259aac93a669f916476d649d439d972b7 (by decide +kernel))
      (chk 6 4 2 3 5 12 0x038a0e9f24caf26d1d2ac28d4d405568382ccf948af4b126c224a1488809329159adc928b126d66a68915384ca824daccbd2be02ab93853aad0116626e02bd0894e9362ce1ab78e827e0e55a8d731b (by decide +kernel))
     )
    )
    (br 124
     (br 94
      (chk 6 2 3 2 4 11 0x0516169549c46d1e1d4a9519325685b95a51c5c8d95a5bc4c994889391b49d4654c5c9c8514eb475aa9f0b0a38baad5e29c48c44444a95aa3c85a64a32dd370d0b52dd392731b4ae1b1d (by decide +kernel))
      (chk 7 4 2 2 5 15 0x00b347a4d0b0995995e4884cc2d36951352454622621a3c31a8c4794644552910a98993285a6d2aab1229f29e2e71d15f8eacaa4c4c8ea6e4ab708bc9e4a85824e4e45d292651b088a7a8b89c0d6e23aa6c9d2b02f45a7e36a4f134ed1155c9449d0b58a552257ab41ed2644c95c2c41c99446168ea7c13f516bf1d89a0685906b74d91d4955eb5 (by decide +kernel))
     )
     (chk 9 4 3 3 5 17 0x0223134ac4c88b59a36838559332644bc4c83ae4a7114a87f05f5986f3b8ca45a4449ae448a555b0d15e8991925d1b8ead47d8a5c9d2b59947226930fb579771719fa4e269da8f2d2269dca61627e95093d65670d0a3227458ca1b1d123351171f5418981169156acc56936579734d8690d1c4b9049d163226e89d161aad8e88992a2555b0d4c8af475199ac2e7209586a6e8cc2c27cb309b999325ac2e1b2712e1169bd1459cd4b52662bc9b9bc36168fc748b81ee329104b922937d956ad9f8712542fa456628693048a4e167b2ac48a6c584fe42c9b08bb6a5522b3868b326caf9662a2b328a5acfe3229f552655b0b166ab8ec4c215261fe2e4fae6221179393653c351923b011018ba164050b4d63a2ae26b38d9472269391349c99d255a266a2c4e321453891e9324ea2a4251e56a324223d269b5cc2c4ccb5556762bdf612aa9a4d492d54703dccc994994624c4d9f64cdc52a9b96a5c481a4c9c5149521526164a9085a2a7693998fb4d86328b3327d16b985c360ebd0a317d128388122d3627f0346c755c850e6b1722c3ac4c4590a9b09328d113aae4998583ac753511d2449942d368bc348da270111350d168b830a152e44c28b0d44d170b83ae57a226378c2854b44bae41624cc4d3b868b12663a2c4a99288b45d252ad731106d22d6227f1341c8ba157a435314c90d22686a0ebd5cc2d5a474bd27c23a4386a2683c2d6ab7 (by decide +kernel))
    )
   )
  )
    · exact
(chk 8 4 3 2 5 13 0x024b1589859a1c6f4888f49cf64c842c5947a453a2168f09357a64a303fabd469d5589524c9b4fc34127270873ac4c15f07444fa7b2661a49e4a2221f51e4c92a9b4fad425a54a36938912c686ff2bc49e8655c4e2a25e4549155c4c4bcab8989393a9e1a2cd7d12a49aad470918b8a38fa48a4e4e049df5232755c4caf92ab48d842eaaff49c83974a593615e21e630785dd44fa644dc452a2869b096acacec9ce24dc6e2a2549784ac461654abc51e9226d4e4a8914cc9c26485d1d0f9792f93c4e1a25450eaa538971cd2a124a3236c29114c61695578ff49d232d1297f89ebfca1c4ca354a1658423785499574393c555abd (by decide +kernel))
    · exact
(br 127
   (br 138
    (br 86
     (chk 5 3 3 2 4 9 0x11126521033a99195191949d3e53ca3098d4d1651c1d4385af449a4220f2185a8693a2eb1 (by decide +kernel))
     (chk 6 3 2 2 5 12 0x13d14622c9b45d5328d221728b0b999c2d1912151c9c9b4f8950ae22ca926d629109aaa6718c8a35c92a9f8d89aaaab98893d8788cd4d1749e02bd (by decide +kernel))
    )
    (chk 6 4 2 2 5 14 0x00eb1b988a4c2c8dd0d191270bb0b958486cab925e7d568954889717c938be4ba553e19552a311945d5a9390b95945488974fa4c9593e9b83842c6cb9146a197c42d468c842ae49588a5e6abd (by decide +kernel))
   )
   (chk 9 5 3 3 5 18 0x010a50c5d95f074aa6b0d05652b0d12ab99395e12d2ceaa8ac354189bf489ad40854592b0d29b155c89fa435545626ad22a22b49868718c9411031cc977e94735809414bd5a55c28dfb472b52a1ac7ea3693116969277e83da5a54cc41d5224586f4a91e49d27158d9cc8784fd2d9393afd49a5c4051b9ac0c0f296a9b573d9fa4bc93bf52e214a91c4fd8384d08f4f8f6711e493bf62aa35c82eae41fa5da2c643f54346cba9516651c3450e2a96a4e8695200aabd15277e8fd8ccac0ba7b1bce63f54646527598566ae8aa534525526ad23612f277e849c9e2a1278a92a8ca4d5a59c3c548a325e5e1414996651c9dfb0157897ab4a94b54727e4be3206fb1ab65a4fe8ea0bf6264fd4b1270f11fbb9264d4a7cfd334c44ce6a98c3d72172a312e5983c8f65d13ab926d473512347146939388aa8ca2a4d275785052625e8f2747d332933189bf44cc51d16ad09799a62a343d7209b4bccc29a9796a624e81a4f249a5d31275724da8e4e49c808974ea4d5e2d7314fd4789cbc2669da7e4bae42e2aaa2a86d2d5a95abc4f8e24a96b2be565b497244a356c9d262bc4a89593a450217799a2c45666a3a3c1e16bd02560e8aced7210daacfd1f8986566a5ac6427a4a9c62aad12b0d14f9f92f8690b47ca710db4cbd5a8bd1410a8caab358793328651e2e57d1443a2f4f9f87e9624e8fa650f61367b1f67e4fa5421a33a1d1611d263186353536854b947256a3c5ca3d150b23e8da5b558a899a8650e1a4dd14854560eb928e08ba1ca74590b47d1724d2ead12f86d1e7e2b51f59c4d7b11 (by decide +kernel))
  )
  · have hr : r = 1 := by dsimp only at hallow; omega
    subst hr
    exact
(br 91
   (br 86
    (chk 8 4 2 2 5 16 0x0243154449889fd3d194f5414c44f67e98c7e3a1c5212434142e2a8b08f1bd0a2329ec3d167ba9c8c9318ec5c45830933218583b9ad36515274c493097419e57222cb349c6f45d22264711745d5164f506939e55e045a76a0cfc46a324dc3ca0aeca7b2ab33121653c9d4f8985f065171dc47a2c6f0e20ca2aa2cf2830ee1fe6544c514aa6b45a4e578ea0b3a2a2dee4ba6c20cd649d665386f29c6126c99908a2cc51944626465eea51159e8ee59916378a09754945c45c2e267ba465b07262a0957117b294a59cfd4146e3a20e8b11da7a94b3969af2a44bd4c191328e91a7123693ace2a1fea1a6289a2c7f2ed2713150c9eaf27e9988aae418532a5534af8b96693c742654b2d909270ba264614688b1cd0a0e685388a73f89093d5e4754148c567a2944292e099d650a61116992454a59c75ef01 (by decide +kernel))
    (chk 9 4 2 3 5 21 0x048c8da0c654c4ab05d9573591a0e46cbb2ae2a690bea1881c75138f890c160e4d49a8ca5f9893117e2a9b0d28e891cb51d8988b7ba0aa51273dc9b32a2a24f071dcf746c2ad1b42a2b1711b899ee8b055408914c90a45a6c4191d8ba9602b304292f1f26cde131475031fa95165981062fa9c7d172ce2a166a78be855384c5432ccd31726d2728733246a72349b92750d371d11f4feaa46c564253c5990a999bc4d50a46a9c9fa869b85592e32a14912363e8b829391169f9672153c14a9da7e858f88fa324da169e59c75ee11e4cdfe9fa9e850de45a44419374594e8d04b9a50a4888593c567a1b44d9469f95f150ca42a5cb323247ebaa2a469882029ecfcd65991ef74c53711f0f0a987a620f371514ab4f67f1f166938e91f5051b2729e88d5169ea0a173f8286b1414ee7e2ae371f246a78912367a4dc3c9ea829342d198aa2c428498de85599477ea0a21e8f9eea2a2c8f5288dc7c8f085a0aa70f0a34292647c9c87a3e8d8aa9c579239ca6e4e67e56412f3f2be6365505458ec5e2613d9fa420f28f26e6613f3d8fa2c8993d134933ca2e970a5d847998a4e8fabc8b94eba898d2d1657a8c418ee5189dacc832429b08f2353641cccde5388f1414ce8b1f4e44fc8c5256d4fe8b2145c160eb9 (by decide +kernel))
   )
   (br 131
    (br 86
     (br 138
      (chk 6 4 2 2 5 11 0x0264499f446bfc46a6c485fe8ba5c242474688b1f63211f3f5254f858264baa0cfc7d53e5e2b33142e2eaf18785a5e2651342c9b4ba940c6422be2e9794aa7 (by decide +kernel))
      (chk 7 4 2 3 5 17 0x04b8ff2314524cfa3a9364688baaa7d2452e123a29f52f53c4c5253d0338ba831327e8ba9b2f246a5a8f21a28459365392e9798c771114ec968d24ca2a63230bb1712688a5f194a898a551317c97a268ca2e3e9948f564eaaf12f264b1328f2136972bcea26c488fa9712a3ca9c35a3d1aff0a2c851345e168c8ee9791926c858bf130f61f87f1ecc24c9952e0cc7b3e54ea5 (by decide +kernel))
     )
     (chk 7 4 2 2 5 14 0x012d89a9e9dc2c389029b13650d2357cf45788f2948babe27011218585792e954d88ba82951269192e998983f93e8ba547d529650959fc2c9b095b29c62b3105792e4d94a88a2d3b96c640ee468a891a827d4c52f485172ce263c91328695095919e488a9aa3a5f192428ba5f1528b05579332324452a4f9113c9332d08b27d554c6969ea9a07146a2c3ea7e928bc05fe1dd110d27d9329b25a88c654aa7 (by decide +kernel))
    )
    (br 128
     (chk 7 4 3 3 5 15 0x012a811f4829bc4a9154ba3aad15991a5e529152cea69ca4253d49455412344dd36a795e5ce4335988a8a6ca540c51cd4af8ea9c57d194b898c7452ea697a7a52e6299c54b394697d341369935a9499a6f05131469158ca549991f52d4f476464ba6ea686552a633553bfc8a84f2555e22aa326a952624c52aaf44c2b63a8a9514c88cc866a1a4992052aa553857c4d6717 (by decide +kernel))
     (br 86
      (chk 6 5 2 2 4 12 0x0a2a2a879231f33143d361847952a9c9892d1134b94b4527ea7aa22b3218acc42965b198b921262a0941909be3e4c48ca2b1f9e92d4c65eaf03ca2c8d5391e29a9b4ba6e0514c51aa725e2aff (by decide +kernel))
      (br 83
       (chk 6 4 2 2 4 12 0x14527c46c54a54bc11b3d4d5315794a264714448d3e49f14a40a230f4d9350e29b445fe9526a48e2ea689aa5a7126a9512a971659a92b234bdfe1947d2566222247a2c96c5d0f4be264bd4b19 (by decide +kernel))
       (chk 5 6 1 1 4 7 0x10b09f4ba1e21698abe2e9511f9aa469e8959892d43e2719 (by decide +kernel))
      )
     )
    )
   )
  )
  · have hr : r = 1 := by dsimp only at hallow; omega
    subst hr
    exact
(br 131
   (chk 8 4 3 3 5 15 0x012a438f991a229b032abdf688a26a916681a422a30325521979f2a502448b137c93152932b7079284b6a5c7cade2626c975cac490898c849929b0153965112329430b0fa2527d98a5a9da2e9f29d6645c5b4ce3e91146a7c5346d1f49288a4a21cff4962e9706790966a75c842d5e47a62990469e48952a82a7162a08a52655e2833f4cd2f7fa6216f4189a2c08b46a94b1a1847a2e162428d42cb15bc5c1fd194051a5393f44d2114f9fa434144532a92263d87b2630b5792e25d62464a4c2d4ab356c544cd3f7d848517451139fa655a44d668b84867b11242484a3a6a92a55c82650e3e89b2947d59c4c3e92a908ba4ed132427d1754ab992ad45285ba2c9f7f858a3ca72bc4c8a99293e53a941f4a752a7ab55985aaa42d6421115aa7d527d4f447d114f822cfa3ddb4ae93e8fa7e5791e4dd1fa094f4590a357305 (by decide +kernel))
   (br 125
    (chk 8 3 2 2 5 14 0x04d41f55285a32af2969093289a844d4a343d3eb926c5792198a8e8993287a9c43d3729d4a14a9ecc42e425cbaa598c3c28a2e6b31f46d2a4c54f97a7aaf9a852a2a9f04fd9d2a9782329f88a54b194ea514b2f5cd1446622a0963138bbf44854a4c9f223529254a5286f9898f92167cc7d2f2b68092a08f13aa543929fb1708b909f2972ba5bd2a45d1f4952f9090b599f2a55789092a9910f46a5e4948c9fa4526289a362ea514a8da6647d438aa5af953ab42671f5393f45e9e928b310f45d0e4554aa789ad408f254674fa9c88ae44f89b4b8469334fe9a49444a35c92145c9953a942c5165789b4cebe8c9318b8a71452954ab62aff (by decide +kernel))
    (chk 8 4 3 3 5 20 0x02bd2514a07fd055a8b588a52a445bfcaf8ea4b2121e57acc14b317fa4a2cab123311045a9c9752c75257ec5c4689abf5251fa4796b1d8f93526d1d12347c7d4fc14474d64d94fa6a95fe22e8d4155e2e49aa2f2f4f4a344c9501d112a78d4994d42271d5353521d02fd1fa4cc54b18992be9690c962e2aa92a2f2f484874f9354a89ad640f6878fcc48b8a1c7c9b97a431d81a94265377f88aa8b1f90c145851a123438fa26c7d469c63a47e4a8283d91a9adb49ac754ab5538ff14144a2e9e84bc5e42b709b23e4222a4d91e8fc4d2f1fe154db1748552474b78187f95f1740d2a99057e6f1d7fa3e92835a43592928a84bc74ff4c4da2871d49642a706d29636cdd314863b138b836a431d23ab78192aa55688724aa52b44b4fd4754aa093ea709f12aaf23a8cc4d4a475135a892a954156c5d6701 (by decide +kernel))
   )
  )

theorem solution_aux : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H2 := by
  intro l r hl0 hr0 hl3
  dsimp only
  intro hallow
  have hl4 : 4 ≤ l.val := by omega
  have hl15 : l.val ≤ 15 := by omega
  have hr15 : r.val ≤ 15 := by omega
  exact closed_to_case l.val r.val hl0 hr0 hl15 hr15 (closed_all l.val r.val hl0 hr0 hl4 hl15 hr15 hallow)

end OMA.W315R1H2R1H1R2H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H1_R2.H2 :=
  OMA.W315R1H2R1H1R2H2.solution_aux
