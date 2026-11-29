import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H3.R1.H1`

We prove that no 2-coloring of `{0, ..., 216}` avoiding red 3-term arithmetic progressions
and blue 15-term arithmetic progressions can satisfy `r 108 = false`, `r 122 = true`,
and `r i = false` for `108 < i < 122`, unless some red 2-term arithmetic progression
completes a red 3-term arithmetic progression at `217`.

Verification uses 512-bit-lane SIMD unit propagation (`step` / `advance`) with 3 stages
of bit-parallel `2`-AP auto-splitting (`splitLanes`) on collected subtrees, checked by
`decide +kernel`.
-/

namespace OMA.W315RedEndpoint122H1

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


private lemma closed_to_H1 {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 122 ∨ x.val = 217)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → 108 ≤ x.val ∧ x.val < 122)
    (hclosed : ClosedState 218 (r_init, b_init)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1.H1 := by
  intro r hr108 hr122 hmid h3 h15
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h122 | h217
    · dsimp only at h122; subst h122; exact hr122
    · dsimp only at h217; subst h217; simp [c]
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩
    dsimp only at hlo hhi
    simp only [c, show x < 217 by omega, dite_true]
    rcases Nat.eq_or_lt_of_le hlo with h108 | hgt
    · subst h108; exact hr108
    · exact hmid ⟨x, by omega⟩ hgt hhi

private def rootR : Nat := 0x2000000000000000000000004000000000000000000000000000000
private def rootB : Nat := 0x3fff000000000000000000000000000

private lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk

private lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2

private lemma init_r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 122 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma init_b_bits :
    ∀ x : Fin 218, Bit rootB x.val → 108 ≤ x.val ∧ x.val < 122 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
  (br 105
   (br 124
    (br 129
     (br 131
      (chk 6 3 3 3 4 10 0x023d7b2328e91a42b730c5ba8e246b730c93123ab92390a76c2bb2569388f4f480a7a65d4e46c531c9693a27eb748d7e2dc7f2bc9e95e5fc8caba9aa9c9c9ecfd7a27b234fd8a256b74fd9b29 (by decide +kernel))
      (br 101
       (chk 7 3 2 3 5 17 0x12d454a78b3d7541005b85e0eae9fb0a7a8aa5b4f47866a7a96a730b29f152aec57fa53230a0d3512608bd32444aa4af07d4f95e96a52cd8587b3fc991fc9f099205574e53f21628873149198a5492342d151fd2166a7c4ca52b73254f370a742cb757c96d1e6f2b05b91e53c2e6e4e6470f (by decide +kernel))
       (chk 9 5 2 3 5 19 0x05742ba9f30d1ea9cdc4550f80a165dcb423c4f49547a7e771d10b5e863a0cfb1ed3f2713d4551f2b2469b9234889d5450b41491a1649cf5378791549d8e1265d9ed3751ca3a7e433909f8ea563392148ca7246c308347a7e0213b45a563da7d8a5a4cd0bd265534393f3727a9b93f2711e59c8c4393f2b858378ef5310e95a7a48d394ad868f5dd5c42d4717662d36329c8b34e6468ea2a2ed474e51590bfc9e8a699b0b9b8149aba9b0b47d8417f49a6a735327a6697e7dcde4e2173728e17b0b9ba4f4d8c85dd7d5320227a80a62955dcfc9ea7f4752e3a06499a609537b9bcb51d4f457e6e4fe3b398a84dd5355e16274ff5dce64605fc2e6ea394f091374fcdb152a45489127ebb2247f4c89fdad0b53b34afa7e2127fcf48d4752a4f49e93a955ea0b39948a6aaeb3c2d2357cafd1c6693f2a67329959374ac809767f92b5ea533990adca9a469ba429d87b24eb7344475235b88e8ff3f61a3c5ebfd76264b30a52fe6ec304f46147a54bf9badcff0daa994a2dc9f2fd3a1f5532de9c9864fa753da7821d862556e8f126bf2b25fa7e6e2babf4ed577fb0420ac15293ec717e1ad1e2fdfe4e94b63aa453ec2a586d1619ed754b4e66e08f5ae9f7b13e5baba3fd5d3a585fe26e4f9524ea3d8ebd8584ed744dd3b4fc1be466b60a72bd25a5480a736a3c9f60a5a54a970b9bb0c5f8919f8fe0bd4790e1fc9d5fc2e6eb702f51e4fc2e6ec712630d825bc8602014a6d61c2e6e4de464de76275fe14b3763b4480aa49b9fe3fe42c105769aa5b449d2a4c14866eb72773f8a8912dc4eaf42f49d68a7f150bf5094e57c2448c6f479869896ea9949150feb73fd9325 (by decide +kernel))
      )
     )
     (br 135
      (br 151
       (chk 8 5 3 3 6 16 0x095c24a6aa53b13a5e5092eaa0a13494093982b044e6569d93ad118221b311f75d5bb3448d539ca8266982196bd84863946445412152691ce4cd2562f61a63c2421c939cb0426c9d4c9969ca821327d9975d5054b21ad8a94e49d304851fe5ebec2950e98caea2c50b722c935294222d4d20d522a49910660932755985e9526695122d5d49adc2f516bf2121032b53672a8abaa72a2af9b845931465415ea645753d4e57a82add3a13a96a0ac127682b254d1525793abd63c2c60992574b729d0e137aed053d2ab395457a504a7a685067b5d05297b5b5561ad1102ae9a243592a72a2a68a0a8ebb379d853ab30d91868cdd4d95c542bc992a44399681628a742c43a758218a81095539165058a57c344990ec7152ff6488ca9a9b2aaa993b8952463b2c45499479964ed757b33 (by decide +kernel))
       (br 131
        (chk 7 4 2 1 4 13 0x086cac61c8c959575100d140a0b539caa29eaae5632ca09419cd6e46c514f669522835ba998701081bba924a8cd28e4e29b7705ea7526a49572b61843a0443c34c312d4493a4f46f21d8aab15661aec55b2e4733 (by decide +kernel))
        (br 91
         (chk 8 5 2 2 6 15 0x003ece4a9424cd868a918268ce521336a72b0ab9cc8c0d13349b5395829d49a9ce4cb9181873da995690caea2bb1fe0a788cf6a6aba9e53d494f553938a6b34d10a7304955367a2059b539589698254a1d5d5342f67230612969274b54d4acf495a9a5365a2263298b3426526bf9bc2ca9a929e9915653d4b45fa2e6e0c39c939a095b9ebfc1499c95296c2d66c58ae932a4ce6b75353e469fc041170b58d6b9b93953e469f83069b0d061cf521bbcde571512d46505858c321d059592745466a4282a7a8acac505ff231154853166bee729d (by decide +kernel))
         (chk 9 5 2 3 7 17 0x012d43b24cd23a90a2a8091513152a6ac522acd11d62912c999aac9fa66c31334ed92ff13d4053613b5b558c97fc8c505334385531d7a155052046294f90a1c21d03334067225a82d4d3731c31ed74d8583fc5466af5354b41664ec550b24d03397f93d4dc4f54f2ee3a11f3d5aca3a6ccd0b4844554e2747f2ec871e5052b30b9c854e7359416d72b6192b42c4754e62a049d2ce96a02ff919014349c952c52ed232e640916ff0b32748fa99fe4666f0b022e5b3785843c2c259775395b0eaec10ff5199a9eacead8819b8506baacabf3d11a3ea8cb3946cd5598b4dd861935d0bd9ba66c1266cd8c85595357d5147ccd3b266ada7631556a32fe3a202b3aac54d3b5585595e16cd2fe4e2f51505297b392a51e10e29d1e52b0ca8cee6e32429d5f9c97d8a9528f265573d26e5e89923c4cc2d152eca755b365614f370bd7f94e225569bcec9d8a72eeaf2b908cd09144af4aaa7ac52a49c94e2f36d10339a4a7e2ac8f61c47a9e7a11e5188f6294eab2ee662acbb618334c555a04c395d4e47112729b9022428aa2299a958e1bc991928aa9d561fc2ba9caf262264912048d66a0a4f52d334bd4552aab31e16484648206facd62a432baf93d3342649b5e94a62822cde4daf577210bd499564ed8a59e163fcddfe2f4912a5572026692a518bd50672ff43646cb (by decide +kernel))
        )
       )
      )
      (br 127
       (br 150
        (chk 8 4 3 4 5 16 0x03eacc90a1642e46b72ec22d6e2ed22ab41cfb11994a8e2dc8350616994cc4367691923494abcee02276fb27691a8c3fb1c275472f8a86b21c4391e3fa64a0a6ea9aae59e4a2bb259d8439266d22c7f0a992a5532a50a5a39495449131e5ea6aae2cd9a24b4725c994a8fe9f2aec385855e964ea8d074952129ea4a6e8a92192a94519259793690a7e66c118e998105829eced234ccfe09b52cff231074953d5492555ccc929478ccee022ad574cc5996e61a664cc7755a5460a0ecd4be16c9 (by decide +kernel))
        (chk 9 6 3 3 6 18 0x01fca88929293ed9b8716192a22bfb4866decfeb1cdc576d22ecfe50596889833b17b9d96f3f0536527f9b9963ed834b0d130cb62d33d2fc324fe9f8da4eade4a49541658cd60c8c2328b346a2216bd2764b2f13b5f84e4cad04a12f555309754ee4ac14465ec7094ad74b5053b9b93b276c19288b1f4cd3254b3165e1828093b2552cc391a8c5359a137b5a3d5f0ab47b3622169a7942afa3e4a2aca9334a4b1430cea52823408a5498a5438fb4dd3e4ea4ac151830aaa5569ec1494a397ccc9884041a4ecce72a58bea973348c9d5d85da964eafb335587d8bb4a6662a4970fe4c4da4baee464cd1d48d3b072669d8e244c443ee52aecbd3226e97a4c4994f444fb4e513152d2a5a32bb07f4cc8d9617694a6494a4683a5e4bebb4b2c297bed255b85749f9ba671d2f47da5e4bca35055599a76930c39ca7e2f53fa595512a5eaa49f28e662f6770129628c9dc952f8a8438e2a526c772549f27ea3286669d1394fd159194f9d953a0888d7d695064a4a9f612e3faf49d09f926bd83a6c7da5666bb608549323fcdd474ec46533575041573da78972ee821321769321eb6fb5067ea385d932bd28ca94f6670726e9d91dab9414ce0e505334fb0407951ebb1d274974c9465b6827d94f556663048ea64a8a8d334f80f31daeaaa99136cb5ecbc2f43f9365192f374ec9fcbdf626e4ccf54199c458a2a2a3d5d2f14f4ccfb9c9414ce5f15152aa9665b838ccd57071522ad3f629335dc459b21 (by decide +kernel))
       )
       (br 131
        (chk 9 5 3 3 6 19 0x029ea0ccd4b0ab82a7a2bd9a6393d1929ece482932c114f3449155932cd3797e2bc2c2a4cda59475f09ec2d82a9a5266868982bb1bc9d20485a1a94a96a6c1480a52cd037a2c931cd3abf48946b718d8581ecc9adb154624aa6c2d8e5f54d54488d054b99cbc2659a4be725a69e2a6c1a08379ac54d9aab28cbb99c8c49cd15d8a4a6487132d130e16187959999a30d2305060a9d609a214182b047552992619530b19295ccd5f8690b0af85a024eb4443522cd28c92a462ec97688346cf2366ccd5615b4e64e24b2f6498655c2d336385fa5e99c2c52c8cafa8e9190b4ce5e9d14f91a165bb36532d12b5b9564cd274e5475e95211e49c345494247af4c313119a918fa714f4de47aad8a11e4392299c8c253233fadcc312348aad7709026ebe4cb0ccd2bd8a2a691ccc56e0aa0b14959335065e28226e675391af45dadc54d8a2ee464fe6695b0d3a48d330e2992568e9239ea66c325e0e24dd867e16f5f4bcaf9593d4e5419194f2bd3f99af49796ecd9489fccc4b6672f63855d2737c8c5055f2b0a9b2e7b331334f4f2990939973352c93d7cde425331334a47b3796f5357af4a78276a6af99b355721 (by decide +kernel))
        (br 145
         (chk 7 6 2 2 5 14 0x05fc9f2a4bd4544144796f2d57d4c13e4adfeb25e8aba729f4cd9a1b44cc95b38cd1f4a94fdfcaf8acdc9b89aa8296a7299a7d825053188c9c4cd5d253576593352c1d4bbb2aad3717a54ca64a09f1fcc932ed26091e11e9f99c962a5053793d3c8a84fc9d2223cc12ec26f7b478ff154b64abf13e999665ba2a17a57ccd4b13e9c93b5747888a45494b51517b33868a49235d32a27f065ed5c9ec566f2f (by decide +kernel))
         (br 133
          (br 150
           (chk 8 4 2 3 5 19 0x0af2acbb166990b48fe5d4ac44a6eab5793e2ad924c865264ab21cc950821d599ccdd275293ab724aa90bfa566e82b2c5b996296acade6e16e61c9527434a9932870a52de4b051394f4a6a54cba3a4e82dfd1e1673b53499092a66a59ba1c63892a7aada74c75364e95c153ec102a75793a6e1fe56af244a6a7d6e0839ba4e99a7d82cd04fcdd275b952043d1d534797b16f5313f2760a742653aac95960cdc5289da4e9ba9582c792afc2af291230d5b8992449d598af6389da0b255242a4a58c96e48aaf3720a415270d1254dd5b13a3aced055294259b1d8221a2649d8ca52914cd9a31cd118f052dd932f (by decide +kernel))
           (br 138
            (chk 8 4 2 3 6 19 0x032ed34d1474e86d15264b0e9c8bd4eebb3d036a84a5275a254982bf18d2f4db4b2be6e0d13695f3755c9424a6d2bf1e0c19cc3537a7a8f2b14bb48284d13366f695b9972912a549422dc54aba4793ebd3264a4dc9bb36232714251c9f688d16494f0de9ca9a43a3c336fe4792a9f60859eff3d336222a42aa9f66dbcaf57423ec2949574f51d973315d928bd2fcd129ea254450952b7a68cb8c8b7a592511132ec218265d850d4a6cf4152cb0d54af99cbc266c1ac8c5274af21c445a24395213a9ba1ca11d582a518292b249b95188aaaad889234a96589d13a3192af65e14ad12a43d9531109dc952f52b057ec7 (by decide +kernel))
            (chk 9 5 2 3 6 17 0x066cdc33f6d5ac40b366eaf02653e5b8c52257b570972256d5ed466e2f45257a9acdd8f2f10552e5e4ad47a9843adc09f9ea54da3eb04af27ab8b24584b0d75699eaf42ce49a3d5d27ca99eafe6e415374cc4f97b2f639330a6af449b467b3755c9413955e6eb74a892d2ccb2bc9e96795a674f2fd7a62857aac9c8bf9badd9a18e65a4c2a49529eaeb797ca4b1acea5a0a54881256af27d9a2447d1ac4893a35af4c92d2a684ecdc4fa9a95da4b64a522cd08f254831f522448af27d9a64c167251d0504de7ab74a86892250a3c23d26ab5ec244f51e5b93ea904167b09574a92669315e559d51ec99284154a9ca750d4cc55e1b4d29e86837acf4f9e9614369614a6f16f488da95adca6a4e0a8f09d1cd2a669574960a29d0d0e64591e9d1ec84942934885399a7d822443688143522b70bd9b9524e816e6d1f6d28f14a5b8a52dd229d60c957e4dc36cac265565ac9129891264f65ba7c23d528694a1d5532dd0d48afe22304bd52caf2dca917a5798aa5ccc3054a4f9525e925b7823d3259cc525488b7a652599a7482a9619aaeadf1a5854d2bd4b526ae52e670d149c68b7952b7526ae99ca65e2f4a5274bf2a54b086a9486a4aa0a9a9f828aea954d4357ec11531114b29b4960a62296a0b04a992cbd8f27 (by decide +kernel))
           )
          )
          (chk 9 5 2 2 5 17 0x017a24e6d4cd4e3f899c95115da3c998fe96b2cbf12b3788aaf533478fe4fc57519255f831e229293a44642bd29cbf43cec266c560a4a538a6b0525444cb8a88ab065a1832522acb4464227a5198f15223214b66e4252d25b394cc2fe2a99c944de7a5fc449b98e96b2e8e9f0c192a2253cfe90892a54c54a41fe22549825188f1fe971518294cb422ac1444fe5e93f219bb0c54e724a68e539211673054b2bd2a668359867f58c64c96be282449a24090d206ce950fea3318af9fc8f61d4b43969434892757a2c35f90c54848a323aa6a562a454915ea43299b829b0d4894690d7c22481a6a431513a48a1a90aecaf94e9c95290ca494a7248d1e4eb715e86851c458a4349f1094f54d86b15470b78c15453e9d8c862d84d114e4eb04bd86cce4e3065a20a09e57c454b9b93b5b0a54fd534ecce4243419b5b86a13275b89d13354612065d2d3f49c1642bd242658a34846d52b16532f (by decide +kernel))
         )
        )
       )
      )
     )
    )
    (br 130
     (br 132
      (chk 9 5 2 3 5 19 0x10b25e4995e51c9d1f4f48f9270f097a56f743c2ca9aa7a9f6095f0ba9a3c97a5a27d2f8f896b0426b474e58247d2e98ab616c709f9e82b58f3924b3518268cf61662c6c18e36ab4b52bc5693248ace1634466cae5f2912b7ba166584fc2d6147925554c553e36206689ec8794c8c1128726c9723cc77ba1e8da3e51c2cea692bdc629ee5fa9f290f794c7e46094cbcce891fcbb23c47b1c97afc8d98e47891a469297123a48b392abc5d97e17e99236c159a1e1625e3190b2446d49490cbe5247ab5262b43029526b04cb1131b24644982225268f4faf491931247114e52b1326894690cbe5209785cbd1f6398b4ac62a5227b5b85cbc4ae7b1f8db0c0c193c2da204cb05572b61653c9d4b8181b52d1f5a2469325697b0b91843e5681b04b327a81844a44d1a4c2c18fa6c0cbbcae7a97c7c4f68e90a56bb8d9034bc52e5eabcaca3a9f2348485a5eb394adc2dc59c9498912245259a98f270988eaadd1cb392b4616044d4cb79ca4b4f2be5627cb32f48917a5993e9114b51e4a93b444953ef79187bc95118f8bd27ad10bd2b52268cd456b1e36344890d19188554c9959912a721644a4cbb1a24cb161eab (by decide +kernel))
      (br 100
       (br 128
        (chk 8 5 3 2 4 18 0x0358de55c94a322cb734468a1e3449230a640ff91d75519ea761254f53e4d91e5193262912ff9f883cfc2ae8e2ae0ed10a4c1d0a9fb1e5a2771141dee0d12224d94f5d9ec8d1f11b3da5b3f27a9fa933b4c61e0de8924a83b453f31e4eb51123583992eff4c9165390f3fc9e8892667e4bc6d7a0ff96c7d2713e10a9527e5a4b94e93c6c12eb396c2d8e2f485b1c859ab0440a761464490283ad67e46529205314957acd (by decide +kernel))
        (br 150
         (chk 7 3 2 2 6 15 0x1512452b14b7f9569591d9daa64fa4621587313444c92a4f857a942255e4fa44b54783f9264fa5f516389355839acc9f26aab23d2b07f6083fad5230d107244c12d6a2c79c94749c891ee939128f28e939252453b49ea244dbd0f98c2c8582461a81ce51b262d15456ac510754e567f82bf25a9d458e9fc7c7b87b98e85a067120e5ba9e915a932071a492a5256f1b20f2f23662a65a21c58729 (by decide +kernel))
         (chk 9 5 2 3 6 17 0x095a474b44429641d8f318e85ecbe324ee3e88d449793b48e235d20e445295458a27d512dd4e4f52f464a8ca6171b27a27aa72164a3dd254ad1f23e92d462298c3c29ea22a31911e86957317b83de628eda55162a7a546164742aea685acf5194c9c4c51b4ed259489fa4b19aec0c57a1e224b331c3d93e49912bd29295cf45b94a83c3616264a34ac51d3cfb7b89ea552529e40d264a9ee44af65213eaf13e81916a721aa36289392387cf41232923c9927ca58da1e294b35388dd2493cad032968f16e9da5f0d44c2c0768593f6f5661a4a49f46e06c55a955294c72b49523c8e95a87a7a9315a8910323c2563a88b1d5a558891fd661fe7a31e56f742ce4888ab98a5e27c4b93eb308f56a464ca9c3a9264593253848cfb114faadee264918a79395387ce51924f2f1272516656ca79cc6e1614e4cc2c53932f711253c6d250a724e4b0394b34869118d84ae72950939cc361e2f4b331c9da062973f25e86cee731d4d4ab85e98f531464897afb2cd3597c642e6938ea6b0f169276a34982732f86bed3f2725e9f8baad29398a7a43d0d31e732b16a5392a61c8dee263530c79cceca998e27d5197c652318f2b20e53849c35534896a6388918e5692a939cc9c51e3298a5621b3955e9e92c0c4d6baa894724e97ad48691e599fc91159bfa5ec79ca7b1b2a66395198c3e16151a9a7f4b09fd5ebaa8c0c53c6d271ee87a36929ff110a721e9390b81b1cffa8cc63ec1 (by decide +kernel))
        )
       )
       (br 96
        (br 91
         (chk 7 5 3 2 5 14 0x04bc9398a5a8fc348fbfc2753b5663e53a8f2112d4fd3b8fa0f1b17b111034fe6240d2b4853a25e9dc7e3629d1f8892140dfe9909386a364092b4c8ff2370323693a3b0d21f2b485765fc4a883c089344c350f25ea7cae173913f3fe067da363ee8e14e4c92641c0e3e047d851ba3c0d2b85c64554bb46c476373f47d3113f4b5214fcedfe9393946cc387a1701 (by decide +kernel))
         (chk 9 5 3 4 6 18 0x04653148d0f40cada652d04a996266732125ea0c9676466960954ccc5194fd3991bdc928ad43d163ed2abb0b5388d112f034cc7c277254d53988a1e4ed073fd0f4be3a04fbfe4b3b4be4212e932cc9d9f69f93892a5f2120e4ca4b399592b07da4c89274da4ccbcff04ea4c897d92f54e569f8c813b6192c653b4453d4e6462747f24a4adee2829387a373b15f43c67929a3231322731b48cd206992933394663aff5d907095d5e069f48c296a8de5ef2f46c4f96a4c49327d328dbfc5a93241c663e204a505bcdb692d4c793a1f3111624d222256f5a8993fa1e43d2f13a3f9169f21c9363ce41fd324489fb7c6c4989fa7a3e24a5aa4695a3d2f1269f7b8bb22637198590f13b2d52541d3a8d8b1a74aaab69ea9f1b87c8c225362653159821c6f25d3245accd28ebfc9da4c4e4931fc979d8714fd398d87fa6c4f51f3b7ba7c4fa6a27c934789f6389d31e1e4e44e597a9a66370b80af421f39435194d4898192121f3946636a5887a06918879f73f41d2b9ca369d206978953461e86a9e7a27e9caa254d3f31d39a5cbc3daae3696a92c0cac93e19dff2343dee25a12aff4cab263a7f4b2b21364bd2cf70318ea9a7eaba5f2b0a9ab7592666a9f94e97a231b09b226da24c9f53a568d93241c663e4652324631e3f0323e97cb495a46b7ce44bd8eaba9f0f0a8d3d0f4be731b8592d2725393f212431f15391c3c54e7a9088398f5313b219cc6e02c3 (by decide +kernel))
        )
        (br 104
         (chk 9 5 3 4 6 17 0x04a64685926af099225ee85a7c44911505314c891c0c4cc6c8da8e52b716e83935153a8933294aca38d93550485cc61eab1117ba3642cbb0592ee523cc94256d30711252a4f115e946282a8a3eaca22446367fa24a0a229794e2165dd45694aca78d892da607295b82f4d23cc6d274f9250774793f1b16f4ae8e2d295d064f073fc5da622ee92445130f55ad4499271772328e94cad5627e2ee823aa4455a4c949fe955b8a361895a4e91a8f292254952891282a3a3eff0c524cbb49e3aab071525565bb353226418aa329d864f85993e66a65fe254a52649127ca75bcfc528ab5752b4c84fcf7772656e5393f470bb28c7f29d325cd1f5b91f4fcec5e82fd6d9a53cd63625c4a4f6bd252c3097248f2a323ea4a3653adc7f8793358a2a6ff8f8ff7b94e999783daf4a32dc129aaa76bd29cda2ec4fb151f29d9a9917a4a4994b94eaea92a50d22944daad123cad6222944caa226602bd132cd92c844c94a5d912044d654983a3692a94992ed0a202990a5264914493e97a3e0ba46a245250a9980880a65771b2b2a8a3697c3416b614a90b2d5225191a59847eea895289123473216cd40d33295b94913594a931b08d948914c88d1b4b5628910e246ad448d6b27448b54843d91a9112247916995d9270704cd253b4f6370f0694f57680c95572d (by decide +kernel))
         (chk 9 5 4 2 6 19 0x0911eea0aba9487bde49dbfd1b1f661a2456df6c51764d53961ca6422ed2731b5d48443e7a94ce56abd2144a4ff24c94bdd7a5593ecd04eaad3e4888798691ce51b093c6c52eeb0738883aa67f9075267f1b0aba9c9e722368f1ccff2ad2788ad448e1e3dd0f21f3907b27d6b2388848e732743e0e4fd275b89f0b9a473942e9242e32948a7ce60eb527e54e0e2756f258da4421eacc6cff586469da824f5614651f475253fe7e93887217272367f15391837d26370f1237b9238785ba3c9f858438f6b323c6f26c97246af2dc9f8da4430e360f71b08f526475330e1e4f91b23693a9e4fd4e1648c4faa71b7fad672990b51312ce76997fa1e116ab156273292ee46b5132c38389ca8f073269fa8e9da649f30e362250747444a7d6e2dc9da62a5a664b215e91141c9da3629c8b9fadc878b22ac4e9572527d1e49d6e1373921f494fe0e04e56b4983a166b2749f8d887b2d0b41c26d6b1b44af448d2951d565189d4a56e4f85b8bda79ec9f44c859b01 (by decide +kernel))
        )
       )
      )
     )
     (br 127
      (br 100
       (br 129
        (chk 7 4 2 2 5 13 0x12d545291964d96f1511b25d0e5b92a254832848b2dc4db2cfe10654a5c29f39468ee9585844d5d1b20c3dade3f4b10b449234b51fa08b746c99286524564acd0b52a536c50d645a761ec8727c974ed8241996f7 (by decide +kernel))
        (br 98
         (chk 8 5 2 3 5 16 0x011f4be2294a32bd4f425c795e89e90e88b455656c542f5fa3d8fe9f214266228c9369112f88a52918798d88fa5f114752346d3e4451b55ad4859566589b25c9ea5e6b27c1f75d97a7a878d88d9973d01e49ea54dcbe1e14985bdc871499e90f1b41ccb2532f09727e7ead8aaa427c754a55a9e8634a63a4c894ccdf6a32deb4897c445a98651ca51925297d05fa2b4cb23cc2aac25f417ea6265a7c47d31b7a8e2a22a99cc487a2b1926329445530d25e9d84491a4dad491061a0a6248a7c48a6265aa61b2d (by decide +kernel))
         (br 128
          (chk 8 5 3 2 6 18 0x04f4a30794d91e2153e4c8992151221c89264aba59471b27655996f727a51a66266368974cc87aecf49e94631d33132a3ae9ae362669fa5cb34c4cb48deea909fd2c23ca335ccd3b7b93f31e36c127a549a2099913112dd1b2ada254cf51d23a54a8d6a344b341c5a95235916b704d6196aa34a93d3dc955e94b13388a4aa08b7a6cfd1b1512a2664651a364cd3b52e7e087549574b2a6b59169490aa3639ef2d2369991613e919573322d292cca3a494b24a9992f1b27cb5276519ec478b3518f65ba2e7ecd (by decide +kernel))
          (chk 9 4 4 2 6 17 0x04450f41c9dca44f9871b2fe51a362dccc20e7661916a595b556672f32c5e89722cfd4cc859e9112df394c53d535519793310b3d4a99a5113610aa52d4b76894613baecbc6b46caea5f336399c97a8e435474fe76918c78d8c799cb424aa3334764965a125304776fa4a7a4f6364b64616f5f16e4f9444953d9da369189f99d257a08d9ca8c5109cd06764e66228e676f48c83a672d8685a9f69b2849da36954cd8e2849726c7946c9da668d8ce2dca1b7cf45b93e16f6f9ea55a27f08b31e528aa468d95213235b44b322b0d1324b96648d12359f4ab93786cb488a5a94aa67a434d146c4cdf7392f45ea644962aa5a7a9cca4435072351b264aba5a7a10d9e94aab293293049996a24549418a982754a9411f4674b499a5a5116e5998e31d3e4baf41461a2ce921665b95b0d31e5b2912a8788568a5a9913ba0aa2948a943c25d6668bf6929696f4442673ba0c54a91672d8685254a4aa2c88a5d8e759790f46c4f93d27a9506f449024aa7a9f2a62a25ca927cab3065b0d66c2c8d9fa17a3a8fa96a265e222891533d52da252d334453d4a425cab296729b93e1f67b0b28c4da7a2885be834b4f4ff150b54889ec1e829994b979832d869114653d232fd4b4cd5044b67a3f6970ba9c7c22a94b450d1ec1fd424ecbe4183f8d7314ab1d160fabd42c9faa4a14ec295fa428a68b1ec86a7ead4b8631ed1e4b411e9d9452d2d8e6418bd4cc2c4188915c564788eccd154eca68b19b1f52d9da467b4f9314f54125a4b53d5065e4e52f91a52a7c2d661536b0ad31d173b1ed235186b116a326426f0d2ce528ca3a1c5378f894a5b0d99bf44c6929b8892647d9d8358adadc354999c4556149a5a7694a2a8f0c2549562d5470d29297acd96f7 (by decide +kernel))
         )
        )
       )
       (br 96
        (br 94
         (br 151
          (chk 7 4 2 2 5 14 0x045443e324cc2d490ea49a6a59a46f71239ca933305f4593648d553589d93590a669b1528c8d71b8f89323c9f2cdef53115bc9074cc22cf25ac75359c8b29e555a49849caa2aea4a2de9cd25754949296b5157616aa80fa674dced1b8f951554895762a99c4490a16fb (by decide +kernel))
          (chk 9 4 2 2 5 19 0x026281c751b48ca9aec5dc7d331264cdf71510b8ca46264c72d6029989ba03658aa1c224872855224b354991b07d2a487496373f236a5a9f352ba88cec345394d54f8d91b4667692d1c5a523839528daa64948946d539a9f64955f888b6d5e3b335d94b51d3f0bb25e373b4dc2256a4fd392ed42237394f9074646b4b88b1ad536520e52cae48d864fcd45dccc266ab1d808a8a92a7a673b273234749d912fb2669dc462a1dcaaaca92a6e46c9f99d4c46c675c48d8ce4f24d3654d773b092a6efe2ec9cd56669da373526eaac463f2105093321139509332548d760509f69f2122c2dc9354c95374ce02237018889d2a454a85394462a176a12649d8c84e9427f2a69325e3e16f371424c92645ce49710f9c8751f633354ce1609cd5519496370111b88a329cc2c4ccc288c543f91249a671f4fb342ec90a3683b0c9f133a5c2c184f23ba6690c76721764f89327cc23b9e69223e99a46b3cc466c9444c849cc740bbaed4d3527d1d9087f1861f014c931494a4933217da549fa1e1f49352e6e5a8990a924d3e4b89754e9626596207694449f4dcdc15db4c0d539b937a5a7f358c85354fb4c651d27211e54a7c939bc2e4a1a29b909031dc5709365d4c9727c4e62aa4888da53e1f48f4de17259d94b4ee3e26b0122a30e3b3926ea493e2ae9b2b6bb4ee73210671dc9f25d865ac64166479864f937579c89b9f91f9dc964609f4d8d7114e50b0a99292e9ba022a769286731d13626f398ec8c4dc7c4bc8666f7 (by decide +kernel))
         )
         (br 91
          (chk 7 4 2 2 5 15 0x0040c666e97a5a3fc2d391394aaec34a322763fc34951d503858955dd049c8692a62a1d53985a5f1d10a486769fa36153493f5154e4892931b859215dc4425516438a4c6d234951d68844c65314e44991639a6f41476069929a4de22a0a72465154b61a14633a97419089f1ed4b24e071f27e87a3e8d88db36228e82ed331b4de4301 (by decide +kernel))
          (br 82
           (chk 9 5 2 3 6 19 0x04358f1112e23a8b5d94162c844ed5fa0ae209d4b4bfa7d062a4091505141d69998a34962b41908bb15d45642bad06225352d0d140c973aa5a4458a4eafcbb4548a98a88a8c2768b5d9112f6afa2283a4b418ac84d215a86c4424e4288c544764288aec4d92e4858e81b14f34900faa3a6c349f3ca5a1e61613b3ed468198c1469090e86d3e825096427e1a8ea067923a97a1f0b10d90a5a4ed3e186071f498508f2ad1155a4b23cc3414130c7e1a8aa22519f4b7926358fa4b9464793650c7456a3b2523a484a3a6f1da0a4acb7b89f9159d90e8ec841f487a0890bec61474f23da5576086b1d211fcec0c54f47d259d85f1ac6f4950e590f728d2d9d89f19432e4292d052d2ccd42cc753b390b4ce52f4c424cbe4599640c853a47e1a3693747c8fce65a4b449976b89024b8792048f28d7c26f5752495909d63a4e48da3a969315d9269293b8fa1e2ed1753116a31d69a1d48b1163a9943599621c8b5d9263a9e622a928ea09f646d354e52f4b4b4a5a40ca9499164ea6b3b2064588b5046b32d3a1f58a8723696836d2e067585886d3c8583f6cb49a7cec22c8151d34a98a8a952d761264fa368887551d34869529acee3e21cc72da2166f0325e5366f4b48c35cd4888b543a6c4d53f506065354191c945aa4a9b925819529ab2dee13b8aa4d473dd1f2ec9d99692917353ee431908718a8f266ae91f96a7335037b15363dd2e4990e45c8423cd6499169d54823a4d90a1ec542c9ba4b1f09b26a4af768865a6f210439ac935fc2c8ca424e5215064a4dd3948596f715d8ca7235a4b1f818147795051d1be427512d47539819852a99 (by decide +kernel))
           (chk 7 5 2 3 5 13 0x0484fd18c5a952479514569a31890ad2809e4a113741d1b5843b91640d26425c602a915a5093e9794640f07193ac742a57643c4fc651d7b88f1ac9c9f695858519344fa55121f5251ac8f4e9254745196a50c841dc975493e509473580a644989f25e663d82d6eb33518bb266422ee362a65f11 (by decide +kernel))
          )
         )
        )
        (br 128
         (chk 9 5 3 2 5 19 0x028420f4f4cd115493b3509f4cc842661024cc7636a990a22c311611b99a4236a1e99235522971b4549a91b0715d8d8974950f1e53d90a645ac455648c5a4b59ec6d1511b8ec856ed105ad764a48d7e4e5492652a23c892653f27e63aa687055224951ad495749d9c92911a4f84451259ce6a6875a88f27e3b93eb52843692e469ad533d16e2335d5496abf8d85751f234ec25e7627692aa444ad51f1132dee2d42ed4bb2a445a5869d24aa927f1d23a5997d5496a26c8b1365f9b542022e26a73d51d3f27d3b167291424f9671d8d93f2cd0792a6427e9e953538da6e49676225192d4a9b2869949078eadc2a4d291813241b89531b13a54c8ea622cf78e88ca1d3ecb9089f9174b4cc4fca127e364fe4a13f3346e228f11f9da3a4f8224fe5496b3d8d916b72429189dbdd52cb8aaf41eccb9091b117215b8b28ee3fce5534fc9f84f92f394cd298d8a94649fca64a8f29a9f93f4ee2a1164fce52590a3e948556cb39317191a349293298dadc1576527e422d646153215364a94b2d7a25287a2a8fced1b20e4294733888d128d330d146a3244a528fade82cd (by decide +kernel))
         (br 140
          (chk 8 4 2 2 6 18 0x013f3729a9487da952951861ca54d8d92f4849f658a5087a96bb2f46c65a468dc8532a90a5549327ec449299629a98a7e9a9335d05d93a8f388b565d45258d845c2c1f75d85cbd3f8791b4bd1f2ee725848da05312367d9974b21b2f8a838a2a204919cab42a3699ba5e489374bc9191a7f2514d4494b4593292b2dee2a645cbd1b3ec9c8a3aee624fa5e27297d962a91b2ca99398aa3eb713f4ed7651e2b2513a8f8977b98a91a6642485391767b8892ed6a4bd3f4a57f61bf45a9265dadc36c6c9a94f545477ba5ea98355d93b46e4325296a8a2a90bec3f58a44a7299508b53f4525124c4b3879fa9f84cbf58b2f09ccdd534bc8b5496af788af43b90b3dc9347e9a90a6a217617d93f9294d4c842c7746c895e95691948928bb7e83b913294caf542a08971265d96f3f2ce22cd (by decide +kernel))
          (br 136
           (br 102
            (chk 6 4 2 3 5 10 0x046aa6bb2a4972cc47a7c47e2a5990f5054747e162d48d11eadaa4a141e668daac49a364f8a4a3e9346d3f54adc4bc8d27c9091a2358a85aad1b4b91b3da0e99 (by decide +kernel))
            (chk 9 5 3 3 5 19 0x0599e4810974ce5e8da245596611e9f2dcab44c5441d263e8ce4bc843ea7a22a8dca4daa525247e669b841ad289688bd2acb74fe2a14a894a4949125b8b7495764baf6421565b9062251a9bbf47911f7e91e1fb2f48506262fd454e2243339baf672a127225e8f8f799a37395a54a852629ba7a7da4a910bb2dcb39e842a7239a3e5dadcab7e8f747c26aa4985294fe5e5251f7b8973f84ed2945a672f46d125dbf57a16655cf475224a54a422ccb25e65916930f250a5238aed4a266bb8384dd167da3e3fa36a14ed2e598509b49730d123dc734faf642991ee23e9eadcea22a754285fa43694f54a0f33d4a53243cc74685262a7b916456769fc94c32a29093b51e2a5da7efb46c54e425fccc4488d224fa0d6891e4bb45a3ca4a768fa368793dae89c9773d47d291c49f90a657aa912f4c52547cf243c932666392e48bde724cc891331273747dee5fa65fa0a9a8ec3476d2afccc9f8a54fc972ae66f726eaeaab1f26646d87299092f113210f7a4a7e979333ed2590aa62aad1295091a8d93e0fef713d8a88f7ba428da254a0f28da25561427942c9908f4fc868f91b24446ea6994393354c50a2cab2449b0679ea5238a769921e42bb4bc94952185960fea52cd32f710e5455d8aa3e4c89925ea9a6d1f9e8bb4bcab30e424f54d4a499cdc9bc7dee895ead429489234da13d1ed56897e9215a90a0da56c84fd0fd9094769242519fb29214b5508bd27d222d29fa1a8fab683a6f33186fb14a4a67e21e93151f6295462d23eaf55a65c8440956b554823685af41d48648a7d1f4b91f5d90afd0c34a51b4cd3b27ed2a92d532c5 (by decide +kernel))
           )
           (br 104
            (chk 9 5 4 4 6 19 0x09caac112fd09d33491a4a731b55a34999764c6168a89acc4b327697a66a4a631509799e731f7e8494b37e84fd1f4d8ad245d8d64ea6a44ce63622452dfa2ad4b8aa5e91d2499a7e8fa6a57e4aa98fd52e5e52e3691ce60e26aa12ac8aa7e97a722ae0e7146e42bd04eaf5412d672525392d43597e92a6a858d85f8c315839412ac559ee42a50fd2cd7a2368aaae969ea5e41cbb27642528b7926285152d696255259e862526fd90af41e5fa3f51a5aa429eaac5a8b22d4e218c9d2f4b547a96731d05dc3e6242d3d92892ce4a58d8852d52f155a4a4a12a50c2c9f9ca5ebd1129796b418a8cd06b27d2f5ea83398f848d3b52ca12acfb8aa7a4ee3e89506422ec284593f977398eadc26235c2d6e8fa0e4f5314948d8d91b0aecc53952a3e6a4e45a9568f126978ea90ade3aa90c35593e1570b598156b39abf4cd9293512f1e49a4a84aabe9bd35555753d8fa4afd98892a749123efd13d5ee36999ee16f037ed343de4a97a37359c866c949ca7efda083da74914e4838d29c926bd0f6ab30c9292a9f07baa6a62b69d7dcbc266ab294b347e0e5bd064209d98a829b94199885d24b7a5a5efd4f49e8a59e52f4ece42849f21ea52aca9628792a47d8ee499569d2ee660f349254ab2cd552867a5bc863a991154cd7e9c9155e88aa7586558714fd4925e4a96a5fa94c32ae364cd3f334ab15566a7f1b4bc6542d67e97a66fb22d4a1dd562ac932fd7b21839513352347c48eae9fa772514a46811c7d1d4ace4256aea5a929fc6c66849afccdb492a4c53b52d1b5aa7e97c549ca5e1531b4ed395d89ea263e23aa94e50749c856e1371ae073d216f74bd3325446d425b956cd02889726a74a93351d8389d2a495334a18d824e3a8b59d3f97c853329 (by decide +kernel))
            (chk 8 5 2 4 6 18 0x01269fc744a494d8586224871e461ca48352a8c23a9793efb52b2c25e931e51b26e5224d02ad04a65aa54fc9f8e8969d41d52f1d4ec8727d358d887a763ca949f65855b2c7525a7183a645d906439264584be7f29455f64fd4f51d4999a4a13c2249ea11ac7909b7b977571364ba9e9d91694cbc5d8a5ccd1649c1c4bd8a8a976fb09b15c9f629771b0bb98a0e8ac955a27286cec81cdd4746d0703ec96771526e2bca4458fa5ac741eeb54d926929f72f1572309dc551b48c9e9f658fb2853f2d52516a0b5167d95392aec4bd1b7d96b290d71f5b91d106398da388831f4ca43aec134ee41865c745746c9f32a5ec52fa32a5e65bdca9a5e4f839a9779bec7c2ed164998a4e9e44751b4bc823890236a4612e8b48d3b46ccb1b4f3290f721c6d475291c576b54caf422ab732c4ea657a4e4b54ccad1565aa6652cd (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 136
       (br 91
        (chk 9 5 2 2 6 19 0x0a9cdc8aa138f1534ae124ddfb1f212609fa9c95d8d929599572d5293f5a22128aaf4caca65614e52bf5273061b2f12f95a3e9487120c5063eab1234e551a9a57372a64ae6f2925694cbe12123ab9234f8ab2056ad12a7299389f25e4fcae2a54e360aba9d231b263275061acd077bdade958d14a4284a727967092571514b0d17b27c6e5e3348b3fa1c2a71f4bd378d89347d234a52f84894b44a98a891304b5938c12a61abf246669094ee6e4ed5748d5b4be361173d27a92a4648f46cd246bf47d2fa9897acaabab30b24e92a468f97697d4c1b6468a89cd4d314559a47d2351aac8f9579e9739da6247d4e9ba5f1b6893b0b5292d180953ad8a321d4f1b4de7e1524c90e8cc2d2f47ca70f63f90e4c9123447f8093b8f88747c4fd2246b354f1b109456468d8a766aad66424576a6ad8c1424899b95356d57576ee16b575dcc1ac9af5de5f0b1568daec4be6f1509ea93534dcda1527d23ca7608a72047f5988f8ab36560fa46d9a5693749956529131f2463349121c65cee36bb12b9bc56430f1278097651c54d9b278581febe97ca51f2528fa5f1543d279589ea46a98afa5f632be532b908a30bb24e57215061a4a51f9fc1c2257a4accd19aa8cdd2f8792b0c147cbe124ad2f9c94e4ad761632eecd95cde2a0a921e133d28cbf4be5213f4728ebb29d2f8d93918397c6cbb4a61a061dde2b374345ea77292ed1b4be42fb (by decide +kernel))
        (br 97
         (br 144
          (chk 7 3 2 2 4 17 0x021b694dc2b7078698e41e829ba2b3f2ec4ca6f1f17b86cbcab040d4c4f97a9b4a5ee5d9572325254d418fa7e21c934fe1a25e4baf58e55cac05494a5696b5b83a4a53977539fa5650450a4d512a33f15b54e1a272a8d6e6ef712b56d532b4a79fca65efb1554f5779f862a9e5f1b02a4a57b94e3fd4ca9cad024552b47ca76395610ec5292bb29e36156bb1fc55a9e470f (by decide +kernel))
          (chk 9 4 2 3 8 19 0x013f2f58b1b0a92f637371373f5a295c2c91a7e1f5825a855ccd235e863aa659e66bd34523809332ae2b0f0454f2bd47899aae1e60c1d0d1299f83469a9497a434a92f50f3f8d84fd8a47ad47f9b91b23646c4fc566e86dfc688d71f85895a2b1f4fe0e2a6a726291aaca51124050b20d324952346c732d515508d1285562ec8fa16a9a36a1126a514244aacf2bd14e49895a673748c4c98244c6d0e55aa61f3d05ead652a998e54c7f049c96d69f9b9534de1e2ae1125363a7c54aa28492e042b1c8b3cd24a5346722f5318acdd298589f03f27efe9fb1c812ad0d41d29999538f81a25356d3ea9cdc2ee7f2923e4faae46f72a626d5b9f8bbc7d3f838caa9a9b8797b21eab56c9f4364608754cfcb5b1d538d892bdc6291249a7c8f5dd090565779fb14ae0a920499b5cfd4e3fc6d0718eb38575dc939fc3df6a318246d524dda27e8c1638a92d51b3f61a46cd14fc8b27e305fa42e370d126c7c19494dc3692e2aea8cdd130911655d5125d399ba1a18283c2d531ed8ef721695c7ca4a3e54d0d25deefd13750856bdd09549fac527eada4695a6f1518a8fa2b1b5e8d109ebd2ae4d47dcae1242d534ae1f372aeb0a0e7da1e8f0c55e9268f91efd0fd214a92d58a2f4a987a6629e168fc6d322a2a9aa485c6c28df709050af5f6fd4cd1594cbc4a5a226ea15e95a2369491b50af450b45fa4a44254252a52d18a830a656a1479b845af652f709b7bc8ca4a6aaeaa30b3ec62aba42d539ba470f10a409364b90e9ac6d52042ccc837baa61abf (by decide +kernel))
         )
         (br 85
          (chk 8 5 3 2 6 16 0x05aa7caf22a6b13e448935e8bd454d73747c5993e549164988d27c8b24d1f5eb344de3666ade8720284a2a5491b08f1ed6ad12a49308f2a48b2b9013da1c5490b8a92248c8b3ca12988bb2cea4aa6459e4f645596bd9e8489d4a924c1ecfa858792343c8faa12457649af59b0f11e8fa664ad338a82468d54d1e8faf59a439150bda9a473d046aed7acd87c1c4749e912d131e1e4fa8c0eebd22e16a990b08b2d509496169baf6de5052529d152d432682849325a87d5387b92c2c57eb65eccd3e295070a6c714d9aaaea9ab641d5b54e661169b96b1d9daf4b387864c355d21a5e98e5393f534ee3e24e9ca1218c8f2b4711e4a92d53e878a923c8787b8f93eb5426a6bd91bdc4ce0e6590f08e9995ea3c1e822b68fc3cf68d87b9770f9185d9270f8e8928e2a12a53f21 (by decide +kernel))
          (br 79
           (chk 9 6 3 3 6 19 0x056d2f13f29ab64baf423ec25851f56e5e9ba6c93aa2304ad1ee1a49d392a515478979848b1ed8e4c48aaa33710a49ed22b52f4c66e0f6d18aa3c4bee625e5192c8b418f6c7649033b11d4bc29ab6735e85e94c304911cc5b2d66e9b47aa640c8c4dd3f538c713f47ccdee5184f61b3f3044ed1e041994b33b4e61a57ce6f71830997851d99a4a7f3728f2b8a95121b3313324d524cd332112f4bc24183373298e126a9478f648448582aecbce61833725e734bbdc23e6e998f213da4cdd2ba3c557afb14ea3a5e8a9461474b81d4a14b923474cdfa54a4221e2ac55ec6c2d47e144289765e22aa8cdc60a621fa2a8f31e978f6c77b89ba830d6687b2d4fd0d17ba5e731827e96a8f46c8db35324551b4e4919498a9092363fc54f33747c8683148f226aea8cdc50662c7848ae94309345518d90d21b239996a1c4994dc44aaa499e4877e88f4ac95b1e2b2f1823d92e9c826c243cd45390fed145484932fd3989b9ec608f28ca5e9397c7126e54c95232925ac551e122c1266a93f4b58688f0ea3f9269ca66c11ec894bc1c489a4a5f1563bdc1e49947dfa5a8972cd5b46d238482d5a28f31e2abf06d42542284d11e4f64c83da667ed4d2b32cca196a9869198db357b0b (by decide +kernel))
           (br 133
            (chk 9 5 3 3 6 19 0x063912a71fc7710dc1acc831668b23c478a8a932f5393d454cd5788d1fc8b24567290c08769db1d5a252b3508c747caf4b9ec1ee5e3f892cbcbb478939ed7e0ce80ca51b27a4783da3dee8faecc71665751b23d27454f6bf5081091e6725dcf52708959cbcf6915782f8fa424f740a3c39abc8b548608fa48cbcbf0ba66a4e7ba728d8fea1086a44cd3babd2ebd08f47c4bd1f9b9ee975e85ea6645a5c848c268a3d1f2565dc3d5203997d2f2f47c7f21acd23d5a23e878f2a93454e1ac4554747af4cd1294357b2f57830992212c9479a2a91fca71ee3c91eaa8a8a92aaaf53b5485762abd5794f2f638a8a2aaea4e7b41c8f2bc25e128aab57e9320e6092e4582d5ee8f3340a91fc3ca3a4e91bdd1e8daec9747c24c87a3c899eabc1ee1e2a74793848e6f49576127e87e96a9399a7b8dafc8d93746d29a495f2f5e8af17e3f48957af5a213787a3ea923e8788fa4d9abd1fa344aaaf5579bcbe5646d1f3f50f3dc8dcbc8dafc8f8939425ea771b979ee5f95d669909bc6d153d8bd3f63e478bd8784acb53580da4f35af5968f22cc7127949328aa9c3f48db048b2d57a236bd9a88da4ec98683aacda22d4d1639ee5e22c7f17a8f10f23c7f5e92f599a2639edee1167ea7a7ba1e8a84c9acf71fd1ebd1ee878bd3dd1ea914ed10bd22e1e6894e4ec4591ebd978fec7499291069952423c4c9febab549c68c5447a2aa95fa942ed2b47a369788f2ed0f31d4a2fe9ea568f00e235a256a92cbd1ec7548714552f40542157195159ba1a39a36639072f4b90d2028c9018dc3d6611b7ed7450b3459c2445a3663a5d1522a84aa57e87 (by decide +kernel))
            (chk 9 5 4 2 6 20 0x00c704f4b98e47af5ef3b07ecfda24fd7a136aeaf5537bbec68a7e878d18d856d03273352123cbb027cdc774d976081a0a13374b8455094bc9e48a6cbb54d1ef70f7ad91ec3c3c80a124dc6d7a86c8c32a1e47a0e7d9364ec734a48f4ad4e48d2b4ec29d1efb11f0f5496629d5d56d352cd2b18afb8d81533911e51886b5304b397bdd2346e1a1f62d48b7b8ff3b4ad1b4058e099a6d2b4f4f7479663d93511e7b8f69b9b87b99c7b63c3cae844a3d3f8a8c75497e4bbec177734cea71b2425053b54d5b7b89b2055b1ee1e099a7b49bfa03538dc8c99a0e65a46284891ac8690d56e7e13d169b1228a95d4556acb54c4566e45a4a99b1cb37ba3612e90a44fd454c70c74ccc222d228d9f6a10e62fd1e368e263aa58b2f5ea1c54d1e0a932d7a8f2fc19a7b952bd47bee66908455219f85a716b3cfdee5fcce764a4f71820a37da66277baa47ba2c9b8b0a6b5b4fe42849330a1bacfc584f24daa250aab21263099490d22c56cfc8f26d537baf4c726f159793f11f472bc17b299fcbe5626e5cccb4bd7b3b9383b8b63d9a24bd7a9fcee3e2a454840c55219487d977332a72b47a72bd0a9a7ea97da5622b2b63822e67094fc63a1a26afb4955554c8490a673949c95c557b2f8384e54a989ee8aaf42a48b3dd7b5315d478c12a45d9527ba027da3c959528a9f645cdd7b3b08aaf6661166591e3d952bd9db1e1e93 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 133
        (br 100
         (br 151
          (chk 9 4 2 2 6 19 0x0236d119aa09fa2df418a95f0d0fda0a3293acc2df153f68284b1c45a4a989238490926b1f4652514184c8ca8aba9ccc49ca62a0c566e4ac2d6629cc9c5aa731512ba0a92fd86846cad3352460c652541c9c93723509a092a92c542251b312925ce6b276388f2bc5249512a893dacc3db1c971394653144a7e36bd1254b66e1824596a5b95aa5a3f410a0dfe2b190a5ad4d15762b318693956d31a48a5c552d55d275987b2622325b5398a9f16a6894eb38d8a702d5d1ec98a9292a5aa0d6c1b549378ea3f54e92acd8e4e5315051f0ad4951ac722a63cde573b131939354ee5a8482466d2ba914c6127ea1e4265b351fa96b466e15e4b96ebd3443366a68a7e361125acc5094652d59909495192cb392caacd5e56990b52ce5a4ccb58a84595e49d4b59ad44c55ac731e28268cb6b7572ce5055a4ed97332ae0b33ec735b55d3d53d6da0bf61a55431ecb8d5b5250622bda22455134566584ad49d8f2d17acd95145896a35662358efda495153c5a98e7ea7a84d8c7ed5e5729 (by decide +kernel))
          (br 123
           (chk 8 4 2 2 6 13 0x1292b647a5227e475709f9da5694b1c27e46528bfcc69e94ccc2f62a5494291a6259c3c53c8f3f9354ad0db4891dfe664253b4cd2b638b7b1c992f4b38793b43c27e7b4121e4793f190e6a7a1f2b13e87c8eaec114a598a5304b329f0d958bd31ca7a6f412cca7cae3a1575d4e4596732b8a85297b4f2ce52fd0772452947a5a0ee8f1fd7a0ab2b8ee9da3e1a8186f272a0a628aaae565988f29c4a9023ba62ab2ce1ecb07731d1e129869bc9315241a3d5310d16a9c90a8f3ba2aab2ce9f07 (by decide +kernel))
           (br 102
            (chk 8 4 3 2 5 14 0x1391d4fd4c50112b9e96b8ca6a968734ac4ca2b6b928891332b9c895b0497455fb370b74d54e928ea2cdfa8aaaca0a5a183274ccad456725052b47dfa4b52798c3424ca786a56266812855a2f56f40c8b0a78695ea99534d56624e574f2b71f7e82a4b3578df4f15a4ca6b1f92ca443d6608191a64a15784c9d556234912cc0d7312cc898fa76a7c0c36a664aa3e57c354e26ab34b9332649d93239a9d3f1b272998fe9e8b32a4ab9a89525caf2ae1a2ae5707 (by decide +kernel))
            (br 74
             (chk 9 5 3 2 6 20 0x00b341d2b4e64e49e2aab2d249d075aa664b8da48ca4938fa4ba6648893839823ac345aaa648a071b1338398284a369ba9e2ac8b28e45c547304f19cd62366d1bca5304b6458e646d2e234971bc8b49c671cc6d8ad3d4e09aaf5331b5414f52b6086d4ae470943486adf2d1863798e36c54ea093272de3b99c8520e568ce6d2565b11583a6e93925bfb1d268f24a9ca5227a56b04b329f23139a78da59a7b29848a396e869676f96886a534f51d594f42f53b5066e9494f9ec962a25c6f30c5669e2474fa9a0694adc4a69e52ace362dc9731cb30b72cedf2d09399a8e95c560e7f13953d1e5986588f9e96d563993246d034e43eaf49917a4cb44a53f933404bd276c7204688beab18296a65121fcc707992d9c1cc790f33d92a72bd1b5269f2129aa5a8688916f2912d5b50d81d2c8690d60cf6722dc81ca491122ab23ac79287b4b52926294a7a9aa1a6d15bab96a3f93e998d8a5c9c94a7aa5cb60f1f2823f91e205376081cf1e4f5155bcdcb322a30cad3aa62262cb49aac55acec79295312d44a2aab264525a230565958c12dc8f226a73d9c8a7404992ac5764a969d459956890d12ce921826f2dc8fa98a99acf6370f (by decide +kernel))
             (chk 8 4 3 2 5 15 0x00ad59a94972649329217aab3054992a128aa5286a368f11e48d0768927598fd2b6521419cc54fd8689ca526f8d83f24c4ec758d9be074f139405094a63616694d3d474de4a8a9495051554e0eaf0aec9e4a839312f63649612425fa3f4bd2a27ec0e5255d1b9c94146e1b1f0a74ee364e491454fd55827c7554d1e59c6c47d668abf42ce72369fa9968884c95152a70709e5992e4fc6d7a1a2a0983251599bce49bbf50747e5629f31504fd47caca3f3986892c248fa56fd10db0ce652236a9e3d154cc2b7253f515688b5c6d155e892c24fd9aa57472367ea2b371378a9669182ad67492ba84a73538d83ac6cfd86909166fd2373994d3c9293749612182a74b5378d894c3535345377ec7cd73d (by decide +kernel))
            )
           )
          )
         )
         (br 96
          (br 94
           (chk 9 4 3 3 5 20 0x092a4684a662dc999384dd4792a728da2a8728e792124c8f299926fb08b7da6b4f11727a5939424992049319c40926a09e4871093a9024c8ce46d5345486b0c7b358f243509505234550e4cd3916d274f9e8cb2044ba95272d493a4a5ac0c9324a998f61f526c707316d26358a72b48dee8f0734ea6e4dcad848b37b87edbd8e1e4a7966f78e8a4d1c1853da4cdc30d17332fec71499b98f098a94f918f74251529a9aa83399594f0b354e9f3d8d9fc929332d64e17198d262a03b3a9263fcdc93a3e124c84492e3fc04931a247a1c3aaa411e93b09e67a424fd4e51524e92a326509193a2a8ca7493a468cc3499a72225094d66e8cc6d9a12e438fc2a50e4ba465308754a24299fc4483aa12392a4e68f0967b05b1151e3f8f6937ba7c3364e999191ecb32dc7ea3a24693c251d5ba32811269196e8fa987b2449311622eae47b0c43aae84a9a929394954d4654166a62b79b8a4a66871252a50e2a6a6cad4949526f7638a4ce4a910ecd8dc3c4c4795e5320b5cac0e722629921a9aa5739669310fe49a1e4fa57399e9314e50f5493725c93142cd1978da6f3d5061254ca6a6acd8cc7c2764a8aa368694113a8696a5258f272a454c54a49669b9355258f0f16b1b989152928a9575065737093d2533a096d49b1ca489f2a5131b8494d0992756b49504a0a7b0d4ac5258e86cd67208322e6b4753c31c9f22d0f492835121e84a5686bee332f (by decide +kernel))
           (chk 8 6 2 3 6 16 0x0464b52a4a094926f2b25f0d9c842c352b524a98ca943f0798ea5e9a879226822e2a980a5a849352374d8c9d4359528721e8f896a3d231fb2f43d1f6888f344fd4f855c35d1ec21b52d2deb59ba3d0f47e0659d3d10e4ac3d2f9589f40e369927212f9dce4a213a594391b12b43a7552524ea4bc5fc0c9797f0d8c8812751924a2468229b379691f7ea1e0fe6b13e478e617f493fd3636d1232459fa2334d4e53d3f4651ce6e2fd272544f22c73478874e84397f4d8dc0c7ea5a534cd879093f52d1164a99b0f9b893cc5194b63e4e65f2b4c84eafc952043a92d4cb444f54b47a1e8f93a47d7f0313d4dd2b2b0691fc3496c663ab7 (by decide +kernel))
          )
          (br 128
           (chk 9 5 2 2 6 16 0x017f0313a4f8aba1e9d4c912156952fe0ed1099afd1f4ca1ea92d420c5f92a36839072ccfe1fe9e1127f25244a731f2cc1ad0322e9e8f24a99a4e9ac1c5d96657a649984f9fb092cc5993e99928fd83d9d2a15d9ba1f232cc2555e2a53e27254c8e1e1561ec97819ac8727d5347c6c5a9323f884a669cd3d0e87b2c49e73079e89f2d49d06d81a4f2516a91aa4970f6939234d6125983fa92a3a53098da6410394a8ea113e4ea66624cd1f46d2e47d66fd099267297e95293c1d7ebd1094b6528e90a155072cc8da6e9189ca06828517e914c855d2747953505294de7a5357f092524dd2940d7efd21221e47a448b1fd0e3593b395e891091468eb294742267a83af5520bf94a351d14984a724a45fc25392725191854e3684a4f3d449532fc8b59e0ebd5aadc49d3747d0955c7f4b4a7a4f6713114f4d2ce3e57c0e52177191229393a54c94a6a4653c9fa9ce484a7293ca43d8af4487b2253e275671b29a98a4a8d93725caf53e52fd2521229fa9a1ecb1274e54f47d3da9c1d7acd (by decide +kernel))
           (br 140
            (chk 8 5 2 2 5 18 0x09ba524fa1b2f0a55493e948ef1b1151031f49907d0f372127d9254396f4f47899545095055e1dd538f8549268f1668ac3c9f126488a3a464f8f69a94a49a8452a724ea451e4dd292753325015d1e2fa951525d52cb7b8911d48a96a1d49d2bb232c25098f155488f84c941f4c35496a526121868f2752e1869d2cc7b4cc6d7e4d4a682fe62aad7549878878d949a8aa46197e1128f6395e5bc251521e84bee5ebd103252a94c9311264f898dc448ca56e274714caa494a857acd (by decide +kernel))
            (br 104
             (br 76
              (chk 8 4 2 3 5 16 0x013b1d4b46d15242a3e4b68ea513a9c88f27e5b2f0ab96c1c3fa063b93e97c6c8da5e2ae0efd081428979225fcb446e0626e97c6d2b7eaba2a4cd2465a4b64f3119a48889969fb39a6898b352d107a9a6efda084ddfabf4b53d8eadc4191e3593d929ee46c3b966f74f50f4bd3a0bb83967254bd1f09d92a568fd4c274f644cdc4e93e9a91297c6dfa27d2313798a0498a751b66af430caf47d3a2bcb7488a12bd0746c48c892053920d07939978dadd9a23f071fc4883fa250766ade5a11659cb52b4e65f29 (by decide +kernel))
              (br 94
               (chk 9 5 3 4 6 16 0x04942be4649a5649d154ae0e4c53b52d474adfb4146c4c52b47dfa4ad1f49d318395b22b4197a368918613b8591a624dd2b8a857cad1f4cd8329e9b8c58fd2c92966f711f4d53e5995f2f7e89aa8e3da46cd0fef70af24e1a95cbe0e1ec8ea9aa3aa651d37a5a6a4f93597a3e3653d1f24e92a464de1e226365052b8ab34334913e9264dd4f43e2a4563b3d23649cbd6f3914148d478a92224e791a69613a55a57154e60e24eb5585574dc9143ca5ce56e1475fa973316ea3c944e9565993f1d4adfa26f3149561979330d3611613ccf454c7e5b84a93a48926e34b12a894be3613e23d12fd113399ad245a9ee59d2b8a85792a418bb5aa932724f3919a5797e0874d52d39a7a4f155b8ada932708b99a72ada57158394d23d3d4541ed6a8aafccd8d92746d154e52b97ca44f95e4547b27d2a51c394d4579572327c144f257a4e4a44840e7a4f85993f3d9392798a460f6498fe39cde3f4d11f51d0f98a460f6498eb4d48e6f251672b29a23e335134d9ba56879664de2a91ce43f8ab2863e2d55e2857f29046a446d2bcb5a6a532f5b88f8c5989ec5092a4f9374991e55a248fa5697acdfb09 (by decide +kernel))
               (chk 9 5 2 4 5 18 0x084a35234b5150d29c89d94a942a42fc7542a969a53e5255c6c5da7213a8e9c552151429529cd34969061f71555d1f29528b3a5557070691e48393b35469494e63a28f3141d1f27556fd05ad2485244d210e7f1ccab44889272a08bf112b51b69a549443f8b22451223d52870d24b4a9454871ad12ab04297eaac555950692755284aa4acd29aab857b36a33706b16b51048cc51a4a90226f5357b369b2729a9da7a2a77566a931b23e2acaf9b8a716aaa92254cdd1229c5dd4f538bf3366f4d2a6b3c9662958abcdd4b2fe460bf9ea35670916a4ae9a54e962944ad2b1f2374f9ea1a29a9524c95a359b3914959cda958bf8689541c7f2059b1520e5997e54cb38f848a54b521c839fd4b2d0a7b190d5242d49152cb50915593c55164b54946d0925b395991555e572f949394551f0fe52830d64d222a83ad65225a6d2d45ad64494da8d2ae7543ca554a542956a54afe3ab7 (by decide +kernel))
              )
             )
             (chk 9 6 3 2 6 20 0x020512b51760db319482569a89a09312474195a643693da987f2fd1f43d354be3613ea6aba891e66e2ccbf24cb74bcb5948213f43d92e8f47c2dcb348cc329a083d8831448f4492e5989bcadfb411b4650591dcfe598578946522c8f1b512b5408449ccc72047f1027d0979ed5e4c97607f40a7a793dd2f599065703f99d668714f4795e12e45a3dee9e996ab1963d83e9d51e9f07f1dc7b4a41fe82b3156894a92f0fe4499d0eb70b348e4a1851b2dc8f40c973fafc204c7578972525f92f415693e47d56934882728987a4c971229f176408762052365a4a1e52521d268f11e91a2a4e49144adc129989e5124b8da48ab42ee462452e995487925f290bf94adc4a57efd0f65b8fd4bcb7131368f68f4989e9e4ea3b0499b52f9a9662352f27c8b12f94a4d5a1ec48cf27510e61a4c7f478875b93d0f65b96697ca5332516e4988aa3e6616ebb0f67f24d329512947dfa5b87b4549747a5e8350af49aa06549311169f43c224236bf139ec935690e3f51b4fa44265395f662a92527e83dcbd1b126fd1d8fd41a857ac5 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 142
         (br 100
          (chk 9 5 4 2 6 18 0x02a72f1829fccc638c125d3e5994e55cac9d897999660936391f4b4ed8226655af4b36588f91c04979379f956a4853957299594191c5413b2d65f31ae89d9c4b313b99cc672a08a5cbd330a55396a9cced4125e99b0d830d07bcbcb7a9868a4cb54958e47d5686929094a4d863f9a31549c31e2b2d14155a5ef795847bdc9a9672d436470712a1673d52ca311e2dcfea5d4d3f8085791eab4ad3f6293d61c6c25e931fc17a8f498c1868fe9f31ca325ea8b0c505396096b3b7ba3612b6096af714b4e5825a89eb064e8dc3463a36fd53846e1ab549c8517a548fea52a67ba3693c1d8a14d63d04948a6cdd7a276a5cdd276394b8dd2416a8da0e9594a767bcae2afb09b61a465590d1b43689c9bd1a3eaa4b52ae7a08b7d860c367663a4c63a66c314eab48cb37b828d4aab2a7231269ecee3e4bc9da5ec748c51a7a91aae2a46c869528a90aa3045cec8555a46f704d8dea94dd0d22d862627949cbd8b0f027f1ba8a4a9b1364ca5239a9ea722d869d92654c8da3e95a7e91c544fe37010fe2d6b746e7e8fca48da465ba0e6583fb0c6f808a7a3ec323eb75390d16e7f31d274b4a90d31c8fa8e93857c9363ce5579da56c10c349c1d2332def03 (by decide +kernel))
          (chk 9 5 4 3 5 20 0x09fbdc9f86fa3b141f681af90d83a728d840a6c8aa2c7ba1e935eab42ec38b1493838f72fca787a641f63686926a32dc5d9ee1ee92cdd2f4cd034acbb0f23f91525c53926792faa94cd0231c8f1ac95106a91e45296a7b8a724cf254a067251af93d52496902a915240ca940a1b39a69034ad2f4dd0f48d1b1fc1ad23548f21e5391fe3648e1ebb4cc2ecf248d4b56d339ca5f1f09325c9f3ca6607fa5a669326c972849f27672f75e883d4d614cc4560f2f29e9fa5f1b4dc2ee3645c3cea12183a06bb13a9bbdd331368d9235d9237b85ed4d3122e670f10343d3a9ba571f4cb0462a1a2fc3f68ebb09fd5ea29c8ff3d12b48e9f2181822c93adc8456e42a905f9caaea0aa29fa8c90aee0e4e448636bb13fa98a7978bb91cf61e4b42653aa0a5a29d0d9c95263c0ca317655c3e3e26f6b505390ab2babf234be664ad234fd3741ca32ad0f14655a5e0c661274ab5290343d375ece44e8eaa98ab445693281a3640c97c1d3f6296e11e5f9525b8959cc0ca34cc97cb40f71b4ad2f83a072120e909212a56e41d4697c55a3291034f87dcbd5212624d7e7bbf53703dcfd317ea744caa57a08fd4c9f51c9b8190d99a6ef74ac2f65efb0bd22e668f9770f6085f89d7bc0e47192a62757617a68bf496b0696518c12dca9bdc609532664223e5b0709923e0eab9194f0a354d1e153535fc1e363066e09b6393e4cb066701 (by decide +kernel))
         )
         (chk 8 6 3 4 5 14 0x0ab46c28d5e4394147c24438af68a6a9ece42b6b0d9da257d330e28786a7b2d4ac2830d8490d96a572f046d9aa5a4f535e857ccd41129b3cb5a29ac0494852cfebd8086692b0d4ae5b1f11b23d0e55886d04a923655cc41a31b4c537399e97513996a8265cf499886a6d1b43cbd8a2ac7b10292d6c2a73d0fe53ace922b6a7ab33d688a7cf54d9fc6e0219a9eaad0d4e63e09b32ca797d062b0f14e4f96e28ea7a7c5a9fc8cabca7cb6361092beb299316b73066e32c9f94e13f53d359a65cdcbb866d1efe27d3ba7a6f1b8a84564a2de725de373f08d9ed9aaf9490753cc34c45729d8a494a704095b4b4b65216f4b41e1a954dccd8fc0c14cf63052f41c5994e51a1f5b27c25cac95a3ea69d8688d69ac251525e35cad3b9b89da573994899a2a51a1ead0cda993d4e61e47c1d56f7 (by decide +kernel))
        )
       )
      )
     )
    )
   )
   (br 141
    (br 133
     (br 129
      (br 97
       (chk 8 4 3 2 6 14 0x0c9465234253d0de284c92d43fa3e464f63f4703e5a8c52c50532499192809624cad4829324bb05374b0a697b318c8a782a7a03b80901b1cf6461fc828fe8ca2e974f0bd3554b13ef70fe4ba3e951235ea1c4d90e4bac55247853d3c9f0a12da6c4da2c39a0a8f05ba7a3e97608c1212a5a3298af43cb24a50fef713922d82a4c1417a731fd1e52ac56a10e9b51d4b63cdc435362f56a1525acc519a7a6a0c9314b14290e4c97abd92ea9119535095ead66ebf (by decide +kernel))
       (br 155
        (chk 9 6 3 3 6 16 0x00f6af21c4ba7c415094045a9513067280a94d13f55e1f4a7224a53f53ec90a16084cce50152a324bb54325015a860c14a94799a2d43448d488a523c735ac14c95793eb71a2569fa6a93a3050e4f96a24e264c9b496a1d54b7eb05155bafc5799a224735a82757ec1528a4a25232949ea72c1828fd3446891e11f19345eea110e425579e899669eeb508f6094a48da3050a5b7823e1315294d113a46bf25d7a2b24c83aabc892967a4bc04a91424044cb449757ce42be462fd824492e54c2424ac15f98e4caaf196a82457ec127448aa4970deaf1fc5487355cbd2a51e524af0398df491ed31a6a4a8f6887f3054ab55884ca62609bd3b18e46a54578d55496ab122aababab2aaa91a62cd14755e4626582a4c148699a57982576466392ebf64a6c0deaf27d622c4c716247aaab58486f21c992f44c64a15d7ab5608425ab4f27d2e29c9b0fd378f78aa4652abc2e673a792a97125358a921a7d92cb (by decide +kernel))
        (br 145
         (chk 6 4 2 2 5 11 0x0a496a5eaa631f535fd9659c9d5711e27a99808809a299326722723f91f3d5ea32286134752c5a8a95a46a97acb808b8975a6ac42a4b358a965faf4ac966c909f5ab36634f (by decide +kernel))
         (br 95
          (chk 8 5 2 2 6 16 0x09da864fc5cb78a6c951942501123312d6971f296f749c82858cf61221cbd5566231b258cd3c284cd2028c902c11313064e7fa86455277b8b33f69ec92d4de2d74f3fcd5438a9c9cb32964e96a63e2f435b864a2e84d0d0149d4f4fa2c2329f54a965a82f4da0995ec64c1345221bd6b4312996cedee296a9e445890e5bad45566280a7e2e244a91fcb51317e9225a9354c5836f262949924898e4b8975a92946687878fa6c60859a52d14050953d196a8a9a7659a866f21d4f2d562bb (by decide +kernel))
          (chk 9 5 3 2 6 16 0x05cd1f51eb266adc4f41be92d1404a694b295aac44f582a693294b545094e5a86f29c992d549588b53149898226ca72d966b105ba1a72bd7b97f0f7bfab387a385a9bca71aa2f59a304a54c5629b1354696ab38f82da62bd56432e629d966b113937b569f191664f93b4894354d4728e8fd665a27693a52ab943b9acc4fa86a3c548fa4ea1cc4aa931b9d3d9a5644ca7c66bfcacc7d2a22c9f2cc5993e9dcb5eec9084a336f4486f2d44db454a11f4349451c8b9aa77192fe93ae647ce58250d3b5993d22519304a505e6a6a79aa5a9e919564c929529c3a6cb38f86f22c5a962b327a0e6a70bd53922b332e725469373a7c142d45a96664d0d5e16b4320249501a1e3c5a6936f8baaea380b545adda36f5dc688955a9695555d4d54f737f9394b449542829250b6b12f56b4d16a5b9625e99331132244c78ca0a4a539494952644ccc5923256ab38f8438aebd32420365566862f49920b599cabc8ca769ea723f9394657a9882a27d8ece4524df3b212950cd46923316487f24562b3a7d2c2ee33a39474f89552d3d0c15e992b525a64a64192b337a9e3e304c946499058accdea722dfe2cc5897a6593b6ac643c92a276589e49f2556665b245e94e324a75256665c169e97 (by decide +kernel))
         )
        )
       )
      )
      (br 139
       (br 148
        (chk 7 3 1 1 5 12 0x00af59cf497b1c9784cad69e99b342c71533666174b55996354d56322d55da9e61afc5f8894bcab2ece629e66bf4a9abc1bcd197b1c3364e3f97653d5e3249163afc4c833bf4ad2ad92b55995b045b269e2953d2fd6afd2ecc761d2ca9848b24b72ac68afccd2d5661565fd266623d2f2fd872d (by decide +kernel))
        (chk 9 5 3 3 7 17 0x0ab41487d6c99a94a598f0721e548854b491638855aacc2c50552cadcbd8ec31072cdfa87aec9988ed2d66618b34ccc3638b12dcab2f5771509b5f96a2d56639986c10e6598235127330c214999eacd9227c87b0cab0bf2ae664ed2754d664790f27d860bfaaacd3797b258e1677f35459d64c317f0b1b48fe5ab0d33ac8bfdbe5f372662d296d64a1cf52f6193330d9656d4f14f594bc8759c3c5fd374566656d0f27c8b59afd822c4bd10f2c536c114339a662673d87896912a1a6e9f2fc2dd130f4db2429d929686893b7587acd9a0acd0d33bfa9e59c3c929625592abf14f5ae1ec15dcc421525a8a9229b0f27aa7d2cbf15e5acbc52a87377e854c3c61cdd3349d2f6388e887cf6669296f4dca12dc9bc152f39a6c37a962dd598797e97acc16a5091e73142a99b88edbe961533d87a5ec36094f18f0514da1c3cbf0bbc3e7b335d89e91a59b24bd04dafd599992f2456661b1c14ac3aca5e5f8b4ab33d5361ec114f5ad5987aee621524f993434dc28659dc533649554deb33d09996646c3cb527d625e89527c5baa69b18eb322d933166c042ad624f89b93eb16690f4dd7a618c3ad8559965dc3ca1c14c318682d6e6a23c6496227d86142955d8c965d0c58d243f48f3790e4f9534d9335d90f56d4b61cf5821124dc3c58cb189b4494ecd87a6e609cca6ccc60a7a16b379797ec314353e1ebb9893330c8d29759060d1d6b2de6ebd13d61a66aca9ea1b262a0af82ae62dc64c3e5f3d50c5e98650d9217fb4a97438795630d7e2bd3f3519a5f85d55da7d34c910264cbd3587cc56709 (by decide +kernel))
       )
       (br 134
        (chk 9 4 2 2 5 19 0x0c91ecb125c574d12d5366f0de51f0e9f077c7916bf87ee3d7f4f9391bc9fa7a3eab1365b8d126c4d997873784c56b0747e963451147d194c420f394f59b4f55d4c14e4c97a4f87f5bc1440ad44881f4e6b717a4ca9e8b4ed820973e916911bd9a116c15a8c163b2431d9255b46721aa58b04264912f5826698ec907f25ca764a9a55ad4a9a772d988c72c4a4afd39888305325f06f2bcbb25d82638ab2bc6f25cbb1567b95f53a7a9cc9ae6cb8caccc38c75fa0e17a37afcaf066e0ede57a7cc79b864a7c63cdc97149556332f6586f1cd760c983dfc3460e9bafc669653563220ecd4559268d3d573318e08f29697394bcb11ee63963115a84bb065a4dd2d3f54b16a8b0a94b6627511ea7aad9212f29b3714ea6d3d833982862d53332a2b513321cb14ba0a4789f21c8f5ab04bb0a4cde5eb1a9652d378fb1e321114653256aa4b5192fd5fb0c222af176bf4654f5ec588665a9868c864cbc7f5bacc8c9525fa7d8227d334d4345225a94f99cc416ab32ee9e0b53cd7533132d1166acd3cbb9ec459b23 (by decide +kernel))
        (br 99
         (br 97
          (chk 8 5 2 2 5 13 0x00b155a9a43a532d17f7b94950c5690ab17f88747c6460d624397a16ac7b04c9182bd4fcdc4d52da1aeea3d2c52e62354c996a721b66e04bd6e5a9ba33599ac7cc58a760cbd554c1ac66eb19593dc4391615731304b49a260db6b24788f58dfe864dc44d74b52f487405194e549a5c3c4c66aa4a2a2aea915754e0c43d196a9355884f5762296b050e4b4306931943cb5a68a894d4c6928a97faecdc8cd2ca8ac623696a6c3d7a1925a95a689635b94cbc5253523285648852f562058a950b2d68a0e5354b4649ca3283cd58305 (by decide +kernel))
          (chk 9 6 2 3 6 17 0x02f4b552afccd3dc1d5290f6bd41cd55f95c2d5555e8bf4ddaa87111424cd5e9929f21e2db5743d1fa593e4c49d31515668d12a4c94a51113b0928f155f89b92e9f22a98bfd1f588ff1dcb554e0eab0ab4e95a4d92e529527b855b34f75e8a3afc83c7d62bb083a7d5629266862d253596aac9b7f95327cbb2aca6919325824b9494662a455565dd1d7e18958eba3066a9ddfd7754c9706a8ab6494a6597b31bf8c3d0d559aa9aa98c12969253878cb2ac2f4cb2aeff4755c5f9aa64dac87d643056b3345e956f7bfd766e51c26d83490a3abb19525377f97ccc80a62948d1aaa121e48d0c1a69be1e0f644b465a102a9304a14ec92ca63222284cd4aa91a5699a84cc52d494aca967b8a70af1fa995749e923f4972b65f291495a8bf929a25397f2930f49d573787e92769ebb7355e5f3b64835a9d2f09693a8cd4d827b524a98952b485524ea538fe2554929c53a5cdec92360a24a2932f47e76c906f1ecf764ad42527b6487b688de5aafc5f96aaec6429c29d926f9dc3caea722d4df05528232a92864a305052fe12d543888a3284a034752c344a937c9cf70912a6023256a8ca221d49d2448968919416122147b25d4f1f064d26a6284d132686a58b5292d19d94f0f029e235d648bf68bfd564b53122b2917f190613d8dea4c3c4489d3d87b55b449723223294a0a6f97a3e1ee1ea7292870a9a5f0f4490f65c2562b3 (by decide +kernel))
         )
         (br 154
          (br 97
           (chk 8 4 3 2 5 16 0x013ed14642cd0727da33929a98a929b8538feb327c4ca2d929689f8c8bf2848d13d4cc3da2344bf1fe52a90bf4c809987bdd664fa0e96b44bd4a4b293e2cc42a2cab27dee9794ec954bf44aa7a6497f090abc3d0e1fa7343d664d87321cfd4b53e52d37479164650f03d4b5fa8cacc1d52a43a2c998bd528fe7ea7d2e4bcb327c8b2c48f64847a2c7f09d368fe9f2ccd182b048f8549a30f10f989a2969837f41d16bb (by decide +kernel))
           (chk 9 5 3 2 6 18 0x05faa69eb04f71195ea7c60c14c9182b123e87a0ecd10943a5c2757e2c4c51fa87cc50766aac2adaa5488fb34975e8f72127758aec284669ed0525d7a0de54d4d6222d2f43c9764905325074f819331ae9312a49a94a0ecd3f47e8bd578fd4fc241fa8941d5e3f4914c59a87b455626246aa4c92bd0725d961117e91ec92c4479a30525ccb608d14148b22268a127b1323dac44886897a8b334b187cc4c141d76732126696211132692fd293092a57e2bcfd33498cbc93a5e68a521ed922f612bfa583059258a646497e325fa48b465a0daa9304a125e4ba96bd2941b525669eec90a74bac4426923dd4792afe322bc9d0a72b4bd57c246492529d2268b345f95e4b8de5d9a2c18288489d50a5e5faf44ab54293094b5875dac453b246a97e64b044957a29d9258b34648c18284c5a265a4abb588b1669bc2128d3557629292aae53aed8266a1e1e344bf252649fa1b612889a22a61e58b3419331466ba92bdd56b30bd3b93e49d5725566658951bd560bd36a7259c6429ebac904293b4914264a1f392a566d17b81314cb24b12ceba2fc9754e13812a69ca3254cb327e1355057d5d3959a132910f55848c1d66d16683e84ca94bd21d5268868cdc6497a9e9625fc94cd4fa6c4facd822a6b1897354a541672c124b1917e5e956525595cc2ad799c9635352e1eabb4455559354992aefe12a5ed0d55526a6a58a9dce4f095dc8c17f434593e2a5965582fe9aa97e8975790f66822e5b294e60e27c5246b64a32ab424838b14f9532a707465569eb34cb9181397e9b41c9783dd3d5099b234d97e9f0c98789f5f8de3fd0f4ba0e8b608c12950725cbf03ab34bfa9c8d7733 (by decide +kernel))
          )
          (br 169
           (br 153
            (chk 6 4 2 3 5 11 0x0335572330496ced313dd290d74f41c6099a2aa875d95e7b848d9a52d3c91a9ef741d561ee5299a5d94c176a54267a66a6c45b061e1faa9334af24687a6d7ebd (by decide +kernel))
            (chk 9 4 4 2 5 20 0x016298c2453b342d6529c868acd4d06f59956af127b9956bb848ab2149916664af59a1bcbd4e583050cd4144729a23c7cf713f8727a2659aab68cb46096a5596211f669ee4795eab5ec6449d5e1053f4feb38384f5825990941d6305166b52941cd31668839cd6a4c57657aac2d5fac9026d3255ad662244b5324af46566bd8f88faf5ff4b0cd6889f17acd5592716564aa54b53c9295e8ca9e1752d4449f68a0ac112d4f5a288a5260a9e8cbdc5b8c934511465255eb342034926529445195ead56651c49d4f6094f2c5a25aacd76bf1252d5820ab3ca7d29053e35012d539a3aae9392798d741cd1e7f95e659665d8794a5312ed9b255e815eb39cdfc2fd051395ab355e23c9cacdef470b71bca7598af55c9c17fa4cb54357860a032d4fd5c3deeeabbfda25745edd4cd2eabb0929568f52d7a2bda20ff8d2d5760e65daf59b3949e120d198a3254a4eb32b29eaecaca0b0915d4a56a634b52ecaf4a57acda7c8c425195e8aec2459956b50b18297a559325baeda22f582169abb4552163592f54d4659a56ca548c8fc442656ec141551111aa81e622c92249966982406a2bd0c192d24608beaeea69625dacc59b064b099e853cc13c94ac92aa2aca726c958891e2ccab82a9648d7f0596037f91a9e8f0b5c3a9e84c4576167115789b4254b5484062291284a727489668a52ac4eacca77b93d0f64395e495772310e5796eb360af4192ab3048ea224794e60af67a17a39957234a82f67b11669eed19c8564c9176ab059ac49b3795705156a5306922ccc92dcab33672d19694d544ab5a519524d10bd0fd5ea1c6f5d86897b394b488d356a4451d46482ce52d6084e4dabd66ace770f (by decide +kernel))
           )
           (br 164
            (br 89
             (chk 9 5 3 2 5 17 0x046ab294b4519087d3d7e1cc89559aa14fa59e496a86bf16594a76a7cbd9229696a52c30fd19d0f4b8fe4287f1d4854588b2b89722d56c921deea9099689112230f849fa4b817d22810fe4895c9f29c97a4a96a52a7bf5922fd0525a9ea52fd6aabca595d878918f299296fd84848e7aaaad6aecbcbf3de221514f65255cb54b53c4594e4b93e55bdc7e8fd1fce65589894a7e9bd4f0f648bd21239a96276fd3dd927b4148568ad42652d8789b82896bf5576a94a2132352c4688d4250f0f10ea3c147ea12975e8444f70f5aaec30a7a5ce4e9782ca6d8ea77694f4b4c9cfd55d2f6487f2743fac49f27a55c911983c9fc6b244ea972dc0d279aea2a5ba4ac99187f24ed52c49f07f3fd8697132a5ab297b265a22c3f90e791bca6909288f296ac42228724a7b3caf44e8feb725a928de0b71bc9a4ace502c9878a5ce4b14b4614bc4bd2287a86abc444ba1f3b8c911264abc3d2f52c40a5e21e460f63f21d6f4be1e4fa32bd1bc9287b4652343d7a9db256ac1 (by decide +kernel))
             (chk 9 6 2 3 5 17 0x02125794e2bda2ab3043f5095488f21e97a32976083faa4c123da2c322287a9a9482534f7fa1f4b5e887ad4bb828bd20ea3aac7b9565710f2fd5255982873fc648c98791e7f96e24a9bd9529176f74157a73a186495cff2fcf74bc8aa0e6489741dee2ac975f89b60a5ebd9982d6229916a3e8e24647944aa42d65ea3a0a2666f090f29e94b4bd6a8cb0453d2f111235295fbdd0f225525da0a52982d161a2c5e84eaf46f5a97e5890543c4451e2961ebd5d887a2484a5c4ba62c7d0c558ac96f3187b44e60a921eb529aacad955bfa8e9b31e4b8e6bb0af16f2f43f46425565fc4de3c7353d76d191857aacb52ec14fa6a24972961e97883a9e39aac9b2ee4648d7ebd999191fd4b4a497ad4978fe5dc2442696fd29e2fd52d1619dc64a12929560f75fa6c9716a7b95eab9984f66658cdc569faab3984bd364bb049989b136b19299260bde460a988bdcfd11e225194bb058682839a6652cdd2f2664cdeebf234c91820bd5a91b257b8b557c8c48d5260b0c4793d2fd277eaac5a95661c15a29f (by decide +kernel))
            )
            (chk 8 6 2 3 5 20 0x0f7424245579793eb32bcbb139a3a6c2b73153d3b4743dc052f59880a12b3aa899274bb26c599769191a661ee91aa586bf16e5294d264a547445afc794f8c1275092fd873717a5885e96f4348d761425ea2d236182b2bf1bd52992f42ee631d0794ca3a66ce44e5332f0bd2c46f5d99b3b598a152c3c30d0f4c83f9764eafc50ce5aa43c7ba76a699b315885fa654b2d1374f4e60734a98b31224af7e93148c7b266968acd0e1e8b5d9664e45baf5592c45995753c9527d33919171166aac14e7626f395e8b163cbd17a8b5d85323d232b288a2c3da7ca55589caf566b51094051d49566132b34ec8f27dee1fa7b9cc2b297cf5fa96a7229deeb357852a2c4aa224faad231114bdfa429eeb35ab2448cb35a86aacc9f30cb52f582668c31633d98259d0c564bf60cf61305 (by decide +kernel))
           )
          )
         )
        )
       )
      )
     )
     (br 139
      (br 148
       (chk 9 4 3 3 5 17 0x0a7b1cff1470315e51cf42b6cfc1d5ea78a8a35fecd4bc578e651c7f5994621d765a8a332434666bb202cd7f8bb2a6873fcb78183fad586a7afc1568950ce63f44a96290a7a80ad4bf6183f5925a90e5b99a8ae0c5aaac9f9574f50d4621280cfc892944396e9b29c5ab2cb3064ac33fa4a7a59dcc25b57431fa909694fd6ac381d2c6a95a6497a2b258d3d86344bd4e8c349d6a2c4bd30c688c52c5926a97a4ed4606037832ac6332cbb0895e9ccb7286a3a7e2b4af2dcb132d930305acfc871629394ec7648bb52d6ea316a479592c41fd2ad15d89b29cbd23ca363b0e2a0a554b0c9797ebd052cf52f54b5416aa32bcb744956474af2ac9b6289aa4aa34f54e10ec52849b23c14673b7a9cbf618bf2bc9ba9822546a797b25fa2a67eab73d0c7abd7a61d0c2f5fa9ed3cadcbc30eda2a4a728dfb3f90bec51d4d54d5b57963a793d2fe57d1d4b1465fa969fc24a3c86063fc5d9275a95e5baf481b242db3f818d15db0e2a17e5790e5b88f58d332ed434d4b783af427a67ada9e30763536662ae869fbfc206a39aa66c90bbabe664fe06d566c8c23d625d85fc0c978fec7265a21f6518bf28caf28606b10a92bc5dafe06d16a90748c5258e91a9eb10c54d44cc8c9aaccb754562cd7f8fd1152d4456de91a4c0c628fda5bfc50cf4a48ff56d624ab35932d (by decide +kernel))
       (br 138
        (chk 9 5 3 2 5 19 0x027d0afd254255925e97e6685a9747daf5622ecc7305874d061bf4b13c9469696a17efd2d6c764c74648ff334a309b649fe61afe669385f94392c0c2c54364a1c9daacff30e969782b69f6691ac929abd2c44ed922a5865bc0e462a4a592a5f89f4d846b34bf27d4628d62c91925fb0e6f0105de9e9fa768eb1d9220e53a66c99e8ab0baaa47f2de9ea1a92fb18f2d4dd6220660a3ac92ed7e12da4b051d1526085bd3d3f4f5937b04594ec751c9ee215553eea4fab6998a4cdcaadecaac9ee2c966a5e05fded8263b24324c3bdc0c2df0364cb49fa8627f512b628c5255d0d8e6245496eb150d9a23b7b50c2a34f50d493f8b792a631fd36c3116539361fc9b23d865dadcbd60beeb3310cd0b726d835d2933f15e1835194961ad6c19e88d182b166cdc9b94fa183fd3d872b2b22def62ed5b5a47fa1cc5f71104d96ea12fd235657a0adb882349661d2e9b372e33164813ebf5196661899c055653d96c952e0f09 (by decide +kernel))
        (br 153
         (chk 9 4 3 3 6 19 0x0065a02a4dbd5e47aac9e99aff18a2bd563f5865d880a6a90a8cc3162ad95652aedfebf2868499a808132bd156c928cd5808cb84cf4324bd16a84df67a2c69aacc451dad88918e87085ad8c5a1b24ff2c4425aaa485aa446358ab2bb222212ae94f3dc5a86a4b0e7e4f49fd25435a4a1d655b2b63246ad45699ec045496ad1529494f569203514745a5779e95164a3b5b50c2fdaa5eab28eaec5391629b2c14f590539965bacdbe7aa4afea8ac695963a1b0d822d4aeb14156bb2fdaa2ba58ad5921773d2c69b51058d455214b515d99653586c118acd0bbd46b7592b34398c3c31da26092b292d187890aac61afd0f6a854cc35f8cd55953a496b217f8b117e7f959336a262cc5932d0c5649a2888a92be1207f4dab643d5b27d3f5197e57aa4cb608ff23d011fea314da4ab2908bd88db4c566880c3ca6c2521444484bf6aab288b15764249ec866b230a9057d6512735585890e8514aac962a909142d756f0a557aaccb6493d6a85b6ef5921252a2280ad5862a4cb2f454543b4ac6b7b0d8214364a8c29cd536aad9b37 (by decide +kernel))
         (br 128
          (br 155
           (chk 7 4 2 2 5 12 0x04c54335e4f7065394366aba18c7f50c89335aa2ba31a9b435888b2a4d5162c12956e122a1d6d56a318e2aaa8a8661608c94bd52ae854dbcc7a6b0c4697e1125292d234d82f4c1acbf55d544aeaa25f8519b59a28d6331648bf17e638fe1b55e9b06bb7a463fa8daa1fca8a3c9f2fd8703 (by decide +kernel))
           (chk 9 5 3 3 6 18 0x11d2a654d47a5afd0f0795260aac9590b3acaf4d58781e4b5ac9535327ca32ed7f3f060a9ac31fa53eeea6975add4e1e40cd533440d4a2d5521830753cc364d44fda58a9ab65a86696a564b5c7d6d66544b1187596095d5469b0f2c6c1aeaa7a074ba194b50e8e0c92a6e2a88c9aea9b0f14659a9b4b9fc94336a9b25fa3360a544fd0c12ed7e2fe97038e8609370540cab90882a9459af4ab2c4d587cec16b5d5d61e183ac9530f669210bdaead45e9ab0311a4455230254dd45193e88a8f43648bd40eb2cd29ea386195283da686aeb04334b728cc3ad907a3dee7a0fe87ad42a503519761febac12226a93ecd176b6ae2aca7a40d3e1775d58daa54c867650cb729d6d3545b94eb31824153d5254d0d646b3546ff066a6ca92d4a3b6c0c484b1235035e9fe5b949425216aaee7f2310760829f75b9a8e06162a9639832f4b31512dd3f034fd9a60ca8af4b70ff2dcd5c18fea32acb32c658aec3fb0d5b5f8b5192334c546962544c5265aaa316a669769faccac8ba9833d274cd2ecbd5356231c46aecadb35ab4316a6397629f5958d5da1b0e1e1834f15b4ed4d54dec4e97aa6abac52ba1835d5a8b4af4bfb0c8d355075dd0c29eb750d9256d7b5e90726daa4fb3647312625ccb3668bb5f8a7b24bd91c9c4247e98aa6b24a92c45f94eb751854eb75127a6497afd0737e96a4e9168d04890d9a1168960adca92429e8812a69a988fd2a6a2a75995362d872f (by decide +kernel))
          )
          (br 93
           (chk 9 4 4 4 5 19 0x0af0c73f6a251adf1d4fc23b512ae4a5466b0f0fd495aa55afc182519fdf65f88d2ad8659a1f2d143a8a6a449072ce5b0511d5b8b35ead4494c32dcab2c4b543e5b230a7a8d236096a1539ea7e4fe6afb414183535dea21824c9be7a9ac3d235e89faf441d3f6893b50d3d20a6f60c756e1135b2a7230ee5fa8c41d235eaa55654454e7aa3837d46b291af41e54728e6f18ca52dcb5a8c144fdf650e1e2f4a191cd44381cd829b7fafc31aad6226437a462a24c9fcc52961e7929e439629da7e21d4a919239aafc2cdfe5299639a46a913d9192383aadaa53d3d13d2d4fea193d9fa6afb28e81c8cab1835dd4f5267e96a6a12a53b55359ec3d87210c328cadd0d274d4534c1618d13fc90b04912dd7a3466a2d251b05ab517d8ff3348f5593b56ca8acc2c6d22ac8d6ad0ca194e5dea2b7b0e1e14356e6aa68adb04aeaf6b2a994f21eab235ab3d919514d414a9ad46921fe7ad55fcc43ed6d3367a2fb0f55487caea2938b7cf487d44b116658b351a1f63ed4aff1829894a87912c309b90a627d912b72c5422c5472872b49c4a962a11668d828a54c42a246a25315b93161962529670f5a9532c50530c87d6c6198a6a96aa50cd9ecc5562942a49959a1cab5f862a7e2a4d526ca12d6ba575822b6b7354b12859b3d27f4791c4454c486a6bd4d4acaa29aac44c535a8b54c115350d2b2964aea6a6a873d44b0ca8860aa3534d57a6aace1e28661cc53541d5651d3f4d6462c42c507a8a46a3b557f09 (by decide +kernel))
           (br 98
            (chk 9 4 3 2 6 23 0x09b20eab4c40adcbd3f484cd88a2cb09fcc77d8a52bd074c556131adc3c88a4266bec27cff2beb6aba198c4494a488854fdaa0ab4c8fe48a6a5293f5b14ab10acd6d6ec135642266623f42dcab7ea7e1fa5ab461f6f335278883fcd4558ff110fefb548ad91298982d52dd0784847512fd0c0cbca6c3dfb1110b0941c5754d4f61f316482848d19622b7354992a44fcdac909931a425bbed4e25a9fa6a4fca72967b2105097ec1234ab2d6a33113d989fa4fb25fea3242888297054c549adab288a8c3feb6cb60882c849ba7b114c59a84884abe8f2327e5353f51a462846aa0a9aab2c141c8e8a12fe6b3d16a32f268384dc14bd91d1e42137579830527ab513d4fafc83b2523848bd0bfbdb253d98c0c3f898d45095187f9084d9fc8b5f832d474f5532125e52c45097e897d450313156e3a82c84a89fb1126281a8e83a46adc256ac3 (by decide +kernel))
            (chk 9 4 3 3 5 18 0x030cfba8b1caf334ab2d42feaa5a85a66ec14fd35182cd7dc44a1a6e50a0e9189ac0d4348d9626a4cc15232a5665f87fa5ab52fd863fcaf50d2355c84137372cd499aa462acb326b4b48e0f092e69fa5a2a4b6cb4a7162b58193f52d234b59a43cab2d5fa6092d14655936475525754ec926428df60994b5233f8b6c317eb34a8c93ecb549d9604dc76e7510a922c9f2f4fd27061d465e9fa8c0b6a948ef626e6a47427ea9b4b0ea30f53b0426c4dc8cb322c7db0d2d2fd830303597d462ac5f2ce1e65826c16f6b9796b9fa8d2364becab0bae256e9ac3d4ecd988598c19aaf45e982878f27eb0c1825f87b54ab05ec7450b5450cd4b3818fb2dcb52fd3560955284b72d54966ac64226c85286ac885296a217a559475d544526baa554ac43f9361464c9fcaf23c9b5b851a92b7d461e091319865492f5ccc32dd475126a19551aa4b3214a6b0ea30f53b04a1a4628d0f608a1c3d661cc368b7609359fa8cab0912149b5b48d23d3f5ba6b0f21f371755b9369f9f72353b343053f9782251b374ed2f648c1235aa2b70f59956304a543cab61bf6221593995ebd3342d58651a92c12b660932b30c19a8c132cb528d4982ab219a579474d3066f0314b32c7f255925096b070c908922ee6b7518b72a25bd4d6655850b04a354d864dc2c4c6a9c14c381a9e133d (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 151
       (br 125
        (chk 9 6 3 2 6 19 0x0608ff669aa8b14e1aac129d05334b545b1427d525a996f72c427d6a579aa32d622a5827e86a9373f2334d07ea7daac1628b7b044d9622454f3f136fda38326b67b4c4b1305ee730a64ba8e4b453b34a996abd888af4d54bd1ca3bdd214dc8c29c5ea433f6294a98827ea9c3cfd53cf5824244b911848bd2a563475a887ded21464730ea8ca9256d4b53a42fd0a1aea5aa884d93e9921ca7292a7a96a9cc4bd465fa18d53878792854f12d4c9235e9371d90aa44155353e4243da28ca740be87c35214b8f60652fc352121cee4d8c52753ea9ad5eec3081668d532e623246b548cd6890d4f93f4161213f88a120b76ab047e99b11426b70d0b71eeb691a7ea686b828b998ede536a261b44ad83f4d75b5b9fe61c841fe64a7cd6a96287eb242d6b74db04b1424c50fd4fd8622cc54388b5baa5215384fb14c1088aa6b691a9a445052a2a7a0b216094f0ca3bc1551535a24444d551889828c9953ec326aa88c36896f27d5160b541fb3522cb5c9c7b4fb25eea31525882d4f75e9627b2a4e651c4e85093b4729d52fd3dd86485472916243d4754c8b5499a3dcb14b923294a4b04529828b25ccb4f82a489bea1c9f85ea1d9b19044a1d9b090162739f9ee9b14d86a8d394fb05290bea893645b45aa2a4448a651c44528e651a7c669ee4fc8c29c8b4fb05920bd53a42589a2cd24244692a6a5ac10a388b25394a5ff33 (by decide +kernel))
        (br 135
         (chk 9 5 3 4 6 17 0x02aab55ba240af5aa135b3bc8c9a9329095b889ee80862aa4812354e29c993dd3d16b4ca94b57f8f63542d4877fa12a914e7fb1d6210153a7aadcfc4267a2628b7b8f70d0f68090e84b1d9220a4c8997eb25a240484a9c3156a4a95258c849ea130d11118e0298a7a19aae963114c9012033d193512b74929d0982b456ea31a256d820a8a737960adc588ff37aa466abb350c1444876a94a64bf45b91a3d9352de0b09538a99625ba92469524c9927ea9c3f49ca42a88b5caaf42664296a7b05ad8fd2dd4ed109fa4287262b76ac260229c2256a5391654519574fd3db24458f6a52325893abd1492657a538bd2c55129656e93053db45eeb304d9933552553608b73f553808b562901166a6aa64dcb3139426db3f4ad6354e7ac11495ea0aa6b1d4e296992af494c4356ba9caa2292abe5582b5cdc4d50d4dec73d0a4a1c469ec8b59a3353535eec30a78698e8093f434c756d9262c5254a58992c77f825cc63793243b052327a8ccfc177accf45ed25559f896b06df8b6183054d45b0d9733 (by decide +kernel))
         (br 123
          (chk 9 5 3 3 5 15 0x0b32f4a493e094ace93855edcc0e647dcea6534b553ca696cb5a9e975989f25d534d546ff060af6ca94a9a51a6a14f60d253588b0c2d91e4d94614f8cacca496d0e49d4926d3e0d14d6b69f0d13d9214e5194fd8c404b14399218d3eb332d2e29b533788caa294ad4c14e456e929ac85870509aa5dfe6696631c4a6d69aaa63dacd9225c6f325a2324589a37312ecb6a8d1405194a4829a2949ab2161cb43048cbf50d21a98a52b514914298a02fd54a1a4356a8b13582a324150e2d4d12349aa85363450132516c754d8631c5b26294a02c3186528c72c4c3a99014d8b130ca546868b1e6a404c193c15674b021d163448b4fb2482a9eb6b0625cc12d6c94fb5546534326628ca230d098a8e1a88a0ad11aab6a72a8a0a8c9494c51588b1c88cd46a98228452c154625ca7a84b531c8b27e232161cdc142d5908d5285a23459211122b4d2f505aeb4416b4951eb68c8b1aaf959bc84529a23060a90cd45a89f2d47badd4d860992c52d689866096b4919209726e9aff68aa44469228da327293191a2989928ccd4ae8ad9e5869a9356894951d355ec856723 (by decide +kernel))
          (chk 9 5 3 2 6 16 0x058a334f344588809bc80a5d32688d14fc974593f8ab042bb3fb98633252ea70976097e1154a54d3252ea7526321829d96bf44aa92465628082369a94c645cc978c8d546c154ec712a96a0254a3211960af53a17364b1c1b632c1214a953ad44e5154c5016098a3f4c518e949297ed2d9211f3ca74a711f23efd20258c852ec114e524a75ea5258b1c4ba52a6ad6322d4b11928512e80b060a30445b1d3552429ac1274c52c69220a6a98a77908c52c66a97968a9274c93457ec3060cfd2119258b1d4e2bb3f5356a9a8358c13363e9931c31cc996a7f331056098a7ea32c30a52664259ad425642186630c31ee32828fd8e59a9c90a0a5394d8ccd52e4042d5525391694a7f2114e0c32da9cc54db1d35a58aba74b7916598c198a53215343358a8ccd499a5264a62c74557ea314e4c8adac49915326e0262b060a2f4b72c4a34ad6a22ca329d86203494aca364b2c0d653966974b5394fe024fe2a13e4da7e970a7a5d3f90a8d354e6664cd4f13da7acccb3459b23 (by decide +kernel))
         )
        )
       )
       (br 145
        (br 135
         (chk 9 4 2 3 5 19 0x0494950eecb090a5586928cb5a865986b5629fca5aa6968495873f524ac95d54daa5eb4672524cb0a4dfea66f1974f354a9b0e42254c130cd19895d5dd3f17a2dcab6885aa1d67872babaa9265d3c085bfa5686c388aec0cd2eca9c3dcd21598bd4845dacc9c96d888ff35642354b555dfea6a58649a3391a261c85119f85d59a90acc415113069290921445526adb4215766498665956c5a7a9c2ff055d921c1aee17655c85aa1fc6a946bb06aaeeba9d848686a4aeeae63c7af62dca9213491862f4c95ae5c6086490f3b53552a5a9c29290af4d5a1952bb5989296ab353cc320a548a5cf52d4e5a213955521acad254a9284d0d7a1115e9ab432a566bb05ea436dbf96da7862dfe72a7a98d50b753932d11fe64aa413658a848d242b5495095e8524994251ab716e2bac5a22e76d13da1c4552bb08754b2e11143d0d765396eb39fc041aa649335d6886a9215e96968d0c0ef2154ca35b953779c854976bd1ab21989390b354e86c92a54d96890983430b7152b5aeddc2f6ba1a353486fe6f166b4854d74b3b6d3e7a1a260a42a9921b6d3d4e3fd1119284c35392d298880a62a4992ab968ab9cb44272d12a7095daf58b5b0a19eea60b55ec14319bcada9268c7762a6aa5e3c2b73db6834672bd2c6860ded19ad4d7618a5a94f214d525558a93054d135839a241c9e1a37f1113050e4fa1d4d8621c7f98cb126cab1a2272c32ad536d1622c4c32f525a48aeaae98a72ff68852a1e434325a64864b04cd9886894b435dd4b9c95790cd566f71863551130c5de2284db6a60cd41d8a354c5ad8cd26536ab30da20b5536f7315261a19242484db55dbfd4ca4d8e6a3fc29a3b4db0e7f33 (by decide +kernel))
         (br 123
          (chk 9 5 3 2 6 18 0x14329347137a495a293377d94e465275aaacae89f6894eb32a6ae95ebb1439ba8e2433751ccd5e8712fec14a53d344334b5274fa27d7e4658296ac6063452118c24a6f5796abd21d765fc8d4d5271a249ce65a94e4ea7c6693abf12529cd14fac5661a29f0b6b35189aa529c8a3c05194455349d6abd0b55ec849aa329097eb355c142a64a06f9babd572a5a2038a85254c5829f7d89cb4503202908629633749d356084cb148d4d57e9f518a19bc9534637a5ca74948d1a36889b37afca95d82a7014fce4a94844a5255793f3555b5425a0a78f9da729f6889f2fe060a33dc9d192a44f89f66ad49391a5a952d124ea75989f4ed1d15246522938cd5ad4c4a666273077d8fb9b94f350a14facd56c925a1525a9478f1bc9bab82f533a491168aa4b518a8ca8721a389b9b8c1119a3aa6518b3abc0c525825aa2a888a19e6728caf48c93615650adaa931519c7a87210c9548a9464c92ff3952cd41524ee3e42304b6137be995574552551b453ec32ba6a98a9a9922029c9933d4c4bcc66a6a596128c68d4e8618a345731a2c5a6cc5294648c8d15a4c34b692adcd45fd3ea6aa73326b4b4ec6085b5dd3e5a96512568a333515a5aca56651d0eaeff (by decide +kernel))
          (br 127
           (chk 8 6 4 3 5 17 0x018a58cfcb318a4296ed126a1779ca9652e92bd14f52e3aae97a4165a1465dd3e7617aaedde7321272d124a9ca42a1952574a4a7292a9aa95193b414a1495773f8086aa3aa30a154b0c55e42bb05952f4990cfd354e666584bd344b34e62ac113f8a8a4af4a68a759a873f808972c44f6929caada25d949629012c49913db29aaa9132c59092154c535533f2a650a92bb32eb32ae17b715367f158c84f4bbc4c85194e66a49423556d12d44b69e6894e5a8b590acc0b35aa9ca79ac5bc854668890d3d773f9485489faa563214e4c9121549219aaac55e6a9faec325472999b349f8324c12d6ca58d3c5555d535925ecfe322973f9c93f52e52129b9b442a4cb62d3e7b03 (by decide +kernel))
           (br 131
            (chk 8 5 3 2 5 15 0x12105e90f014a56a9cb240af92a9f2948454e525993ed158890a0651d3c5196e57c9493b460213321243294e58acd054e87294d55e28e4d8da4fd5d210b157cd59a296a7cc498d0d394345792216250abd8a4fcd593090cb2d66292a122732112d81b241fd66d5809214e4d562b042ccc15797e2dc4696e31e6355abc55afdaabb04bc058208f4baaf0313d4b9629cb068e23d76c30c55597e469494352113d90a53356698261809f57c24c19aac44f96ac56497733 (by decide +kernel))
            (chk 9 4 2 4 6 21 0x027c315822f462b255f5b29c9e99b151094f890a7eff330c9356663153194a862ed6e4dc5e97627ccb62cf533608a1a329f2ee2a4148f062c44c99e86aaecaf99d4d9b4f10d60939829925e8a7cc5059e8d18aa532704f13e9b25c4bafcb7609050bf5594e73668c3013ea71147d3c39afd763fd1c5e99261a8e92899a7d5e29c7f484929192fd21998a953a7c64a2a4cd254553ea327a3fa322f6a94668e90b0d82454c914e43ac5214cc2a592a33559a21223e22bd2425196928d2160a2ac35dcfc3269296a7231eaf2fcb754d3b17f579481bdaa5b93e5396b639e819a5d97e57966bd2de4a9e8b768a932930493955536329288c96f25526522923eeaa28ca7ae8a7acc662ac92326689cdb64a153bfc9549949f62ec5db44b12db015646899b299eb54ab97a5b5195265254e7ac39f834521c1b54c306f1acbf28c97c1857ad47f24a68a12a36498701051c041fd52b12ff0653c566e4f529242d14245252d9498290a1257632b119a26d5e4f89b8c996d5276548334b18ca7ca49fd3665b24a4aaa404d14a67a8cb0c143394a4bbbf99a9e89ca529ed4e7efb18a2128c9967d589a20cdbf8a929d5e9b648464b71a26f57a6daa61cde8e52d3f4b49ea7e98b14485763f93d2853b27e024850924319a3b54464d14268f0516a608bd54a7666a5a05a9229f2bd4f198a93ba3b269f03 (by decide +kernel))
           )
          )
         )
        )
        (br 127
         (br 129
          (chk 9 4 3 2 5 21 0x022a4c9ef4b286a3a9e12f355d96f050a726452bdd82668c5062a3f434f8a15b986c182882a9661d1d5123453d4d54dee51d53a5ce53b1eea8c9446a5d7a14b61d44992924cb04a1495aa23ec1051d42a9e1ca1a5d82f71834b142c53366b1907b98ab54d69614b52a9c538a74cb1460cd43caf63331099609496a84769e6191d4cb065a5e92d18ad5296a9a9e9da8e4c98abd475422729da8ea786d2663e2e7534ed3951d765b98ac18288c9534752cc54f56b2114f49453a2437a6430d8e5dd260a29e92da54214654b144ecdea4acc37b049dc553f0c5a49494c846aa54e978c85ea9c995752d988a9a76a3c84a3a5b195aac496a9211aa11517ba964b8a3a866f25d4b54af44696e51b3632314598c3a364a9fb349914a3367eb4c145292ea189fd5d478c8c52cb1912b43a5ad4a4cb5632916e54c7b0b6b72c53628e294d52c4992de77215353f50c90a86a899b2908f469633d82b44334b12925889fdc6a26122a30cb3166cb7b98a21d632d4ec16387a4a9b258c9432769b12ac332c18b695ac1496a86a8bdc16d6e5a95a6392eb10a99f89fa96bca9cc35352da4a3e92a86a30b711a3da2d4e4c8a72d54692892a8d62cd94853ceca8d355d0df5316b5508ec54f754c54d4f51b9a9e252a9a9e3e4a54da1d2c52e761474d13e51d4d3b7b94d4ecb562a3f2d9882a54e53d43a5c5444aca12ac328d4f1f09722ca38c8a352e86f79cb244da9a9a8316a7d365a494c39a937191539aa77211193248b519625993626d87317b818a5aa96de7bc854d4c67a1922929b589a33b4762a116599eebd2dcc9136c50a924b5759ac4b7afec394898d354323335296a1963298f8a7b04b526a8c9a2d54a4a9a3eab91e4b90e5a919a7ac576bf (by decide +kernel))
          (br 81
           (chk 9 5 2 3 6 19 0x03244654f7303fbdca72c5256499b0f0f74c94f5854e972022957622deebf101669ef051ee588c9414972c59b2905ceba62d3c7bd0c8aa0255992464c9a6d2e62404116952a60292b24648c350e0260d245dc765a0f78c9834d475050c9306328ed754352e721ee53b0453a4ac9262b1314a78d59896292d267641d1f0cc9d9513254f9ca870f10192916bfa98ab4e4a198a21ec9314d580a734d16da7a1f112233b29eb592d43cfb234c950e9a0764dc3e774906b4fa1e88d4e6633455aa51d2344ceca8ea4a7d94ec914f25b334962a9894eb130e52c719a25d01639314e416f3966c044e59a5a992162c9315533d8788aa62c923b0120229d0164b1e960b739475492ed3d2a262b1e0a2ecb14948786693ec79cc040c94bce69b158c8bb2731127a21e724caa5f609ec4716a1c3c5d69afb9997518e5da5cc312f050c97e89929d9a6198f4b06b5b49d63bee533f04c98a50c3c26d32bf6a8a596a8ccfd492fd398283354e5ac3d190166a74bd3c99405258c94f4b49929f5d18b3d879194cd252dd7ed50b727c976099a6286298f4fa89ee14a4fb063f059d9394fc9ca7a5467f0f23e9eafcfb4ce22080dc69ea9aa33116d60a62a8d2c15351314b12d61f3d1014f499b4a933f4e43ed33338e898a7a29f3352d3dbba7688b155631f2d29e5f9334fdf653b1cb512d2fcb78394b9fb3653211ee262a788976969f65f9328c890855bdd86266c74fdf65384b956f74caa454ca58a445192ec83aad9a25ca14642ad524851929d314a58ec524a7d9299fa3259b35623dc7b4b51920a4ce1e4cb0d4b0f72ed8620b5147d4e99a5c8c9334149952afd8335 (by decide +kernel))
           (br 153
            (chk 8 4 2 3 5 15 0x115334993f42acd1458b163aecc317e669fa60b245e9aa2f602355356897e608950c125e6a44a02bd66848a25624c468a0211aec80ad53518e536929aaa6f716a60ac422d535496abf618a92ecc711164cac56e2280b3488b44b2aa29ea76b11a31d0a1962a988a7266cd5570f156608c10a5a6d24a6d4e029584a96254aec3072a53d4755c76420aba8c1e6a15a2b692c7015ac758aad8a61c86532d1112c4ab3453904298d524c9565f962354bf2c4ab68aee1e252d13241dd56b118d8e5dc62d3d3f054af4875d8695594e4f98e4229a5888d8aa7f11132a495626aab58a7f2116244b259a2fccd1cc5d98c4caa65249709fa9cc6a95ec8582fb (by decide +kernel))
            (br 125
             (chk 8 4 4 2 5 18 0x0b12de182bd2b90e2929892abd2dc8731d4cab1a24aa42829314b49504b9e57a4293a4aa5b2127305608baa224bcfc5ecd44acb562c3023351a9c867e8ea9a18e66d4cc39aa5ac518614954582730b52a4c149562c3958a909f9a29139b366a1874d968c39cd1c2a7515898aa694f05ec86b668a7e9ca9b535d88b2ecc522215262d4e42649cd9b3d19a3072b31ccd4b68e06099a97a3d253d19b354b58b430854b56251e86475a29e8c331d4b183344bda3a9b43a484e69ac33367f1518616d56e0c631072b56254a72968bda589f92ebd29e42c332d8f29 (by decide +kernel))
             (br 85
              (chk 8 4 2 2 5 16 0x04a94d6898a7b26a1533551d3966da23456a8d0f74b94e9f09f4aca94b52eb1064ce69288a5296c548794da5a323467a09ea0abda7d24d152e72454fd948a3d265a4e49951d292148b12d4668e98a72771fb3d446422ec90b1c82c7d392a5474652d17e63d2e6a232c74b4b53245d9214f50f62aa4464972a4854b58eb195b0c7e8b10995f92e43bdcfd5497a272c76888b4d5252744864a46c045b93ad116e4061e285358c992a711924b353451a54ac59a3f5194048299ad1264a95aacc7ea024e96266a72324d14c5114e58e60d4b1194b562a5b1c1ecb14e5a2455655364acda4882ca5115b48ca0abbd1e5610756d623458acd3f66b43 (by decide +kernel))
              (br 101
               (chk 8 4 2 3 5 17 0x008966a96a9264c70b663ac4315eec3173908b34e90a41cb34849f6698e4ed2d50cc31369c92b8c8b12949f9a9865ce866f60c14224a1a65294e42a7019c9019da2a94a622ca5493234da53190c6454ce74b5e94b5b8a9bdcc524296a56c1265861872b4ec232989cc9b379775331d62b519a1ee16aa798cc588d0d211aab3548bd484c78092b23ab34d5822766f1ccb5588224a726d5258966f72d49ab05870f07f7b94e3796260847bdc5767298a4ac15e8f75a87e98a94962b50fec1059a16629486329c87acd525351d60bde56c9 (by decide +kernel))
               (br 93
                (chk 9 5 2 3 6 20 0x05347f1fb531fa62b0c314c74d4c1a98306429ca93531a24e53560b0e9654c8b1874d2944d53b90a72c114ac737c144c54220a5a8c75329694b0e4230e6a63cb46091a4c90e7b8c72f54f378a922a608b54fd354c525a9af42357a54b54a9ac4e64152112b4e5315ea6a9f9353f642224d51ecb163d2d87190bd46890dbd6a2540995a91a6344a4a2d54abd136c78087baa29ea4a8091ebd2dd424854f4650109e98c6f5e9aa8913d4848d2d6b64d92aa55493d31339121b4a733f4d5a22f49b2769ca5a8ea85353349ca6b0529e1bd3553bdd82545194d56255d4f29f112729e853a7d4c306a60c14651757c5cd429d344c6eea89832b222a9a6aa6a0a284a9a6ad12c4b5125254fe538e62faa67b3f61c3c26b3d3dda21ee88d458258a0226b214e49fa56c1828993156a20a4a932c12c4c7969351825396280af4c78ca5c48535544525361a66a4d532569fb0f08d539530dea12464a54c8d80c657a152345119ea030f1214b91b19149484d1a8932132b5a9d258cc15aa415192a4991a24864a9a93229325266330f21e4ca329758acc5682550ec111990a1ea7a65660911bd0f21d3646892b0632b35894abf (by decide +kernel))
                (br 97
                 (chk 9 4 3 2 5 18 0x0b1157548a6cc5394a58e18e7bca5fa454a189964cc44a9ee58ca4544993f57a62c8490aa7015aa6b4b08a9ee80b1cb1648b11014569a58b1d8230451d4b4cc76420c1b8c866a046b1d93494d6532d29231d4e2baa9a964eb1c31d932d49531054b1d932912d5092f357b8c10c15ead45e90ac75891f3dc2cb394953f5e850a9dab471577b9538f98b3590c64354c5809624856a0c9a8cb48ca0294ce44ecfd3563854ea253602a1ce446539a19518fcd49acad3f13950e029acb5830516a96a72a493a90853b24a926cd116ba7a629ea5aa18a1cc52d4e53da6d24a4982a684451650aa519306ae2928ca2e973511da7a72a4ac7212fe17ca753d2d465662cd4d30687537b9531050c15460a9d2d4a94f6a6a5a9b390f7a4a97314b521808bdaa6f712eb562c3c5888b4c94b688d1948a9a6abd25ac50e62b73117b194d5214b5161fb4b4b536f701d5a2a697a8b1169b7bc3d524c47ea3262c856abf (by decide +kernel))
                 (chk 9 5 3 3 5 18 0x0252cd4e49cb04a6a6a948cd4a499304fd2e6f764cb429d92494a730f2b1fb534fd351624890ec712937a2d9a4c8529ec9f1325297aa18b6a7dcdee316d524abd2eab10de9990c6427e9da5a9adccc395b3f9bc37a2c7bce58227d93129539292d82da45ef731bd9a27696dcc6f2e637a762356319233294d53963c1411953b34225294b53d809194e53d53c14095a7eba5b21ee694bdd92273053dd155e88b27417d0ef74cad4474794e5196084fd83013348d3f53d08ba49a2f723aa76488fa7a9c94f052a4242634054f194b5aa242539fac10a964bdc7bad5321833b23442b44a92652d58a5c689254a4d12a6024649712e9aac4276b72a5194592f0129315608a511a4652954ac44965a94c058e18f53455297e96a234a4a424966aa9a631909964cb5eebf14d1ed3b4d59a14f1148562484cd2d4494b516e54a2cc7a9925a6d6c6497a17a4a952649b582a6a92589fc0b5a8c85494f4cd116872c6764e5254f6a6a6a9e02234a4a72256b51129922ca74e69a0c15393268ce4a4cb6a64c5394f63ac908ba989aa3a1fea6c131af4a98c14b4cd3dac5ef0f (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
         (br 157
          (chk 9 4 3 3 6 19 0x05192d4fb04ab31c24ad19493e809016495328cc99c9531773960853f1f294e451a7d8f052526689fb054931cd18286099ab35fa5ad525b3312d808609626a94ab31626aaec2eed24caac2c5124cade42176c10a7abb435e8b729567019c826497ae96b4329c13d2254ed55498ea31532c68654d6a9f9492ec892c4a4a3e9eb44b4a7f2151adca68b5262cd4858a262d1264b515268a924c98c4c5a29094d7650c8b344992d6022bab493290d0d625354eab0ae5396ecb15d16a609531f334ab24258e3eb7538a9304ab1569ead4cd8084f54f492656223460b54a92c4b55dace221436a95ca1a9ebb0bb889a33d324a72cc5260a90a7a2866aaeea6524a71a25498258aec68cf54659ade3a0dec9044a34b1304974d8cd4f4c70a754b55465fcbf91fa794c2bb2d571199c3c05aa0b43878de4baecc61524bb5422d5d88a1ac911692992c751887a5a80d353141c88a0220299494c722c80afdaa1170d31d92a35586a9314845a53d1a31554593119b8b54f53725a9ec052511f4b94b21524b7a4b3982a8c9b4f814f5594ccb26e230f27e66f724a5b92e0aebf1aa80cb461c2deaae2e7f4b2fd92b78e8b7a7c53c9c92a92a893f3f28e27ca32ccbfb7aaf4328e59a7a51dfc3153e29d19519194f5674f27ea1a8e5db460a4854d5266f03 (by decide +kernel))
          (br 136
           (br 91
            (chk 7 5 2 2 6 14 0x01862ec589766698e7a18d3994d4c255165d99a4f487252b1336a60b1609527f1636f27cbf61d1c09593ec1619fe8f370c5a7a8caf18227ac15898a8094f4fd762436d18b492cc30501bb9561f63998654cad09a68a929f494aeb647d5b07366952a7405673d1fa538bd544a790a033f2b21f75b2a34915bc4a7ea79e8d12f4cd6296609943af4a1234c32cccd524ab80ce6a70f (by decide +kernel))
            (br 135
             (chk 9 5 2 4 7 16 0x04ccf7053cd45ecce3e9c91f424fb26653b1e9ea185ecf4b12a4cd95d341555dd0d5116a66b14f729e720d5549765794abd99a575b0952c63e80a722a4b14d4997b94eb32daab863ce55107bdfd36a6ccd57026d17335e98e53cde9255c84cde6a09cd3e3e99d644c56a54982b131656256b110e4496a26a85589531f007e56a29aaec5ab167e50d394ac95ccc424a4a72b55e8b6cf44f58a8929d524e4a9404a72f58f4d0bb29c58977939e8a1952871fca77b8bd534a9808c9cf4649323fcd63e29f2b3dca322e66c10c2d25432734f7b817b4d4acf458d854acd63e2a54eb305fe7abb1764f532bac7d2a4f54f5397f99cfea6544574649b2a421a3254ad45bd7a5997b1fd529085eaa5215a8bd5358eb12d653d4d638a6aa3574e66a166c12d4a322ca94cca7ce6a64d44acf642f70997e96a9084acf4b5a9a723042f4bafd27b35998959f84ca569e27aa790d33a896d54552bb14d0c1bf953532ce7254e6698a6f010fd4c97a2aef714b5325d3f4acb15493d4ad6a90b16eec3 (by decide +kernel))
             (chk 9 5 3 2 6 16 0x0b554c8b26c54cb39a84895ea798f532ce729096aab286a997ea4a9e5aa7a608c79cb0c4b82bc9f2cea7394d4b511652ccc2a6ba9c9965396b3155814d2e55aaf7f2862d6a71f2a698d3c99a6a98afd871917e9ea9e2de16a8b4da7cbfa4a6a0319164fa5c5249f5e98f4d2fe66ab1512d52145450a425b4f9512d69e22a8b2d57ec3a3cdc45a6a4f4f72fc45516c10d14597ab5045dfdeec7256b118ecba183dd7a630c68b32cbf99845af45eabcc72d4c128e51d8e578545474ab0536b1182638e6a71225a8a5a394ef7a992118a4c5397b852ccc636387b669774f29c4542f61253ad42f4634ceb282b1ca9a66f74f82a5123ba2c998b122ca653a0a970bebb47899c54735fd1d56518152734fd4c6089f169a8a6b6bad8436ee4faa43f67ac154d4e4545727d8e1a22facac756c5dd46c11822fc85155d85ab14bb13ea73fcfc5bdfa28c8caa64a8e28f48576639ee2a4a5304ff4f2a24c942545151772b18e7ea2a5aca52a31ca92a260a7f2b4d56210a58b04c894ea19e8549151fe729f53dee2c452aa5155fd1c3145a61a9a94690bdc28e8adfdeec71ee18d8e90a9d3e18eb129c25d62c14796f2a443ab258a9b513fcdd86fb (by decide +kernel))
            )
           )
           (br 148
            (chk 8 6 3 2 5 17 0x02ccfd20e28d4b7ed4d2b2020d122516a7d0d2b17f5383a3216231b1cf724e39afdf65192d59b5414abd486a6848a7853cc65aaf4a8a424c922d1a9c1d9a15e8fc1d8e14f23c4e43c1d462d48fb1c4a94e19b475fbdd67050bf4b5aa17f47829462d4a90b5b7a549f8fea3091335491b4953f52d2a5928cb541425aaee7e4fd6627e8fad4bb2be8f051056695258916356a65aafe060425774f6ad4c1764eb55053f95e5fc0ca7a8d217dadc818a4aa6fb41ca3486de151639fa9ea4251bed4ba78c940d7e2c48198e7eb25217b98b9f863bf4315fb03425551a252cc9344a39f9ee1bc7fa7bec40ce22a54247c4a8f7a7c1da32d27e28d4b4fe07192065594215bbbc1d532120227f033dd4684afdaa4fc58a728fa42b50a8ad5214e57a649a2f70a7a3f519685390efb9fa6a16a9ab2672c70b528cc79fc260ac3 (by decide +kernel))
            (br 154
             (chk 8 5 3 2 7 13 0x029d3f2fc9bd1c608f764a2c54d7a5895e4ebec31d215899284b2c16264d1e4a53883c85a22c612b31ee8f962a3151284a7586a66283ee8f398c84658ab190863d1d0f2ce124f51f0bb3ed0931e9290d1da2ab031e5b216893a8ca7207f9cbdd920c59faee1206fa992e27c7f9cbdd3714e81cf424aa71f0998fc6582c3206969f6166c94f4bf2c44cc868e54cc7266fd137509f7210f74cc7bd4e1e25e5ac115b1fb4790afc548f74e582969fac961887d753316f43dee63976a3a6ec3186187514cd47638894cdfad1061a1a87ce5ee7eb25571d (by decide +kernel))
             (br 130
              (chk 9 5 3 3 6 18 0x00b5486a6f70c956933092249d3044867ea7053b053931e8e9b13d539218f97e1519b92a3354ec11f73f18242a425aa968e2126696a9094a60b140f34d29592f745c0c107a3c85624e59227afb84a02cb0552d85bcd9214e42468e9096acd8387b18cd154deeb31016488cb05010617b98ac95f962a31217b83448b879eeb518abb08698ec99ca02849a34d0b59c97642a943267280c9c80a4e484cd18ac73194968c1ea60d106d6b470a49932da3a730717a629a241d9a57c3c8394abba18d11922ed4ac50a568d0c9ca7b071514648f27e7293a7af75189292245939a489b63c0480a8ed12b683a8e7bc850909cd4d3e5fc6566ab086ded0f5189ea333f1519faec3789fc25471f81884c7d0740566157433045dbec5a8f66694a90a121160dcdd822bccb1ed6225afb2bd764dd4e2bca72ee3e52cbb47e7f0319a9c84a94ec11fe06b3a3adc14da9a8cb327dee50d512dd762ed8a15987c944f52d5749760b4468d24a4cdc9bb1e0243c54d82a193af715150e1e7ba0ebb1515ab1443d07a9a9ea485ed4e866296f019c93f27e9ba03511ee9fd0c8794356ca5c7cb4d3e5a9587da3e5f96b599f85e957019cd4c7b87ba9507a9a7e5ab14275829c9325a98ab79094d4fc9baa72150c29c53add4360cf417aa4d667a2933da8a72a18a6c3c87c7d6ebb2b643d76c58489bbdcbb47c7dcfe32c3 (by decide +kernel))
              (chk 9 5 3 3 5 17 0x009b5fd4c9095326cbf2c5932d20e7b94e4d8609a25a8d1a6ce68e58a42fb10318257d4c974ccfd64a42cb103a39eeb3103648c94cd7ea302c532a5d1c4c6b213297a3c1c5358af79688a9629ed3c9e94f5309fa3adea1a9f3914fa58a39fe7a2928f2656251b44142c54f93653c85f69f88a962c148452602868c59089fb5bde6e07ed56a73151c4ccb533132262fd54a2a99b44aa903a7962ab84ccb5ee4f68e99a7f21242b6cdd7e27ebb263332667bb045d820f49909439cb067a12154cf52d7ba6753878fb225515aca1a06a8ac43eea2a7206a5a6f0128ea5a7ec518a9c8c7a8bdc3def6a8951a9c3c2a75780a6695bf4818c57b9fa2074b1036292ebf4de029964b0c7ea6212d53e8f074de42808d19c868a2a80aa47ba7c80a3ca48c526d37908f725b474cdfabf6192741ca7080d4d7a2c58e15362cc61a95bdc4de0295bf5922d4c70a4cc6a2d113950c7b97653b56420b59cb149ca9cb16495199d4e1eab12d41d8629614e2dc051551880a932d58c0d9250d032a61629f2be06c922a5d93158b0c21b4fb5a8c4f69f217d821b399e962c350d213f66e101aad4d47304b52f4fb1325e8aacc67eaba4eb5c0d155f8a996690bf556182908a8ce4c52c5935318a050a54a790cf6a6c32ce1eb7 (by decide +kernel))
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
    (br 145
     (br 123
      (br 85
       (chk 9 5 2 3 5 20 0x0ad98c4e519429aa8490992a8c9d2726aa0e56ca14948f84b3464854e529c9397db2427d92c34260e7f8b192898b250f4e44c61f09285aaa90532d5053fe32848a92ee6a2ed291e449d09318f29f0af27d22bf43d390cd368fb4896a57cbb87d4c2c5392994e3ec5a9528ea7293d1cc65750f49d39424ee49c84aa53d57428ce435aeea624421aa42c5528ca4eb516d3e8f8889d097668f24493ab11334960215e6313793a02a091b5327d2521e92cd6129113566a8430c8f4950f8888f2350f22612a96a9150d7095684fa7a9492e37a4a9acccfb087d4e2280a823790f61a4b390c66693a26aaf2760254858cd5119286a98d770913e9493d5054ba9a4eb583af42db07445527f858abd0f2fc5d96a4d8b55053327ce30714248ab57a1b529505394244e8c6579472726c4b92a15e6326c7148942bd10a4c9464e831c9d2205fa8e4e799d9429f1868892d244bd8493d25d3b87aa5ab21192489425ea420a74a9f64fb246695226acd314cf276629cc242f61f4110f6299e9cc85aa2824a56a96b242c5414a92d27c956499f0918a54c860e14951d7a6aa961aabd878d567c243353e7f99f1908f5e9aa5aa1e465fea992cac1294256250c959a5a8ad24e4693692a124652733d295ad25218889493549e12cd12e94ad52183939425112d4ff548a58e7074e532b3 (by decide +kernel))
       (br 89
        (chk 9 6 3 3 6 16 0x0122631fd828791a669ec1ee6a6696a6094933e4e304ad4e6334b2126698229e32306872b0c935aa41ecc1578da488fe548a987860d9e970b09394ec93d99ea313e4944fb060a50d5342cd16194a404d14240e65dc150b3d93e3fb044960a2fd2f85a648290542c3fa1661a85822424d4050983d4d7a2f4b52164db44859475367a746498642c19ca739aee2209167b45112a4c929a274bb5ec244449d24e4da17095ead52d0cf5da57214c8bd152c90bb398a120a3ca16b1669532507f4091164ad48597ac34855a19b1f42b937875da4ecf32547291412f6725aa5a324cd094ac59b25484b556901494774d45347b5053654e177f1368ca1621d77574fc42d92a960921494d112154d6c304cd8c96a1cd21ad9ec04d3ea9ac1278c139a6c8a92e13164d6ce696c2c4d96e5e344c121e7b1396897a6689760c2c4c9a292cac43d15465861fc9bad89294e565ba1946ff (by decide +kernel))
        (br 81
         (chk 9 5 2 2 5 18 0x03bb0c5383067e9b61942d500991b3f27282d4d876784aa349961c6291a1114258a46a5b435f9edaa05251a4ac25aabf4bcaf094ad592877d882a128a929274d5908d64bccf21e5090943d1abba989c42a12949024d9dd86d1060c14814a58615e2fded3f4ecfb1fc4b5394a44dc9541688aba6e024054290982c36a8a493941ebe7f2bcbf02d6527faf97f3b6489498793b4492a6ad5094c9539af95783846b5587324d73b67c0c1fc8f17df62fc445aa770d5818ee9b21c13309445aafb21e98a22908eebb053a2b610adb69dd2d7dca586a92729a96a60a4216a5f1d58a484d52047554a2a26e7d4b49d0c106521e22a99bb0c5a8d14d44450354a8658a6a5f9bb240ab4d26491234a90891f4c626a991a34d5049a4ad9c750f660c96124e42fb460a27aaeb447588b55f657d074dc648206bec99b93a44460c0d354b5aafb9da7c26582132774a55224b19485391628704ce62490935728525266636085fd25ab7b81826b65528a4c85aac1324aba4a41ac5419d84db04a1504b50a75249560c0c21d826aa5246aa4b15d9574fa86ff (by decide +kernel))
         (br 93
          (br 127
           (chk 7 4 2 3 4 14 0x02425aa9cb4a7e9096a9b21c8304b69298dec8ad6cdaa0aa66ac82b55419096b7f0d530d03379250e292a92d11842158631a5a8aa34b5338b15051942c4949582b0492ab4b54386894a2556248552d541d5c4acb54852a216468974eb54b52c5a27b23a59e164d96a1a29c936c1405aa08d3364ad158a32354b554905234929a246ce53d24b29465012d57a8f (by decide +kernel))
           (chk 9 4 4 3 6 17 0x0b1162618db032648590b4c8f6d1294244389ed8223e3db0e0e3baf4475865eaa4216830abaa4958eb0c47d0f53af43450f42506cf60d4c19a849ccb52750b5e89cc2d05688275a29904392eb568ac52130ca5067c84910faf60e284cd2d55a548668b66199ed10d6508f6bd0fb2857a4dc845a91a6695e23291f64b91a20a5b25c9693a9c92e6d25a7d84ccb5094e55e4da448589184a0e8d12e9ca1248a9da2169b6dfc15d069592e7b0969365748c1c34541a9d5e0612f014a460932ab8f2a09a33912f1128266a228d051a18f65392f0908d5792e1c49b37a457a1e488a341ed224cb4431a5427298a82494e84ea8298cb56246a0c9706f95906a78782457e5293a67e8c9702bc7187b4541287099a90362a0c68a129b07ba4a7a9589d2f6862861f4b8994f503419574055f4d9bc4ba065e95a5292a4fd5f15d36c30d149c9b8292287a9e4222284a342869dcd442687534453f4194f0f143ad98653c8552d506f6892a21c6f43c54b0616043a9dfd0f4fc6b21e42e532b1823154388860cfd39bfa1e83a1c6f5e92b40c4b10688a341ea4e4a84cda4914b8915f85893ad1255063444e9b51a106d1107878792b539ec81855c66d12c5312a47740483879bdaa084c95a28d46493a4a20f6d495015e86896b2742c60a4a5ac648ca34db0302857b258a99a496721c6124a5394c448c25aa10d09a9cac859420de3890d7a688849cd1a232435a9dc509062c539688717d86d4c92708641c2d535a8a12c51546a559e8f (by decide +kernel))
          )
          (br 97
           (chk 9 6 4 2 5 21 0x09c90913f84a5d2157d4e4bcfb4fa5ad120221e3dcbd2517a6aa7d034054e528879ed5b42c9f3ed210db2d68a6453a5a90a0680a843d92e485397d939858a14dc1c6890b26e0eb12b441497538c91ed070ff4b52a7e4844bcd45719c346b27f8bd6a8a4bfcd5425079a93c5289ac05254cd31485414fd497f9dc64cceab89783a7e8f8a5ce5214c5497fc0c978a11e5036aa2a2b9022847f7fa0e9f4d8909214b8a0a7cfefb03549f3f1dc6a8ae909029f454ff43cb69b22a4e54950412a92cfd494d9457b4ba187da044b83da744cbfc811dd367daf44da669f8c8d121cff17a53d9c13a99b45359b9437fa7c1329b5099e4f90e4bc0e16c109e5397a3b8bf1324057a889826d4f90e4d4673f9079083551527a06a72fe9613f372fa508bf4cbfc3fe7ead444338ea243671d61288a0627e4950b5425dab072424ca9b0f4d89aaf4d12f687b54136774e49f688a18cbfc1ccf29a9a337060a7eaf03858b3c24b3d7456c552d139609a25fa2250e7f69143848d5455119fa067f05ea760e97a6e18f39cde23217daa45e9034fcbd7d8f60bd3ed2554cfd030bd7da1681a066e22b3f04660b3f266c2a9af50707b60a0f0317a8088360a7d3a2149f494834c5015047b1414f537217fad442d011f709485aa589033ed0b8395a0d51fefe6750d0715a23e99c25ab4b109454fe2fe4296bec266bd56aae6aa0f0b5491148485c1c81b256b29 (by decide +kernel))
           (br 77
            (chk 9 5 3 2 5 19 0x029283af418c734543367e88a2a715e85ac4509454cf68a3c3461257642182d11a28f4bc4f921c9a7f436784ce4b0914784a930511d6793e33d9a5a95e3384fe86b1d251f110a3c26bb2f5ecdc5781ed5f112b5075eca44cc9e11f374faa4162bd849a29c884a7c52b4416ed24ac576126f284e6424894752ebd6080512d8f6b184af59a4253323a475822457a96a7d52d5099b44952f57e182589aa46b44bd7f8d18785e9625341d9e054b54ff275a2c50a59ee124e952bd1a2b53b82ae7358f1e94b54bd17a4e5576acbc94a6e0b69d1e485244af6892acf43c56e725aa5aff958731826d1c42865fb06d22b511292cf0e647af6ae34439af62a284cd11ebd2a6720ea8f2ae0e32547b466737039a85336096aff4fc2c52d093448493a50ca64a2cb093067215a4091ecd2fc4f8deb52752d092c649947a6ec1588af2fc4787b11f699b90ec103996a7d3d90e3397ebd858b12648aa32bd077a6a96536622643bac68226f3b90a92c10a5a84d12357b397f85fa16af9bc37bfc4e5fe66dfc6083c98ac1406d224ac1404688f2a085693e7e4fc2457ca52d33522424a1404973ecfe7b26a9ba8248ac214960ac4ad274af92860934a19c86f94892982969c5396888d2bd1d80a3c14339425415258215a58c245fca54166d5c23cde7d9424b5a2a90ff3d83ad258b4e6fe0de4f953374aeaf216a85895a5498a2448d51d7b092be51d4984933010bd27d3584d042be6f84b04a4a569aa7aa0c860f03 (by decide +kernel))
            (chk 7 4 2 2 6 15 0x018a9ab450310738858a6418b4d4f48d8893ad15a943274aca32a1a9427642b160a7c689113052d82827ca1c866ec141d036785ac1e5247abc4fa52a9216a710e8186d11e9dad45b1fcc14f89cc1d3723d5e0f6a1c1c8f2a4a794b242c40f29d236128ea0696aa53e13f84a2294aa54ed5 (by decide +kernel))
           )
          )
         )
        )
       )
      )
      (br 135
       (br 134
        (chk 8 5 3 2 6 15 0x0183539ac24306f3310a4b2d520c1a0ababb425aa156cb0a36898284b565a4c579324bed250967d6c2c642a0949292f933cc916e5ed0583152122dcc54268218a4dd05831f07ca9ebb2d6822eab48bba4ab74f25b412832130e7a23aafa62adad4c91499a976adc24d1678c11a261d65092ae56e5b418f830d7662b04605699a9365ed2453e6a26a55b3e9309053d570952e6ad10ab2a692619964da973118a156af2ee12969354e8c55ad0667071461276696a2d656a72ba9895da0b2e7a618adc24b530c84aca9eb2d9e4854132cc333e2a2823796a9b06295e54962f930cc933ececb99cbca08cb186cf4cc6a9055b986bb17e6ab1582b49522acc114b8bb2c32d7a152ab30c6f32daabb16a2c4715d8589464bb2cbb60b3d1f8485756a5fade2b4d (by decide +kernel))
        (br 127
         (chk 9 5 3 3 5 19 0x052d92264b32dda3390ab50e2a2ae169987f14159d6ca1aac9a93d968a1aacb3a0c2ca74cdf20f69f87f2a47329c9d4fd6e2dd46b322e5494e5064aab2ce0b741599461f4a77c853dd49d28e2ecb808a9193710ab6494665c943e61621653be602add05339c93f04cac45fa753392aada2cd135216cd5993927292a74cb5ea5a54896a6496b5498abaada66a09335e85b9563c91aa72659b397c8b14e4bd2a4ab1529904e9524b9e672d5272a0a2ab768aec22a7b9f8ab2ccc0b2d2213d5ba9d0b56cc54ce822c44f46294e859629edd6ba7910baeabea7aae99cb6622729b2ec5dcfd4119254a6208564d749d4fe87178089d2ec4e576b1a62b768ad492858d266698898af40de4fa1be54d10a54a97531254e6a6a5939abc0c58a9a97cae1650c9ca6245e0214367d2e2a9792f4c6669b1315a52db39254d541588b49f2968769ba196797c2d2b12f1fcb1309ed8656c5f97a9b0c654a827f14aa0a1c136549bd7a49541588794149561a3c82adc30a9a54d4f95ab67b5d94d0829bcb75b0b62c49585a3c52cb1415369a94b17a82ce49cd3535504b618b054bd3531a9c589ec1f2a0d9f2a588bd2a463b49fc3e535809dc2732b45d369ab3c588fe6789b4d60a3daed960a15b8de538bca91256693626c5b3e67254a6a7f14e9725a54936bb097539365d8ff150ab9e4fe53d574e54d25e06a992d4c5414e5770b598a7292f92a461ce52514e5da6a4b5354e5f214a1d22e539329cced524ac044951581b3c2738b819773351b0412d4fcb75d9874f80a921769da8ccf282cb8a83459e62952aecc4a7d06b619618665952bd3e582518ab669aa32ec19ac047c861af692a0c540a9afa96adadd7a688b756dab3d9c95b282cb30e5f21 (by decide +kernel))
         (br 106
          (br 144
           (chk 8 5 2 3 5 17 0x02ac9c9314e57a96893a3aaed0cb74b6a6bb2a6c126a2de56989171554b686ac8a1b44971fd2d4ca72bb22e4cb0497c26b6cf0fe4b98657922659561569129cb1091128da9926b095d85bafabb05e696c12ecaba196e9c98b550c332cbb2aeab354e94340c54e72a1a62bb4eeba2dc53ced2f12e554bb4e9564892b432ab3f2853966c041fccf3356626a4bb34cf65956618f929e4c54f5055da1c9c5e55d4ccd44b532d130d7632cab30d8a27495122bb2ad6e16e852854e49cc50c52dd7655ab6d11272dd7660a9c5b8955db0e733d143a98cb2ccc32ac4462e3c8994755613a969234337aba61aec65a9e7aa9 (by decide +kernel))
           (br 84
            (chk 8 4 2 2 5 16 0x00c6c1041a5c85a628b9fd82c332c345334955d9c8c19893a4b51abb25a9c9f2ab13f8f868c2d2b6195e659315d8bb55c24305669998a1a32d495766592d4748f55861a16c17c8ab27296aee12791396285398a5b608c114e92987394c5762ecb784896b449142556a306f0b637c7d664cd9629a92ace1613a47cc4a155b343324190b2d5d88baccbb608832bc6312d41ababb216b325ca308f2892a599122552eab84ac485860a26b227e99aed4642cc59785598699aed5d9e8d1304bd4f5622cc58c5d0b2ad9b11 (by decide +kernel))
            (br 96
             (chk 8 5 3 3 5 15 0x00679d9633e53549d2f4e67aa70b14a9121ed3a53c7c5b87cade969a844a9c1be7a9d4947ca54f67f256970a73d9394bd314d69620c9cc954f8187b20c95578793f92f0b2222f52d4d6121e67210568a0c717c90915e2b9a2830ea3d9e4419f52a0fe831e43fa54504f93d8631f4f237abc3d88337acd3222e929053e5065f92b7d4e85cc7f0345cf952834495479ec1db3c4057a689f2599bd2e1ec98a0c17a8f378c610c6320d3f5bc149553aec2ec7b4a89723e862ec5da023da7a67cd4fe17b351327ca6a1457a1dd9c7ca6ab3534ab8a52ed1f030a54794e5dcae1611f9faa74b2ec2ecf7030ce5dcac9ec5d6ec3176099275761d688a5c054181841d2d2d4cdf22ee2e1775345c8ba7299be6b61fcc520ab71a2406068b8b7315f34b20a1ec7d688ee18cb759d6eaa3e498a6b1726a9396e2de2eb32029ec0e76a3 (by decide +kernel))
             (chk 9 4 2 3 6 18 0x017a80a8208b9c4f24ad750525d3a2f517255622c442e158a2749167aac7c93a5892a99b2c8fa166789d68acca1a6a0952fa757a146274b7616ba54d8701202aed05f2988f920a918884fedb4b0afc4cf4444f246aa6850be0de3ba34a5b151d11b253c92a9d6885ea0ea5df54323e234bf3196d2575d4a8276da952c55d5e94359d04122ad275317c9051e5415655d5e90b404cf262995998d286ccdb451d555d68ce4556024aa82a7a662b55da19469ccd420d5b50d3a0f55d54d7a4ca569f89d2c43da6567250b1265665d4559548d272839e57b4d84898a550b1c535244255590cefa15ba196e19cf6820a38f98c9545d2299be48594312b5b4e4a34cece28c99cd50b2deb22a67cda5314fd594ee0a2649556ccf153ca955acce5259eb442570b59ab68ba662870926a9396f4168ac65abb099aedf21eca306328e02cb324a089e91a9527661a8e0215e3dcf4b728da2bb9cc0c255764194655a824d4a1a72ae93953cc4812be5d95e53851cc45dd056e1349d29c5d94e9155c7c14ecb3793150557331555955d53d3398c2df245ca31d48b9469d0de8b8bb13ba0acd0345d3a3e417d7665a16bd2554e4fd2e20c9551a242f57622ef94e5464b94e9113d13a7d29df28baae020a19ee4aa0a2e85acc8baad4203da627f25ca78087f8f87985acc25c9923c7ca454eab6484d525505664acbb32c7b42c4baac8f5ec24aca7e0feb32062e2849128e07010418ca44902b31564e90b41af6122cd924ccc5624e45889ca7b975391e679772b0fa85884a548d23c9153976f90b15dcfc1965d957414c60299857adcbb4cd3f9ec5e22cd (by decide +kernel))
            )
           )
          )
          (br 169
           (br 133
            (chk 8 4 2 3 5 16 0x019a5a92d3348720a5d95e559528f5899e9cb444788f334a928af42d55614eb526d1e5999ac9084a4a9cb35022c53a12a54ad54b2fc0fe5a84a72a6a4acd558a921281275662aabd25ad10a2575a296a542349126556cd13ab15dadc5997a0aba0b34668af5ece5f2282cd2ac8f2d592192a154ab45e8a921c3467a4a879425126287b5889557aac39acd6a1fcaf1e49caccb189ea7299932f92f4f227b63163094e5a210a752c55eab6695915ab12fc10ecd7c97a2f6ea07dc2b34912655e344bd848af42552ab5dc444154a28292ce4f94450934533408b12dcbd40c6f4785e9ecb70a14a8de2556256a0a2dc515ea3d762ec9ea9a9ca0566c1 (by decide +kernel))
            (chk 9 5 3 2 6 18 0x020e9d599870119229b359e96ea709d5bc7c3a952809053e4a94e81fca32767ac16189a8bd344c59cbe4c94941825ea3ca39c860a728fa6860a3e22978f9182812760ec3998a0be488b34a9187091f25490584a763e47c3795aafb34d11173fb0d9e9b23e1fc6f2dd9a60864ad4cd212b1304f61056697a609ecb719acf4ed6cad85a99a7b2a54e334a72d5090b77ca763e3359e2db1f484cf14a929212a54e679094b5418fb05872b152aea5a1cd394452727a9c96e88b346899a9ca12a32baa9808d1083e3df288b342160e3356eaf19a5055d68a5a5483b1dcaf9ca8d8a1dcaf0af66be4152652f54162a03391072b72757d62212b53358b11088af5624ec9666404a9282cd1416695257a0e92a9b09152344a94054156454c256a29a99946a0ac59a62c463e2cd2105bb35670913d83a4a9aa730120e9296e625254e56ad1678b72b449e225696e6704c8f69b31527888ada7a92a735d5b91e47c8fbe53356b345b96a9d53aac2a5a22bc85286939ed57889394851114356e729292567c25461438f94311fa1c258af911fa18f6bd56890b44f9334a90d17ccb450e3f094056e19ed142430e12ad292a0b042adf210e2fb44c161858b44345372124a59c259ea30a4b04ad7c8d12f51a3064e7b0611b4cd7c9825892a243431019c98290d25255e952b74e90550d5d14196abaf92ea26ca92f6bb11055b44a77c9820f2d13058623ac317b11bace42725489d669544459a60ac4ab7c8f918284a5ad12d460a55863052750535275430c34a945095e9254f5494d460cb4d5ce52782c04186f99ca9e928c366d4f88ccd1ebb (by decide +kernel))
           )
           (chk 9 6 3 3 5 16 0x02f44e8a0add2292c5d3526444932968626bab545499928505593c96b2d292cd83b4412a992c59a22442cc329cf213d3cb3692b15e89525c5da3ca32dc17a792668226679a4a7acd026e83692d4a33cc55a3110bb92a0e4d5172660230c58af53d3345e98a264c553d3345d9b6327aa4a665753d265768babe22a90af889152921374155ca2428479e5639ec4447d014553d15b753cd0c4c9492655a519a29d1a215e6399c1d9a16e9914112a993468683a66cd9693126699262aec44bb54be492a22a68a4ac49d196ad96d554a988aaec57c90720aaea67112b40a30ba4c954d17682cd57a14e9a99ea4a02cd5993315b5ea9f4d8b816282d256a5493a51c946695d2a48bd8e6299c45a3090b53359e2d4cd25c5896e7c9874326602282f9111ad99eb58a8cd2125a8915ba4f115391d4b43459e5b885264c7072b41a3438aa769ec4576444cd2f55321 (by decide +kernel))
          )
         )
        )
       )
       (br 129
        (br 131
         (br 93
          (chk 8 4 2 2 5 18 0x01628d1ee3e5796e5f83fa12bd2ae872dd3347be45b9a212735ac499809019a87dc7672848389325bb04526cad1235094eb3c16bab8f99e4d880d7c4d96ec120257d472d42458ad51ec30bd334d14ed3325a4b59a2be4299d1caa9a293d04344bf66d245d50f577c909212b11095a8cd5893a5087f2bc6d4693b51adc4251a588b14257a59d215252d68c9c266b166cd59e2be62ad4b99f6a34cd572a52161ca412158af4d11f6c167c34a3a825f8fb03f92eb1a3a6a5fc246d3e4c12524897e58b454196842602a095268a34972fe4e33d4730c97998c12347b30d41ab8bf53e42d5 (by decide +kernel))
          (chk 9 6 3 3 5 19 0x0a5a42486a6a7be52d09745e9265952d507dc84c14b596c54e4b50fe2728d25d4f50432cff537c83fc259226ca5abc2be2e3369f3d5053b6ac040bd5086aa859a24a7b64a6c334feb70feb312d4ed3964ad44e4b5849a29704ed6296b25173fa8ebe306a9a6d3b27693b35572d57e32d2b54d5f290fb2d57e9eb0ca58c318665b04b54b939484848d1b25215893b0d09f534f830c7b4b9067dd7d1e26cfb32c3552984894b249d4756a599964e5f75f3f862cb44ba5acb21b3ba78c54053921a1fc3e9ca425ab2c94cad4b57d1c2bcc92d53e1094856260b541626725d826696abf066db68e2fea39bc40a8e9f23d62af057982d55f9f243a746a91e4b8276ab4757b153654d3b09dc35929f21d4629e52abc242a9334b16a9f2495929f21d961aa4ed3c2c48f19c9755d7e9b61ccca692e848cd504bd32509a99474cd57263094e6f62ae60a6c9ed7cb504f0c1585f29d2d50d4da1c64982a31367b098a5a6f4db14b74e69657d862dd412d44b6da98a72a08cd5aa6c2c5525aa7ac395c7c5b9532feb7579820d67f10952d9a90cd45ac9cb7599294e49d0fb58c25334840d691264952355e4e90e4349d59ad441a6a318af8690e4eb059657d010c5426c28f12d809a29c8d14e93186896ad6533b13a26b334f61a4d4c594b2d460a362ad586cf (by decide +kernel))
         )
         (br 156
          (br 127
           (chk 7 4 2 1 5 15 0x0464fa65a6ac1484a5a6eaaa4a19ec34945ead51d6084954ea92e260ad4c36492d52cc12ee83151f29293741592a0ca50b16d2ca33cbdb6b0d4116ea7a5c7cafa7609d5096b7b4eca4aee420c13e5471fa5ccc0c14d96ea920cb5a58d51aaa9504b72652990b4454d7a5d82ee435f085d4cb754996bd7c96a16ec32cc9face6ab1ebb13f5bad5a33d (by decide +kernel))
           (chk 9 5 3 3 6 20 0x064b2cd12933b292d50d55d848546d5324bd4f96767ccc0cb9090951a8297285ab0142c1aabd908c9355f7290bdb28f9a48556bea6a66bb13380b2c32ebefb6a85bac365536533d08e96a21680af53b4adfd1e1a29d0994eb043ecd19ebe6be2bb3d2ff0b5782bd1eb708496aaf922bb4795a65af4c1828cb11d564c36091d30da280a3d9e648c33eccb17a216bd30d2a32d3e0cb47af60a64dfc2dd328293d59d7a52592af1f66595e20c4660aaca7a8f5db3ea652c4854bb0d954d59d6d1768099e165b0a5e42302914860b492ce07b4bc85860f72168860c15f73d6a94b32cb54165347051b04c52aebd8a93b4d59e3054715960cf60a648cf51d4b0c157e0b3da996d3142a4af64a0a67adc55eda59d355b57a2db6768c953d9487da5709232a9d1c4a882e356d929472914624e62b060a68cf417741518bb84a7b016acfc5a897142c32d49f33d82568bb2d51d2648d5b8a12d4c90d1324b5549364897626d3a166a926caf2ecbd2752ab719262ab6523046193692932a90f65baed332f63f87733cc5186a9ab8b326caf5bd2c2a4b72ed2252e673d6a8949ac494879e96f5f05796f5f6adec67862952990d657b3daa2d4c957e534b14daf8609a35fb985bb56f6bb51c7c18ca54ac9f146a9628b7314439869727c990a3dc4c64cbec30e2b2b6083f8ad23d2e46a6d7a15e2652ec52f48d65894a8d014645493a5ec7d3d12b1fcaf27cb74d84cd529765c85aa4fc2be2a99a8c62846a8cb78fd65922f4b529cc93145e8a7609873d0c5bd8c165d1e0a192b529ac12a49d182870af5b9866594d51d535644bb55833d19267c9f489616594d5955d5a8af14d1e6ff5960c161737 (by decide +kernel))
          )
          (br 146
           (br 155
            (chk 8 4 2 2 5 16 0x014d2a6a74d98651cfc32d9a8493f53d5c22e7ca6d7a6889d14666a9d825a453c644654f5d09b28e9b296482c5534f659892c657c668261c5445eba53d618aa82336533d06bababa3f8af55d3f27ea74d9870104260b71564b5ae8649f22bf058495353506f71f0a9c66baa6a7a424304cdc8a7b532bef6acaae2b3097d829b8358a7b8d65ccc8495e6498659cc353ca7b2e66244a7a675959c3c8d64fa033d15348a66bf17a6096e47996af15332cf268b34a98c12766280ad6ba504c3982ff53caca9aa0a022ff594158216e6d1e4ad324b127c9d2659a3357d2f4875a45e9634d54a6c5a5821837f84b0eaf0b (by decide +kernel))
            (br 148
             (chk 8 5 3 3 5 16 0x02dcad28c16f3fafd2ccb04796ed129e7f0527e99a971942c33cb79fa16af282a6a92bfa662eaa4ac4d1256538a1369322c57a26d53199f8b719eb3d2cbb8b931296b157c17a54d2d3f58dd63ecd035a34a11465b9368142c85aa56211a8c88cac4a9245a34796f3f1677fa96acced412857a2c4cb0a75bb34b8ad42be2bf71b2cfe76a306b2de7eaf16a57a1741648cd2f4bb33cc31525d96a57adc9fa8da31521635466d4d571366197e54d775f2ae47aa4a6854db6565dadc67a8c30d1e5f95e679474b0a97d9765199aa5cd67f09 (by decide +kernel))
             (chk 9 4 3 3 6 18 0x12d4d53b05ea3d962d2c59accb61ccc3349dc653547b3c658cb505f3151866885e9524cd865fb04af47c2c998c14797a4649d11d5663284ccd2d17b314d59e3044555d42d1ebd7c8b19ad86bb26a96a7a26b5d2a52d1826499b334f596424cd2ca9ad8c324753f91e52d745489899d8257a83690914196a106854797abb85d4c30413ea36097b151825ecf44f9a257d7a61ccdf20fb52cb784a035f058c551e99c644063335679924d4c32ec8e992849197cccc2757f5dc054b082dc5f33d506a73f04ea76bb29d8252ca0cb426eda5bd4ca9688b516a61b0416ec1aea749e8bb9f89ba595d2d59753808f9050cf5f2d127ebd5062b170a3358588a36497ec12a4cd4d8c1424a9858a32dc5c4bf2dca1176a5d853360be49aa96335465bcc455ca32de965867f091f2549572347b4c8f951b441a32da9a7e586af414ec7c1e53f3253b5060228458a0285da6320a13266a4d69e5a5619fc05490cf2ee7ea7cf4464c32ee9f330d64f6d248c2c2666b2dc9faec7d41608c12c6bb1965f8bf5193f332cc524cf599772b06f27d371f15e26e0252e3e999335d9473f84845d7667b4416e51d2cbb848b7a0c7cafccc2de970b968f909f589865d89f9fccc55d664797661c2c234a32ee131f54b54325526698218285d25570aeafd8335161b6cfc136c115f64a8eeb330a12a4cb28e2a96cf5f20a764ced5722a19367336af0b0cdabc7c68cf6822ba2837baba9f1f12da9c2c1774f85aaf339889ab049a94f506ae5ac2c668a3a694f0bb51d5e8315162304b5536765d97a17abb66cfe32ff (by decide +kernel))
            )
           )
           (br 171
            (chk 9 5 4 3 6 20 0x02c42bb19505299fad48a94e949375887fcfd3168b344dd9b011293fcc32d8ff5da16a9153a5a6e94a0a678414e6479873719b4185c2447cc5274bf23ea651c4763f5318664abea997e20d9f331538fa9f414d6960875fbe5050718c96ecf15398a6aa0a668f2825fd1f525412fea77b5d83b33cd127ca09599aa0a8f1598fa669a88f5257753859474048e88cc75355189aac4a327df282a3d419d8bf23e47cfa8a97ec929a90a629a849d3541cccd1264b75db3c4faa458936599a26493e4659e5bc2e1a4651547d310a6ade3e9aa428a9f2955049fd24484d64d89ba4a8298ccc526828ca6b0b7f8c929c4c6aaa0c7c5f93f0130c59d629a935669194d48fac9198289aae2a6d650561c2c648a78acee6e465214c537524cf95b04504a933466e1e3ea391930ca7bfccf51cbcacea7a0341266808f735a59014a5472433329e48441c659e18a8326e669ba8ea0b0499a52a99d83799a5b9865992930e7e4fd1c2558266a6b1f166cf9592953c8f11f23d35285054d966c12121295766f094da66cd8589126b41232b10b18cc04554bf526023e4c39aa1a25c8323ca317e51cccc38c91f2de8282b04a907f99f4999a76a0a6a80a9e53e57215db54a697f33e6a534cf57e662430d54d6133c95a9b312426a9f22baf94059b75202b699aae8cdbaa7467d8c19a82a3efe4accd4c61a33d05a9b068ea08858acc65214259e304a94248cb35f3330c1336167cd0460ebb35324466660cd54c266a2eca990a82d5a78a932441460e9e6f1497ca7c87608276128ca7d9a29f195a959a0c2c60d8284aaa908f930ed5534c3326ff3306f2dcc32f613290fe3049d566675f9b9194852921694983352533104cc64b56699260d05fecb (by decide +kernel))
            (br 101
             (chk 9 5 3 3 7 19 0x0121bf93333cc1968c148425251b156280b3e7aa0899a5b7f2bd3d59e9b530af80a320af274c123f165ba32cfb0d2c15f83909825da6a4a65a4f5673249f999334b69b5f0af8ca6296858c54cd4b652608f95045aa1a2c652a0da413a7f232a6abd623e5554c54d4a59a4a6be262c54659f3330299a3a8aa8298d2ca699e9ea835d19e829f254b0e27ccf4b8b393a97608af87c62ad5054655f21b0d1c82a4254c4a59e99d9d5f33521a48d52c70119e82b04afac7499e90b0fb94c147db5482b040bb24cfa38b5a092917594a335f2bebf99e9ed8c82d4c58e62a09633067b67a6c9c105c696aaec266212758c2e829e90b1d4cd99a5a26b014b5416a9314d4456b2276428486096b19153b291b279884eb165a5f66acf0bd4a81d48d999231958c2c267194eb3411758c9e8e85a6a96c14316028c8388eb1942d8227552c30a3334b18c8809529790890b366a5a6824265ad52420fb25d82849192347f6686f27d5257a3c176979091ad59986a963219aa82f914184aba6aa5ac9b0d3c4649d5955590866be4d51f26a95d5ec84aecc4c912790d5541998bfcccaaa6b698581e52f212d67a097b68cd4871b33242a096a64a136921257a43639482349728d3e2c51ef92fe90b0cb713d55616bd0f930cbdbfca62a066aa63284a2e6196764884c2e4f6916a66ace5668e8ad740d594abab4ac6fea7a126485798b29afcce9b3712d589154f52d2d3296682f51b154852d5487f4642ce7990a52b15056a12d94ad5922cacf4558252c4b6522d62aa0b248aa8285b069aff (by decide +kernel))
             (br 106
              (chk 9 5 4 4 6 18 0x0a6b44f927e12ab1292ada6c243e67e9b93e2c54116217ab18c98b4da3850a3c9f808972849f6794725616c114217a8f4d93ecd0c21acb7619297d894a172d68aa48490b4ed3726a9693259c7ec23041d423e134d60c2ccfb4860c657625b49277614dd1f5a5a29483aa6c8c93b9ab0494b36026d0cd636527c91753d6127e022cc1eefe47a6c9f0c5404b14dabc26c9916e955051f5888d8087120ec2bb0b147a5e124243e9f64cb353a1f661ca44796e4096309549fc2a50b5365a14fa3a3e52ec32d4d6127c868cf53f3ed694ed4b2ce54a974d14b6889bad3052fd4bb0c24cd948b116e5899b690cd948b78fd3682234c13348499abb80a448c89b9bcff162548b0c04f99e90bb3dfc31858d85821c54d3eca15499a424cd80a3d3653c4a53dbadfca921227582305195889554d84a7a8e4a4a4c2436c659e7f94d425011b4a937a3d7618254a6d3e294bb0d6a961ccc9da6a0c327ccf9694f3ee9b091f6b3d04f918219e8b9436d505062fc66664b51d50412abb82be54d9e85bd353f13a9526aa6a3215268a5a84d4ef6bb27e6a6127c91da091d4ad2e3e59cfb0955dc9c5dc7c8fa934b4fc669533b94941425192a699d852910d99a52fb4ee6e06760d4d3f2665848ca6b9b9fa4ea7aec4f582a0a526688ca6ac13369b4b07d3449a87b8ed75833b80a8c4f6f67f8b3ccc6292e5b9533d22f355d8266809a2a35f92e3d96f6757d599d87f8f767a582bd06bb52cc313d5d9369d93e7ba3899820efe509a333518f6276033b035b147b1fd2d2a5474ba784eccca3a9e94cee6f21 (by decide +kernel))
              (chk 9 5 3 2 6 18 0x05aa2e489f7290f623e538c994a45361932b1416891f11b158c94729d1f94a6d6b3f1664d864a9c9526e52672628f9193442aad5299fa8c28294a2ad1163199f8d12c4cebb1293f8b0a3294d1c4dc953456b1f15d9b88c92ab53368f0b4d8cd5d85052945e3e9b3ed46af0d1334c9162bfc7cfb949ff2d02d90b694d85890a837d9154a421b474a5055888aa968ccfd4e51e162c4898fa6c2529558b0d6a1fc4a5055893751d4b85a6d5e4a4c5c7ccf519311319499a5ea0a8f4351f5dc241469b42d9a26d67357295dc043fcb6346160ce6d4fcb51fd8613b9fa3ea72c5462bd3f3fc45e7ebd28d76a90a3358a5c7d364f5f626cfb99a162ecb127c9b4048ca96142712dd7615941ac4bf594b77db3c2ec9ba3a7b05147456322c5154d8b4d1d155ba02c30830dac34169e0b141dfd6793c2c53cfb99a7a8c84da84464b75db3cc38085ea0d2785d4d1e05bda60a58a2a1159dac56a27f1547d0b5f83262b3f49d3551c6451a661774f12767a8cb75fcc447cfa5face85a9f410b528d62998a367c261a3eca30afb3a024fab2c9415830fb466bb472bb1f0bd11f5330ebb0b49c9e8bdb2419ea70b57d367dcce6e4c53b52d3f0bb4ae32a0941968a32dd6da5ac71f0a716a5293f1951c542ec9f1acb35fa2a9692e59e970b0bf52e62a0ccdfec1 (by decide +kernel))
             )
            )
           )
          )
         )
        )
        (br 138
         (br 133
          (chk 8 5 2 2 5 15 0x0186c1027df29b1292aece86b2d9a26ecb1495766e7fa1a7f19e12e877c87d21c9f5ed9d8268ccc558c14359697c9c55a52222cd32c86b064eb31574ce6e32cb5344c15361a26eb10cb345f2cd558c12525e9825299f4b59abc29ac1a3892ac4ff434a7aae21a8692be450df309022a5443a94b77c848aae99944ff5eb040e9634b56e55d8267b46ce3e4d129268ca46096a68c345e9a260bfd66bb09bac52f21ac10cd22485254b755982732ceae0b3ab2ba98343a7d5d772b (by decide +kernel))
          (chk 9 6 4 2 7 16 0x0cf53c52439ce5259bcac2ad419ba4aa6c5c07554a7d2b0facf2f4a39b91e24b3723e2ec114f46525a08b74965653525afa7a45cb732e8e9caec1868f8c98a13b7cb04cd9ca2233c5ba185ea424da9c336421ce8648886b050646b3d5e29c10d53d9d92b51395354e1864fbe6c23261ac10a743592cd51843be4cf122bd111464f95e9a22eabd54a3c5e9a23e511344b151ca50d5dcfc4ddf211ecd252bb2bcb3aac9f88833caf27d7b3f176f9928495624d91e9f047a6da28692acf26ec909fafa32bd2ed824a4d14346084f95f5f4ed299fbe54609ec509d23d829f65ccc609294dcab1469f7c8c199b3764a7e16ed116e4358266b269a32597270cf0cf61a423594e979673f609564850d06b58a3f4152c65c5ca74942c4a95064a9ccfc92a72fb24aa4996618a945c2d54f45d4164a3a53acc12b9752952535396484aa4b974f962a1bee7e356a7a873f286a4c5c8b96acba5b05460fb54ce53f4bc29b3f27d36033ec37bc5a2e4fa6d4b6198ac19985bbe4c52a4b31422a4b53e5192856e244a156a424e596bd1199281ad3bafa3256997255e96eb11674d84199d3d2c450cfd6ed1139284877c87d27226d2a54bed4a11951cfc52c5d86475196789faa541589662aa97284a929b191fcb75eb0576ff (by decide +kernel))
         )
         (br 144
          (chk 9 5 2 2 5 19 0x02bdab014a4cf0d580c9c6797a09d4cb552ecb0c151b0c27462a8ed526a54af4b716e13e9d93b3d5eab1aa284a0a6aa1a6696a227c97a4ba8eab57810a953d9225592e4d93ad55f986166b109d68aac99284b52f59ebb0972de964049f5789b4acb5678a31aa5ea5cb545d962535b16262d1c4c92a50b3c2b6c53599e54a8c2bd4fad8afa38af67d2d5655453d2e5aa7acb252ad909149a7a12af2459eab10555b464e1aa274c54f90e97049ca958a02d51365485140932f95789f2c49b18d2e2bc97274996289f5183894232a04952459eab9985ebe44ab3cb32dc2849d5e99e212b549d6f291f24ac83254a145d5ea799eab20a53cb567c344b956a7935998ab8bb5576cd0f92f64e578aaa832705497b4356cfe52156af2ec5692d60893c1d7af99984b92f6055e60ccc25e5f3f26a9faecb76790745d270a98888bbe64e17b114e67f3d1114e457c1d2f4fdf3330d25889b2ec4a98a9a9355ecce0e9ca8609b86a5c255062230d4bcce5ecf66bec2d4ab4bc3596a4ca835751855be4b1344c120e8bcd4c54657628c80a529ea72bb3ed2f9f89fac4bd20e62aec9f2ae9caae66ff (by decide +kernel))
          (br 132
           (br 139
            (chk 7 4 2 2 4 14 0x0cf4d4678a0c7cd6504bd5368eab2029ab2c47c8f2756e809425f93567956046c7e82bd5aaec5063e80a6a2355367a8c4d8d52f4c323c14666a34a19ab3d761766714b5498a9aaaa5ee8eadabd56334a933eaf2ed973309b52d462fc314fe54922d5284a3a82c333c4a962489465096a0ff4fa0add7763 (by decide +kernel))
            (br 133
             (chk 9 6 3 3 5 23 0x00de56acc61966c12d40856a96f054bc3ea5ab123c9d1535bb35a254c991aa4c9ac5ab452916e8f5e952344b68f220439adda33705b93256cdce66f4f89125c85234891dc81089aeb44b5106bd2649f073214972a6224c8bd2749125c852a5aab10b75ea54344360f950ca9279ccd1a99114f84f9aaa3ac4752749595b35560ab9b8aacde6a9f20a589524a93e5599f2b54d9627437a6ad533c33d7b345ab2f25433e9e4aca5660b5a791ea3aad2914f4b5434d436b45aa94acc5ecb3abd4e96af13e5ba5e0689c4953991e4185bbe4d12f6a62dc833b93eaf1a24fad55629abda227f2a668b04a7a92157a4a9ed597abc60a5eb55983ca5d530aaa7d9a97cd4b365c9c5855e2ab4f0c1b08f99bd25354f8a5aad474bcc34def62d44b936979254b58261be425d9a4d98735346ce0bd4f86696acba7865a7c9b679fc33c674d91e0a390d1eb12546aa96bd10635b3556564a7be596afa9ccc54c588f9668b3ad69a5ecc423d7a66df34114db399b352cebfa78a9adca0a4aa6d3cbfa38912d4b70b3cc746598b5a1ac34f2a6b3ac347a594f2fd4752cb5106416e75325a0cf5e8ee9b671531dd7acb0bf3d8de67ace4e17fa3a3c564cda9d3c67a9e5f94792d9c5e84f54c5e8ee83a7b2e66bb (by decide +kernel))
             (br 125
              (chk 8 5 2 2 5 15 0x04e4add25412fc1aa5ed06524a59e9ad3c3447f254a9479f2058ca69e7f5bd1c525437c827296a7d46c16a9922c5435597a434ab2ee8e0c951d9ca70ee29d0d4d5aa2dcab2c5a223caf5eaec43592b594c9c9ca6a92a5e5a886ac448c64a9161436fec50fecd19e88ad486c9c619614457a54aec54c968e324c350c57a863157654c4407abb2a4bf5ec9433ca248962d5948f9495473f12f25ccb668af25cbb3788692f28d3a96b053e59cbb2fc5192e4bca34e93696a9a93a7daa26c4dc64c54d4495417cabc4fc9ccb0afa9ef94794d378c68395ebb5e8868b14fd9aa32fc29ac15895e62a7d9215f22546a792e8f27c144815892d274a9b35f25eabc579764eafd5617a3450a58abc2feda8c86acb54d26e5e25ac1b390d65a5c97ce468a733513526da2196b15eaec9888f11e28a5c60abd7a55b359f33 (by decide +kernel))
              (chk 9 6 2 2 5 19 0x008fa6a4059e9b2a6f62249d092d1d6236aa5434d4c50b5869a2cf5584d5295890d9612964b2d1f30c16ac5ad90d54e3eab0ab8696668b3d475713a1f2a7ad25a9bd6623e8098acd558bda8e5a85a9231f95aa6ab03db553a2929ab5602b3579353543caaccb6783254186aa654d571f2a70116647b3d474b16a4b8abb348093a28e5e922b1274f954818c77254bd2a4d6b11ab019a9120c93350335678a91dc9f3e50162abc51c3159b5b4fa5d5625cab0fe4ba9e26a9766a7c3149d4bcbc3149d4f8c94d44fb1556af17a5ab3d97330cf8096e56cbf09aabdab0130a3256ac505aac45898a80b34bf4f975a9ccc669a228cad89fa4abe1a59b3d5615e4e9635b080b35aa0a39aabd929f0d566a96ab2dc2cc9f9a9564e8b35a97acf65c9c3569658894a556e43956354b1284ab67859b3cf921cab5f8434b14a966d528447af44a96250adc871222f51a50a5686b3cfe23e5f91ef91422349d2150d68b3cc3518bd435272cc95c456a11f23d1a5595ef90e6d530c4d56721ca3689272d4a1143355eb3e66bb (by decide +kernel))
             )
            )
           )
           (chk 8 5 3 2 5 17 0x054d0d15eab32ecb2ec56ca5abc444a986a8d560ff494d59618c31af4b33e5355dd3c405aa09f4ea5ccf15394a2227d537c8aadf602af55833d7a633e57733053eb6af1229d2b72d09f7cccd56156632cc8f5db4421aaf2f6a6405414e5354f84e511268f29f33c949410da9f1bd063256aaf558b529ca0a035520294a825ad2d6627cb36884a5635bace688ec29daa589014459eb35dc2c4e9354ce624f65a9c825caf28c9ada52d83a8e97be428caf58b261a0c74782967344bb8589caacbdd1e329fbec9eab627a51b569b17 (by decide +kernel))
          )
         )
        )
       )
      )
     )
     (br 129
      (br 127
       (br 101
        (chk 9 4 3 2 6 16 0x052932c54542d57a41bdc20c9f62a8c08d48d357a6aa524cb343dd0f418989eebd5a83caf62a52d5794c84276a295a529b99aa186a98e92cb49893246aa4b0a8e2af319ba57211414b53555ca346906cd141a185ea34a35066f158c89293b514b4cd454cf0f2a4906abc861e4b5471372eec292c8425a5ed855f8ba56aba6e26f5792ca5415aac4a3a165d89f2458e4dd4642d9a4552d22e4c9764592b53b349ba8d1a1319ed452125485a869aac52d12b9ea42ab962bb162c7131484832358aa31412c65a95a6a53a42cd87be43150b5291757c771ed625e9436793255c2d26750e56f710f5390e45b3c44936bb25616533bde6e51e5a9c8ab9464fc650fa19e4485397b95726e8ebdcde51a1e990de4654e1dd324fb160a50c95a1f314dc29b434c5ef251628ccb48cc5455cfd54e62117479ba5b211674da324ad1d7b9198ad048aa1e9694119f4d4b6330b28617b37475438aa8e85ce56ac119e4c50f454f225a92a52cf42ca099f154a8a3a5acf2729bca60a4c44b536a54556255c27d624ac54959facf0755893f0b60861a6d1514e3fca44a6168aa548ea1a244b52de5a9291d8a8fe54492c552d9493eb1548a9256b308aaa5412d5299ba9dee4c42d59e3fa824cd0c67a2a54e62a0898c3d4ba1c5c535418aa5b3705cdfb4955543a5a6eabca43194a42a2a94bdd46c9 (by decide +kernel))
        (br 81
         (br 88
          (chk 7 4 2 2 5 14 0x1314dd3526e994ed331f49bad460846b349db24b526cb612d46cec64a52548a7c64a99fb3506324f94a63e1f294b26665ad33878b514155e2a9e9ef3b9bc942936f60a528f84ba4cf79d8f921e8f9ee0fb159dc9447d829919e7ba3eb51ee4caa3293d852e3ec10fe8f952b53dd334dd0c4ca969b9374961e152994b9424dca58834fd434dea3172a325264978c9174948fc6592d5 (by decide +kernel))
          (br 100
           (chk 8 5 3 4 4 16 0x0971ec83152418e24a96a9b296348b34d94b1847141a2c4e516a1252a6a861065926c854593160c3d9027f5a92945d376193b09b22d827ed2e660f64b5372347f6196a5bd2c2dcf92d6969b8fa245995a204c14b6761029dbf52550e2e4a53b4c88311246cec3ca6225582495027b5a89cbf66610650a5b1922a16aa33127f294e4b7aab3310f294793f446ca4b33b0f996a66465439c8b72d51998845d6f492553994d2c9ca628545b3ca59314eea21659daa2aacc44650725297378a84ee724de82a7a63152727ec75259983f696b58585874b35cfcaaaa2bfccc30e96aacdc5243595367a592eb4aa29ba72119b2a0e4b3b9484dd33609fb4d4941fb51a5ca4a8860a54ad338c354ce63ea7061a89864c94e29c9b0f6488ee6b4ee524649d95b29545529883d9c56ac502d65b434a48bb5860a7253c5676f7 (by decide +kernel))
           (chk 9 5 3 3 5 18 0x0b730c99098b0c9f7eaa4f9133297294dd3b54c8409962da52e5988b93352e3ea1a932d0a99ea5a99c848fa5b2518a92cddf223e9ba4aa133cbb18a485762ec8d14b9bc7d8692aa48b142a0a962a66e4ea6632d5125679522dc505aa9da0c4890210299d051a90c3c8ba76358cf102934593233e3e5dafdf2cd14b2962a1ec81254a767976484f92ed8a2ec8929c7b4d9394c8a5a76929764594f190c37b94e9b09b8fa644cb160a2628ca4a752548b14396a729d8a1cb63e9994e2335f9289b2dcc59bbe48f8954669692a7622536459eed50c3283254ed4b29d378c89dbdd434de7245c14495363d9167ba654219e999f424e8667c5c0fa8ba962a1ad9e1ae664dd417bcec23cc23e8c649aec0f93e9023ca94c65ba6c26e4d5419999f214751947cd618c574da64277654cd3117c631ad9e4f849be62a8b5f8a54e48ebe42ecf67c877205262059e7d27c23e955da9699a6e3dd36c310f4aa3e8288167a9c8c94e9b8529f24fa3a6b99a3e994bb04133252a6320da54c658a14e8111927e3e9cc148fa6624a8b6789b4edeea513a10e3da249d8f9ee62a6582b5 (by decide +kernel))
          )
         )
         (br 91
          (chk 9 5 3 2 5 17 0x02c50b47c892744f92a27d624ec95170b19d87b9fa42a7256d108d8c9129089d45d3f29df2415a24c90595a4c05948a0652122ad8ca5642c8290b4c92a56ca42449521c5592265056889db452b90a2c2c4c24a8b326c992548b8583b4ac996789b29c678f8930ab8e243c7d154da564c677212165992633a545bd578f99e9cc15420cf9da3e9306145e2a22e618fa6c24cd1184872653659c2c49892a3a98d0c9967a6e10298a3b431a2478cf3b13a40a62a09333785a2d7ec107ba583f9ee5685921414255214f50527a241c4951dd2160a5224b6f9fac4232bd47505609629d10e68a526496239a9d36164439365bd3f53a43291315e94a40a0a89040a6282a9e52858a591aa0a548920ccd8ab248a91d2652a9089d5fa0ac145ad487a2ea19a2618b124a8b9fca720c5e9429e91a949a2939d9731cc50b464954b345069350c43e863face162c49ec3c6896624d2a61a8461a168fb24b5958b529d2b3e446cf4455925aa544a5928cb3495c840ee339d616bf45aa406655255a266a32829623452d4a494aa6ab8ad9dc84a8a7a94a73052c542414283294e5319f916d12a466ac56a1739fa770f4b4b14644b5f258b34277255aa6296a730522e87a72b1abeabae7212823e4b12a6ae9cc7d06bb (by decide +kernel))
          (br 161
           (chk 9 5 2 2 6 20 0x012560a1e7b2765e89dbde6e4b84bb060a9f256162a13de322c4c12561e41919a58f61bc7d3452ec718208ec14a58e19a489a2d50f99d90b4645f2777f414c21644961649632a527cb141517b4b04a59a2fd2dafc6a95a464b122e58a4a9e9eebd12a4f92e43962c92164c8d1265fabf5488e9323dac421d2547d1d45d3358b24998611e66ea123e49885a664758a8f926a5266b1b291f24d3e39afca58bf6286f589129708bac68e26f198fa7292c144c5399b8afa9b25506322463e504bd5362a47e66f76084392a3f4d55487d5697a8bd2c8f84954b0da668fb04fd0c532582a9b28e6314f94fa52bf092c6533609a2f76389d1fd05304992248c894a629d7e93241492bdd82bd09521e968291225582c909fda4a968a324c91d22e8aa3b311315eaba96c6582b15aa6c354ad4a57e1932d455624550b47c4550b92c6457c649264ad04bf56a2f2928256a568bbe4d16684da4a68a729ea5ad517ead548954f49d07f1848964ab56a13a49aa4b14c8086775f8f64b936ad7b89dd243544f25c6f8590b8fafc92a3e8589dc957e2930b1de1e4bac45aa1e9541406e162d89b158f6f760acc455a22553d1e4f727a9f2ccd10c97b9fa4e9a2bf54811f374f907193e47cafc3dc934cd7ead0f6b3668bd50519296c911e19e8f504a56893e4c9524a51564c9444ab56a2fca59665f93e09b1966c2c2949327cbf30c54193312057e18d2ecf2329cc15828b (by decide +kernel))
           (br 71
            (chk 8 4 3 3 6 17 0x05ec94d53148298a2327cc94fd5e808d4ec3e5a92be5196a867c547b3e48cb552d58aec3552514e25dee41c657a629a22f4d525d624648c9a32525cf909d5ea2cbb5faa44a525276cf354a912287ac632689192a5f2cd17a42d4b24c99618931ed624d81ce5aaba3b0b455514e44ad4122d4e3f53342d864dd2c2f4d550632cd1254d89ca4c9b50632f7508c32f467a542a6326aa5ab109b8cbdd2e13bc188ecc49f9993210ea52c49927e164997f2ae614cd1d7ba6c24cb12567650666bb2165da66678c68b5f9390de28f2b4ed4e4c97e459862f5771908ec95ee3dd769b232c52d2459771743e0ac1044cc57a4e44e50b4da94cf928a9a74c533ca72ed0b3dc4f94aa98c8a913b30c9b5ec64335154c6ae61ca562232b12550514a4657a4c9315884eeaef74fc9d455534ce4a9b1325f92a82a2c82ce582b5 (by decide +kernel))
            (br 61
             (chk 9 5 3 2 5 18 0x04b67a12a99908475aa82a4a90c3da2bb0a5be5aa53b1c242bb7cab4508d17eb146a94e4f9a22329d27cad7cb34859ee454f75694e30dfa24a2854eb32659ac908ac6450ca4c94dd9a4c899524c526c4fd662a29fc95764b8929e4832949763c6466b243149b90b45aab119e4d98a8a8a58593226e4a0a5b6a4a4c94f2133467932f78c8256932cdee458615d8a715a4e92648cfd9e5b4a78fc643b833cecde9b04654f4d499364cb160a0c2b322ccf1662dae6a5c2c1170ba099e8fbf43b84f19cde9b648870c55299f21192f7186b113bbf93a62c144d9fa3f59e951621da644e4fd67a9d2e1775152c4d59f2b2cc53ccf4e54995aaea9a970b0c29b1629299f158783398a47ebe9b30c8b0da1629b22eae1630b879fa619bb0442c8a99e8fa164090b33d314551f92ab41170d4390214eb34dd9afd314f764a426889d264890faf745452c2c41516cf315820bda569da3a98a7f254db0562b5 (by decide +kernel))
             (br 171
              (chk 9 5 3 3 5 20 0x02e65b2329ea7c214187194eaf4b54fd522a4bd505a22ea5f9e4874fc89648649fc3cb1424b1950bdc9d5682d51954c94c542c894c9624652513964a421e5258caa49d08ce2d533f6aa6c4aa0a13f5febf19334b52fd0f085a7ebd8ca1e999290f14990ac45063e87be49faa42833510721495f213acf4fc9b25d4158c65aa4ec5fb445faa50f7eaec9a821c548fed6bb2828ca729ec2e3e87894a545ad0ebb9f8c92b485a64b12a21fccd67b5676b3061d7a67cee3264a0a17654966cd3dcc91fab541506504c92a433cf76aced7e2ec4d95a5fced0b87953149388bec31fa7bafe9652ca593b9297e6abdc4fc2e6e0d61ad0f618bd3dc973e57ea93348c87cb346aafd059d8d599aecce8b29623a6b5fc19cd5474c34e833a765ac851d4953158ccd47266243339bb144fd336190e414bf1dd159dbdc4d5395eea2928317166f33c7c2c525338d652cb11627b99cde284972d4b143c2d360de8fa666743c14b3331afc2331f4cd152921b6324c8fd7e1369d95a9cc949582a1c8c8bf504b1254ce136954660a975d93f17ebb1dd0f24b3b2769aa7287c2d664f882a7ebb0c95fccd3712a66c2d16c1 (by decide +kernel))
              (chk 9 6 3 2 5 19 0x046482b047ea0ac725ca395f04f359be561ae762d81dc2d3f4ecb14bacc6088ca1ebd4389d0bd8ca1ea0b369697ec14b863acd62bb0d1464cd5d8e64ec68aedfa830ca59d8e0dec718a66a0a14f196792a58b04b612ebd324b118e3792e3451954b540bd32a1d3a628a944850a0b69255262669da7f2558b04648b14e48947c99a32f71ee9c9130b60a641e4976098a1bc8d5e860c159230562a74d82fcb14548ab050b282a6a66b3bdd299b9393de7e9b61815263e2daa9b4186aa7a4f5fa454a6a9d1f24aa4a9af7bd8909eec13e54d554bf2429edbe660ca5894f372eac584f18298afe43334e4549753e6669cc2c4de173d18f1fa9a6c858c92424ba0ac12a42929d92afcb14dceefe0c935d2d254ad3d1830512b2c47697b582f4d1325ee4a90e13afd5faa459d2a33ca725d7f908a9274cf18d7e82b0417afd4d4852b54e3dccf3f57ecd45845b04cd2c44844ab05aa62962972a61659caf4d52a7410a1a992e7c854a0dab7f909252b4fd3059a2f4d5304975886d9fc6492a9a29f314a53db5826e4ac1041d3d7f90b56763554123a2654990949266aa47e82c124ab118258aa52999afc589a2112b16aa721eeafcad174fd1f60c157667 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
       (br 133
        (br 95
         (br 91
          (chk 8 6 2 2 5 17 0x043d274344a6ca8fa2e40a1e4a5fa92a1a9b0c949922ad1f28ca129f1f292a7419c48a2d0940a1a4ea6411e7ea2c9e08290ecb4352ca1cec92cc61e08f27a44494b70f0b6672624ea4aa0992fd0ea4e91e868135224f4f896a64c97ea2c142d123d0f3f4b6939b868d276f1aa9b99d538f82649d27d22535658794113f317ea2c9393b0412794d950d3f90f0fd92cdc3aa7c4dda30d458b324b3761aa445cde1194a5627ea4a1b5194e8bd84cdd1f2d8d12a501131a9a1a06527a666e475055064ec145986b5 (by decide +kernel))
          (chk 9 5 3 3 7 20 0x06f12c4e91e932ec64a2cb5152116c96696a6393a5743e65a5e99a5aa7461916c98c92c5093e687371375e8c9232cf6682ced6bd4dca55aca5322bc91049a9b291e4ba2a54a2ecaf7cac4455525793a2756a7c83cabc578ff092749949916bd26e84b0c2672d5d9295a817516b55eb3d1f2512620a48a748125c8f11e932ca8bb1e8631c22cda4889e26e936389124e4e8f4f8a7a3d0d1bc4a9024796a43a1a05b13e6e8ba3d1f4fa6c4350e37acc1f58e31e4a4661a0611590ec72068616f2da7d0d0c24951d454de408f2f71f49945d2743d1e935888308787a3296d0c971223de3296a3c8cc3420e9e43ca12d5050eb35a1850a0b4f27cb54790286a2d9e0cec74dc12a3ab1d263286f59d0c8b43592c1056b34c120c99a4ebb1ac4b94a60aca4cdee8fa6c5fe76b5a3ea5accc3338d1062f9068a32bb679592976b7c848ca69b2d21e8ba9e8c88145a6e35892cdd174d91949b048ba4a938a6cce9e116c125e6f094789a8b4d3e4aa8be51d102a497b190d1192cdb2ca418259c955546533a7a5207e9131d554663e9bc24688d1285f2425824b8874591f67cb42d30960a5a5284b99f2d3350994bde86d504ca9650cd5336aa8223e6e5e899127a4b54c321a2653a5ab3da21355654396aec96850cd51d80b549f505820ded1434a6845cc4979aaf55249c96c7c4796b37948306874120296b5450d3637a4e9b93e4992ec7434bba2e99a8250ca524c979ba4e67ca592fd (by decide +kernel))
         )
         (br 135
          (br 106
           (chk 8 4 2 2 5 16 0x02849920c9d5744dc5666ecb2de9a414c7304a92dccd32e869ecb424d824ea5a544a8cad2d4385db059b3525652e6a26e4cd74c34ee5a20c11249a563a2ce0b4f04b91f1d4ad2d4ab0c53d438eccc4b58641a6737050b0cb3288f325608952dc87099274b7234a9acaec509525b94ac32b29d92543acda212a9bd2c52d2b3b182578892bd3256942489170564ce46095e2dcb325672536968ba7699a4e4e4791824e933179e89d0b324c9d61b064a27b69588b4c9c3c95e4e9932566c042749bd3535495824965a4dd2554822d4241966c12b420d7aa904797aaf08557a9a92a4cc32cd822ccbd30d3a20c92acd5279a589325c995d52513a205524bd449a93225c83549672d588495072d2648d13259a4ca12b59b19 (by decide +kernel))
           (br 99
            (chk 7 5 2 2 5 15 0x045d054db04254872d4971edfa8c95a7c83d91ea520409679a592e14f3982a4d82bd2960ea95244893d8950ea539ed364e4a1a549cc148fa6e66bf526c917a5288ca4b2b1134321c8f0de3c92e43acd82117a187b92acd5ab12564495a26e95b054b3385a92c89256305199ba97254e51e11f4b325397eb0c2027b5e860abc8f29c398afa18c11d656524a6ccd5d495415466e829bd62cb (by decide +kernel))
            (chk 9 6 3 3 6 20 0x0cd19c9330c5ea3c5093659867a0cce13143a6cc324d1e4c60ac11864399ead066c6496be501a1941aba4e50e76b711e4d50e4a8a95e8676796efd10680a32cb20a7e8f28c89ed448b23497232795484b6b2b2ce5571390798ca4b69a5843c04792caa7ae3395067a82af424c4991295419514e49382add820875e96ea7264205063ca6c45c145ba0a1d4bd4dabca9688bd25b0562845b047320c4ca544b582a4c14aa8d12a5013069629682ce5192a536bd5a8609fa930c9d0df28c8a1be4c14649949add9a17a57a3c334915055e2556a4eadc529523c93a55d2540821a251ec10ba66ab42f4a92964a53d6f5a58223d6e9358866abc2a6a245a5ab7102b4b04568816096f2517a1e60aaca833914166bf43050533537576489ece49698a22e96b054a5ebe43cc641f28caa26f2dca5a6969525439a91957569a08409e49ea5a3db06b217b19abac45287f1ed621821beb2792960ac96595712d4f5a2b72b426c7f5892acb087508f24086721c811e536498b72568ca2b571e51626c8296e8b478cb133574b54d23d2ec11419caaea682267a8b60ad587371824790620ac933d5e50cad2027c95260992955b9012a42a50223d1d5b8f20f31958b041628f60952a50379528160b243356e549412dcc122d1723ca9a18c99cbe536272f90792c57aa93f42048d5ba4a7eb340f2af4785119c20c9526d5e7940916c10e616ef930481a1b252633c7c97a528b9a1d6250a0ac10c167bf458a829cab45899ab712747519495264166a03f4acf5195b84195a82b04b558a3d7753 (by decide +kernel))
           )
          )
          (br 75
           (chk 8 4 2 3 5 16 0x0434c9354b11bc31f19456c3434ac425aa6087922c6ab132915b15a191e2bad50c9ce4f647a444569743c78648fc7ba7a82a52a09bc4f522a1e3d96272c92f56a7ecdc6aa6e659fb271626183057a619528f8c99224c23d2b61926c11866497a2d4c98aa7a0fe4ecb9b852b248f0f65787d2a51ec18681973982c9c4e53b1fca964c7413b7b2a5012ecda608872bc8f99963196a93723ac97ed3c5a93a2ae22cf70d11661cdd827e8c926e9ea0ac12a59624cc363a7c38a76619166581028f6095a305628686d29665cccb16a923192d4fd3269e196648c186a526ac14535355aec6203679dcb64ecf18e4e8bd264a524ccf9c826e808e27b49a448493280aec43aa47ca9ac70a98c992c36a90526a9eb548cc346193f3725a9b92786a444993e43986c760882b2450b056a404c94f5fb1f (by decide +kernel))
           (br 155
            (br 97
             (chk 7 5 2 2 5 13 0x06a94a2b50d4b53947c9f648b73dc6750aa48f08bab99282827a8cc14b645d5cf74f88b5049510e4a9246d27a24a330547a3ec10ce354c104339a8462c23508354c105dcd2d829377f4782849b1ad1ec13253e1823f8fb1c27d291f84ea7c952c47f21d6e1fd9622b572f42dd32a697a1ad4a40b043058eb11fd1eb5 (by decide +kernel))
             (br 90
              (chk 8 5 3 2 5 12 0x0564f247a4a3992ac10579ec8f6088f1ec8352af44c55a5786f09d2b60b245894a808954158284845d5727dfc8712da69154f93292ac51e2ae5b8f86f2748f4ad5eb7082a3d934f8f62f44cb04689524ca02cd21ca526253531688af2129c90644c9d83055b92516f152945059afd1055793ec164a2c2a4c58494d15ea7902cd58822503092c57a5283ea5a8f55d4d10252c944963284a72bd6090906f92d3c40abd92cb (by decide +kernel))
              (br 101
               (chk 7 4 2 2 5 12 0x015219a4ed653eb119a4c93ad515257922b72f414ebd354994799a07b3558e36b34f72455e4fa34133093e4fe2053e3e41326d7c9637b5793a2129892d7cac58e5284656252a5693831562369bd8e8f1534952b49eae1e52763a7c464f94e58eaf60c1426cde1be9e0f6794a4a51438abdc36c14fd5783fa2aaf3f4912a53ec9 (by decide +kernel))
               (chk 9 5 3 3 6 18 0x1390ad3c86d274a9254ad47a8620ca92b6aec110560b3452ca14f50520b3914282d0c54d5d8214250d3982b058aa51f29894a5493e10648d2c18f4b98a8498c151e2d2459e452e863daaecd016ca763a4c43a6d1e24c8f27a3d906a54f8c78fa8424d19aea12a884898e47a4e7254e86abc1582115c8bdd050934d8a94f8f6a11e55a3341a2cda098e80da453662a94e5297eaf429582285520c17ba8505478a13f95a2f4833341fc917c87b0f29c91e9160c147c98208d489fac51fd16a1578bb90f05284244f982982528892f4a550a4d8ed519a63824632af2a42b4f6cd20a2757a3db1ca592891224669229b2a4a56a89f0b648a4c84a5ac6899ab94a50ca531d270560ac49a9824543c95a52a2aaf0e6a914ac14cc1ed26c79287cc14f74541b559578af338af45936c129230526c72a67208cd4d82b8acb05565254f8448f68a9fc82ad214aa59ee9128233ab28bccd824ccc1244b18aabc0f757b0526c70f79998e15ecd3dd05609329fa186090a4c94a9f0994153e8fa6eae454c122c64e822ae45a9f418ab35fac922e2251520d1656525245554f92550d4d3449b55e3e7e8cd17f2290615793dbd1649c144490e23d26a13f44f9fac9608b115a449328ca721fc95a4c46a6c8f11e837c94a106479269160c145a4b141686306729593645a4a24652c9122a1115a0a5250bf55e5a4494a73f59a4aa72c912a399124fa8412a7f27d9243a2d52b7 (by decide +kernel))
              )
             )
            )
            (br 165
             (chk 9 6 3 3 5 17 0x02932d25b3d0b30fd9e47cd40de9b16ac34785b96ab330d9f672c294a2abb96a455774f71e3541ce4ab719a7eacc8f2d59f4305a92663837ad4931585f4c483478b323d9f43b7bdc2cd9f5708f12ab74067229b310a6a3e336d187015ad57b7d1c9c8b77ca622b2a3ce531598a69f26a992356f66713659a1ac114192a7224d536350da6abc4d9662dd5ea948925534af284a924ac912a57ce42deb3c6d0c7b3f8cd0a99cc64f9ab848aa450d5266b25317e85b4a1b58d1a1cb41634182c9450ce449466a0a724a9434e5820db2d4e5f2c924a64cc49c95a7ea9c13164dac7ec3638528c158d35311fa608c12653155d92b30adbcb3cabb0c27294d35314dadd6b1f0c3609251599294ec14e8a4ab3254edaa277619c860856b30bd478304b1479f2af499666199b611822729aabcad126cd2a4da2be664cd86d58c9fa24a8ea334323f39133334ed9211ec32cd6a16a8f192abced1f2be1b4f (by decide +kernel))
             (br 65
              (chk 9 6 3 3 5 17 0x1411fc3fd0ca0ccc5b91f3b05b8cb542d4fd4e8fd9482be525ad0ca1bf6e7590fd26294ad65b3d0912d6fe27a4c5825acb6e635448a74b5a189f1fcb5098aa28fb7ebe770509d4a4d50b5be992608c96adce86f70cf949298ca8299a775723264a2e5a882af4c913925aa8dfee71945d82157b9a3d6e4d45a5831d0abdce0a66891545ef19326c20b648c64b520abd03096d3e3f87f5eb2cc902a2c182aa7314b51eb7b79054542d533608aeb05735896f67c60a3caf5bc652d0c132d3e57b261a2a6b52f4c97e882d25334d49ca031d15e82a73196ad1c7b85894b290bd4e5572c6e7415a90d0af8496b393344b6e608fd7dfe9a4f6aec116e29b6355c9dbfb37251295894a4f8b52649f60b2e0a55c30662abaab051963dbdccd2aafd49593270494c158c9ea69c89d16248a661225aac4f74eb0450d35a9a7373122679f2cd0992e926bd8c824d1f2754493aa23f9f2cb55c628936096b3913147686272cba9dce0a32d9253455d39c3ced274ce1a7e905049ccd4d4ed3566962b9a73196ad3c9ea0a6690592819296e365286adc4ea1ac14e48299a94a0266d4784a72d548821ab7668a1b5ef94a5ab0524a2cd29295aa9cb24fe50458d83354e41f286b04d52657684c148c93692a72a0b26ae20b292745dadc86b056a4b5fb1f (by decide +kernel))
              (br 100
               (chk 8 4 2 2 5 15 0x0b54cc914951727c8b334aba6cfd15e2be8e8b8fe2be4e4f9160cd37a447f4d9fb7328249d4f1177355cb9bdd599c84e55e96d1d3327327659fb0d1434953916692b359e12566c5d274e55e15759937434b5398f9157eca429369b9a669da8619619ab3b99be9e1364992d9aa86c124a4aaa5398f8809bd29494272a4a447f37c1437ac4f757b54a181d8d695a4e0f7474a5254ad27599bd5e55c4995b4345d2549cfd4f833a863f539499433d96e3ec7 (by decide +kernel))
               (chk 9 4 3 3 6 17 0x08f354cf4a48fa8e23cc723ed54a52b591f247ac251d2719e3f95e99be5aa1aa9530e5280cf49298e6293a6aa02b11326ab345895a949aa61bdc12d65b1d629c822acbb995eb15e9522dccb04b557a6dcd6e99997290f94fb1d9a31ca909d2a51257932cd205aa18e4f99e4793ac124a57976b106393eb156982264af0df336ab342da521869ca82c1b68cf1be4a4ad4ef750c642ce1250d25132568d158b54a4b14093d84b7734787c9674351d276ac240957cb55229d55d762a6b6a53430b733f0f2502ccdf879296996a8e9db54849f294b2d9a1fca727c8b28e45adc254a5688b732d290b16ada4fe3447ca86a494352652d5489bd5e35448947538de2e72767aec4f96e24451d4f48942d537abe722ecd527c4589f22e1a5fd194e5aa7914ea99365294786824d5e9523c9b6a88edb52532c23ee633ea618735b7a1a6a9b6ae494a7095369320dad54355e8b22e4ae3e4f91e9b1396a94a5393e93489bc2128b9aa86dcd1e05a63a8ba1347b9a3ede22c9330e9e4ad9e5bc9e89b489263c942d52330d8f96d820a38df2745cc306f659876fb9a3c26a96d1d274acdeaf2ae958f6938bfd1d2b49d969f09b60826c933cb04b71f63c1422ccb2de2df314ad2949d1e4f96ee654ca4a4a94bdccd0ad32e521bcf78e8c152cb44355350d824653965c159e2643f0fecb28e8f61822c4b5177326cdf5330f3b4144aa0a34505504af1734db061a4b519476a695d1c5059a3454d8289560c9c8684349d2d8f6bb1cc4a99a43a629bb9c7d6e50ca6d1c2c696dce9b1f49cab8b9ca519a1a6654ca090f438b857c668e16e4e54e9ecb01754eb3c7b43aec4e8b69bc386f52c948c89692d50e637349d254651e1224c92a869bd5e1e48f6190d4db0562b5 (by decide +kernel))
              )
             )
            )
           )
          )
         )
        )
        (br 139
         (br 101
          (br 100
           (chk 7 4 2 2 5 11 0x10108367a9b2715e4fa0e67ccc306a2aecc49a902989fa4c543464fd4b66613f6f2827eabd2da3829a73b3a970f08632abc9f8acdc2d533246de235531434b54658ad4956784dd4c8d2a450e969a8c69ba8ca6a5a84a2ab157ca4828914a5460913ba0e4da672d2529990f27cb396aa5622529aa12a32c602d5 (by decide +kernel))
           (chk 9 4 3 3 6 19 0x02c4bb3142455e2744e93c7ca4582cf065548cf5d521275624cb545498a48adc2a6bb27c9d438a93044fa74bb26acf908c126c9f31ca92429d58af426e5a56ea5a5b4d4cd9a2a5aa2a5862a42a531496a2459224e932cd5e8a89f299b352d028e9acd4b5f252a3c9d18aaf588b12759e8d029e7a8aa52bd90854af46a93254491af8a347aec0da8f31d215ea9c5854390a52c57c88357c318a7daf265283194ef9454a5638cd2951551927295228f1aa18b5151c79638d551a7c52a0e9d5888f22a9e90623cbb37ac4a7a6ea1a7c479765382ba0c8b4faf44651e4ea6ec3608bb2449ba7cb757847ac412158ca49d9ea869aabc54e424789d8c953a3890c6662c167bec40492a2a9eb049b478b129e27a2c2c66623e028aa7ac1379192a6129388094184a3d6e1625b946458c54cc9e8f6195e159315434e9332149c266c3aca3b192429696e93a32b1153a1a63010afa584eaf52558ca44a58a5ec259eb5266a194a15252a3ca5a66a75e8a73140dac4b722aa5a66a1a7af99b93a141a5a6b2522a46499a2ac1a6cdd86176b14cc99135449624cc044b53d30e669bbe408352aeed27cc85aa4cc8ca7a7ca42d567c3c4495329b377c91929af960a862c4196a65855398a5a9ab050967852ac4c14d57631cb54852d0b1504b52b24c93e9db096154441c9d2da988c90eb163a6ec118250e42485622872198a5af9a38a3d855306199e62b06c2a6c2460a5af93567b05 (by decide +kernel))
          )
          (br 93
           (chk 9 5 3 3 5 22 0x020a9127f0f17a6184669ea933ca7dfe42670cfa7a8c56946b5098d4ef65aa769fadccfa2a99a42a78bd2b56a2b50551c3ecb790a1ea0a128c8f98096b5d4c4a399f271099ea033f16e4694b51a9d0c484b54663a9a90f4657a454cf19d86fd090b3d3f4d5f65a8cf5fc1c19a5d4548946526122c12b45d4cc89378aea5a2da4e92bed1950d0f10f2ea5a929bc54cc52ea0d6e15323b693686f48cc5253f53524a496a70f4247c982106c14c4de5b8a19f635d4d1319044d0602225252c63284ad57a474f950c989f3534d4525a27ca4e5a96e7ea6b2d17ebd9122025fb356a11b3551c64b0943234b598a4a50d258ca6afb6782f49d5bcf467a124cad4893060a16e51a323f868cb5fa9a96afb4cc92a66183253f6a70f61a3c62ca52dd7a58c44d0d3f28c3153f1474353513511a2b53f4678d66195b217d8b5314cd0c35aa3e9fad699c1cfd9682d59a5490158adc5aaa32519a6199efd8c8a1a4a50d2568b3ca55fca49299a1f707528f946490a12ad1358092154bf5075e9072a649b453351d86295274ec8f82b1c2029d26512519520d6a396f21418ad1093e52260cb4b1023a649d8088329e876096b50d3b24242c6563350a0d3e86274ad31d1e999bc0de917ca024b65206e3253ca1be582a55f8b314a1fa999ac04a914d4b67af924e9f84eab6a296a664ce6b190ada1c861e4fd3d28e9e8b59acb5afea6d1d3fa49490b72659b4728c13252a46d651cf5f28ccb454ca99ea7ea1c953526a9f93a2a69fafd67091b5cf4a3969fb297d82767aa1be45ba870909e93a4ca9b2d4ed437c94d84a0d191531f35118f4796d241833d4fd3b50df258a324cc94a1c860ad5 (by decide +kernel))
           (br 157
            (chk 9 4 3 3 6 17 0x0136b519efb4645263a9a8a7adb41243514d57afd4142c5f60634f0bf2da7cb16784f563698293d0c560a2c9b2325ba5a4dac45ec056a11d4b5825a8b558b3d4616319162fb2fd5208b24c4664a5b26ed22049351a66c17c892cc4b31322c5278c8b17db05071350992f63296c758268962cf2870509fa8d414cd2160be53b6114b4c60e5396e7e97a304cd1825b88f10690a968b5a9075faf4336a2368a37e8a35ab2490c3e023e45469a4155da1b04a8c1ca5a1e90adcfd9e8a304f9068f8c99251bf4f941e661823fa4c68bf44493f5105ba86276333121e29b518c97e81608b74c45a94681808c17c8fb4647ec95928b040c6428d6afd80aa223b4b839ad9f5315122ca9a3a023e44f935ae8bdb4c04459f74760a7a8a9413e45b99a60abb0105eaa5f22dc9f64a831592854d34c1315151254d481809418ab25fa263513e4829f25e89f54602b38f959cc98aa4c2328aa4369bfd1e873701f351526dec16286b4fc41d7e5995d5896ecd0b3519164d8833255db7b060223b013e47dc95354b4336a3196789b2c452ed2b31054f90e588b7a7d3f4d966c1a3827a83bf8d6a310e4fa6ca089f26d82bf998a790551a7d0f10166afc9a94aa3acc2fc41c654627e8687b3c33e32b79083e53f5193ec509b266a343e32b114252a1f212dcb354b543e5212429f6aa86499fa8385449ba6b0409b40a4efeb5d0c5b64aa88a92247f09f2fea29326e0e2aa9bd05fa1824da4e86c9131339f224c9b608c12b642bd8a8499368f1692b6fea7d0c4857afd13659b568e2eb7f2fed541e66c7 (by decide +kernel))
            (br 125
             (chk 9 5 2 3 6 20 0x026f434b5074fd35093a188f016f6364d4682a6a97370f949d0e4aa78b78feb6a86f99f80c1bdade6e92a7ea7be65a544b750e63152963f8d1262c1589314d4162c17cc94fd4ea8641cc14b4969072944eade4253662b1a9898b045e8bd54df26696b253f54e2420c347ded216096a66c94fd9bcf4608c158a2a262315f2a0ac29ac1d434e931a985bded433f66e50d8f47071839325356e619fa11252a62a92865b943a8be407957a4cb729d532124a244a9c860eb15e82fd52c3126bd0f957adda22b4a315a245262056eaf09357916488a1c1c6b3141cc813190ead282a530d46fd20e639620fe57a4ca72c4e6a964826e7e8322c992c4b716e21f268397754cb141e7e57b2421c739f9461fd6e2c51ec35aca4466921465ba33499696d9ba6a4644f96e4dd1d3d5884db1420f514dac458b1c3f95258a7ea394b542448cd8582668a59f3494653a2bc414a1324b19f891a1c664a045906912d6a6b7464a8a7ab0d0e6250c284b129df33d153839712fb532968623b533e4b15ba76429a8254b126687070bd50e4258adcad3f44b42e902af5b9fa4c91661ad65211992b05354a5aacf (by decide +kernel))
             (br 69
              (chk 9 5 2 2 5 19 0x13317e4053e618c35a94a37a1e82a3ca685b43c9f4154eb716620287cba2a21e5a8cd279923257f7f9996e82d0c324fe2ce9e5a85aa94f926f1514b4f224c16187e92c649ac1ae524a592225aa4d5837304d632571fd096ad3d9e192cd3f447498bf0bf6a8a3284c5609fa4951d1fd6acf0bd4256a21e9b60b0d1e0c1b99927cb3d150a74f69a145fb291fb2112930547454a724e9a14f19485157ecdc5459e3262a16ac933cf994c956e1bcb5087809f24b09612d6f9733f332e294992bb892a66465492fe6a528895bb548c9925aca496cf0cf998892fcbd2bcb74566e19e57c6439afcc994a4e874b0a3608cf92a128093f262aad4d0f414ad17a1c5f254c953a2fc183194faf44059a2d4a52f420cd284a3253df3054d582cf4790143d152bc9f0b54f452a3ea620ac14253acf083b0a7aa5a9c49cb3a1a5b475b9330cf80c9492add3d1594d57a9d7e8bd59d4b3e4cd15547592404512a57e474c55a884a2aa896b551465ad2e86b7232233695e84ca4592519435ac9496a7e0b52dea6c9678ad2f46b5fbf652023e8ebd2a4af274c550982418a9182b693e5ba0c56902a151c6427d4628cb32bcb780b249e9662970126b194b5094a59e19e60a7e66bf060cb525464a167c1433d338c85bbf49ab06030f6adac7c98662861ccd430c133cbd2a6664ce5b6b2a6378965b9354cc73678cf2f5274b5f880d2c60a024850952696cf30d6b07 (by decide +kernel))
              (br 181
               (chk 7 6 2 2 5 15 0x0d14051f2dcfd109829254cdf22869347d84539f25e8325627cadc7cafd9a27ea1a8d6a2f4cd2d4a333dfb292029691529e52829295e850e4a937cb1c5b86637899c3cb723c0fd226a34996a66808fd94a4a1027ea0ca12366a47b3d46d51664fe32638d18296a5192d6486f7c9194d59e4b50912d4d58ec92ccb583863b24bf067949a24eacca31462b462a8cb52ce52cf7e8c72bc6715e5f8bf7ea8daa6b (by decide +kernel))
               (br 53
                (chk 7 5 2 3 4 14 0x07e8a9af67ebf4145e97b92ad46f0bf9f8075b6d06a6bf59e662a6bf51ef70709e4797e5794a1fc8f618bf83a8c0da639f2548d17eaf505499056199e0b192b0d6a23e94b2414f8fb1d296493ac32d494a329ab3c1dd7e2f9120b594902c90c98ab45864b53d4d59efd23e92a025f8809633567b55462a4174fe579bca52cc7c95e39a4ca333c2a49b2fcaf245aa1529a9fa9328c9b63b246799263ad60f4b (by decide +kernel))
                (br 77
                 (chk 9 6 2 3 7 20 0x04847f47d3f43c27ace87ccc30c9e3f9aa8fdec304fd4064a90a6214e57d0529562c127e7cabc454a558ad44f97e8795352e7e12548ad261a1f3d608914050f4555e465154c48a9cd6b4d12144a2a6494a60bf66e17e910bda5c94fd22a448da39ad45a94b92a427eabe521a49f95ef9465290894a5215ebf53a24444bf5251b49d048d4e3ea3a7a2fd3f4e9474fd8a3f512c10c52c4914191a37abdaab710a48a9238a0243d5e10d6a27b37524335425fc05823f8a38de9aa7e9d17f012c4a9066c04b15097e82d347f6a85b1bc99a523fafc23602282a68b52fc8d99c04c58ca3a9a82db131994af49a97e94b0dfa152f92d47e95e1e582589526689faf56b01061cdca53e6972912652d374a58652cbf4fdf31592a3c4182bcc7778f8bbc7c62987335f91e1933730cfe214b343c99a3e4f23c239aa599fc64a9c4ce1e47915275293fa3e9f9255a89d23d8247c8f1fd122254ec3115278a707caab4d3f541b9b0692a52b7cfcb38fade96a31413e463a8210ec97e96b01aea2a9491927f29ba9773e4d52d28f9f26ac645993ebf1328fad6421f2b4d067a54e1e4dd1917e8cb548cbe4a6b2419375b0ab37743e660c2b05759096b1f5a60a2ccc12d4599bcb71772d91e16254857adcad64c542dd9af920a5f992c139915305773f454ca51217730b048f63a4e974314159e661bebe5dc90d4c5b589a987ed4e8261acf335f9672fcc3968c959c4f57f5357c41d1ef649440826ad539a04de5b85eabd26bf05799b354b5252a4916ab2464b1e962748f495294c4c930d6b07 (by decide +kernel))
                 (chk 8 6 2 2 5 14 0x08fb54c92d449706b129c29e9a7e85f0597ec32ceb09fa7ca52295294d5aacf1927c97e678be9319e5e8f92d5199283094e62b2424ac93e4e65eaa4166c928e82495627cb3429ccf51ad6521254e9624aacc67a8c62a0daa5cc83050b04832a69a7ea4cc39badc539350f94092d9e19e7cb3413acf2f4b139b04c70ba5b96254a0d268f0b72c63e16f1f5190523c5b91f3e439afc8f6695551ca41cd6e5295261d0551aef370d12964a26ac128d7764860da48d4a48f5eb1d2743 (by decide +kernel))
                )
               )
              )
             )
            )
           )
          )
         )
         (br 130
          (br 97
           (chk 8 5 3 3 5 14 0x05b96b3d3145342dd8264ce430672d58e858a3cd51aaf721e3c9f6c132484992b6ad64a2755727292aa6bb064c367292aaea9bdc4ead6321aa9d09d7ca12589a2bb2d6533f065c652d4846596a90d4dee15f84c967a28d574c4a5b1ccb27e98ad6533709cc34d59e93f4865263cac4b44d992a3638995d96a4e82ce96b5b1c15b2d274994aa4a8ca42bb6a82ee6a9bc6454e3a4ca6a26a64a1c951dca525d461bd630de4bd7cf69b6081eed69b8abd2d36c10954ea529090f304b59faed6e534aba42d514dafb1e571f (by decide +kernel))
           (br 157
            (chk 8 5 3 3 6 17 0x02929ba1e51966cd2f4b508ca42b1a3a6e25b0f9e8163434da9f217b887a3a53df293863a6f5153ca38cac453d2722519a88b7a768e9b9ef4349b04688a7b057a8e858b36529ec944752951d8a28e4ad4f50deec129e8ec95295ece424d8224dee62a5292b2464a5a9c982344c18e8c52c61e928504b12859b2929e306d29cd1c49a4abb8c94321c60bdc7c8b3acca429ef92ccff4790b54668a79466ab05163052723b554dd3f7d8485f2c1538d51215388bb7a6e6ab04cd2d4608c753d216a8b5abac68e24293b04c9095c353160ce45b583437b82f5826ac864a06ada5831d9ea7ca689ba251929d8211d68a428923b394657610d5a85a94f396093b1d193272ae2d4412ee72b78fbb49ab1909f60858a953a6ac8490a3337a394d5a496cc5499e8cd5a4b523b2d167214e652b7 (by decide +kernel))
            (br 91
             (chk 9 5 3 3 6 19 0x157484910b5b4a62a09599095e96c34276aea5a132913a0cbafd861257d6b0a760a133d31ab18a69f2912857664983519c96198919554b0a3b3d29e8227ab115ebb33e862f64e9aabb2ccb796b43672255ab7316b4a9074302faecb1276c24e48b8685da548b6abec86cac4e95e20e4264b2e8e5fc45ad4cd11a5aa624254341aec2bdf25fe62fb29c424a72d56264b2e53271416a89cadf1d98a5a12a41c24b529c16d4ea1a2c1913e5414794f09b0a1a6aaee4e1cd5f474a6a3b652c28e9ab3d26c4f551466d62d53a5bcb16aaee4a50c2972584a2c8ca6c24c912c64a494fe52d4ecd2ae2250d6691d96a12bb11620ca749576a31161336b275764d9272d31947686b5142434a339948aea834d4e49ea8ed50a2a1892944a72d50d66a722becd136b52eca184ca6573f060c354398a429c89cd2d4152498a4b3f1f24753f495ab43a89250a320d0d68a4a5a886b06735f9ec3c4a64a538832746f29d0d6089529d6a20c52e4a87906a30c920c6f6a8c986b0486a8694ad4f6084ac4a3929129eb545aca49d27a53af694d1d3634495265210224fe83849a213644a0cde2de910f6b1136c192b54a706f284992f64a448a72f52a9d24ab529a1bd830d5d81bd6235526710af2edaa50d572d6529529aa795c7c2956a4e93d4a43e5625a93acb19aa6cacfe6088690958cf5194a5214995d1bd572af4314192aaf7b8f82c49f5ac652d1316587cabe723e68660c84a5c7e8f37 (by decide +kernel))
             (br 79
              (chk 8 5 2 2 6 14 0x13749c62a7a7bded1f10d31d8249f2667a732b029e3f7b49ea695c942622b37b4d5820f6c152c7c5acfc6a8d595d1d375726e1be3e5a93f2fe9bd1ccf7d8b357c55d213cd1e57431191ef2724537608a1a4ec12329ba4e8b5a9536384666f47424a398e939589316a8e838b553731e5747495368f28c64a7a03064295cdd8af92749b8a708335632794b58e18f213f8f9579192647f4eac4c9a386488c9468b484a74249760c9d9ecb (by decide +kernel))
              (br 103
               (chk 9 5 2 3 5 19 0x09d10d959fc8d1924890943d21153929f6cd40a1a24acd4ea4c4eaec3d83da9d212d4a5459257d89ca0c0ab275da5725256fb2d45a98a8b0670ad0f49d1695a9d3a0f65894b19117571767d8a795ce61ac124a24b1960a1290842b0424f6b3d8c59587f5d94345a4429238c25228d1092ed229d01c687212432968a727c91a95578849f69150c890fb42522bb5686695b2b3ed1923a4aa728ca4a8b12e831214e4f646a32af508a491949e8e4aaec815880f695abd021ed42f90cd92ac4d123293c2566d5098b054e102bf0a3c651d49d2b60a9ca54583788349d2b5394ac11fca1275261aa91224a11ee4aac4496ae8d15a589fd7614e2f481295828b08d2c64abb5aa3c2764a6aa5a94884b04d54964e13a494834092a68a1ac110d35a4a94ad63e12ec4aab194a6864e4d14c61e474c54b5352c26aaa719068c94d729157a98956aa525464b1f1aa53a7247cf65ac3c565aa948b50e6d54a6bebbd0e96107254e492a526aa732706b8c841e44a73564f732e649c465028f5fd3c92d0c9389ca6286b06a30f1433263a96a6a584d554e321ae52287214c61f4b458a112a9cb0424e955248f435299687f90b44b52be4d50646693095da8caba720c558a7290ad652848b16a85aaf5094d53a608b54950929c28d6a20535848694594e5951d14a40c352ec1060cc5392a72d4d4b186896a62b542652c99384e5830d354f93261ecb (by decide +kernel))
               (chk 7 5 2 2 6 18 0x04349b9096382123b4ba6e468de2527caa31f48a4eaf2a6bb084d347e2cf2b49cdec729a689f6849fc8fa4f216a9ec182639ab6b2ecf67d8579767b2d6c909157b067e4a66f3914f958485aabb8f8f72d71f4ad5e2dad3b55531aaaf5bd829bd0c3e5aa2c466ab46aa5614e95a133f2db06d249d2b284938d595b058e8f (by decide +kernel))
              )
             )
            )
           )
          )
          (br 148
           (br 97
            (chk 8 4 2 2 5 18 0x0b4aff5f4c4cf2be4d92e325962aa4bb2eff4719e5d997072967d9413ed4654c5f9365bcb42d3674c53d5263a2dd2d6ad2c4947f28daa8abed5228cb127aa14d46aa2a92bed760d664c94d528e3214b354e6a905cd25a593653a8e3ac97e8c92844b60ea5a4ab1162cf5acfc5191d314b75a9734b896a12c92d58e27e7cddc9aa7ea0d4d364045197e648a950a02d52b4a70a32a5654e60253992fd1017e95ab51fa2a2a93f5925ac9416253acd524d96ab7a583f52e5acb4519ee58c65771f11d6a9968a9fa848c73f5392c463aae9c9fac98388ca963faa67e18e7ed44475527eb263e9090732d252dc2c4a13eab25496f3f47d6a48484a72908a162ad59f2b0bd569965197e5b9396381a33954c349fc64a11467b953a598f1f04dc7ca550c84bf6a96b37 (by decide +kernel))
            (br 103
             (br 125
              (chk 7 4 2 2 5 21 0x034441ac4ad46425562266a9c252216333037a45625bc544951a5bc257a28e9d2453f68aec2c52229284dde563faa6a59531925ea8662c1e66afa7eaf0832972b424ada399623e4a020c8b388f6f7689925095b434ed3928f0911da1cb533116c58388aac509324ad9fad44395efd0162c52f55e5ad4d49054f12b1294812b4f9b6a93438385eaecaf525513de56a5a7721 (by decide +kernel))
              (chk 9 4 2 3 6 19 0x119109a98e62d9254252d59b346493d419a226441bf49159abc46527bca7e2b4b67b93f47ebeb525a9eabe464c94f64e1fa8fa0e7e16b1fa1a8c3dcd53f54351a5c8a9aa24ed1405433f56a1073f51d2d0b74cd9af92844ca8e37942b53de320b67ea6692b34af27e99835cfd06a33dd921229950d3349486a3299bdc46546fd1193491ab55f8af2d52e8b0a745632455a20b1669431911567d9ab4a72c99285191d0a323c96a9e2e332522b391164796e51d0d6a5ac24546b0c94928b58ec05fa057b26ce5ac961228cad484b729d251ac1252657ea32c4a7468f92da42cd1922d89297e5395a6b48546fd0fd3d95a54c7e902669a2589ad2151ad63e24a8b51e674b21a8a8454b7929fa90ad6960a35aaa299923070afc354352d6b390b1c1cb5afc94669614cd5151a3a5251da5bf5921aa58b44839015b9326496249d2e56ad42c61b33192fd968a392eb51465e99a1948125c4b6c24767ea364bf466b542c4ad4d59a324bd524b15ac96333b12150da299a2a5a95a091b5c9e122b25d24ca185d28c932451a93c1c28c8f23ea1b9932b724e5a88325532264b15bb345aab468a12345214252ed5083cd55f418b55ae87333f65a92816a9966adc2c666d50f72d67f2516a8fbf632bb16e5995a15cad264b719a7ba4c28f4b5ba2c97649432965096252def250a166b56322674916b255dcac4ce8e80a120b3ccec298a3a405ee58ad54b454914941465ec9d2bafa97096483256a2ce1327192324f9a3a0f33968c951c7bccca30b5545ee53c9e32cb (by decide +kernel))
             )
             (chk 9 5 3 3 6 17 0x0b13343ddaba18639eed690a96485429582859a5ae964b563330c7a8d0632d513657976fd02c4d11daecb32a4a16ac1c17a48aa49f9434e4fe41c892c4f947aedaa7ebec50d527e82bd1f4fcfd3ddac335332455e849518f9fa9fcacfb6a854a3b2b3ecfd83b24638a1ce4519a3072652554a5a0fea37e8934b4cd41c2b57b2525b397c84fc8f54b4458a871d054a3d7a63bed370f728c83c3525af81a248a4cb15489366c3466c967ec90bb24df24b87daa44cd772d152fd3367f190f92865ab7c848c90eb28b12849d34451a44f94de5a4fd073e59a50c873e4b390afdab3b0658459074d53b36d608f99c9d22d4babb3682262cd20d46928669fa5191689494a96a851b442565a90aeca903ba6d5e688d154b5542484a311ab115328e6e93abca912b848da4e96923ad1244a11268707f83ac5527e946d57d82042bf4dc8a929bd2c49d176b7cb34a93ed3b5f87f2446d20248a2c59883985267d916a919a7e91636abc3448b1fcfbb9a8c408fb83a76458a5a56933eccb0fe8b0a74ecb67d916a32fc9da2a2548696ac5522d6a5a8ca94ad5f1d648a747c4ee0e4fc7f0ff4b2633bb789dcfd4e8fa8c4947f9fa3e57ac56ab7 (by decide +kernel))
            )
           )
           (br 124
            (br 99
             (chk 8 4 2 2 6 15 0x0465274851f50c50d4d4b63293a42d506f8a830c55330f6a1c3c8f09b23e2abf608d12ed336a85751837cce0e53cd5a380c2c13e9467d9a315182a4ccc60946464a19663d91a3457715a7c950f3b1217d94623283a8c35a4c9b99860a4c296873755e2a24c9b5389b29a9b93b4995ab11aacd48419aab861c194f338c853c66428eb2e8e9f1318089ca9b0f9994b08727d5f4dccca5c566e8381e52d51d4c25a92d06be9ca6abb19250aae28ebf4b296177599a93f6b8f899a6f4b2c5213ee8ec3 (by decide +kernel))
             (br 155
              (chk 8 5 2 3 7 15 0x028e3f7316f92dec51a324ed052128692925a6bed2b32c18a6aa3ea32de9a959f616e27d467dd35351471f60887a8333455964f50122a8ca034d2668ca6a4d56280b051fafb0c908af97f214b4cb9ea0214e9b8f8a5b245baaf0f0b79ebeca7b2c47857e666f23e329089b25b3d22d3387b04518871acc1a5c7cbf61d4c5b98665952a786695eb73065a18acb998af52d339cac259e8619aa5a66cb19a127695665aae96e61d3462ab258d0e320f2cb2846094aa5ce543908c92dc5785b26cc35bd2d438fd1c909352a6a0c648cc9c90ace3ec9950567b7a8f431154f890a7d1951d5d824ac4057ea09471919a55e9ea0c852d6a89895abd3245097e24ca18089d4b44fa8e3228d655055757490d0d5f8ab064b3b (by decide +kernel))
              (br 157
               (chk 8 5 2 3 5 18 0x1411f662a82484a329e9aa5aa0afc90a82a160d0c27cb32869328d350e2a126d82136bf5e84fb04cf7dc945f9020589464ea7ccf47b04264b126cbb24c9d6095554afe3a19e5ea8e4fc8b49c4f55ca34f8aca3a5651d5d9469fdd53ac18c89aa66c166851b0672093608f2a1947193ee4264d8415e7e8790f4950743a4223c40916935390724d7e41c23d26278fb43ca145b059e27e33e1e49942c118287b1408145b059ebf1014382ab059ec951856c648c9a2a1aaea0afc3065a4b559226328f2ba5693947c3d7753066c04a99e8a7a86bb4f433eff33968cf4f4cd1772d958939469a8bd28d7599b04a894699a02cd26666aa45d93251a672d8c8c919e99cb467a5b199285e95a51a7ccf33419f7f4969f2d0cd2cc2953248a82bb24e9ebf099574ad5d8a8adf434994367c3e42d5 (by decide +kernel))
               (br 163
                (chk 8 5 2 2 5 15 0x019e5ebed5f26e67431f7070a1b04ad2a51e0cb27563338ea6a6480ad67d268616c60b3cc32bd97338c8c15d45b9922668f55e32cd0a9b4cf64e8fd8433df69f833d97338ca0e96a86287194b63e02dd075d8cb364f530b75d9924253519261943a9cb4bb8f89fb352b29327056977552a4af32d9b331697d9864c94b50e672d8cb544e85da768665895d5d432ecaf2dc2a4bb2be66cb6a86196e658cba1aded554e5b21 (by decide +kernel))
                (chk 9 5 3 4 5 16 0x05064e8eda493a728ad7c60850a54bf5e8a312525a6c87a86bb176fb24ebdaae22e1e305476b24e8f8c1b5d86829d0669476b12a51aec5dd364e9690f4f4c59587b26ca0cac0df4187aee3e90b54177334fd357d858a6a4d5339fb063266a4e1774341c26777a1bed2524e87899aee0e9f8bba18bf92cd4266fba1a3e8c943938aea42c150cfb9ad853a13a953344d55999a7b2d0b796a7a4b4cd2fe6b1f25a80a932726a27ebb7da5b2518296aa225ac109d60b366b1913350d55a592d4cc4cc65762bd97216ab3c24a68a865a13707879f612128d831926afbb093d13a9519e99a7b2d1365b92d1469ecd5524cc3cc3d771f11f6493f7d97f251519fa829aa5b1925a275425f8bb4ce83216a92d46515233332324b9f63561ec105baee1f2b47b0c9ea0220ec9083b266a5da5acf9997ea18496966497696cfc96cce3a33ccd24aa5adea8892b3e673f8c846596969862be0eabcccb790830ca73467a304d167ce467c64295079eaaa9c8a8aeca8bee86a094ea7c849e96b5443557d0df6d5d9f73d13a5895acfa1cb46aa722eca91829b61a0f33878af0afa592d494495064f52d60dad467b0c14650f4b6d615f496966f4dadc518a34da1e13a9b29c649424da8c7360b0cb990643884932b720e86928b730c68a429993d3456e61c3daa345434957ebb8f86693950d25518b095e99c650f45dac304ad11249a3c37b54a38c9434e4d587aec6688351ace43ca120d762ed161aabb908935fade4f53 (by decide +kernel))
               )
              )
             )
            )
            (br 100
             (chk 9 5 3 4 5 15 0x0101519969c9eeb50a332cfb7ba661367da77072dccb28ea2a910f1bc9f0c6b12fe662fcb128e3e52cfb4eca332deec110151982fd0c64ca764ecb74ccc3808b78f8b75784ca24b72be2568e11f51ccd865b81ad3e5bafd4b9dc058234447d473ecb68789f99946c15889313b96a8c51a5624d2b93b05ee2973909747d464fb14a8861494fb8cac461a76a4a3ef754b5418347455627b953494bf4d83ed2530ced469585393950d07344fd8a8d54e4c12a4a329def3b06b0f2a99ec9dd0d827ed1d2621e4b9364b53103ba567253a4a98946971f013c7e9a43d6751d37331518f8a32b61b1c18b072c56a254a312b8ca6a93bdc2bf332cf194c6bab10c9d36331f608a31f665a9645bdc262f71e552c51871f9c9333dd0f15f7ba7c262aeac6664e5417bb049cad6762bab1162609531f5bc34b4a724a962112588991f6eb194d444ce582cf (by decide +kernel))
             (br 103
              (chk 9 5 3 4 6 19 0x12d0b528e7693d845d94b2fd432c6769e8793049996a5692a742c53d5fa8e9592b4edf6d516aa9847ad424d3a9da8dfa52e4a5b96108b25546618b747dbd4313aa98116b54c92a9da5afc5a9532d4a5275fa51c9d5bbec4e92b5b9fb2d292aca66a1c3d8213387b061b3124e9593349d3b4b5472d5fa3f5274d495ab24bd540ee38a8e8b3490621e7da565d1b47b4c8a1dbd12b510fa4a8e4ca572d608a3a4eb54b4b75885b94e95d654251d2b4ee1a2873b2852b32d492669394b9dafc9e9970f6ac84564b76889fd66a62945da770d35427aa1cccc3495aa277874cd3524e1a4cd96c187837aecaf294b735424c9d284d56290f1aaa12d42953b215bb05f62648fb55532b2a5a7654e8e2de3e8ab065b391254796e519aa13fa3d4cb6a92d513f57c99974b74ec4c5164ca1aa5418b707d4ea956a4cd4222c99a0e6a0fb332d4a72649f8f92ea327ea58b6a4afb55c4792e44b2e6695bdc0fb3b518419bc7d294995d85da8639bec99498752d4a12ae55e669945afd8215ebd28c529324e97a184b72947d29c0de9d388fa3ca3c29d06891766194e972d95126299a4a4c9967729e1e51b046aa865b851d354343e9265cb4295826596e0a34f8ee3eb04cb4ea1ab558c644ee962c6323053218268cee5a2ec93a7e9ac64838609ae7f4b16a508b128d4b2fd8268cb6a62953b2844ecfd4d4a122d2560d2c5ea4a9a93261829676a32fcc37ec65ab01 (by decide +kernel))
              (chk 9 5 3 4 6 18 0x08ca57494e46897ebb151047ac57a92b053f27f418c828cfb4794f87b04d19cccca8cf4f714fb49435fa1ea4c842d2c15fa43011a22653b0b15db45f617a9da5a4cac632909513f6034709d1e4b6aa47ba8df63073b1466581c563759dccc305464dc7c7d84cd59a8bec836095163a5b478c93b0c126d169dafe024eccb322a1099524a59dafe429f087bed768f91f149a88835da3ea36896221e4ebec8fa8d258c854c3e4280862a02a09198fb057eb72729ea6231e2a5bd4f0c1af9ef411477e897659ab2d0cb54e9e0bbb4ad4b39ee9b182cbafc640debb2c5828a837b0417ac19292abfd7d4d4d8c1534d565c3c4d9a27e8a36aa2abf998b596e989530f202bf099356d65ae6626399a9953a3cb42d4d5808586b24ca8ea9bf45f96b25989315bd2c28479609521aa5b932951aa4cb065a2dd6b39185a58a364e669a87e98ea9a9e62296a310db5bde73198f8565159caec26672a9524afa9251d2f2d152bf1396aaa658939053cf67353133afc361e275153dcb15ab044e44ec7cb524b3387a8e7b8a55f830547398688fa8cbf6ac667e21b4f4fd1f14d469aa4c88ad7df6d12be182c74fd63190c7356beabc8656c3 (by decide +kernel))
             )
            )
           )
          )
         )
        )
       )
      )
      (br 133
       (br 123
        (br 89
         (chk 9 5 3 2 6 20 0x0233310cb55ca8d26534328e9caaf2b2f6aeaae1173932ca731e3233e63ce57b82867a53155acbc30c992d442a2d9268cb41fe5a1fd261fd9f2708696a9911666ca59207b4554164c34346865265f29021ac3334e77354d92ff9694f5cc27cfe435925ad1c86cbd4313297ca60a1154e61a4565242b24c18ca0c30561344fd2d41274caa4a764905325827e845b1a4f5ac34284ad89a1f58992c70d12c5325682b5938da4ca65e064cd68729434fe11b052128ca4a94ad49c860c352929c8397856ca686475272660ec95786896b2f5842c64a9382056ac92769268ca483d4d9f4b024d05648c9445195ec34a7a9295ca4b1978c94651115b292755e4a50d3f8b146456e0a0be7364a228c9630d4f8c912ba39112b49997a871919b2d7fa5c8894141458b1d4b92a5a4b525838424b192a3260a745264a8ca5a9abfc54d6f3f6a23465a0bd3464b351fb49a5ca415b296487b52d62c7a186793e3f499849829d0c998a230d2972993afc0934ca5f195e8bba5f4b6094b22c731394b532cf688494f641843c9682d10fd0a543aa4cd689828ccd52d0f64c90609954b44c930692575579acbc2c5515e854a65a228658a8369608399ed932b7f94d49422da2345625299343068cbd4358882a727b64d6c4bd8246962529934b6387fb240fd89848639ec936494b2b042cae12ad475190812c40af26c995a3ac1446a70f19298a7220e88a32929e53e1ed2d41d7e1facd10cb549465a72ff53c66b3e560fd4959a88b3c1ec5329d9a25d6a9f9387e923092a41cc8b3b92e3f54ec92c499878a4acea9c3c55d9aa4b3d4f41e96ab (by decide +kernel))
         (br 97
          (chk 9 5 3 3 5 19 0x028f2515626697aa4ab87a825ac44196975493a8a96b1902269b194552f54cdc8aca48491236a0e8c850c24b141d3a15659c8b2ad4d87c4414a4baae3ac90b7d0d57a5ca42c69aa1ab72d0978494a1fe5337052d5c9243d33324a54292f1925e9ca5a7eaae99c1d533525e9c8a0ad4a8a5e0bdbdcce3245aa53788896deca5a72968bf949dc7f4548b0becbc25281a0bf5114b8fe4c51545ad5921964eccd2f0a9216664a65aa89dd630d0d594a4a25e22d7f294565a0ff29455f6252a54bc894566e4952d096cc5394ca95158793150445a723699e17e9952c9422ca16aa73294542932dbd85fcb5169cc1d3a0eea3bed0508ba1c3d76d11054392eb0a3252420e5e64cd5aa7f88acbe1a4d413b0f414fb4d94f250bd4353653c66cec11f682a323056a5584961252cdd2d2751909d4dd4a7eb066a1394655154c44969fa8ab242f96a3f9fa41e6697b061a4dc991f61ce0a99b044de4a7da75a29f119b991d4552d156a5c94558fb5ccd13253e3fcc4a624a9889c8eb1d0f29cc95196093924b51456229f9b894a7292a6a96bfc1267d96aa08f2c13464a26ac18ca5a64a7e862aca1a96ff99898d9d6b0bd56931535aa093526d66f2feb5a1c9b60cdc2cec134537332623462a4d4956092d22a2ea93934988aaf4c934516046674dd0e1e1a25289bdfd0560c9452849a154d524bd21d83192ba1ad83608359264dce6c15ec4446993150b129e96a0a932997825682a4cbd332ae0ec7 (by decide +kernel))
          (br 65
           (chk 9 5 3 2 6 16 0x043c574652f14a8ca0f3312e578c9465025484b95f332a5f65f94e445195d8d53f48c89993c45570d02c62b735db441ed57505332d527608cd2d5920fb5794e4997ec127494b34b7a3294a4e465293e99a5fad50208f27b247fcd4bf0bb2797e5f18a8890f6a855cded55595786a241966f998bb43d327d96aa50bb15c9321e6ac129707548fd099abd265399a5a957445772949da353094b3562232a562884b55765f8af4bcbf25d924cc5a9294bdf65fc44122cb579265f8fd2bd564b5414456ac92c655e6633e5f198688525e7b0f63390f2d71e9b24cbf048afd056a89696b294459e938a1b561ebb689dc5d9425395e14349c1f6870f28511415765a95ed1678bb4654a28647bf4a7648c511ea541c19337679fe3247f99f1114eae324a94551e83c35568b0811ec7f4355e5f8c1222d14d5f6304cd25c15799c358247849b053a5b1074b52f8688726536b509d68882a8299c1d574b61a7f589194550510a4caa48f2a63f4b14461ab50a528952c10b64b8fe82a4d9224cc97f854c445a8994ee0e4b5fac90b549e22b11521b49bbf5196693a4798a58cd5569f (by decide +kernel))
           (br 73
            (br 79
             (chk 8 3 3 2 5 14 0x08cb045f91925c79145096099a50499bec6399a54b45119dac4889a250e123daa64541cc976088f5488f8ac44275825691e99aa7097d8689e44ec257e15b15053a12c1454b6a9a844793afb22abf1fe4ea5e32bd17e22a8b25d331fc5b4088696d1e283154752d41d394cd8e2a453a121fc8482e6e2671d4652f49d097db041ccd12ca121174363c550725d7ac90732744752b2da3c848bd92b1ca19fd8214a7f56893a7292b0437b1c972760f05 (by decide +kernel))
             (br 104
              (chk 7 4 2 2 5 12 0x0991fc92b54a50c145656459332c58f3703ba3cb117d763f897cac52a0e54cf2bd57bec608a4a464e4ee22849074c44ea8652285155e896ca5155281e47e949332d4248890b1558afc5094e0fe854bc44c24cd5897a528a12f4a560c14529155894e7e88510a7e92b96c1c9597a42c555e2961fb159bb1c979628aa9d52c9 (by decide +kernel))
              (chk 9 4 3 3 6 16 0x04e95a4c82edfa66a2c9497652a0ea14562229ccb1fc2b5161768b48d3415aaf1fcbf48c543c8af48d4e12bd066a2d7b0d12d4ac2ad3b87c44a16a91114e8d2ac4461e22ca78c850d1711b4a5c3fa1a0ad9ca862459697c6657150ee459152569922e32a541d7aa90bb4352a1dc65ca50925d52223494dca707784d344895e3fa1f1541d7a25d310518c84cc665292cac4ad2f4a47fa6af44c8fe99c351566ac45583d94e97c36622ae2a256ab12a3ba563fa944ccab1bcee95c1c2f49ba520ef0f99cad0965a5d1522c43c739592f4591ea7548a90a0bf57a54a9443d1624551137a195642a2dfa88c541f6a0a674995c1d5ec9065c557a538bf33484d34669aa42a228922232d435ec54a5588cd1bc5e9aa4454a9883d15c772951b0f1118795eab5482568ca3e2abd14ad550888a4453bf4a921484a2243d2f53cc45051653a925253788c559212a42915254de99b251183b1c2bc4aafc87868af5aca0cbc505395ad7aa6ccc9b9f617ac91bd5e2bc81274a987d4c7da1e28662849922729582b549ca322329ca3e9e97c3429f315355150553878a929e92ababd8cbfe5629295ccd254c429e3254e3a92a636904dd4aa09f5092540fd1e87a9c9bcbd7a2670f2672f1fe76c926e378954de662f53343e4a19c6f1f47316d2f538878febd8481c51e3e8f2bd8ca844dd2f5385ece64a324b1274a184c1492a328291584afd8ec1 (by decide +kernel))
             )
            )
            (br 153
             (chk 9 4 3 3 5 17 0x043c9f2bd2f23d0710757b3c41c974653e648a123c26e8691e855aa7c9b91e976794ca510e3793a6395e3ed825f88b4ac88aa45acae4391e1428795b040ff9b94d0e972fd7a0c17fcac7758887a96b5214a925c344c75a92e8f2fd4a444c1038a32a12d582bd29410d625eafd3e1628c94cad16238a32146565461a56b34af2320b76b9baaec1254142c1234a6478cd5fa7d9e22d2b3041c61a9f31c6098e949cc88a534152d2d83a6ca79926784b4818cac44bd2e25c861dc6b2567357b24578cf95b061a25626f2ba7a5e6f5484ad478ca5c438e64794efb04b9fe9e2569726d9f375e89ca82ac962a6cac132c995b54778781627337c3c874bca563b2c939093f48888ec3d96a95e9aa08f2989494d8e65a56c9035c4592ff111629923558e4f95d7fa2662111534b529ca6256a92f5974f0546734f95ace21e223b9170f1112a51eff27d2e324628cd4b4fd25d922d48527440b35623251947c3407ec36db81b388c94d2bab91e9f6784ae723fe6288a325faa4b50224e2a94956abd22c65b1d4a4b4cd5049ca825e9410e67725e529598ec916a66a72a0c460eab (by decide +kernel))
             (chk 9 6 3 3 5 18 0x043d7a47b1c972a4848a163a6a9f19a5489f23ca98ab245082166e9f4a4972748f5ab3c5896a5e9520d123cad8a8a4a1d2e83af45eb3d161feb119e5aa327fa82bd2a50f9585e8ae3059f3717a45bfd3e21cbf1ec3f48f8a9153d92543d394ad356094983af58e9b0b14e92b6a8ce2529d285054443b8aed54591e0c12ba3c223157db3c4553a479370f05fa4a5d7a43cd5162469bd521ecb163aec5691e264a1b255e4b95221219234c558e9aaa6bd4f86723d4e1a2948949c48141ea6af67884b54c90ee2c4c93055e25e6f26e93d4d4e4ad2f0d1824b88753af40d59ca1294a5b5337864a1e6f4797a028b2656144fba99bd4e3552d4baa4255191ed6207daa48d589bd1e5e8fb26f535390ec7658b19ab2b28e97b1c58d7b0f162ff038af542570d14a6860995492a83a532b24ad1589bc2a47f345f650838a848d5ea7c22c2366e9fa1b3d365bcaf19317d073051efb26288aa70f12b25643b44b6489523b84c4de8a8f683a3d8e354524a937cc468c5466d4e1eb10f68a942439f68287b4561e7faf444423652878aedad3596a4a82b468693b3d7651d2721e770cb354fd579255347eaa4ad25484b561e494fd4e5ff2b33c3ecf6938c79fe7b95a7c4c68e29b0f55e5694b1c2646493289578889faa69ed3e17b375fc2c66e95d361e12786b24b143c9167d4ca3a4ea5a824ad2949dfa63c1d5673 (by decide +kernel))
            )
           )
          )
         )
        )
        (br 135
         (br 99
          (br 97
           (chk 9 5 2 3 5 20 0x03f45493ad523c95a624eab4185113f52d5495ac12d49b9264284dab48526695b054db384255280b54d11aac9192ad12e4585649b042e9a2649129c8305131134493204c942d668626636b44a72b4bd2d464a5c5aa7243926c145445a951e9509b6090a568d1175392acb4c06865cc8b1cc64a025d478304b5276825ea9a47c9537182a0c0445d4d609aa47c645597a23abd60a9b310c15e993392629cbe4f24d4b4c0447e628ab44caa6a8c8a924abdb4b049c97d4d58256be50f4b2322d5923ca1229c8f2f55a1bc536869729c5356a49a3ca6a1d8203f19c7147af45692eab079479a22b5828788ac41b5419595d344b52c458a92a5b051526aa08d5468c18896383438b1294a8aba459664de2a98b24479435997598b544544b5ed334b6b2b1b062e2a421d5258cc416a5de725491311a8a96c11528ca73155e8872347915250b54b52c4b99aa30767bf962c1a6cbc16aa52750952cad92847663376aa9a4dd2f4acc99c92f4dca5c7ca6cad8305 (by decide +kernel))
           (br 89
            (chk 8 4 3 2 6 17 0x04d539668bad05274d539a5822ccf174e65e2eb2f4b5519db24668334ea49d0c55d4d92938d156453b367615d3d95d9db265f1108aa5a6692b414c4a0c2445a4b1106f19d2a896490ead17f19334656bfce52d45ea60f668ce6b64b495a5b0913a24d521e50f251129693ad126a9297f17a18438738b93a44525ae92696d0c8ca0296d34809a339978fd2029aa5ed115d97a9c2ad3a648a1aac8754c944655b97a8717a592f08ea2eb6d12a433a9c4494f179db5484a2a213754959a4d519286424969545775475256a8d10e6a7286a6a930988ac414ec93784e9bc79109494ea82b24f64b58125a3e9e4fd212928f29db552625c93495394394d4b51d4944ba92449e48758b047ca1280a224e962534809f35b0794b52f84d0c37c5d3b6a982cb (by decide +kernel))
            (br 73
             (chk 9 4 4 2 6 18 0x0a92c440c5441672c912d7ca023e501202b6a6e9cc647ccc52b99847df2af4c4972ac8926a988af4ce9a97ac45355156495a875544866a26b6a911258a561213533a7257b347c92ea908c9be9a97c254e4e4a69ec98a964ad509792abd84a2a234bf628bf6484b825d74f246cbc95548439843da12a6956a7588971ec3092aaf10a3c8f6a766c445592e8b84be72bd14ea9c450950843a5e54d495ec2501549012732f115a0a6a92b34bf64bf40daa53f5422a6a1c75013f525277314bcf24245e9aa40a2e790bd206728a90a54b24538fa408c28f4a8a51f44cd7aac94aa1133508e22a51297438f922d0945c6aa2e45d4a3d91c8f5f82e9c47b0f2a71923c9f4969528e93a4a9bc9d8f25e92e8923c87588bd1424acb44b90a4ad351d29a5d02570f2ba9a6e92ce49ba4a8f82b04112bd3554e4e8d545d112f5522f40def948aac9989da9c6fb18bd0ee972ac6f8485e9e62e4564a4065aa91229d668d54a88bbe5151512a46a8d0f95047b44525669e40d511222f93c8f709079a6a768b91b2d275620972f56496ac49760884ac4c10a53e56260d8e0acb (by decide +kernel))
             (chk 9 5 3 3 5 19 0x03245292ec10bf5ea3cac83f1bd5a454ceab06692a6f26d563b91ecb043a2e23060a84b525cbf2250ebd324cd4d9aa17a571bd762deff0a592a225483bbe553669137f5585edbc5ed9c3f9785695cb545cbf14a6896a872728ca02a69f28b9013e4308f64ba227c99325c7b2d4bb2f0f6bf3357a0f63c9d4cd45d929b0a9275aa464d15bc7e9a2c1a026aa4a792a222e897ea7369a584d9d46aa2a9d66911424669fa848f64589d3e62a54d957eab15a4b912528a8a448922c4ea3c3da5c45df2a52a5aa3348f5eaee8629c1bc7727556cd26d965320a1129123df212543aec975494e579421221ecf2579172f05095d364892e3f55ecd096954141848b2d576875e84b5aa56d0ccb2142a450b5481988a74ba2a356b6a9b342b4a1a193125ca7404d199aa75907d12246b2cad2048aa12539a31166be48ea025693126b0126b196a8d57cd2c6a997055591d4c52515619d5a4784c4f2ab42a54569fa4552d4c5361454e15d12cd04d569fa334513dcbc4da73056484892a3f1ec6a87ca2a8788a3c3349112a3bc268613cad1ec3dad4d129e22131ada2280a24489edaaab156478938ee53622ab2bc8f235125244a91b433d8a1c662a2873114d314df334d457cb5f2cb20a4695f2f0fb1bd5a3da5d6273 (by decide +kernel))
            )
           )
          )
          (br 89
           (br 85
            (chk 8 4 2 3 5 17 0x045a121bd3a21d12d12025fb244d4ce96a32192914b64a88a124b48d2126d20cea2026587e3292b091198ba1264dd4832966f498659aa7d0d5bac5c20cf32515a65c243cc4562072790fdbaa4448a124a9cd4e4650129d75196834953a29c9b234914e52d275a25d41b612889d5010deb1274379fea74bb341fa6750d514c5494ac7764826cde888ee7eb2487448a0a2298b24a5c04ff54d4e4053a548679133d334274a7398a733bf5a2b5 (by decide +kernel))
            (br 127
             (chk 7 4 3 2 6 15 0x02649e2f8dec3a2c9d4b42649eb3cbd21e5680833cbf4be2285689535465ab509ad45412654955d4d979354b49aced2f5f8fe4ed6250ca4a6a52443d5e232f4bb04ba93a44525504c1276561e4e6274c14b86496ea6d05255565acd22aaba5a1a2608a9c9563935254f162498de3e6cea7b2e56bb (by decide +kernel))
             (br 106
              (chk 9 4 3 2 5 19 0x011a9592f0922c9c94279254aca5e9ec44538fa4e93245a5a958a59528ea2ca6cb62e45ca9c08224491f4751fd068ea8427b31b4a7296a64a917e9d6889890c7f1358ea5f4b25aa6a632710643aa5fa0953790e8b2c445a24a7a4a9323e1a35392a4e9da5a7f24a8ca3a96a9b173c98114f8fa4e979e4a788984cd4438df2b4bb044297a4e84293a5bd32f9988a522e9aa6525809352872d49d314ac3c8870fd0637d3c3daaea717e3c8df2526b1760860a5a4b64a4bc65010a1a4c97274999aa5709588bf0cf1d525ac9e4929014c525379394ae6a9909943a9da222c9588b4b4d1496ae8725643a4d522124ba244a8ab8ed2ec113b4992a4bac48491649aa622bb27a8c8b29124ece53d4bc53d019ca7b2714d49d2f236124ecc425f5753c65f20a7a0d76c1574a18b12ec8d226321b64f099a8f94641b5969a8872152b091764ba9e561349aac531969352849d2a52b9283253d4d512a724a988f29528497a74bacb62ecd0d14e92a5284e5094652d4ac96794c94219a3c8814052a0f24ab3c9945d051d99c1c9353447f43139494d10fe8633cac4f505a893280b2c929253e6028c8a8a32735393a5953968cbcde19a7ea84ad2948493946509404f25fa6a9926a509a29d3d81bdf2928bfd4e6a969ec445019ad0ca9cac9aa5692cbd26af (by decide +kernel))
              (chk 8 5 2 2 4 15 0x0790f2c93449508d6492afd0bd325fa2662256ad4b12dc425194e6962969aa1c3f1ecc29390513d5451d1d6829c9e4fd648bf2556e1e562c11925897e5aaa4a096292849a730927292a6aa0b2484b3dfa1364aa57095b8832dc5ba7273888c922483608216829cb24cf3e51157b3419ebf4bc817e8a514a992ec935e9626695a20c971fc1494e4ce5d97a0ac30ce5dac58225cc31fccf6585252f5f9497eb04cd5b84b5625eaecb52b417ca1925abac5395db0449a724259e52bf466adea69d (by decide +kernel))
             )
            )
           )
           (br 97
            (br 90
             (chk 7 5 3 3 5 14 0x1154752f0990f247b04a945cdc32d11a7aac4147923c876093258985848675592f2c5fe1fc8725c7323c7fb044dd828ab25094a9492545ea9a52cdc4a962ff54cac97a0284a96998369921b57b31116cf15da0c5464a9aa51594188545516c19b87eaf433b255717 (by decide +kernel))
             (chk 9 6 4 3 5 18 0x0405094bc3f96f4394a425aa96993350874bc9e4ccbe2ac9d4be2ad10ff5267a524d597a9b2b45c136811f4794b8b112e36cb5f20ce9b24c3ca5c188f296a1d5216f1d4944966ad53fc2c77f928ff8ca7a3fe932f018c96969793110f350b64b91f434b49ea9aa8cbdaa086a5a5a9aa6dff672784ea5aa10f2a90f2106954648727a479e57b4925a4457a56864a94a904ca95a254b54509fa9d3fd2a0bd4eb450e1323aaf4851bd1e2f52d82cd453ecaac850c8f3ccde329aa7a15733d335ae6f59968a52b60af9458a7254fd4b43328b4aa4a4bd5753ce41328b4a94e44aa414e7f23c979e8cb25c7f4154f498510ce854b49d14d55c8933d51276726d1395465eacd2482d3d1616ba6b075959d3d99cdc58a9a4584c57aa6d465e9cbfe5608392d3d2f4cc97d24a793d54a2a09d2f633695bd67a58bda3cb70b74796252902850f240aa515a689a8a923e9b6954515a1865983b7a86acd45152a34b97cdc4bd439aa3a92a325bc96a2543a885088f7b224a91e4a5a6892dc454d3535a7b562ec10b72729ab063a849f2356323464a2de45497a7b167ca3e661326acc51942496be44d51e3e5356a9fe96b04479094751925af91aa55aa6863bb385b8de4ca3c9aa3250c79929359689323e66d50d512d6a8d556be41c66a88af415daa4cb46860f937d5d1eab296ff4588f3143cb44a93f42149914e4ca56b226af914f31097abc467a14ec125ad182b5447847c956254a7a5bbfe562a452d1e495334edbc53e7aa5847a54c19a87952b562ebb (by decide +kernel))
            )
            (br 73
             (br 139
              (chk 8 4 2 2 6 17 0x03e442519505319b92b09b3115d2d7735566f2f26e809534d5b898902a095f3716e9d08ad5686ab56864cc64a0cf434cc6f17d17d09a1aac8aa7596cd2a6a8a120335f341244a12a5012c69b534556e92996bb0ab8a89bc555e5289aa260214166a5eadaf612fd17e58a0a20cbf22ed6a8951334f27e909335052a423c9543212fda98416828ea7b5317a5b992829028920a19906cb4790510282a828aafc3f8de47952b109b8297e58a9424a9eda542bd13333b2d3ac1 (by decide +kernel))
              (br 69
               (chk 7 5 2 3 6 13 0x097aa6bd0812645b9457a4ac241e57a2bc7912f5794a53be4bd6a94b2fdfe4e96ec117a12a8291943be44a90e4c60b2b6a86a97a8a85729d0d567f895287053056ebb18a5397617a429fefd11250b5453902c1264f20796ab04c94a8c121d6ea9 (by decide +kernel))
               (br 59
                (chk 7 4 2 3 5 14 0x012f64a027925433932448f64ac234835b8f2891ec5f884aa499268f2f96a87315a5099c3e56279112a90bf4cdf32d7f87b0e63cbe53a2f44b5096596ef91e49583cc245b9fe997c99d562c68c95ad51f2bf282409fa3560288aacb14bb344e489163194444b8f6a9c257a4249d24511122a5adccb08748882a449584b55f21aa4ea0c6f2945e92b6a99679111425aab125552bb (by decide +kernel))
                (chk 9 5 2 3 6 20 0x04d4244ba7436a862752ea94b41ecba39a8625d7b1ce5e4bc4acb4ab65be42e9520f237b2cfe0febd4d4a94bb045e99655860af4a1a32a7a4ef96a9febb04796e84af57649d3310965af465a54a9668c97e9090ad4255207948932f92a498a555650963424852454e3242b484a9c7d0fbe47b0ce96a12895b9092a562cd0ce3246f214b5a669753b0466a0a424c15e83cb2d52132f92c5093052abb26a9ea865c551a69056267217b63494994253997abdaa1824c95f4d29309212465095497b5d544668b11f355324304afa6d66d6504c1b3cce6e2ce99aec4caea9c93a4493d4d4815052d4e5337c89aa5af94a87ecd47c912b154b345892e135b4a4b4d12b414b53366a724e65ec17fcac84857976d52c4b7608c1649111fa49d9a27244b34fd95d344e56e3c8a7c9d1f083669623ca7b89414ad5d94e2228ca049ca3d05578b990e3fb353d23d0515e92a0a539e4c995b045767a82a957a314bd15e1ec15d565399c7f04e3dabe221279ca0511224912c55a282a5a7b1f2c72b44426c8739ce49cc9d2d5bb349c8af66a5a0b71ed9a992852a5892747d3d50d390cd888254aa5184a0b2b5eaec0de43aee561fea12c42ee869d2bc8f084cf657392a893a72428fe8f2755a2844ca749ca3c47af6a7828991d44cdac874149ca3c829327940b05f205ee4e12a69772b1625b92a2acaf15e4890244b54339093f8e653adcad669514b5091e4ad254b15dbe49aa7a20ca1142b712b4cb241359a4f54b29cf2bd9c89d97a40cad12c11fa14a955353 (by decide +kernel))
               )
              )
             )
             (br 169
              (br 96
               (chk 8 5 2 2 5 16 0x099afc5391e0f99c95266a043da3d5e278fe45a0c17a3c9028733c572dc7cafccd45c86548ad10e5f8cd45ca93f83fa1cbf3394c3c9628f0ce679be6622ca94149c8f288a2e5486f2dd168110258a75069b1524e91e5b91d3e47b2f450ee637ac45ea945cd198ea3e1a37396a2e92b5496a3213cbdb987c93d171bcaa8f09d29d39495aa9a9325e9355894b054197f0378ff128f09d23c6f1f94a53998bd4edfebb (by decide +kernel))
               (chk 9 5 3 3 6 18 0x029655af4c929b050d545d9ea68cf2257ab125420c959e97efd16e255925e84f6bb1149d2d58a0a07f91e39a6d125395607343c4562bda68464fd5e8fd68a728315a3452a82962ab67ad4398b74442de128884cc2492c05114e5024ea6c58902ab5e89b4252d4644ad6e96a262e07939a6da2cd04247f01444445424d48fa4e5184a027b5e8449328bc05aa16a3daf4b75883fee6fd494958b9d2d434d4b9d652b4a8f339414274fd2dda20834893258b551f4ad3d5ec242aca1264b192a3e15658de66a96c0428479084a65aa56ac57b1967aec20e2219255a0282af44195b4d95682b456a09550af517405052c576a504aa0d4d5b84a9cd5a6a8c523282a6613a5794a5692a9116d399064eb453396843907354ce12d512d4049d9e92aa5a4e58adc4edaa4f4ad0e70595a4f392ba9e8bd5895a5fc4576274ab244812bc5354149e124ae3213268a567320e5a25a733ec839cadc4e4814cd363144ca9c42932b1245562baab156589e49b5d84696299a6ca72549957c4408164a6c1cd2a18a3a9cd02aba09620733caac2c4f2bb2be22ad66be4848f2809099e92a4449b2dd626692d10a6a96eab1fa9bad855b342ad9a07141a1c955db5496956458bd52c952c576b70b73999a5fab5f223cab045a1c952fe222060257bf417d4f2d5061aa8cd446ac44b1aeaed4aa9 (by decide +kernel))
              )
              (br 65
               (chk 9 5 4 3 6 18 0x014f3316a7c8bd3e55258b2cbf196ab8bd2c6662ba990aea742498a5ad122213a4cb3c972a66a5297f53df3336aaec3f47326ad53459a5a85a962670d1455768f26a66b2cf999aac3459e4b93219e4caf59613d549620fd54976532be6abd2642d4cd274792a6869994a16a5ebf4548732ec92b7b7b45560a93466acd054d0e4a97ad5fe2acbb2bc2c59a5d95e4baa43f5564b4a94e42563b8f5da5ed16a8b18f242b352d25ba3274558d15d95ed504c93b5d8c8d1d765a9992eff7c9dc4a868c557e4b8445a25ecdc5f8b79bbf4d5578a1aacbb855a5414da29d244992959e152529e4aed51153e46adccae8f1bc6a87cb549982adc5fe76ff5d9372ac13ba1c756e2223c9a48155884912b723d7a4694a286ab82b456a1aabb05ecdd2a9b17e4aa0a26d059b8996a881266a1933377cb3c6a91e409bc40820537377cadd828b01833597af4b14d8cb23c162bd658d192ad41749ea2a81a69520a52b96d962d2fb2a4cb4555ba18a95bc56686b7b2e66c113684a0214b4392a9b32caf2fd7a32d6e2054afd9b97611958d2d5bb043f55ecb13dbf8c1274a518331262f916319424a9a1aedaa0b5216629bd0c4c9772509a953435db5417b435ab2c40a6a20602ac95984bf55717 (by decide +kernel))
               (br 153
                (chk 9 4 2 3 6 16 0x04ba5ecf2a47329caf054bf4cd2624092ec15e845a2ec9b059e1cd622f4bf0a494d82cf23260822d0e39af4204a6cf6888882997582478edf367088d055947ad72b1773255933dfa256cf29a4360c5e6e0ee95af53b534990a695b04a97fa6c84992324d55367a4aab24c57e14e53404fd08ba18cf3391513b98a2ca547b4439a0256c5c29cad6a17a5fd0c445632b45c4c9aa7e92a73578d133c466229cbe42caf9b39154c4f933e5668839ab4d54d62f4366aac589f222e7da5731080a1d1ef96a8d54d5173e56f558a7cacf922dfe50d9e0ded517a608a92f4d16ad2c345564c8790febd6ab341336f132d56895252afc2ff3b45a566697eff29aec47a6a678bd3e54f0e66097a950e616a73379525eac42062e26d7a4bb366e1672347939aec29df29592ecd2a25899eaf0a8a867357c5daa152c926ebd3542568bb256a57a540f2a6a225562a679cd6ab13e4a0962205f22aaf92c66a115566cef9378589324ed65358bb3556cb (by decide +kernel))
                (chk 9 5 2 2 6 20 0x01173e4972b4a95fb0421cf65f92eb50da174cd5e8975496a174b52a45244ccdcff43af46692ecf278a527af92f505087415a24bad4a94592f958cf8ba6c1e57a6497e4254f16d2d27427499409a28b952c518a971f69ca2ecf6682266e9288b5262ad12932b33d6aab08aaf4cd7c88d1f291275a25487c9a2cf116888575e952265a2ab0829bd1155a3c3e5164c93a66adede2642236d38a02f909ac0525489326094b170fb11e794e89d4c532d124aa96aaec25c47a6e95ad57a578ff1bc990de8f2bc1ab6395adc975485392e57a6ecd7c8679aaaf8b8b13e48badc62b3c3696a3e4d1378ae67856d325e9d484abcb52a62f3704acad6aff4d8b547c159a1bf5a213168d0d9a0fd9a899355a34354896d0df3671fea181359a7e90ea933e6a2dc5bad4af335a2096d6cb1a199609996d0ececd7c9dc10b112dca76696a16acb2dd5216ecd2bca96892a4564a7e84467a98a4acd3f54d6a84b56a8929e29e9a96be4977f862be45f14f549f284b2ca695268c95490c9449f258a56872b2fe19a4e953253f56e137356628a9314d51967b34669526a8cf2259284bf4535125453167a2a13144b25490cb98c04a9bead687175588892ec92dc1e66e6a8d1414d58492aaf18a17a9541464a9cc555847932bd4e9fe12aab2dc8712598c15a212a82a2eab67ad51617a215f287335052c4ad25438888d44cd4884052268cc49693580be53a57838996f9568f945d8b4ad3556496cc5324c4993456210f313e55241479445314ab549888b23d0e1969521cae22cde1fc82a2cb15b93512d9ad9c8b67dbd7673 (by decide +kernel))
               )
              )
             )
            )
           )
          )
         )
         (br 126
          (br 100
           (br 99
            (chk 8 4 3 4 5 16 0x13b45c619268f2f4ab1438ea5a4355394a731f14994bfc2bd265bcff47d2e4ad438a8205573945d0125693d048fd2d664e52983b34abac6454975e8b39d9018b830485c9916b314e126af5feb659a9280a0f732ea8397a80929a4859d250193a5e82149506e71725c25ce250ca45b68254ad7019694911a4d916478a0a3586127a0cb5271726a24c8ba0af4a0cec8ace4504938b941125add469329a5866a963042be82a4ded4bb9a4e6f2f1364792e4f826c9722ecb4314b4a5254b4eb2f21a42c5c458459bcfe4bc9d660daa14dc22ce23daf460c3526bf (by decide +kernel))
            (chk 9 6 3 2 6 17 0x030c6893e8b902618d73d10a4bd3d3ed1730cab8a89b9567967a2c44536499165584ee72d127aaec462a0de9b32c9f24e0ea90ffa081fe831722b4f33e7a3fd0d97856952679fc6727d7e95b044592b26eb78549fd7e97b0486a530710d568bd45b3d361bc9584fcdd4f50d2b609fd2f4984ca2ea1a6acf55b3422daa2cd6a4f867a3eab32c9f54c53a4a0decf29d162b49f3facc5594a459012ad668aa22a913754cb3a0b04f20fa56a2d0d27c29294c35665593ea95f853a0c435824ad0d8aa4c9ca023549a94f2958440c36964a682b30928ea81585114059e49aad9b2712949e5e5f855b342ad9a9697ea930c9f9a82fd4f45a4c94a22a08ab9273753d1613d8ad05822d65b3330e1a2925fca494c351f10d3565e4d50d504df2727c4faacff59884a829bb35334be56971279b9aa96aa692a3e2b339505118689929c41c8f16d569347e5626e67cce2e1030d45e5225b252a645cdd2b47c95a9e4593e9325683915a7ccd17359071372ae6a94a1a26f579588aca5358b88b9563f20307999cc27c894a66a4a4892534186a0c60886b048ba1a8993a662ad2945c3dc362a305151bc7d4fa4d9a4acb19aa94a0c4f846c348aca496b3ec77325c5cc835ea5a8b9aa45d2b94a4c3352614fa4a529eaab0d99bed3797883a2a42916ab1223d854a3c47a2c9155a0c22d7a6884de5e8b86a4d7e4ac86a5aa9a531f3341ce92282679f4a95652d869ab2f0bed6c979791112f37b56aaa089ca8391a9c9c86a52a0afd66af (by decide +kernel))
           )
           (br 150
            (chk 8 6 3 3 6 16 0x0ff1aa53525a4a4ec74349ea3f2b0a0a565999e9a92e4bd86c14c91a16793cd52b45c12ec14c55255b1caf4bc6098e59afdab0926a23b356398b011414c8bf2ce3a9789911e955d84aaad2f1cd5e2553d55d2704d926fb4a90e55dbc639361275949d3d55c7c8facc1674922ebb2ea6686a4ebf14d4596f2f142af6a826b2750d7e29b2750d3324f1f98aec93a66b513d2cd3299abd9e17e97aa47f10e19e955589950aec2aeb22ae9697b1d86d1 (by decide +kernel))
            (br 155
             (chk 8 4 3 2 5 16 0x135434d10adcd59b431a26a8ab5e8ab67d4d2f4ac559aa1534954c95aa6cd30f675457a19ab392ebd8083357b4d8482fcb58ecc4af0bf4e57b156889f354849aa7db34bf4f5596088ba93090b55ea2ec11f623a5fa2d6a2d4b5cf55ed167ccc26da28b9f6136bd5a88b24d7e558ab6791d4a43063b354352f4b09f3995313e9333c2acaf5e99f3366868a02d54d45cda3414a67a47ccfa586793a832bc8695e1386f458bd4fa4d7f2715626caba58af1a23da52bf29cb799a5fa5e94a852615ecd1374b0ab1e4b6ab916a58f660844b352f52ce74323e2ba4d68645cbd27093c7e034b509095fa4d7ac7 (by decide +kernel))
             (br 125
              (chk 8 5 2 2 5 17 0x010da3aec292d12a4a4a9f115eccc13951e96d14d4a5afd7617a4f8bf2a69ed14d6671d0bb4257b2505e96a67a133352e9f290cd99cac2833568c5c19e60a5cd5494a4ca4d199cbcb18d1425114a4a7a8294a12bd99a5609ad8ea2d18b8bd4952997abc29a4993ebd08945b561aa0a562c286a4c9a8e69f149b0aac56c8b25526b726639ab6254a92dc5f952aba492f9cb55a229a2c29d2fcaba4af52b4d45396e558935f89397982d58485797ebd94c9c8b90e4f854dbcbd2bc872ac9f3981a28fa3a0eb3a5447d2d86c7 (by decide +kernel))
              (chk 9 5 2 4 5 16 0x07f91e97a3ebd2dc86b0d592a6b30599e4696796e5a48faa68ece455a5f495eb445587f47ccfa989ca3e97af58f010cf1664ba057a45c8f22f2f52ca453d1f45d2f5e89ec5c9794c242de7313e9729e5793ecd28629511418874b927435672f12e5997658d175a50994901638d1868bb2cea74b5e897dcd4b30494a5e7f8c186a0d6e4344e9294450d4caf4212bd266999892b495173fb05861275dcc4a502257b4b20e9525d776f0444f2cd225095ea7c495a286a5295a125ea66af0a3cad9a494934ed2b29266a7247696c71768399b3368bfd57411a288952488674e90d2d4d511d4e8b71edaac10eaab252a910d2756e434b55e82dd834b6a94a7f5989ab546a8992ea2d0d27c2750d3f8489fdaac14990142511554d533c54a82c317a9317a80a5288a1256861c051533d115a8406ab073fd294551154a2c285aa67a82c19984890955552bd3046088f3fd5294cd488c352e2aa2ac5564e92a6692d113d2ce4e4d62e99c051108f445a25984cc9c99a8659c5dab0914329092b455659a53412a5764045990199a65094351120288af4164f24cd114053294a134157884952bd52cd5294c121a4f8ff609428489794a4c425296aa8252acd8ebf (by decide +kernel))
             )
            )
           )
          )
          (br 138
           (br 99
            (chk 9 4 3 4 6 19 0x00c94fa528bafc871feac8ff0bd43dbd7e52e5e55d3e07b45e964fafd923259a9b2c4445497f85899a4ddf692ab42cabfa4c1edea5aac5faec27d56252ab344bb58856be5114952b66ab225a3f93ec92f48f12951cd155ac427df2cdb784aa6cbb2c4ab29b0745e960f74b32e5e730af5e93e4784394a23298b79cc3255acd0a52d49f29a1c7ca3c3990f2f25c1827321e964fbfc27e0e09f47af4a5888c960afd3658843bfcbf5d815e479cc1cd5e535259bad4deb111ebd14a43a7c6697a8d0cd4f97a9725a5ea232f6588b2bcab9117f97ead0b7cb4b7abd922fc732948b6894188c1c26a2257b2d573314a3056230417b67999518894b4bd8337508cb08750b044ad1acd8c8bd0476728f435524451722c6f49d8242a54af22e949078ea4a8887b23c852251a11b0786ac4cd6494b253330dabd3243088b50cf63250b11059e6623e7648a86b156e5227d2d1b50d52c8564c1c4452f50df2998b18484b8c86f45c7564b057e2fcaf10a10ab1578c9194855fc1ca1b2d569312e2c42957f1168982495074452b2629798295e0c4bc7f5aa4a53911459a33b2e65fa96525254ad4b49d0956ca428298aaaad97a0e4768717648cb51c8d444324d122e0e51d2788afd56b308fa3a869982defb5051f4750d3360a22438ab8ada1a4a7dd1c9885ff1f7b92826283a5292dd4e76fa1a56526668f252c1bfd621575854d3e51960a3e6e50cd12da1f643b066e8b843be4b55264a8f1824abfe964b5192c430af52914b4dd82b51194b5414dd829715a83a34569824dd434cd5152e2e16253ab652c90bd5566eaec465ec3 (by decide +kernel))
            (br 93
             (chk 8 5 2 3 5 16 0x014a58c5c8bca4f919e9714f49df2045a0e9307688b121e2e53c49da2ac9f31717a8b47899d34a4952b0cc48396254b44a6899d3df246ce61a1524e91130d7ab119f039a457acf53e2f4b16758ab259ccba7ccca5c9e52fb12b49c262b75eb44a68d19282553167e24c38b9494ce56b1294a7c4652b528e5b9f24cd262b4d1334b137848b4458c834aadd255788e9f2b712acd2959e4ac8390b3351c5269f4149e22ab17558a961627314b505628f99a761f65ac44b74754b1337daaebd0ad7ca22cd049ccdf6c145ace59bfc60a1a09356a8e7f96ebd1f286886d3e66abb069625a99be59a0a7d1cffb3af56219a126bd589834f95892af4cb305671919a4699e4a53321a7fa525983e9e48549c1d6252886ac4a560892b04b4d0df219e8b49cf92ce22bf (by decide +kernel))
             (br 87
              (chk 8 5 2 2 5 16 0x02523059e0cf86b057b2f41c8f2927ca1ab72868391e50d0723ce6fb0bf8896e21ab766a0eab02665ea6d8265cf4cd4be6e4cccb01fd37572d50653d471534d99b061a149a19ec0df337cb2d0755a7c32d825591e839070a0cb52f86b06c64a4c12522acad84884cdd834ba189bb050723c6491a4f9f2cb20eab99c5c4665245d2f4445ea2ec1b1a6e93858b24ad51cbd1627306499e9b568b165b349c94d5955d51d6b9bab2c199cac244952fd5a092ac69f3347a2e5b9272d22528b4ad17152d11fec6b72b445d9333669634352b2d64584bd928caf61a478c98bccc998fe2f495a674f22e1a9160a4c12b64ab65265852d0d649f2ad32d116684e56b2f4ad2d46582b3 (by decide +kernel))
              (chk 9 5 3 4 6 20 0x059962cd1579b88b7f96730c8b7c88b5352f55e1a2d6ab8f30d5251d59b041670d60957071024a5472accf5355945817b699bd24a7cae2256a5e8b888d9ca7cad2f45d9613d45acf3713e53c9f45bec4596319296c93fc4f66e4e89bd0d572544de86c34bccb4b89529e43a753d29e6797753d5d9ecdc61a9e67bfc4954249a9e649072f4594153c9f09b2749351e6e47a5ecef904f5f28b10945d9e6e1fe97af56a22c19e8b9bd9df622d7ed109b9fedea78a0cecbd97965525414e557282bd21c24d629ea5e61a5d3e272f93255713d9ca5e25e9fabaf45e9f24998687459374b5194e52f6789ea9e58bee9a27c8b5357f0d018697b5cf5679b8b1a7ab32b16a6496f9b9410cfb3d0c50d3559584fe23a64ab223d267f5fc5d8230425d364f91604453e45a5e6f43558c933ca3a7d5953d7b096d0c4fa4e6f6760be459e62094ce682c933cab2c55a053a5e5ef95954155d830d009fabaaa539ba6cab67cac1fca1a4d5a53559609571725215626f0d2ad3e977ca568bb2d9b331564acab92a2259d2b45d9697911214ad5990d22d252ac20d2bb18d1324ab59adcb28aac36530716b3466e94c444bb2d9a083b090d5356b63023d62834f97f330679cd4e2f50d4b94a54864ccd3ecb02853e4359245a46e611e29a9f58bec86b252f52e662669d1930d22e8f5fa4c5e9624bc7ccb54d86acd8327 (by decide +kernel))
             )
            )
           )
           (br 132
            (br 99
             (chk 9 5 3 4 6 20 0x02c49f324af16f49d2b16b1ecb198d4d174f95e415538fab42a74728f0529c53c64978f8de2ad5ed503da6f313e60a1aa6f5890e4ba3cb08d58b92d1aa734663e131b3c644b5f255c94589aa47cdc0715d5f2a9aad5a15dc1aace65dc7ede15b5b02b66f1f7c8a65664aababd0c478d523d365d83cab55655c8f2c4ab27d2e1aaa6d1cc913e975fccc6a8f64f821e6e2628f8caf52d10e39b54c9a1a672f1625797e11a6487f58956274a92c4a74bc7c7ca66a1abc93a92998f94ccbabf1194b95955a243e563828b13e65a2c5121e6332f6a8bd2c4b78f992a848b9624dd3998b242bc9d2c5ab051f23e53ebf47a4c10eb12ace62f54d0ab2f5f36f99855dbd260f6559cc934164e1573324d438b85e90f194cc9f3e42e69358c1458ce699ad65ecb17e82a5a4e84b90e9b6a88ca6f2f3eca9c157a1cc2691e29e2e82a6d92125a690e8b9cc938a6fb41562354b12744e49f4a84aa3e0a58b244aa0a43a8497a3e4149a9707b506ba999175364e09a6b2852ebf49b040a6b05f72d2ae4a8c9595ed334144a90e5a97a8289524a94ac4bd24b052d51f6f12a4948f82a7e6e50cd58b87ca83572ae9502b60ac42b4c19ba83058f85aa24c128460a229309e23357a4a6c44a9c8b14e9cabab7a3c5a9929caba2b51144851d7baea72aba9a6d5258337256a09310c2c18ca2294a5e5ec31624a894c9497255414e5922bc82a332f08b2559225e95c9e0a6f096c9d2997a564b4950e6449026d8fa5c4aa024e91258926ab28e8b9494b51997a86bf6a85da5549556220f7052c4255926a96249c9d82a828c9bc24d051bc9a9717b968aea9a9ac154993a86a0afd820deb125cb52ad96b3 (by decide +kernel))
             (br 93
              (chk 9 5 2 3 5 18 0x024af959c59e96b7a9f171638b8ef2728644860a54b17c9174d49749d112bd7b47055d3ec72b2ee8c9560a72560a21df67314f2785ec14952c6de8302f64ef945d06ab478f93047b0f66a9f260a4d5e444569a26ad344171a2556e414b7a1962f91194157a4a9a27b0de6ab063e15ed514f4a51f02ed8d071749daaf909347d2d49d3a58b057e23f053ed272aca5846b44b12f64e88a3e8367849a3e55af4954ba4460a52177b7b54b99ab2719f174ac9cca492850ec7771ed176ac7e0a4952709547caccf7d9110b1a9725a3a3e93a2ed533d7e1dd1f4ad2e7f2ee49d1724f3d59c558a5c95277ddbd1e578cb11e52d6794dde9e23e321625ebec2f56722d1ea7c658224ea3bed2d116b38febd29f2b4b8cb16794a334f49d9e45cb106a9828368a22cf25ca95fccc252d12a4955b98632d622553212949ce641add7a5062247d1129e8fa8ebd0e72b3d893893a4a835ba72d11494ae4a5baf51167888a8e93a3ebd4bad422e93c14a1a9693afdaa888c12b4cb4a5114896ab3 (by decide +kernel))
              (br 153
               (chk 9 5 3 4 7 18 0x01f28b0b3cdd172194e7f045aad2d7c9129f13e55e9e9716b29c88d5df21329b5ea2ecf1356792ebf1aa7ca526888b8bcbc3e48ccad2ecb04c95afb5e9962b4954f4b126517035b254749857205568ba3c4a5f72f06f4449122e815593d53cad64a5ecb7c97e03e526d59791e8b17a9f043111559976924e9f2b4b84bd171fa569b22e68aac25b2f2c5f2324ab8ba56cb2528b67abc32d7a64a2230e525f89ec445e91661d352f44953344ab0af559872b45c27b2721d7acb678a799e61cad2f4bad422d1e5a849cf66e08f4593f2f2c63214d5b56992cdd4146492beea612a8f1115a465c0a7aa988b27d1efb0bd9293749d2f9eb2417a9393d044895e509932d7c9535044792e45c652d9a86aa6f4f30c8704dac4c322c4db366e93b3e56162af161969534de7ac911e9ba8447d3443962a1a5eb58b8bd564cf4b49399efb0fb5ead4c3688d509b67b44a6ac26ac5d7ec1 (by decide +kernel))
               (chk 9 5 3 3 6 18 0x04d4a7a5e679f28fd5c2d248cd57a54a3ec126eb5196558b4afc9f13e9707c90c7b20d6e7f0fb3fb2d2f498c9284ad2fc2fd2520d6e26b7352d052fdaa88883659fc1beae4fa223f9969759841d8c27d927d91637868a84b1325220514788f50adcfe22e8f4191722c9f5f92e930a9cdc8327d927d89f4bb2c3793e1fd925087f2452e4bcd51ec9f5facd820d12aede9bd2441c5d2b13720d2b45cb739911196a696e889cd575309f2654182aaa33e962a6bd4e82f4e6cb2b511948cb44556b35ac9c4652723d164bcb52dc810cf2256eab49ccb8b88288bcf82f4e725464cb6092920c3583cca4891acdeab7c8082ab94be4bd3459f3706b20abd398731bd571f07cad26f9b96d55a3f2b22292a0a4196e20c4fc14cd65c9c24ac115a609a2cf14d949254a59e839b896a52b7252d58b8839385e907570609ce9ab50e620c95245aa51e4aab8fd2ea616e9495653cb54bce68b16ab495717027d9fb4cd52e20b37354b120ccb6096920ccba98ab95d5e861ab274a435adc48cbc4486892f37b4d0c5583391e55906f93060a588b0ad28ca524e54d0c19cad325cfcdd271f209ef6a6c7e975325a94a4e2465ea18a1a4ec92fc93a4583171379c8c7da6a64bcac9f49832e0b274645352560a734b1254c9969d29645d2b97895b24b54949556a2265ca45f94353d25a58a7a4a9a99268cbca9c7c5f8f7274aef60994a69696b244c95260c66ae1eccb29f43253573fb5566af (by decide +kernel))
              )
             )
            )
            (chk 9 5 3 4 6 20 0x0f94a4892c47c85d5f963532a4a9b045595e53a6a2454d2265a25c7f12a58aee62244a703e4de57da6d6a6d3e5215e55be602d5080abe0a64a8253d3d435354aed21693dabc911fc8fcaee620aaf0c9579766f16eaba9ce468a2e95860abcb72ed4b0822e97657afc5baaea72502ed225f2bd564b85f9fc9cabc979bc443ecfecb2c6a5894a1abf1bc9748cbc378f21828b2bd92508f93257e4449d2b497d8ccb4ba7c97898dad4e928bf2c4af2aca9cde222ad96c715e4e98e5da2e415a24bd16116c910120f7327483a4b69828b741d2596a827f0da5dd5c97a8283b1cde193572624f457cd4a7cc59296b544a5929aa5a4a53186880a62d563cbc2bd92b4a9e67c944c64a68c1c2254e9288b49592b7a58810c1a6a02324dad5033adcad4895f2f41d110f325142494ad41d9288b1c22296a4a7f5baa49f5f8a7404c1444cb1fc578765d98e3f822d92d536a0e6f27d2e55ccb44507139405924a507494ad4895288a2c53a4a41d7e8bb1cd155881224cb12d4a92ea09014a60ec9284d1444a95aacc459225a87b2ecfb1393e5223f93ec10d148a653a0ff533ee6e1a20c5a6aedf2b7125a996a27475459770755896aec9f0b39a859cd65aa993554cb598c1c2ed6e13e976085e9f5a33905aa5e629ea5a2d672aacbe1a17b31404ab658489a25a966ab2d2c1aa337888990829638fb194d2ad572ecb5a98f95351652ca6a2d66b70b759cbc4ccd422d571121a57a6a55b2e5283080d9d7ea7a6a679f294a5e107074bc5966267a0f3925301aa8c92ecf94a4ab4e52ba0831c9f3e4a77f00faada8d5ca657aae6e53d6f2ce4598e2fe0e53272a0cbdf62acfb3059733 (by decide +kernel))
           )
          )
         )
        )
       )
       (br 97
        (br 149
         (br 99
          (chk 8 5 2 2 5 14 0x08c9a264d2c143199792f6492b292ec47d2997957214cc4ba72609213fd562a4b1494fd64857eb30923b2196a0b0729652d76094d64a788cfd058484d92e445a32929e42fb2d650e2e84a4212eb12a46d35622838a5b05435ad254e4344b5aa4a7ac8c12a454a1563110bd2ac9758c1e662baa6a555334653ac5218f85b4f69b4d60a97c3c2c52f64a42143afd2d217da6e2b2a18fe90cfd0747c10ebba356290c3c2f4c92c4a72a61f2f889431fa444d1306870f2670713187cbe2f15 (by decide +kernel))
          (br 126
           (chk 7 4 3 4 5 15 0x008ea52a96aa5d330a8a532f4f4950a19e5526894e1dd8229d2b4b4b911182a1d2d2199bfd17053cf5aa948d545696fb0a58b8951e4052d13257b9eaa54e0cb9eaa517629178aa3f0f28208bb4557414b4c1465fe07f8bd2d21094ddc97a5d3df628515294ff08d284b54ac461ebb (by decide +kernel))
           (chk 9 4 3 3 5 21 0x13f0925aa529716a9a8a12ae82bb27e97882d2d6a22282ad47f5dbec3c92e8689d11e934dc5450b0d3f882d342a5f2d520a7cd4c9ba1a6a9532f11e3fc5d4e5454b214465355eaa240a4c874f48c88ca9c769e8a4cd5194b5519b8b1415214b5357f9351634d2732f86a5c3893a4d9fe595194f49e8f28ba6d4a8b2228b83ca6ca5544b17f8a5328429bd3a1f6a532d2e869fd9e09b9ca744da96b129ca91fd4309ca561acb0a958aa229ea6464a96ac441fe9aa1c5c2969b58bfe6620f0d20a86e2d1116e55cb74d543a9a227f8f85693a89214c12a48f953a889cd4e934b2a21125d4b8f252838cd5562ad315355250a546290d60935156a912b2d12a796acf44a94e3f94237adc4b942558c11e4aba4ac46a8142c1316da6ad0d39a9c84869566a84950ad114339136275aa86a6ac10c1a9c267a4842de429529c9a8fec114f098fc1411e1aa9a91a5ed46ce5ba552116f3d416721ec5496e951533d4b505a68486a299b045eac446b4458a7a90aa64aff0a12de7a304a1a898a46890d45332433d234a97f83fd4e972b48d12a3c94ea96a862c84b130f0918722d5721cbea955c44496ce6789ab0453d831150d254782757d6f175d88bb14a9a1a8b93132cbd7f854c8b54c45174158a7f182909621ff43314ab8287f8b842a2c970c54597a4aa33372ae22cf047d46228398abb29a2a2b133c23c4d8fe2358d4cbb19eab88939222234c5ff33182306125b992989a388c7d6b0f06798b0f1554f5214be1f3788a3a05889b9e8fb22d6e54c3e9af941d2f14d45d572236b4852f87abf374758221e5a9531129a2ac8d2d62f0d5d816a3fa3c68add215dbee5315 (by decide +kernel))
          )
         )
         (br 125
          (br 151
           (chk 9 4 2 2 6 17 0x086a42b523a94862a1b11053c4553299fbf41ae7e222d50868ab3f6494e90ca490894aab1154486c84a19fb149d0a952e1a4ea3ad17e931424b160a8c86884aa3114750d54884c953a9691d4c4354bd9faa69893f9494b11344151a4af51d6a89ea831186b04525415ea6a869a29d7e888a044dc346089f8f2bd2942731960a7e0a68a745b4bd4ea1a2f43994b3743622a90bd54ca64226e4093f54d5d27d3abd0fd4b8b68ca524a69684a5b0d05b40937215a888b551d4652912929e7e9ca5b0d0492d61a94c8412b3988a42d126e83a3211154911589833f4b61a1825ac35292764210d9ca531148537275a25f222354c94752d4e66a0c12a4bf114252d868754b6322725f68a423453a9f51bdc2a4a7274d113fb9aa64e50d53b067a5ec1a3739f93f297314b53d5485464b3f60884a5b994c686d525a52e3a9d4dc4e911274938386324d82a6d4dee21a90a237b4fd535a83f6964089faa74b498f642a724d8d54fd2e25d6b54e1ac112e43ad59f0f (by decide +kernel))
           (br 139
            (chk 8 5 3 2 5 16 0x023b3723d2d0ff2514e5044a926f915a9ea1ac93f83aab5374b50d54ab33f0338f24ec85f224c8d2548723d7a2dca323c4a6233f25b4b6888f1fc27f254b6c6a5bfc98c3582bb05b4d562a964eca67e252c93449d8a85490250ca52118b15539820a4a759e8ab44908cac1465291294aa8494a42a95dbf4464c99498211e51cfc1ae0f310519ff299fa8e988ff5b14d5897d58529acd0d370fd94894cfd512f4c192d2c28d832d8a84dc1c9f26a5293e7ea22d120e15ba192b3f4f94e51b0642c70a79ea2a12d479fca5a8c29b7ba9921a5a9cfd50cb1a1a5369ea594d9b937a1ab3156085064b4b4c54f4dd4363860a62a69fc5644f662a4ab2a5b24ff150fec55a8296232548416f2192a6b4b24a989824c4c12433fa8a2b435d91926c224ff4307fa1aec55ad59f0f (by decide +kernel))
            (chk 9 5 3 4 5 18 0x01531d4251512194a2ac72a20bb274975e9532927c20a9d2a4e65ad4cc790a2af70a91febd94aa6252b531c519775f54e1231d3913a63d4c63953111115493a446424b96a638bf51ca4829513042f49588aa6d72524b2d7b9fa2d4c73144a541525462a49b90a9a9ebfe2b3f016b6994c45ee0a9274bd94bdd15252929feb53f67f4704bd6ccf1210ff3f952a38ab067e0c114a9da1a4a13b439c9a3210bdcfe4a9094f27ea651c445196313988a2a2d59f6b9f888aa4b552ea729062aa4c154c1cd52c99ca5a2235327e429aa971d7b84ece47b86aaa4c9284b128c8f94c94545ee0fea942653111054467296c7482a229aa8694c84a094ba49439083fd2c2835f60c85f23dd2188c558f3714f2dcf729b67b5812a4f609529ac34bd3449ec86a613d4d5aa90adf670e634467c857753a1831dac64a43533466e4e44558296c3418d3f98a7abd4d460a7321013e971d48582d17f9831a3674844856a07bdae3b492f6a1c853531cdc92a2a495373fd5268851bfe433f0f75e84650e55926f71fd52538933dd823052124a90cfd7753888cf28ca719e8acdc5de6ea5a7e4e5fe0b7bdce4b133d43a9c851914d8a83ca5450d2e3faa6b167cb49a82dc8f27ce4a8a7a60d0e3a9f94328d073fcab9084f4b1a9d0d4d9687fcfd438aaedf254c96a42f91aaff26a90c440f9bbd2d36c189d5d8d13e67e484a6a4b4b5396f96c553724a5388726c83a1a629b86f07b26d8264d2e3a96bdd8f0f (by decide +kernel))
           )
          )
          (br 153
           (br 123
            (chk 9 5 3 3 5 22 0x028377474ff5fc3fd1935a8c464c741a1ea0cbc87c1c2ee6b50dfe9790d445099f81495f62284cbd2d4d67e25affa6d0e1e5f9111578890aa58c82a6228cd0d2e2528cd0d9e444446870f83dac7ea12bd8c7435214a56a02d67ea9928abbfd479098f112223076d9096a63ca42baff9f94757e42446731d0d5344955fa529cc366e054a5dab0912162c7494a5f0d969354353f3f49f93720cbf8698f11113298c84267ea4c444bc92b4541536d61525a90aaec45319fabeff23a97c345ea729694d2f6220f241b063ac787854b544bd04c743e0e9b13e2630d5463a7f92f2d5212fc0fb0d5a97a2d5215fc4421a5ead53560957909fa9cc768254d211524596b0d21a9f94d2f48ba9c44545419faa62bea999e4286bfe6e1928ecbe5b5b09e6390a16b112a51217f090a8a63534863ea797f1107effab83f53980a5290a3223287aa4bd22cb588a94ce15240afc98a829aa7c64bfca0a1a2fe235b519353f5211471f4b454a6d2e44488ad4b16785196a9c92f1f43d2983aaca9a4a878809ac67ad2adcd4324a12d5823061ec72724e65e98c363a25f0d54d310ab4e58e4be1a9ac750f525fe0bd80c75093454914d97c36534b054cd52180890c0412e21d9cdf0daf99e2431d2a75f33e520a96a96b2d5046163b1910d8eb265e1270d2a5534dc4b9ab412ae224452f054af66a1931d86a2e1ecb (by decide +kernel))
            (br 135
             (br 101
              (chk 7 4 2 2 4 12 0x022cab4bc60cd425e264a945b063b0d10129d524a93a1628ab2519102989170116fbaa12a89159bc456a20d312beaa864d9d557eaa2a6c3543111a8a3255567a1cdd831711650ca7465152a62e22ca32c55f45e1af9 (by decide +kernel))
              (chk 9 5 4 3 6 19 0x02a6c72fc5197ea92c45885754e7e2c53f0bb26e7258d4d7a12a4097a9b2c58e23c5aa8cb186b0426e9b9f9560a75192a9b22d8e13923d829b22e1ac92624daa69fa2a4c5520589376792cc53554d3f455760ab9ccc5156388f2725118e47936409e450a8d82d11374d91625b514d51e4dd4659c8b11545abe26ecec108f4388fa6d46c714663a9e55977539c847d478b4e5aa0cecb5aaa5d9d3f17626f4b274a314649b3c96d9cb14fed64febec1176458b13793628ebec7a18c729a5654d2a4b1b5cb60ef915224a9bdad012b4852a5156096a19c8f11f7b042d0d6d526b36b08f5ead41626728c41a048f60847a0ebd5ad4d3619ea354ca9ad5561f35d4fcbbcf4a314f41916ab05ea3c7e2ad462f4f94dd4d760bd216b2b3a6c0bd43a6eb251a4ca70bd344b5acaec9aaa24b95268ac42baa497aa923537ac846d0c83215629a8a1ac6cea993653aad8f110c963943544ab315f219e5e9578b09fa3d0116f16bb9e93531c9f925a9c4543588a9136b55f8a6abf41083a7a86a9854d16c19bc7696ff088886c5cf4ff274c71374058263b168f4d95629a8fa5808e22689f33d24ccda6c4fe22a5e2d675d861696fd4dd1151826ebe4decf4b080d7d675a8b6ab15a688a5445aa5a956bba1c5c5f9522224a8b6c16785552d5058280b54ff2d4c7a187522441dec20c974348760b3f161175ad6713a3f24ca71bd824769a67a0f5305bc58c18ec344e5496084499c934ca9aff13ab3a0e0bd1c4ce9d22e43a23011f94e02b5ec444190e5491db3ded26c74d955041a2d833552432b5960a2b171165a936cf26aa4a2e6558f4354e972f (by decide +kernel))
             )
             (chk 8 6 3 2 6 18 0x022d150469e4a3274974e5152163ec73f452982639561c4c1544c543622b51a218ed1285aa54a7e344a52a5152c4b50995d93a8495258a2a5a98eab8b8b5978909972f4b9171352a557097ccb42d52e5191f23d5612f23d8f178a894a5dfac9222156a09271722e6a9a249a2c977eafc6081e5114db056a558589565eab51110129e964b956a32ec4588897a9b5064226cb152cbca852f96852d3751d34a5a7286d7ca5c5d9222f4b12f64a7290a2258a6d6ac11a25aa5ac58a93d15728f0e27f29969aa26a9d68aa45ac444b96ac114e1e4fe888a0a22a8942c529d25519174356a14e4fd058245b25faff (by decide +kernel))
            )
           )
           (chk 7 5 2 2 5 16 0x01195ea5a92a2a1518893b4928c11659a760a949aa549059695d8cc851597bdcfd07fa6eb7dae222d60a3fe3a5465e09360bfcab5984b47fa5a8b54966f71ee809fe9eb066a24ca5314b723a3dccf97cdcafaac97952d59082b8de4bb3c96a829ca3a9abfd3d7cc3c7e8a5aa26a97c9308b62937455827eb3e1f17 (by decide +kernel))
          )
         )
        )
        (br 89
         (br 123
          (chk 8 5 2 4 5 16 0x05ea22cf1534857a52ca5a1c938283256b05445154859e63cbd0f22a222928c1a0963494d61eff05b2f663a2a939793e55857d4cc727a43c5a9238134521a98cd4e5219491912309304974a4a9c85624a4c764cbc14e5e53aa69f09583a3265a8eab828232829f4f64fd8c934b4659a23052197a862d2c14b418cfecb2ddcc2b49caa6c1132d125f215e84a94f93544a4d0c282855ab2c465314e55129cf72f116a96494914f2f2eaa4d0c969529958c3c524a6324c64f96219258a42ad0bec1979492c499a1a5c0cb3ea5afd64a4a09f8cb35620eecb54932ab7f884996589a3054746596c4657722e534b1a29296a4ea130f151659252c4d187bfc24b05464ff66aad9f2b (by decide +kernel))
          (br 149
           (chk 9 4 3 2 7 21 0x1250fe25e6f494cd10937d2d5ec922cbb1298a93a45d764254b4852d67ad5050fd9f9153f65e22a7ea54cb4f92697024e2a8fa12c94165e1bd158bb1c63884a2ec749e3e4f91667aac3fab686911484976a90545c4be2e82c344a92f92a2ed527497608b730460c14a6c5cfd262889114ed353f52f21d822dc876695e0b793952c133468d2e2ed526a7ca72548a96a96e66d4d4e3e55d4440faa7511077c8a9484fd544a76aa1ca88a8c95aa0a52c4c64cb5597175d832d8b57e769796ef98a8cd2d4a91f283c345d91a7e8a7669524bb5482a0e9d2a66499a398538ced58883550a9387c53b360ab78f8869aa53996889e445cd186884a424abe4b14ec52c5d356aa22bb117495028ca4253888a32a14247945daa29c53b261acd2128c886a04d1485092760a88ad59e45c8ba4a499a22dc1e6bf1145d535395314e68add4341e3e22e83df62a0f6a745d2514e8b99d9ecd23e18c8d538a78293a29e2e45d192351167ad55624ca714e8aaac8ac5c24a9388cbc326770563c3c20ea125d765591912fa3a525acfcab6392f48466863b267e90ca53d4b44b6c64baedfa11a58ae65ab2d5310a3e4c9669523356e3451125d351f3435887ca425a952cb5dcf46a8b16583fb2cd144521265195a86ae9c57cb688add4366b3e1eff (by decide +kernel))
           (chk 8 5 3 2 6 16 0x030ecf8bbf455983152528ab1c3546aa12c71412a55d7c9920fa45a5abb0ce96b35aa242d54e9153058f3b498434cd7cac47e849a2cfd86af4c911d264ee4194ed5316528990ee4c8a937aec5dac5aa4ed0e2e40511274b5474c79aaaaa2a5898e17c6f218cd31d2717052e2e93274a76696a2a52e63ced560f9446028a8ab8b90545d194467686b356e22ebb22eab2bc9d4bc297171bd7664897b25115aced9f0f037c15765a95619ab123260c14b52ad8e4ec28c8b9dc64b52f4c13262a1192ad5264cedfa45d21464b51f227abb54a02d50a77c8abc860288b341bd174056ac91197ca6a40592c118e66982505354c51918299abac43051651cbc25a92c04505f31513a9ac5d9a24aa8c5c2c4bda4a2e49c558245d6a2d4f94d4b167d0e1eff (by decide +kernel))
          )
         )
         (br 149
          (br 93
           (br 127
            (chk 8 5 3 3 5 17 0x053d5f524c9cfc416c67daa739464d532c415192aec7250b15a943070bd2aec62a4cb28526c715250962608224f2a93e4c10f2b16589d4fc3ee72889635147919544b13064a44488911a896efbb985b55fadb3d11242ae8b79ca5b3d02faa4a1498b992af9344c14956eb58b7889251cd6290d46a70f066a863214b689524c57a732956a2242f52a4399a935592e4f495304933361efd1562424cc64cd355411424b9354660aa0b0455a1eb13452620a87a827eb0487b44b1484b5a9bdc24cab2a60e6a99aaf845d1d4452141d57412a52d305fa1cd531f2334c13e57a9322211a7929a4aab12aa898292ac44b98a7ea5a58dae1f33 (by decide +kernel))
            (br 123
             (chk 7 4 2 2 5 13 0x02a70514f475f6464334c14268e8f50c4ab3e92abd1f828c187a4c47d2194a1e4251982aac688a1a6d5390a7224aa99969384856a1a90d4cab49632031ac62b4354ca9c8449a8690c1484d2c0b5a1ac57b199489355d252d63acf (by decide +kernel))
             (chk 9 5 3 3 6 18 0x022e15f1f51e6693c24c7090b54a1be5171aa67a82a3ccd563e5334b98f2d22294ad431e430504ce8f2920e33a4e49e661fb2737b54c7afaa650d273f43e6128a91512e8f88a42ab08abe686a3a3aa9a22b7a78609ab51445294f43f91e292f93981a343499fb29a598f1514313c9e2e29ef9464a585bd9d4b68ca50d3044ce528888cb5553a49472d64b090ad4265286aa72167888c55091fc3e492c251f331093465210a936ab3e7efb073af88b57d6e12db6a435f545497c93b828b704ac256e60db44949b3d5443e6a24d415285a89a31127b05b69973b6a98e0fab14244ef06b704856214d52abaf8b122e76d524a9db1c33515c196241ccb5cca8a7a4b8974cb548f1be76f90889633b6a8aecee1a63c152631eafa7aab0cd4f57a54d3427a54af55622d256a962a50a19db045352d2c6eaac815b75b6d0e422aeaea58ad15a5e9a260d643ee9b4b21268ac416756db686abc86a2254a71cca14ec2a5562928d194ab2856e6a9567a2aca8962139a0ab6429eadeb6f92ba4b67aa4ab61f2d544488a133d0f75b55c16a6183252d5494c42f4a1499570913152686d107b156b728672a68a1ab87152457c4a8e2d15598e862928396efb0e22a3533567283c252650d96f92860c1689176d32d251569292a936ac459e10d5ebf4b13e5252826793d2b5f2829114c4658734aa4b516a86ad458f431f2a196eaea22126b38f9354a521e1d6b33ea22dd77add4e2e1aa5350c35423d4ef92c55b54ebf1141c8a82ad137d88a9a536a610f192ac9d528285275360854d1f1150ccb7c89ead66f27a58c454d4d443962a5305ab171aaa685360f0d2b6d532d537c8566be9f9169eb557788b3e670f (by decide +kernel))
            )
           )
           (br 85
            (chk 8 4 2 4 6 17 0x04262e88ccc9333c41d626682c5524b9ab5f9ea2a144c52c66621250592465094c5aa2d4c588863a2257a25626684dd63118acce2e13db1a862bd5f9989311e13d35399273350d6224cad25e2a0792debe9dd8c3cccd4ecd7c943828b550c9524d9f0f16a54833b3526336866789312149a86b163bfc11539b352606725d9b3d4554e2d48b12e3e497669634324d9e444c90cf88c3c1f35f87a8e7f8cf3fc8b478cf3fe0ecd2befd999151aca1b34b551d339381cd270f1f32110f49849c3e22838934451d7eb140e75f88a2e8ec552921ecf093478948bd3351f113e6be4460e127431270767ccd5e0ce49e8e83a2a730ff147889feada18ff83887d7dab330f6a763bec2a5f683a3e54d4f47e3a18e5aa434f2bc54d5e87b2e0a19329465254841932999926cb678a9325fef7 (by decide +kernel))
            (br 101
             (chk 9 6 3 2 5 16 0x0849faaf41449d269725e8bad425f0549b1d3309b53a86484f9183053345cd164df073d16282a22608c766862b04d52c67b2f4987ccdd0513d66a4d435b8608e63043e59a528a70f26760cf66e63a4e2e50c2c5262dc2a59a6098e939bc44232bd498b186853c35825bbe62a18cad12e3fc349d50d9e5356b12a4f69b0d31cd503091b6b39ac418e66cde22849827c8c164a4c8b8958896207925582f92d61a4e9aacf99c3c4dc973260a8a886a4c54c9092e9350d8207d236c6439cca9d0c46a1e3064293588932bcb564c14a199209783c245acb187922c948526d5979152872f0609930549c3e7626e2a3374665287ccc94845abd09a998c3250560a4d9ef71435a8931394b5f290cf59a07f3ca4d8222e9ca4a932d59e0b14984aa334b14a53ce492a732182b0412639af4b13548d87aa43052131ad42cea0c3e86162a9398476a2a5d4d4ec97b80f2938296af727c49852cf23de329390850d253c91a88a4e1eb11ee0da6aa4c9b4448d878b15aaa450d0560ce441526465529cca58eff (by decide +kernel))
             (chk 9 5 2 3 5 23 0x0252fd4854f2f062cdd82cf126ff28633e124dd114a62a58d430a1cbd8a94b55fb3f025f3960b3ca94584bb3c3fc534f49d3359e9ba18c114e04d91d0d225622c58acd0a7c1a6e0a92098aa76ab04b626c9baa6c13fc9bb14fe0d560a9d173d25c12ad545ca8bfc81a58611bc539e4952dd161846f1e4b6254793f937242ff4352e25cff222d554c5bc3490a4a98a1297a6a16e236566b3d260c17c860ade6e938a866a4c18a932d4fd9ea9d1539c3ca9819f254348f4bdf30945c25ef90f94452f50d83179e89087922ea616d3754d2f8693af92cf1167c3d3f27a9fbf48b91722c8bd2d5f9ba3b15286679254e543a59fb294982a2f94fe7b2f07ea4e1f1707ea4e7e8bca443d264fa871539abc2830f4747cced050b76a9fb4745d262c687270a99169f2bc2a3197ecbd2628e1234b9792f90a728384bd376d4a507b9a4c2bd4b5e99343143649190c139c85275382860a729f29d530a91fa54b053925d2692cbc1629b54ca43f5271d10949c3daa0bd18e520a4b44c929ca4d545d0c49539325191832182890a2ac18e915484a59490d4849d47464ca55e9367bdc0738e9f2668fe88a4c4fa53430f94a6cf07a384662a8f41d4327283a86cd09383abc43daa18284a6e6f111ef1d093579624d925355074e5ef29678a596224c47ac58229c9766c3dff3328e7b9fe54d173fc3552962a2e8a9ee9b3988aa431113620e9b90bfe66c7 (by decide +kernel))
            )
           )
          )
          (br 101
           (br 153
            (br 123
             (chk 8 4 2 3 5 17 0x017a638bd484c76acbc20e3997c8f7d92f4de1e4bc7f43d374b88490f5ea2cc7485aa04a6775f3f91e8784d46f54a3c43cb12b58252c34a325d2917afd8e9dc8e8fe8b64a4c87a8ea9825aa4cd25c63a9f1d10725e5280a22af23c276c788c3daa07d88ca43289e4bc752d43d1915209754abe22153678ea7687c344755248af592ab1824b42c55ed5046abc8f25cfa49a5ac90214731d25ceec18689b16786847ac53a0a6975a9dc27d4d7a17b091113e926968435eb2516cf (by decide +kernel))
             (br 135
              (chk 9 5 3 3 6 19 0x009e946f945c345db542f458a966f28df25741e4aea71828b88b1c528f2aea2a1dc4b946c1041d74975eb1df21f28ca228088158b1daa0de8b25c7764cbc299065d85a982a72eccd2b731091304f24a91a41b1c3054e62cdd7a0e646b1d3704f15e1958283b5be5622542758e18576b10c22faa4a091920d624e9e463916808cd8ca346681bc57638eecd2948aaf431d62c1204f212d42562c72ed06f94985a9cc0eabc8b0a32558239a4c3f54e6296211e378cec149cdd9211e8094a792553111e53a62cd1766695eb16ac5c0f254b1ca32b8d529452a9b35af8565195a99a4eac4a893aa90ad4c53d44c245aa622042252a40ad4afa0844a62b558b24ae98e848c72a69a5286f9899ad58b8b11fac926b118e806fa5b14b1a8a12a94e5154b409b23c8d8884337ac422317afa9cc50c78b92e933c8c5506122c5414065a9a90d44480a237542502cd28248a72244b18ba2aaf7caac1832f11a8ea2212a539460ddad63370b55891a4452aab21288a62d58b82332f60aa2534536133558c5c12b39545195558258c761a1155794e49939455464583ccbca3254814bb045897a46aec2d6652051960cdc96a72d52adf2cf (by decide +kernel))
              (chk 8 4 2 3 6 18 0x11d0c1639fb2115e7e862be4aca428eb1ccdaf811162922c7334937cc869e8aaac222c77ca524c5117e8c92528cbe62b3b129549828e84fd242868b1fd2663830562c74fbe424c9f45b262b4713b969f66483161266abca34ed477c831e42a3a76fb2d457a76a38afa0aae2307276475f7270d5968f949df6054a9caf315f2949aafb325192d612484b563a2b2f14b2f5925a9768a9fa2bc88b0535121948609772188a3217abb9a84a55e60b151997c24608c1908b18683f98a8c92ac1286bb7cc55f652e4ecf17aa08c721267d47a09f28aabccf558206128ab3c9f10210a814d8f9628ad4f821a5e6f102ab5486b1564fa8dfa1069f8aabd9317 (by decide +kernel))
             )
            )
            (br 139
             (br 135
              (chk 9 6 2 2 6 18 0x0081a593ac12ec3f5373fca5be5261274b4c4a7a6e6392f4dd275b24a98c5706a31f2539fe0c1a7bfc9d21b2f49dcc0a74590255b2480aa5464a824e9b4b0489e4c1a2b0d3fc9d49a2c2b897be4435f27f902b13c89e98d0d3fd01648670be938ce796791d3e53741a8d8216e8b33c4f52d29b0d649fe5593148501444b167a8d6a29b4b0b5235624c52d27556a366893dd5053e52114649953830a8aa4cd7ca5a90d6c4692620d7a15b4693a93a4c46906a35889d55c558e16e4795163c44444ee4786324c8f2c72667a8c6f5dcec4587e90160bfcd53e5463f4c14e880a8d8e24a9d858d454b9ba3c51b1c9d8a84dd92635784095301335213e45199a4196e4595ed5031a9642848ab2a4b5156bd14ab180b1c295017cb045454b22d6a7e89b6099aff24288a1298890aa53124298d754b2bcdc8ea4213164d9d699b9f26082a6a2b5334c17f8a32ac1cac48d63c54224d5264a9162549ab210d544c255616b015b9829dad849d375596249eea7f8acc553a84b342762ab48a88da797fb047f836aac8b5e93a5295b162bd121baaa254be48b4258a24551274b122e2a17ab114a5e9e582c7498af2f51d0414466e105117fad49d1260e62aa5a6a52ca6ad6aac54939bb04d56782256293294458de242bd33662f914a225624c84c54b215493184884d442a49141947217cb557743 (by decide +kernel))
              (chk 7 6 3 3 6 16 0x009bb15463fd76fb1765cd47a5809f54547619d9119bb14bb043a8cbd629525460e92d2df6c724296854d76cf6099219ec92a454b1c54aec33a9f019dbf47c8f91fac92c5f63fcf913ea5821dbc5892d6298253bedfea31fe936395e0ff33e96a35dc542a262ca57651a82579924bcaf33e4223d4f33dfa4543f58f294d5ff432866a9214a4a5589218a894ab6a364849976bd22ac960c9d09 (by decide +kernel))
             )
             (br 135
              (chk 9 5 3 3 7 19 0x03e5aacf14622a58c34f998a6a90bfc062a959ec13dd1622cff1cec629c7f24d3551cdd2727a304c93dc6299e7ba2c609f2974982f67a7b98219ec1274d545a4ee72f04dd6a45a0e228ca4e97a0a116938e896a64a919e7fce44bdfe0f2ff6091d5899b191315251960a82c98691129e9bac6f725b052c64e893608995dac4cd9a822e5e93080cbd265b89358c1458c7422d262956e3265d916837fc443dcce49aac1fdf67b858c448b24d2fb1976cf1735d93d668932ac8b29d52d59083dc5f7f992a91016a860a2b0d3f5921260993ecf25aa94c721454c97f8265ab2155e3c6aa1a88a421eec924cd57fa2c408c1909aacf5187f12d3ba2a9329c2ac8f3ba8c56d3d4b445c5497917374984c95cc908122cf2937f88328d9ec1099504ff2c44852d45b548f49946bb7ccec465274952f8893a8e822552f724a97a3a58b048aa02cd7f88e8cd04b90ad57ba5a80aa65e93062d754d4c5527e99a60bfc42552ab20a97962cf9a92f33cb725e454a55b8f78287d96b110aed6d6b1d67cdc0775292fa322d2f498835b841c959ed518a80a2a67aae4248496cf44b6830112fb3c546783ca4d01264c533c1e5269aac5fec10ae6792d5ba12bb7cd0c535397f880a1296be5111f21848b2422a54ad514a54962f949cbc0935e9ab253ed522f4fb4d58217a8ac95411157d91aa35888b5a821927310b521cb480c953555bfe8625e9ac845197a3dcbd49a6ac11465aa82a1ac47f8ab5487bd8c8f589465d94e2ac9749849c55171125ea1c748ca5a4648348552d50c552963050935295a5496224c6f22d1d2422aca723546828a329c9323d63516289320c8d09362a8ccd12697ac4a88de53a5aab8abe676c7 (by decide +kernel))
              (chk 9 5 4 3 5 19 0x090c45154a5052761433e62ac167a12212cf5788751890b3ea74b0d594a228e91d609292a71d5e91d1fc8f11d454de57aad5201cc9e31a559ec12f4a990bdc414869f282a3a6f51d56082d6e428eb153e3e43153ea38ab1c2de0a19eaf2d4a38488ab24c144496922213535a92d51bec6093a1aa24cada8becc948aae2a222d09a9a3a8698d6a9ca2abd08b678fb19f0d608fb28663454935e89899f056ac844b88492f114890d51a5a8aa42a91435a8b1829aac77bcbc0c6869fca6cbc64c543fc85265592d2c4bd4859e16b2f25f53049af60a22d114a59e25dab21a18b99170d2f4414e65d916a1d1d2117b4795e8aa1290aac3f676a3a2a9f20a8ea2ab7131305214985ba5321356872f7dc9c9094b2a4bd153212d4a37b84593e51dce4eb198e20a8328cab12686a5e24df664845bed5233d565a86490e7f33d464a53596bdc6a976156932557a146c994bf4869471507bca5622ad2788a2ac73e6770720e9482ae973b14b649f64fb062a183052d415258a0d6b155d81e4a520e0a5596a21aab183053ec55ad4a3c458a17ab5092cc506b13e5761aa79294bb518f9948c51265192f5895292c6431546fb19a8ccb458b04b58aced8e2526aa9aa9c65114dd2d304c97e88891628cadd7485162bb4e437a6ec1828c14e4d52ae8321051a6a41c14a92ae43254a4356432d21a31d8a334a34a56a5ec5422d0628258c55465eb25ee4dc3ed8228cb522cc155c2ba5ac66972f63c5423305454c92d57a22c234de5a9171963bde86ff (by decide +kernel))
             )
            )
           )
           (br 125
            (br 123
             (br 81
              (chk 8 5 3 3 6 15 0x088a4a96a7c930c102c4a988d7e669f8ea5a434d193a52d51393f6520fe838bea98e91d8a91e01f5061a47899d7d8eb7a6f1d21a9fa4f154f814a9bb55528aca50ec90a54f98221ab54b5a24de6a4986d2b51d2b29c829632934e58226a937ea125254f2769acfd39475530d2a3372923f61a4fd495451d54ca59229454c445490993a3a9f088a1c9c89ccee22a8a7d527e8a931612c91272a61a4967e15258994254ca634147554484aa2a0c9d254753ec16acbc26252a9aa09fb1d4a6660a55496a7ea2b1d4a676435414564e2229f43c648bf25d3788863a1a4bc761f3b6a9274860aab (by decide +kernel))
              (br 85
               (chk 7 5 2 3 5 15 0x024a9490539857ca963ce4b54b44e5516497a5aca4324b186b3ea619f5349cdc878c7116c918c9cca52da99273b023e23196492903f63cc464a3d1231cbd0a96497a8f528254d547d1c9f4b94716a2fdaa57ca60e22233592444cd0e562445293248127c349167ccc57cbf868295155495ec98e848c353b2d60b2708b4ee2241e0a2664b95283c457b21 (by decide +kernel))
               (br 151
                (chk 9 5 3 2 5 18 0x05756a23d43285524ba6c7313732951478e6ae854ccd5d4da7c05091a6d39916a4cfc578ce47c1d522a4a1575823041ce7ea722caf6690d53d5d545374ba4ca18c1336a627e4596b53ae9ec48490a730d6088358826c9366af4d109ca94af6099a24d5a5896b0d0a8ac32134535a1af69ccde222d54b4e55116a4ea1225c83d0d5390af652cf15e127211cc90a757a4a50d2048523da209b5e94e68a459a21a908a7c86e69309fa7643431215784ec856213f1949d4d820cf2757a90d0c88a4227ca722ea6830bd486869b5ac1424a53af4ad8489b4b5620fdbe94293a5a8ea7c928a9a4c39a0e224913f5169f1255267e9b88a52bd5484daa429e4a1429b29d5388af59a1334e5515262292a6c3992292839c46668e8344a932a4a8eccd069f053936bd4e4a927e228493f82a3a4153929ca4a73412a61a87a4c9883f53341a7e235360b542534323d5e54867abc912a4e62a47b21a47952af0f64298214a36ccc296228ebf55234493c356a9f418a72f4b107329ea69b93e13f19334a999e3b93e7386b0445860af48b4ed3ea92f61fb4d122cf45848a12549fa56c35374fabd26c9 (by decide +kernel))
                (chk 9 5 3 3 6 19 0x00e68f4dccd3727e28693aa6bb9488b41e3ad51074b562688a1c9d075ec1460a528aa0ec926e3f47edde6626693b05aa8393726218c938ca6e57daa045dfd259faa4931cc49b050723a9ba5d7b338889ba4aa1b04a1ad4c78295f086b05314e48fbfccd072869b9262863dc45075ec852d13123cbd88a7319a9a7c4fd364fc99a0f2943daa4de0a14e8aca5921258ac4426e83a9c744e93650d7b2123b334f91d14f0543c9494726d1e29ccf332663053e8790f4ce7e5b13e5fa2c6089d0f7115ec85273b0498c4aa649a4b5914b3960cde428c84199b3303e8da7e89731b04cdb187951d6b3981ee429aa7c9ad0d3f4184facab532539335162beb2c86660f4a5334af22d273717a569623348b2d51e15fb1cdc83ccc49cee430d1095eb56224ec86a7288cdc3053927426d196093a648ad9ca3e1a9accc4dea618b0d19e67218e81c57a6aa841aa83af4d148536b12b4458ad9b95399abc319114ba96a988391ed141ad4455a290aee52cf (by decide +kernel))
               )
              )
             )
             (br 99
              (br 153
               (chk 8 5 2 3 5 15 0x041d4d23d1d2420fd5a6a8334bd2b5f3212fd0f8391529c8793e0c52355e64ce52551be45e98a3e45f588898485ebe6422bd098a94f1124e4e5093347ed5afaac4754f27df228c57e7f150c55194e43c3e222227c9471560857df3159284e8ce53aadaa2fcc91258aa7c8f938938de88c3d1527e0f3b111418b144411761326220469293a9dac5f3154f8bf2228ed0d574709d5f8c9519435888b6094d96814e9b60dd64a22cb108bae9f288a7e50d62ad13b2154d5069264a7f0711158831a9cb1649292eb1162a8c112c927d465e962c18a84955af92c4888fc444c55699c568c5157519484593e635565ed3d3f52e6a2ad49a088326cada9c1c54a825b42c5527c91252a92a0c458aa30c529d4a13a9b5e89f58b0642ff (by decide +kernel))
               (chk 9 5 4 4 6 18 0x10f4649f0a31473914b074ed435585455a2df5b49e0eab15ba1cee42151568a551c3c9f8e9218cbe42ae4293a0f050ab90853aae1e54e6f111513f5378e8ad3f427df2c128c27c31ab4ab2f6875b028eb6637c97b0790a6a1074328c295475b4d64e3565b1702a48951ac4ab27f072f55b9092196bfc0e65195c1fa84d8cd7370bf3f49cc86bf27242a75588394ebd03594ea95e89fa8d92fd8b82f60f3f4ed4b4e5ff29056be5114953557e1e1095fa1e528de92be51d938b11fa419bcab27e1ab834392755a8c2fb0f3f525446a29482b50755af6434313194946a52621ccd54494b538b9630a52f60f3f4955352d3902c5aaa3496a30f7faec324f92ee8693888a4a4c47ec9c41e6293cfd2526e589ac9fa9d4b64a8c60cf93f85f96a6698cbd458c1af4649fd062bc8f5889f4fc57962c95185749d564452509d388ce458b59bd1e88a7ebd5dd0e2e0cd21d1609f90af4b11fd0743062927a1a7d8210ea59c88edbd3f8889f9289f2c460956465626b21d9253a8e7612160ee660898dbccd53507023693114e6df8364e762530719a60d249529cc902fad73b53e4e7e0aec125243b24b1a5a8c2547b20c3054a64a7ea30f6b12b841a54cd2c4ff437fc5445c11f3f2962f193049bc44c97e9052fd1108f2bf37446c69f84a2a1674fdbc22b1d5599b2702b6ad94c54cd93c5c41bfe8747 (by decide +kernel))
              )
              (br 93
               (br 147
                (chk 7 4 3 2 6 13 0x10f46529424998d5495462e652a8e0e47be424a9d45860ac4a61dd1e12b090a191e9d2a612f9475aa2865e91f09828a1c151d455574710f23ca37c9679488f82851ae6f910647c151daf89347456d16434c6f921a8491705a3adca892516192af62a1f361c1921129a0ab7637e866be5050fda4d842bd5b5b96a519fb29a184c6b7430ad319565893551b34a18c1a0a32fd4a5ab17 (by decide +kernel))
                (br 139
                 (chk 8 4 2 3 6 18 0x01fec12c4a327f110ab51c1ca996343111314abad91152f065346096e528c18cc942ac60c956f21a993d0ad98d442dc67c94c14fe43530cf39860d6ca6d455d98a6ad5a1c3c25325a5a6223468a429295231a6294ac462a947f846dace6bd10646941c1a3c4c54148622ab14b9092d30562b7b18f91fe4eb04495297cac453525a5adcab51847ab73149498a93610ad90856b3caf2dc7f588ad5f91e5185553cb12d424eb6ad15b2528e9616a90af456be4a39fca68715058d3290cb5a28c97a88867b44a99a89092abd94833e96878bf54d3d16344d04a396b4519305aafd (by decide +kernel))
                 (chk 9 5 3 4 6 17 0x0d12df1d35505213113e45bcab44529414f967c8535090c26a6424fd4745fe423558323d168cc4459d5a7e9828691f1567858a4b0917eaf833d4366af63254c60c9613111534789ac951167be4256231d1114a5a223c59d5b297c8f92c61b15a387eab252ca44a4d5bba1b1109119a5e954ad849fa344d5c1cd42f6127e8256ce92c25aa45535436224a52523c35522a8b3df3478389333d532c4bd19e4987c97b4d1471d0f9518ff5f12a459a3412c6f7157fccc545a21aa15a771bd3a84a2b437c9192945468613da1cb5aaf9496a64e54323a90946262afb1e969dc8b0adcf65a4f49d90d4e86f95b8276864e6a6d10ad266865b957214cd0d1aa3441d65a2dcad8ea74073b69124a95b5396b568650d0799be425ad148686434ad232d57ccd59e1f29ae0d210eeaf9352dd196ae3c55a2c3b89aabed567ccc999438ea4a15af9294af909252a25ac856f5388856d4d31485352d6a317e6889ca5a92d4c8b47947337fc3c88a2a4454d1813e6cf071197ca0f159983fac4a098a28d625e8c153490a52bd0bd49ac66715464267118aa5a9c88592899b0492a32d52c5465cd534b6d70f7f892925948bd24623090f94a64a88c544a62b4329ab5a422a68cb5521a1a227fc3d9f3f (by decide +kernel))
                )
               )
               (br 81
                (br 127
                 (chk 8 4 2 2 4 14 0x09da5e2951927b318b853cc4b186b249f92f4952d4e4445259fa73219e85bc45254e5430a6d55f264d2d3f12154a5ab18a84b58a4eaac97a2209788955524552d7cac422d398aa4ac999b344fd62434a92c61e4f89b52c8c92a4e5375361a0d2319fc937c83f9f51d435522a62ea509ccc61a3e55227f318b9374e63ac91498b88ebe62292a868c89354ac445e8690a765498a2c6329f8a88b2eeafcfcaf98a50cc57c9524fc8b4993b58c544998a4ed6224d9b210c57ca4254a7e66c1 (by decide +kernel))
                 (br 153
                  (chk 8 4 2 2 5 15 0x04363a68d7c7e99a60a3b2f0fd4b5254265e3f66a8ea523346290222d9a22cc52a49560cbe1a27e4ebf5a2d50a16086ab14b12743261a4349d2653987a22cd4846a91f094a65ef91aa25e8cb55524bca52255a097a230d58be53702265ea9589f2d56693b4556a8708c86b216232f6aa428ea6e4e86293a96b05354944352d53582f92d46a9f2c98489cc362a9f09abf4cd649f22c50d16a9aa1b1d13e9899ad5484409214549d66be6beab (by decide +kernel))
                  (chk 9 5 3 2 5 18 0x0126f90bea4c5d374944ddf3210c15344fe5ea6b261a88a4a4444ee22a6c5cc1cbe6e3e55612f45e6288a4a9fb04d16ac3c5ad2f9b8f955c2424df208bd550d2760b4b5b95608b21b5b82add351f254aac86a6b17938c4b44ab0b73f9269f8654348d27449a8288aaeb609d2aadc2853a58a4d82f9083b45129fa1ac90918688cc34f9498c49fe2ed5879275443268252c5ca8850512b724c7b3246ad45a31d21b194840656aaa33f97a3a4de43117e9111f243e6e648992de1a21c49d3e41b0535545ab2f0f9afaae12c51094f61a4356210d87b34b9c24fd1933e5833b060b5552425f2c5498c5434f94389dbe6424d49309352c9b6096b0f10d324d587b144d541648c93058afd4862e23a82c9c87a4e3246493b0f98c5ca8c4509484888f6c5063668fe5742c6b6b1a4f3d87be56ea708b559fa10a49d9b410af4fe4a68cdd0d16f668a1b366e57e1b318b8571a34864e9f1374344e91e86a4c93883629274989d204953fa7d831721c9394313ac14362e22f0f43adc24ea1add3b4e59aab7c83e66f21116544af3e4c58b845aa3211365456958d63175b87cac5570f0cd3266f3f88c54049a05159f85696a812948ba5a4f170938ba3a438939796e55aa59232452d265b956a913a53a965fa7f176a854cfc4bcb768c142dd3535b5452d6e0dab72ad8a9fbe61329 (by decide +kernel))
                 )
                )
                (br 153
                 (br 127
                  (chk 7 3 3 2 5 13 0x009eaa67f114e442b4423d4349831a6e5e0c531a6ca924d7e1fc97589393e549504474a9b28c59d97aa0abf2115264afc4d89b4fac62ac10a749622968bd324f95044ec939fac62a20ecf2c44352ea79082b5171511683c8556cd (by decide +kernel))
                  (br 85
                   (chk 7 4 2 3 5 13 0x018ad52fc4762a83b24458e66a8738390733c47a1e2c48f67a1297099284913559e4794e8b88b3427cc52424a8fd4fb3caf94733d2eb1889113246899e86c3e3ab51fa41c4794a4b89f83af51588826f11265357eb44c92c454e1288c1ccd67864c1d2512ebd1075ea828ab35f2af (by decide +kernel))
                   (br 87
                    (chk 8 4 3 3 5 16 0x10f066909479fb531537ec357a2f4548a9544975ebf65311084a1a66b269a4e8ad505554649fa3c9d4857a3348491e4eaf4d14c8bd94be40cd4ec1e421830f8c93592a2a0e6b13e415a5292a4293212f3f57d3953d264dcbdfa83c36223f422afd909f2a9cdc4e65f0d8e85eaa2688ad62cbc5693240c844cac49faa6525898684ba66424abf652cf090a87370a79372f0974e47390cdd9efd8882661a60a4b2f7c84f182b124260a3a6493b4341e2a9f (by decide +kernel))
                    (chk 9 4 3 2 6 18 0x025e8710ea714e8a91e9f2228ea329895b27c21a9b29d0f3f41d8ad513b8aa0e4f86753b2427e22bf1213f62213e4e94e9512d7c84793628647a0c4baf526f9127118aac488a2abfa389c88f86a3a88c547ca225397f0f9d83391e26eb0d1c8b4f559a1c54286b13fc951948456521a191e9e89e97b1528721589aa4848f86c4411e4ebe62aa98a9b44f987a4286c759e08b4fd5309d20d2e939369f8ca3a29e22d514e9f8102bd2949f8cb551d4852ecf053c467e93b2435532a684ea7d7a648a7284bf678418addf54145a7c318c92fd26d5938f921a27d7b19484a4a7254c452f090a12950d4b833a048ca3a889f2974187cc35534d82748b4caf5390a92c5024e91ef911e2cf19c18bf2a5170d0d57ca7e5489986a5d270f97b040f99f97e8f3f9164b88f41c2c4d53f92e878c55f94f119d8438978893aa703061e2a4888aa84af52e45a4d4ed50e68892e6a89b21e25c84aa5aa908737ca4d4eb107322d4ec997824daa86cbc26d6298a227313b27884cbc9a921889030d318e64784dd8288831af5aa18d1eb10d54453b5e87ecfd1ea7418f92123697a90a9c8ca85269721a18c47a6c0e24f2984de2a5323d26ad7c9fc3f5254848cc4460b2442511454f95ea3d4e8b67b347e90f23c539628aa7c4d9160fd97a9d3ebd8890f21ed10fd4ec850d0fd425163f5a23f42431d45962116fd4fd0c22dfa3fa3e6e0854f91e10a9ca2e5efd86c444359225c2fe1a90a2d5384ca59eb5 (by decide +kernel))
                   )
                  )
                 )
                 (br 147
                  (chk 8 4 2 3 6 18 0x04fa4d0f09ec15275f060a4a41be4cd43d265a8669fab5c357353849a4266a1e53be43e50521e66a427ee0d270d628879fa33562930849f287a4d82c56acbc49843d16935391d434bd4856e4f845a4c830a77cb34b53f49f4867b3b049962cd50df24ee0aab057c352655886a4a93668669fa93538669fa334fd5461a9350cd52b66696aab62c5c3e6d25cca74983151641be56e2d2f9a1943045dcd277b25e5e5a845858adcfe9350c435271766814149cbd176a97ac57e8c52c50955d1c1617eb44b0b0682286ab6485f91e57ac658e9ac1020d3f3b51d8343059e9aaf182a0d1d174994745e86b71435ba4aab7c82d6c3492c32113ba494155b2426f4948561a1be63b15097be526a19922dcab5a9aa15217f1d504526b6a6cbd93170f24ab55fb29 (by decide +kernel))
                  (br 135
                   (br 138
                    (chk 8 4 2 2 6 14 0x0a0d0d25534525a257e42283219b89096a46a2ca92c6762c6a1bfe7f110ff60d265e9563125bb3466cc51a093225922ada2cd0b723d261273723c8326e86c1a085794360a0c25a8f608c15b83fa1a96b05521fd3a50d0d57a4c4451e569ccab58c5c167a1b05fe2428b5b8c1060b4686ff0b3b06d153687370c14eced9e16a5255d9bd0c9bbf62e04ab24a95a9634355c744852da19435b9062c4a724cad2dcaf888ff57d3f45c4d99e5ba2c5cc9ba5b4353d397f94f4e53a8685fc5d2d52d1947853e871722d6e9308147539535439ba0d82f9 (by decide +kernel))
                    (br 73
                     (chk 9 4 2 2 5 20 0x00855b916185fa025a553a3e5aa7fd2c45e969c90207cce65e6345d2152f065b2724ea1a14f193f4b7989028b21aa59f27f0b70818b9fe7fa58b645a159e0b64ebe50d3548ea226a8f33917e3ca158a08f1e67aa75485fa142156e5b0f93095224b174ec7ccbc869aa5497a53dcd432dcf56229c9d12d7c952d50bd4859e58952ff4352ec1117a9917a59113fd73354b627e2aa62bd398bd4b92f121a9a6a674dc7f07cce642928f945cff3392f4b0ad2ad923fd535e9cc142d597a769b93a1fe40b049d8b8f92f4a113b17b996d9e26c7b11e3d96e4b511536e6a196c1f353889aaa1a4a7325d624454d4b490d94a72844dce6ab07eb1040d2df222f212d89d424fe96add8acd11e7e82a51e4c982bd23a7c92228b265e013266a7112ad1d0a913696a3d82a1c5ca5a2e90add621f2bd2227cabeab2dc5489ebe59a21af960c5d8a102c121210b0d609e420454e729fc85f2cd0791170d60a5416e8bd6cb2a73439bc459eaf (by decide +kernel))
                     (chk 9 5 3 2 5 17 0x016e4d9ff511fe4dec64e4974dcff10ab52bd16cf00ba5fa32815bb0464ad49712a54d36508ff4b8b725d6acf4598c08567a95822228b9fd625496a7f86893288a1a84b3c0cecfa9840b3e423f89ba1b312052ac10cf3fc989fd32cd14360825662c13fcf9334feb113160a128e9fea95b82d4b19088ca5ab11f28eb04fd2b24e9027fad686cf4b87cadc3c89788a123e5094e4a599a84a6a7ea7353408813f5174e87c9828525ecd25d3986b3d5e8303fede991ed366283e6d7431f29b495170833fd2e8bad4ad0a8ab5f23f4ad2c62e45d2f88abd9e73088d0d07354e62bc648735790666b14ae54c68d0c4a9a258a231727a073adacaf90e6262739ea6b17a18496caad3f5119bb349e8cd116739b91d19b212da6696248c5e86af121a1a5c3250a4b96220d2125d9b3b67aac9296e2429296a54cfc8b7f95133e2e0c109ed2d82bd3e416e897c9194f5112ab346a96ea933a0c314cf31845e969cb3c4e4a9279fe4e495486126360a2c33d0247a22afa9823e22928f6bd07b4dac6c93f45e9fad52a627a88a6d9a324b15ab3c7f9aa9b8569325e9ab5397b14e6109a9b24b1041ceccecd25d56a7 (by decide +kernel))
                    )
                   )
                   (chk 9 5 3 3 5 15 0x0464bd2c44165f4341c484b597a5283c24286c19ba0f1511962a521831d4d52967bf44448ca84b56797325e10ea96a9475eb14066b05ab2f888979ab1154e2e1394fad4a9d1ca78cb3c888bd3255249ca5fa0f9446a72f24c6a9196497ac50b524e5f2914e232c13f4b5a9823cf992a535324e6ecf848908cec1335071174ed3e0e717678f76316a33c93304f93362f4309f5494b33686ff8a826b3767d8d2f1194459f43232a192f94c24535419ba524a60f150a788a528383049533516b5c4424daa67cbe86fd4bcfc7c8c51828cd4497a3283be497c459e414d15b88b037a6d9e732862256e938b8b7445560cf92a435323219e9354e429ccbd432a30707c916a7a9a862225ea44c50bdc68a1af643294983050762d4d3e0b592a424849496b254665f534459f3f8481567367a52a9c4425a9ad459e94c5c5052d8bc1c6785ed4e5e5384bd92c52228caa690b3e2e15b4f6a64ba4ca70a5225715497e62c5c8b91122d3997a424ab3e533f7e91103993e2aebf218899294cdc9696b23c224a93e4b190a0e6e283374a6871711d9b8c93e41218ed0d4d9ba8286b062e94d2c92a5248529a1890d25592b2cf182f9325298bcfe2aaf (by decide +kernel))
                  )
                 )
                )
               )
              )
             )
            )
            (br 127
             (chk 8 6 3 3 5 15 0x00ab83b440c54b6ff4928d075f9f254b54bd13d45d073045a56d584a12c60f2d9a98acd2caa097a242b59ca4a3153f22e220a952962bf2f583151214757a14b90917a4a657e0898baad314551da08d188a5208d55b4552354a523e92a228ea2e992a5821494d4a947541116976096a509572196bf4889a214a8525d8266a9633c973353f4944d98a354d1495014444bb059a434679aad131d7f7f29868a74ad25429e9d4195a871bc8b13f41aa48082bc45259e9353f59a33582bd07619b174fd7a9317e4462e45aad1e24b5f544c11494fd5130622304d14d64a8f5889cb051125a86a7e8baa46a96233622c706ad3539bfbe5470f (by decide +kernel))
             (chk 9 6 3 3 5 18 0x00568892d51f1755d04212931092a516aba3a222bc8f2520ad399744c92aa098c57a8e9aaae12039bccd64252a22bf8bb5404a91e57d061266aae2e9dbe46894d5bd0d5894a5e8425a258afe6a2b53109d22e129094abf6a81f92650b44ad454cd0a7d1d16589a32d94a22425f2cf0ba8c898b5466a7b3556e221a36720d112641bcf256a222b4ee530ee8f2ce3ba8df21597e93d6a91f1125a59ca756ed668a029e96756d4f4753d9c94f4f55f21ca356e22f9a993508b60a4c08347a0e7922d5621c9322d8e11e872b498d753515da7ab6accfdab1113129a0e47883a0c952b49b285326391635496c1ca315a518ad6694d5b55888a7260a0c31d159c89ab44998894ea31516a9562b6d596c1d0e222a31461dca696ab6abafbe414a93609626f9d8a98874495a4c962adc448aab686a128ca86fd1068689ec355ba6a22a1b042c61a1268f04248529cf512ab15d9ee2ca356e22444d1126c730686f915b57555989f247457dacb5a5a13a890fe62cd1f33d304832c4de14355612a0a2450cbf2ab05199a829e631917ec14054a15d9aadaa8d0d3156c2a551c4a62aecf622d58b898ac42f6128cbf5430a598a324ab542753166824f31ad8c14c69a8cb55154e54625a8aaa260d348ca7296cd6865444192a56a933521b3b83be42a739689627ca325bd3946455be6871d0997c9353f484dbda22b28b23a92ab33f45c558f33d163196ac459f0f (by decide +kernel))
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

end OMA.W315RedEndpoint122H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1.H1 :=
  OMA.W315RedEndpoint122H1.closed_to_H1
    OMA.W315RedEndpoint122H1.init_r_bits
    OMA.W315RedEndpoint122H1.init_b_bits
    OMA.W315RedEndpoint122H1.main_closed
