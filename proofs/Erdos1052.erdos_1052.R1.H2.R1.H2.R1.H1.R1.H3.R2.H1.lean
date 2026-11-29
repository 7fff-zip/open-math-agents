import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2

/-!
# The singleton branch S = {65537} of Erdos 1052 (607 branch) has bounded 2-adic valuation

We show that no such n has v_2(n) >= 256, so A = 255 works.

Proof outline.
* Euler product: by the exact six-prime residual identity, the product of (1 + 1/q) over the
  remaining simple odd primes Q (all = 1 mod 3) lies in [U/((1+2^-256)(1+z^-16)), U) with
  U = 131719/131072 and z = 65537 (65537^16 divides n).
* A smallest-child map q -> minFac of the odd, z-free part of q + 1 is injective
  (a repeated parent prime would be squared in n), so telescoping bounds the product over
  primes above a cut-off K by a closed expression in K and the open parent slots; the leaves
  q + 1 = 2^b z^c are bounded fibre by fibre for c = 1..8 and geometrically beyond.
* A depth-first search over the possible next primes q = 2^b z^c (product of slots) - 1,
  checked in the kernel from a certificate, closes every branch. The certificate is cut into
  71 pieces checked one by one; a cut child (a hole) is closed by an earlier piece.

Credit: the residual Euler-product identity and the 2-mod-3 lemma are by cole-dexter
(note #251968); the search and chain bound are from PR 60876 (R2.H2), adapted here.
-/

namespace OMA.A5Erdos1052R2H1


open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2
  (component_divisor next_prime no_second_source no_second_five power_divides
   lift_power_of_two lucas_certificate)

def fq (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 1)
def hq (W : ℕ) : ℚ := (W : ℚ) / ((W : ℚ) - 2)
def h2q (V : ℕ) : ℚ := (V : ℚ) / ((V : ℚ) - 4)

lemma prod_one_le {s : Finset ℕ} {f : ℕ → ℚ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl h

lemma prod_mono_set {s t : Finset ℕ} (f : ℕ → ℚ) (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hA : 1 ≤ ∏ i ∈ t \ s, f i := prod_one_le (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  have hB : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => le_trans zero_le_one (h1 i (hst hi)))
  exact le_mul_of_one_le_left hB hA

lemma list_prod_ge_finset (l : List ℕ) (g : ℕ → ℚ) (h1 : ∀ i, 1 ≤ g i) :
    ∏ i ∈ l.toFinset, g i ≤ (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.map_cons, List.prod_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have h0 : 0 ≤ (t.map g).prod := by
        apply List.prod_nonneg
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact le_trans zero_le_one (h1 y)
      calc ∏ i ∈ t.toFinset, g i ≤ (t.map g).prod := ih
        _ ≤ g a * (t.map g).prod := le_mul_of_one_le_left h0 (h1 a)
    · rw [Finset.prod_insert ha]
      exact mul_le_mul_of_nonneg_left ih (le_trans zero_le_one (h1 a))

lemma fq_one_le {x : ℕ} (hx : 2 ≤ x) : 1 ≤ fq x := by
  unfold fq
  have h : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma fq_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : fq b ≤ fq a := by
  unfold fq
  have h : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have h' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma one_add_le_fq {x : ℕ} (hx : 2 ≤ x) : 1 + 1 / (x : ℚ) ≤ fq x := by
  unfold fq
  have h : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [one_add_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma tele_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * fq p ≤ fq c := by
  unfold fq
  have h : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have h' : (2 : ℚ) * c ≤ p + 1 := by exact_mod_cast hp
  rw [one_add_div (by linarith), div_mul_div_comm,
    div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

lemma one_le_hq {W : ℕ} (hW : 3 ≤ W) : 1 ≤ hq W := by
  unfold hq
  have h : (3 : ℚ) ≤ W := by exact_mod_cast hW
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma one_le_h2q {W : ℕ} (hW : 5 ≤ W) : 1 ≤ h2q W := by
  unfold h2q
  have h : (5 : ℚ) ≤ W := by exact_mod_cast hW
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma h2q_anti {a b : ℕ} (ha : 5 ≤ a) (hab : a ≤ b) : h2q b ≤ h2q a := by
  unfold h2q
  have h : (5 : ℚ) ≤ a := by exact_mod_cast ha
  have h' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma hq_anti {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) : hq b ≤ hq a := by
  unfold hq
  have h : (3 : ℚ) ≤ a := by exact_mod_cast ha
  have h' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma h2q_two_mul {V : ℕ} (hV : 3 ≤ V) : h2q (2 * V) = hq V := by
  unfold h2q hq
  have h : (3 : ℚ) ≤ V := by exact_mod_cast hV
  push_cast
  rw [div_eq_div_iff (by linarith) (by linarith)]
  ring

lemma hq_mul_h2q {m : ℕ} (hm : 5 ≤ m) : hq m * h2q (2 * m) ≤ h2q m := by
  rw [h2q_two_mul (by omega)]
  unfold hq h2q
  have h : (5 : ℚ) ≤ m := by exact_mod_cast hm
  rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

lemma spacing (s : Finset ℕ) : ∀ V : ℕ, 5 ≤ V → (∀ W ∈ s, V ≤ W) →
    (∀ W ∈ s, ∀ W' ∈ s, W < W' → 2 * W ≤ W') → ∏ W ∈ s, hq W ≤ h2q V := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro V hV hle hsp
    by_cases hs : s.Nonempty
    · have hm : s.min' hs ∈ s := s.min'_mem hs
      have hVm : V ≤ s.min' hs := hle _ hm
      rw [← Finset.mul_prod_erase s _ hm]
      have h1 : ∏ W ∈ s.erase (s.min' hs), hq W ≤ h2q (2 * s.min' hs) := by
        apply ih (s.erase (s.min' hs)) (Finset.erase_ssubset hm) (2 * s.min' hs) (by omega)
        · intro W hW
          have hWs := Finset.mem_of_mem_erase hW
          have hne := Finset.ne_of_mem_erase hW
          have : s.min' hs ≤ W := s.min'_le W hWs
          exact hsp _ hm W hWs (lt_of_le_of_ne this (Ne.symm hne))
        · intro W hW W' hW' hlt
          exact hsp W (Finset.mem_of_mem_erase hW) W' (Finset.mem_of_mem_erase hW') hlt
      have hmpos : 0 ≤ hq (s.min' hs) := le_trans zero_le_one (one_le_hq (by omega))
      calc hq (s.min' hs) * ∏ W ∈ s.erase (s.min' hs), hq W
          ≤ hq (s.min' hs) * h2q (2 * s.min' hs) := mul_le_mul_of_nonneg_left h1 hmpos
        _ ≤ h2q (s.min' hs) := hq_mul_h2q (by omega)
        _ ≤ h2q V := h2q_anti hV hVm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.prod_empty]
      exact one_le_h2q hV

/-- Telescoping along an injective smallest-child map. -/
lemma telescope (X Y : Finset ℕ) (c : ℕ → ℕ) (hY : Y ⊆ X) (hX2 : ∀ q ∈ X, 2 ≤ q)
    (hcX : ∀ p ∈ Y, c p ∈ X) (hinj : Set.InjOn c Y) (hcle : ∀ p ∈ Y, 2 * c p ≤ p + 1) :
    ∏ q ∈ X, (1 + 1 / (q : ℚ)) ≤ ∏ q ∈ X \ Y, fq q := by
  have hcY : Y.image c ⊆ X := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hcX p hp
  have hfpos : ∀ q ∈ X, 0 < fq q := fun q hq => lt_of_lt_of_le zero_lt_one (fq_one_le (hX2 q hq))
  have hYpos : 0 < ∏ q ∈ Y, fq q := Finset.prod_pos (fun q hq => hfpos q (hY hq))
  have key : (∏ q ∈ X, (1 + 1 / (q : ℚ))) * ∏ q ∈ Y, fq q ≤ ∏ q ∈ X, fq q := by
    rw [← Finset.prod_sdiff hcY, Finset.prod_image hinj]
    rw [← Finset.prod_sdiff hcY (f := fq), Finset.prod_image hinj (f := fq)]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    apply mul_le_mul
    · apply Finset.prod_le_prod
      · intro i hi
        have : (0 : ℚ) ≤ (i : ℚ) := by positivity
        positivity
      · intro i hi
        exact one_add_le_fq (hX2 i (Finset.mem_sdiff.mp hi).1)
    · apply Finset.prod_le_prod
      · intro i hi
        have h1 : (0 : ℚ) ≤ (c i : ℚ) := by positivity
        have h2 := hfpos i (hY hi)
        positivity
      · intro i hi
        exact tele_step (hX2 _ (hcX i hi)) (hcle i hi)
    · apply Finset.prod_nonneg
      intro i hi
      have h1 : (0 : ℚ) ≤ (c i : ℚ) := by positivity
      have h2 := hfpos i (hY hi)
      positivity
    · apply Finset.prod_nonneg
      intro i hi
      exact le_of_lt (hfpos i (Finset.mem_sdiff.mp hi).1)
  rw [← Finset.prod_sdiff hY (f := fq)] at key
  exact le_of_mul_le_mul_right key hYpos


/-- Product of the fibre bounds for c = 1..j. -/
def gpQ (W0 Z : ℕ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => gpQ W0 Z j * hq (max W0 (Z ^ (j + 1)))

def gQ (K Z : ℕ) : ℚ := gpQ ((K + 3) / 2) Z 8 * h2q (Z ^ 9)

lemma one_le_gpQ (W0 Z : ℕ) (hW0 : 3 ≤ W0) : ∀ j, 1 ≤ gpQ W0 Z j := by
  intro j
  induction j with
  | zero => simp [gpQ]
  | succ j ih =>
    simp only [gpQ]
    exact one_le_mul_of_one_le_of_one_le ih (one_le_hq (le_trans hW0 (le_max_left _ _)))

lemma gp_bound (z W0 : ℕ) (hW0 : 3 ≤ W0) (D : Finset ℕ) (hD1 : ∀ c ∈ D, 1 ≤ c) :
    ∀ J, ∏ c ∈ D, hq (max W0 (z ^ c)) ≤
      gpQ W0 z J * ∏ c ∈ D.filter (fun c => J < c), hq (max W0 (z ^ c)) := by
  have hf1 : ∀ c, 1 ≤ hq (max W0 (z ^ c)) := fun c => one_le_hq (le_trans hW0 (le_max_left _ _))
  intro J
  induction J with
  | zero =>
    have hfil : D.filter (fun c => 0 < c) = D := by
      apply Finset.filter_true_of_mem
      intro c hc
      have := hD1 c hc
      omega
    rw [hfil]
    simp [gpQ]
  | succ J ih =>
    refine le_trans ih ?_
    simp only [gpQ]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_gpQ W0 z hW0 J))
    rw [← Finset.prod_filter_mul_prod_filter_not (D.filter (fun c => J < c)) (fun c => c = J + 1)]
    have h2 : (D.filter (fun c => J < c)).filter (fun c => ¬ c = J + 1) =
        D.filter (fun c => J + 1 < c) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro c _
      omega
    rw [h2]
    apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one (prod_one_le (fun c _ => hf1 c)))
    have hsub : (D.filter (fun c => J < c)).filter (fun c => c = J + 1) ⊆ {J + 1} := by
      intro c hc
      rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hc).2
    refine le_trans (prod_mono_set (fun c => hq (max W0 (z ^ c))) hsub (fun c _ => hf1 c)) ?_
    rw [Finset.prod_singleton]

lemma fact_z_of {z b c : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) : (2 ^ b * z ^ c).factorization z = c := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hz.ne_zero), Nat.factorization_pow,
    Nat.factorization_pow]
  simp [hz.factorization, Nat.prime_two.factorization, hz2]

lemma pow_family_bound (z c0 : ℕ) (hz : 5 ≤ z) (hc0 : 1 ≤ c0) (D : Finset ℕ) (hD : ∀ c ∈ D, c0 ≤ c) :
    ∏ c ∈ D, hq (z ^ c) ≤ h2q (z ^ c0) := by
  have hinj : Set.InjOn (fun c => z ^ c) (D : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.pow_right_injective (by omega) hab
  rw [← Finset.prod_image (f := hq) hinj]
  apply spacing
  · calc 5 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ c0 := Nat.pow_le_pow_right (by omega) hc0
  · intro W hW
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    exact Nat.pow_le_pow_right (by omega) (hD c hc)
  · intro W hW W' hW' hlt
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hW'
    have hcc : c < c' := (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
    calc 2 * z ^ c ≤ z * z ^ c := Nat.mul_le_mul_right _ (by omega)
      _ = z ^ (c + 1) := by ring
      _ ≤ z ^ c' := Nat.pow_le_pow_right (by omega) hcc

lemma leaves_bound (z K : ℕ) (hz : z.Prime) (hz2 : z ≠ 2) (hK : 151 ≤ K) (hz5 : 5 ≤ z)
    (L : Finset ℕ) (hL : ∀ W ∈ L, K + 2 ≤ W ∧ ∃ b c, 1 ≤ b ∧ W = 2 ^ b * z ^ c) :
    ∏ W ∈ L, hq W ≤ hq (2 ^ Nat.log2 (K + 1)) * gQ K z := by
  have hV : 128 ≤ 2 ^ Nat.log2 (K + 1) := by
    have : 7 ≤ Nat.log2 (K + 1) := (Nat.le_log2 (by omega)).mpr (by omega)
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ Nat.log2 (K + 1) := Nat.pow_le_pow_right (by omega) this
  have hVle : 2 ^ Nat.log2 (K + 1) ≤ K + 1 := Nat.log2_self_le (by omega)
  set V := 2 ^ Nat.log2 (K + 1) with hVdef
  set W0 := (K + 3) / 2 with hW0
  let B : ℕ → ℚ := fun c => if c = 0 then hq V else hq (max W0 (z ^ c))
  have hB1 : ∀ c, 1 ≤ B c := by
    intro c
    simp only [B]
    split_ifs
    · exact one_le_hq (by omega)
    · exact one_le_hq (by omega)
  -- fiber bounds
  have hfib : ∀ c, ∏ W ∈ L with W.factorization z = c, hq W ≤ B c := by
    intro c
    have hform : ∀ W ∈ L.filter (fun W => W.factorization z = c),
        K + 2 ≤ W ∧ ∃ b, 1 ≤ b ∧ W = 2 ^ b * z ^ c := by
      intro W hW
      obtain ⟨hWL, hWc⟩ := Finset.mem_filter.mp hW
      obtain ⟨h1, b, c', hb, rfl⟩ := hL W hWL
      rw [fact_z_of hz hz2] at hWc
      subst hWc
      exact ⟨h1, b, hb, rfl⟩
    have hsp : ∀ W ∈ L.filter (fun W => W.factorization z = c),
        ∀ W' ∈ L.filter (fun W => W.factorization z = c), W < W' → 2 * W ≤ W' := by
      intro W hW W' hW' hlt
      obtain ⟨_, b, _, rfl⟩ := hform W hW
      obtain ⟨_, b', _, rfl⟩ := hform W' hW'
      have hzc : 0 < z ^ c := pow_pos hz.pos c
      have hbb : 2 ^ b < 2 ^ b' := lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
      have hbb' : b < b' := (Nat.pow_lt_pow_iff_right (by omega)).mp hbb
      have : 2 * 2 ^ b ≤ 2 ^ b' := by
        calc 2 * 2 ^ b = 2 ^ (b + 1) := by ring
          _ ≤ 2 ^ b' := Nat.pow_le_pow_right (by omega) hbb'
      calc 2 * (2 ^ b * z ^ c) = (2 * 2 ^ b) * z ^ c := by ring
        _ ≤ 2 ^ b' * z ^ c := Nat.mul_le_mul_right _ this
    by_cases hc : c = 0
    · subst hc
      have hB : B 0 = hq V := by simp [B]
      rw [hB, ← h2q_two_mul (by omega)]
      apply spacing _ _ (by omega) _ hsp
      intro W hW
      obtain ⟨h1, b, hb, hWe⟩ := hform W hW
      rw [pow_zero, mul_one] at hWe
      subst hWe
      have : Nat.log2 (K + 1) < b := by
        have : 2 ^ Nat.log2 (K + 1) < 2 ^ b := by omega
        exact (Nat.pow_lt_pow_iff_right (by omega)).mp this
      calc 2 * V = 2 ^ (Nat.log2 (K + 1) + 1) := by rw [hVdef]; ring
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) this
    · have hB : B c = hq (max W0 (z ^ c)) := by simp [B, hc]
      have hzc : z ≤ z ^ c := by
        calc z = z ^ 1 := (pow_one z).symm
          _ ≤ z ^ c := Nat.pow_le_pow_right hz.pos (by omega)
      rw [hB, ← h2q_two_mul (by omega)]
      apply spacing _ _ (by omega) _ hsp
      intro W hW
      obtain ⟨h1, b, hb, hWe⟩ := hform W hW
      have h2b : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
      have hW2 : 2 * z ^ c ≤ W := by rw [hWe]; exact Nat.mul_le_mul_right _ h2b
      have hWeven : 2 ∣ W := by
        rw [hWe]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      obtain ⟨w, hw⟩ := hWeven
      rcases le_total W0 (z ^ c) with h | h
      · rw [max_eq_right h]; exact hW2
      · rw [max_eq_left h]; omega
  have hmaps : ∀ W ∈ L, W.factorization z ∈ L.image (fun W => W.factorization z) :=
    fun W hW => Finset.mem_image_of_mem _ hW
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  set C := L.image (fun W => W.factorization z)
  have step1 : ∏ c ∈ C, ∏ W ∈ L with W.factorization z = c, hq W ≤ ∏ c ∈ C, B c := by
    apply Finset.prod_le_prod
    · intro c _
      apply Finset.prod_nonneg
      intro W hW
      have := (hL W (Finset.mem_filter.mp hW).1).1
      exact le_trans zero_le_one (one_le_hq (by omega))
    · intro c _
      exact hfib c
  refine le_trans step1 ?_
  have step2 : ∏ c ∈ C, B c ≤ B 0 * ∏ c ∈ C.erase 0, B c := by
    rw [← Finset.erase_insert_eq_erase, Finset.mul_prod_erase _ _ (Finset.mem_insert_self 0 C)]
    exact prod_mono_set B (Finset.subset_insert 0 C) (fun i _ => hB1 i)
  refine le_trans step2 ?_
  have hB0 : B 0 = hq V := by simp [B]
  rw [hB0]
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_hq (by omega)))
  have hD : ∀ c ∈ C.erase 0, B c = hq (max W0 (z ^ c)) := by
    intro c hc
    simp [B, Finset.ne_of_mem_erase hc]
  rw [Finset.prod_congr rfl hD]
  set D := C.erase 0
  have hD1 : ∀ c ∈ D, 1 ≤ c := fun c hc => Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hc)
  have hW03 : 3 ≤ W0 := by omega
  show _ ≤ gpQ W0 z 8 * h2q (z ^ 9)
  refine le_trans (gp_bound z W0 hW03 D hD1 8) ?_
  apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (one_le_gpQ W0 z hW03 8))
  have hz5' : 5 ≤ z := hz5
  calc ∏ c ∈ D.filter (fun c => 8 < c), hq (max W0 (z ^ c))
      ≤ ∏ c ∈ D.filter (fun c => 8 < c), hq (z ^ c) := by
        apply Finset.prod_le_prod
        · intro c _
          exact le_trans zero_le_one (one_le_hq (le_trans hW03 (le_max_left _ _)))
        · intro c _
          have h3 : 3 ≤ z ^ c := le_trans (by omega) (Nat.le_self_pow (by
            have := (Finset.mem_filter.mp ‹c ∈ D.filter (fun c => 8 < c)›).2
            omega) z)
          exact hq_anti h3 (le_max_right _ _)
    _ ≤ h2q (z ^ 9) := pow_family_bound z 9 hz5' (by norm_num) _
        (fun c hc => by have := (Finset.mem_filter.mp hc).2; omega)

def dpart (z N : ℕ) : ℕ :=
  (N / 2 ^ N.factorization 2) / z ^ ((N / 2 ^ N.factorization 2).factorization z)

lemma dpart_decomp (z N : ℕ) : N = 2 ^ N.factorization 2 *
    z ^ ((N / 2 ^ N.factorization 2).factorization z) * dpart z N := by
  unfold dpart
  rw [mul_assoc, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

lemma dpart_dvd (z N : ℕ) : dpart z N ∣ N :=
  (Nat.ordCompl_dvd _ z).trans (Nat.ordCompl_dvd N 2)

lemma dpart_ne_zero (z : ℕ) {N : ℕ} (hN : N ≠ 0) : dpart z N ≠ 0 := by
  intro h
  have := dpart_decomp z N
  rw [h, mul_zero] at this
  exact hN this

lemma dpart_not_two (z : ℕ) {N : ℕ} (hN : N ≠ 0) : ¬ 2 ∣ dpart z N := by
  intro h
  exact Nat.not_dvd_ordCompl Nat.prime_two hN (h.trans (Nat.ordCompl_dvd _ z))

lemma dpart_not_z {z N : ℕ} (hz : z.Prime) (hN : N ≠ 0) : ¬ z ∣ dpart z N := by
  have h2 : N / 2 ^ N.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hN).ne'
  exact Nat.not_dvd_ordCompl hz h2

lemma dvd_dpart {z N r : ℕ} (hz : z.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrz : r ≠ z)
    (hrN : r ∣ N) : r ∣ dpart z N := by
  rw [dpart_decomp z N] at hrN
  rcases (Nat.Prime.dvd_mul hr).mp hrN with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h')) hr2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow h')) hrz
  · exact h

theorem chain_bound (z K : ℕ) (hz : z.Prime) (hz2 : z ≠ 2) (hK : 151 ≤ K) (hz5 : 5 ≤ z)
    (X : Finset ℕ) (slots : List ℕ)
    (hXK : ∀ q ∈ X, K < q)
    (hXodd : ∀ q ∈ X, ¬ 2 ∣ q)
    (hc : ∀ q ∈ X, ∀ r, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ z → r ∈ X ∨ r ∈ slots)
    (hPU : ∀ q ∈ X, ∀ q' ∈ X, ∀ r, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → r ∣ q' + 1 → q = q') :
    ∏ q ∈ X, (1 + 1 / (q : ℚ)) ≤
      (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod *
        (hq (2 ^ Nat.log2 (K + 1)) * gQ K z) := by
  let d : ℕ → ℕ := fun q => dpart z (q + 1)
  let c : ℕ → ℕ := fun q => (d q).minFac
  have hcp : ∀ q, d q ≠ 1 → (c q).Prime := fun q h => Nat.minFac_prime h
  have hcdvd : ∀ q, c q ∣ q + 1 := fun q => (Nat.minFac_dvd _).trans (dpart_dvd z (q + 1))
  have hc2 : ∀ q, c q ≠ 2 := by
    intro q h
    have : 2 ∣ d q := h ▸ Nat.minFac_dvd (d q)
    exact dpart_not_two z (Nat.succ_ne_zero q) this
  have hcz : ∀ q, c q ≠ z := by
    intro q h
    have : z ∣ d q := h ▸ Nat.minFac_dvd (d q)
    exact dpart_not_z hz (Nat.succ_ne_zero q) this
  have h2c : ∀ q ∈ X, d q ≠ 1 → 2 * c q ≤ q + 1 := by
    intro q hq hd
    have hcop : Nat.Coprime 2 (c q) :=
      (Nat.coprime_primes Nat.prime_two (hcp q hd)).mpr (Ne.symm (hc2 q))
    have h2 : 2 ∣ q + 1 := by
      have := hXodd q hq
      omega
    exact Nat.le_of_dvd (Nat.succ_pos q) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 (hcdvd q))
  have hinj : ∀ q ∈ X, ∀ q' ∈ X, d q ≠ 1 → d q' ≠ 1 → c q = c q' → q = q' := by
    intro q hq q' hq' hd hd' hcc
    exact hPU q hq q' hq' (c q) (hcp q hd) (hc2 q) (hcz q) (hcdvd q) (hcc ▸ hcdvd q')
  let Y := X.filter (fun q => d q ≠ 1 ∧ c q ∈ X)
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have htel := telescope X Y c hYX (fun q hq => by have := hXK q hq; omega)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)
    (fun p hp p' hp' h => hinj p (Finset.mem_filter.mp hp).1 p' (Finset.mem_filter.mp hp').1
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp').2.1 h)
    (fun p hp => h2c p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1)
  refine le_trans htel ?_
  rw [← Finset.prod_filter_mul_prod_filter_not (X \ Y) (fun q => d q = 1)]
  set Lv := (X \ Y).filter (fun q => d q = 1)
  set Bt := (X \ Y).filter (fun q => ¬ d q = 1)
  have hLvX : ∀ q ∈ Lv, q ∈ X := fun q hq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  have hBtX : ∀ q ∈ Bt, q ∈ X := fun q hq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  -- leaves
  have hleaf : ∏ q ∈ Lv, fq q ≤ hq (2 ^ Nat.log2 (K + 1)) * gQ K z := by
    have hfh : ∀ q ∈ Lv, fq q = hq (q + 1) := by
      intro q _
      unfold fq hq
      push_cast
      ring_nf
    rw [Finset.prod_congr rfl hfh]
    have hinj1 : Set.InjOn (fun q => q + 1) (Lv : Set ℕ) := fun a _ b _ h => by simpa using h
    rw [← Finset.prod_image (f := hq) hinj1]
    apply leaves_bound z K hz hz2 hK hz5
    intro W hW
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hW
    have hqX := hLvX q hq
    have hd1 : d q = 1 := (Finset.mem_filter.mp hq).2
    refine ⟨by have := hXK q hqX; omega, (q + 1).factorization 2,
      ((q + 1) / 2 ^ (q + 1).factorization 2).factorization z, ?_, ?_⟩
    · have h2 : 2 ∣ q + 1 := by
        have := hXodd q hqX
        omega
      exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) h2
    · have := dpart_decomp z (q + 1)
      simp only [d] at hd1
      rw [hd1, mul_one] at this
      exact this
  -- bottoms
  have hbot : ∏ q ∈ Bt, fq q ≤ (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod := by
    have hslot : ∀ q ∈ Bt, c q ∈ slots := by
      intro q hq
      have hqX := hBtX q hq
      have hd : ¬ d q = 1 := (Finset.mem_filter.mp hq).2
      have hnY : q ∉ Y := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
      have hcX : c q ∉ X := by
        intro h
        exact hnY (Finset.mem_filter.mpr ⟨hqX, hd, h⟩)
      rcases hc q hqX (c q) (hcp q hd) (hcdvd q) (hc2 q) (hcz q) with h | h
      · exact absurd h hcX
      · exact h
    have step1 : ∏ q ∈ Bt, fq q ≤ ∏ q ∈ Bt, fq (max (K + 1) (2 * c q - 1)) := by
      apply Finset.prod_le_prod
      · intro q hq
        exact le_trans zero_le_one (fq_one_le (by have := hXK q (hBtX q hq); omega))
      · intro q hq
        have hqX := hBtX q hq
        have hd : ¬ d q = 1 := (Finset.mem_filter.mp hq).2
        have := h2c q hqX hd
        have := hXK q hqX
        exact fq_anti (by omega) (by omega)
    refine le_trans step1 ?_
    have hinjB : Set.InjOn c (Bt : Set ℕ) := by
      intro q hq q' hq' h
      exact hinj q (hBtX q hq) q' (hBtX q' hq') (Finset.mem_filter.mp hq).2
        (Finset.mem_filter.mp hq').2 h
    rw [← Finset.prod_image (f := fun s => fq (max (K + 1) (2 * s - 1))) hinjB]
    have hsub : Bt.image c ⊆ slots.toFinset := by
      intro s hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
      exact List.mem_toFinset.mpr (hslot q hq)
    refine le_trans (prod_mono_set _ hsub (fun i _ => fq_one_le (by omega))) ?_
    exact list_prod_ge_finset slots _ (fun i => fq_one_le (by omega))
  have hLvpos : 0 ≤ ∏ q ∈ Lv, fq q :=
    Finset.prod_nonneg (fun q hq => le_trans zero_le_one
      (fq_one_le (by have := hXK q (hLvX q hq); omega)))
  have hlistpos : 0 ≤ (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact le_trans zero_le_one (fq_one_le (by omega))
  have hgpos : 0 ≤ hq (2 ^ Nat.log2 (K + 1)) * gQ K z := le_trans hLvpos hleaf
  calc (∏ q ∈ Lv, fq q) * ∏ q ∈ Bt, fq q
      ≤ (hq (2 ^ Nat.log2 (K + 1)) * gQ K z) *
          (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod :=
        mul_le_mul hleaf hbot (Finset.prod_nonneg (fun q hq => le_trans zero_le_one
          (fq_one_le (by have := hXK q (hBtX q hq); omega)))) hgpos
    _ = _ := mul_comm _ _

inductive Cert where
  | node : Nat → List Cert → Cert
  | comp : Nat → Cert
  | prune : Cert
  | hole : Cert

/-- b-loop: candidates p*m - 1 for p = p0, 2 p0, 4 p0, ... with p*m ≤ K+1. -/
def bl (K last m : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, p =>
    if p * m ≤ K + 1 then
      (if last < p * m - 1 ∧ (p * m - 1) % 3 = 1 then [p * m - 1] else []) ++ bl K last m fuel (2 * p)
    else []

def cl (K last Z : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, m =>
    if 2 * m ≤ K + 1 then
      bl K last m 128 (2 ^ max 1 (Nat.log2 ((last + 1) / m))) ++ cl K last Z fuel (m * Z)
    else []

def sl (K last Z : Nat) : List Nat → Nat → List Nat
  | [], m => cl K last Z 128 m
  | s :: rest, m => sl K last Z rest m ++ (if 2 * m * s ≤ K + 1 then sl K last Z rest (m * s) else [])

/-- The primes up to 5000. -/
def PL : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
   307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
   797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
   1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
   1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367,
   1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
   1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
   1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
   1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
   1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
   1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039,
   2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
   2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281,
   2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
   2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
   2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
   2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
   2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851,
   2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
   2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119,
   3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253,
   3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361,
   3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
   3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
   3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719,
   3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851,
   3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
   3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093,
   4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229,
   4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349,
   4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
   4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
   4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733,
   4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889,
   4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999]

/-- Their product. -/
def PR : Nat := 1324915058464619246850195224101627242766135855202412634436161506798734598211081334834438369439970398752635069467023974179719886835221476394522632593069800702147763029249851810352184069523809925837859960000873463392616722147063806280237580604765880362152213990742240798921969747411835871544987928159053473305200268882069035869086612577229901912967631127091884053659169250005864882105202343786219182420828702373239266179201085701637921227833859270041063845420350978489975143434499412847079683387555802518174848774993194750733511518164050488256227627820320536139242782554836517551784827113517505195764519930197086173303390919198146214249272391439398797919560227945818820717769824681678787653215636777885516826811860695709268881675201327434778818488019329953882776981185427763788317295594004701625414156976811811703248545869418344108623474431671739177864868425214451184784177942109210656415224836248504244653411973340882370247311353159349670041041936798397734311656777263421114122708900261461230284164433370664650688263800602161125625189825310217531488712026629582544074515123393501709860053593047897973779321865683567737105814946175662262785747201053241781081313782719770741949525605261599831410033505629679183978958973166582228642378262769205732115098694828140347177202530839904503303157741069957636309956774910111645503251284847841980581653957723184760175455057330960020140196152739147796979315576896606224749390940895966241347760554404520659712606379635704031286337387094227119414006617180792015407884443748551594483929146906829812413760519059432841200436951302843139640707284347726654198219513898555458278404292159720021679563680886604117647837104463689704625135218070821694700391231810509111546416165563909363266594126525305177011160288371286655726078381041035606582769438210010401869577898627589288891797295074242688284847668818587278841298938329878109002428144901349985365263344762978153017521598032719318380225277388943506120948835248477449968577273396453249359568903986130568875507640775890859854476964976211399133204805592364477627954665375800020679180632222472379653633557120873804559984527098207303427251770519881424112004030

/-- Candidates, with those having a prime factor up to 5000 (and above 5000) removed. -/
def cands (K last Z : Nat) (slots : List Nat) : List Nat :=
  (sl K last Z slots 1).filter (fun q => decide (q ≤ 5000) || Nat.gcd q PR == 1)

def ubN (K : Nat) (slots : List Nat) : Nat := (slots.map (fun s => max (K+1) (2*s-1) + 1)).prod
def ubD (K : Nat) (slots : List Nat) : Nat := (slots.map (fun s => max (K+1) (2*s-1) - 1)).prod

def gpN (W0 Z : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => gpN W0 Z j * max W0 (Z ^ (j + 1))

def gpD (W0 Z : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => gpD W0 Z j * (max W0 (Z ^ (j + 1)) - 2)

def gN (K Z : Nat) : Nat := gpN ((K+3)/2) Z 8 * Z ^ 9
def gD (K Z : Nat) : Nat := gpD ((K+3)/2) Z 8 * (Z ^ 9 - 4)

def mN (K : Nat) : Nat := 2 ^ Nat.log2 (K+1)
def mD (K : Nat) : Nat := 2 ^ Nat.log2 (K+1) - 2

def lowN (Z : Nat) : Nat := 131719 * 2^256 * Z^16
def lowD (Z : Nat) : Nat := 131072 * (2^256 + 1) * (Z^16 + 1)

def nodeOK (Z : Nat) (K Pn Pd : Nat) (slots : List Nat) : Bool :=
  decide (Pn * (ubN K slots * mN K * gN K Z) * lowD Z < Pd * (ubD K slots * mD K * gD K Z) * lowN Z) &&
  decide (151 ≤ K) && decide (K + 1 < 2^127)

def chk (Z : Nat) (T : List (Nat × Nat × Nat × List Nat)) :
    Nat → Cert → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, Cert.node K acts, Pn, Pd, last, slots =>
    nodeOK Z K Pn Pd slots && (acts.length == (cands K last Z slots).length) &&
    ((cands K last Z slots).zip acts).all (fun x => match x.2 with
       | Cert.comp d => decide (1 < d) && decide (d < x.1) && x.1 % d == 0
       | Cert.prune => decide (Pd * x.1 * 131719 ≤ Pn * (x.1 + 1) * 131072)
       | Cert.hole => T.any (fun t => decide (t = (Pn * (x.1 + 1), Pd * x.1, x.1,
           slots.filter (fun s => (x.1 + 1) % s != 0) ++ [x.1])))
       | Cert.node _ _ => chk Z T fuel x.2 (Pn * (x.1 + 1)) (Pd * x.1) x.1
           (slots.filter (fun s => (x.1 + 1) % s != 0) ++ [x.1]))
  | _+1, _, _, _, _, _ => false

lemma PR_eq : PR = PL.prod := by decide +kernel

lemma PL_le : ∀ x ∈ PL, 1 ≤ x ∧ x ≤ 5000 := by decide +kernel

lemma prime_dvd_prod_le (p : ℕ) (hp : p.Prime) :
    ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x ∧ x ≤ 5000) → p ∣ L.prod → p ≤ 5000 := by
  intro L
  induction L with
  | nil =>
    intro _ h
    simp only [List.prod_nil, Nat.dvd_one] at h
    exact absurd h hp.one_lt.ne'
  | cons a t ih =>
    intro hL h
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · have ha := hL a (List.mem_cons_self ..)
      exact le_trans (Nat.le_of_dvd (by omega) h1) ha.2
    · exact ih (fun x hx => hL x (List.mem_cons_of_mem a hx)) h1

lemma cands_filter (q : ℕ) (hq : q.Prime) :
    (decide (q ≤ 5000) || Nat.gcd q PR == 1) = true := by
  by_cases h : q ≤ 5000
  · simp [h]
  · have hcop : Nat.Coprime q PR := by
      rw [Nat.Prime.coprime_iff_not_dvd hq]
      intro hd
      rw [PR_eq] at hd
      exact h (prime_dvd_prod_le q hq PL PL_le hd)
    simp [Nat.Coprime] at hcop
    simp [hcop]

lemma ub_cast (K : ℕ) (slots : List ℕ) :
    (ubN K slots : ℚ) / (ubD K slots) = (slots.map (fun s => fq (max (K + 1) (2 * s - 1)))).prod := by
  induction slots with
  | nil => simp [ubN, ubD]
  | cons a t ih =>
    simp only [ubN, ubD, List.map_cons, List.prod_cons] at ih ⊢
    have h1 : 1 ≤ max (K + 1) (2 * a - 1) := le_trans (by omega) (le_max_left _ _)
    rw [Nat.cast_mul, Nat.cast_mul, ← ih, mul_div_mul_comm, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub h1, Nat.cast_one]
    unfold fq
    rfl

lemma m_cast (K : ℕ) (hK : 151 ≤ K) : (mN K : ℚ) / (mD K) = hq (2 ^ Nat.log2 (K + 1)) := by
  have hV : 128 ≤ 2 ^ Nat.log2 (K + 1) := by
    have : 7 ≤ Nat.log2 (K + 1) := (Nat.le_log2 (by omega)).mpr (by omega)
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ Nat.log2 (K + 1) := Nat.pow_le_pow_right (by omega) this
  unfold mN mD hq
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl

lemma gp_cast (W0 Z : ℕ) (hW0 : 3 ≤ W0) :
    ∀ j, (gpN W0 Z j : ℚ) / (gpD W0 Z j) = gpQ W0 Z j := by
  intro j
  induction j with
  | zero => simp [gpN, gpD, gpQ]
  | succ j ih =>
    have hm : 3 ≤ max W0 (Z ^ (j + 1)) := le_trans hW0 (le_max_left _ _)
    simp only [gpN, gpD, gpQ]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), ← div_mul_div_comm, ih]
    unfold hq
    push_cast
    rfl

lemma gpD_pos (W0 Z : ℕ) (hW0 : 3 ≤ W0) : ∀ j, 0 < gpD W0 Z j := by
  intro j
  induction j with
  | zero => simp [gpD]
  | succ j ih =>
    have hm : 3 ≤ max W0 (Z ^ (j + 1)) := le_trans hW0 (le_max_left _ _)
    simp only [gpD]
    exact Nat.mul_pos ih (by omega)

lemma g_cast (K Z : ℕ) (hK : 151 ≤ K) (hZ : 5 ≤ Z) : (gN K Z : ℚ) / (gD K Z) = gQ K Z := by
  have hZ9 : 5 ≤ Z ^ 9 := le_trans hZ (Nat.le_self_pow (by norm_num) Z)
  unfold gN gD gQ
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), ← div_mul_div_comm,
    gp_cast _ _ (by omega)]
  unfold h2q
  push_cast
  rfl

lemma mem_bl (K last m : ℕ) : ∀ j fuel p, j < fuel → p * 2 ^ j * m ≤ K + 1 →
    last < p * 2 ^ j * m - 1 → (p * 2 ^ j * m - 1) % 3 = 1 →
    p * 2 ^ j * m - 1 ∈ bl K last m fuel p := by
  intro j
  induction j with
  | zero =>
    intro fuel p hj h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [pow_zero, mul_one] at h1 h2 h3 ⊢
    simp only [bl, if_pos h1, if_pos (And.intro h2 h3)]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  | succ j ih =>
    intro fuel p hj h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have he : p * 2 ^ (j + 1) * m = 2 * p * 2 ^ j * m := by ring
    rw [he] at h1 h2 h3 ⊢
    have hpm : p * m ≤ K + 1 := by
      have : p * m ≤ 2 * p * 2 ^ j * m := by
        have h1j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        calc p * m = 1 * p * 1 * m := by ring
          _ ≤ 2 * p * 2 ^ j * m := by gcongr <;> omega
      omega
    simp only [bl, if_pos hpm]
    exact List.mem_append_right _ (ih f (2 * p) (by omega) h1 h2 h3)

lemma mem_cl (K last Z : ℕ) (hZ : 1 ≤ Z) : ∀ c fuel m, c < fuel → ∀ b, 1 ≤ b → b < 128 →
    2 ^ b * Z ^ c * m ≤ K + 1 → last < 2 ^ b * Z ^ c * m - 1 → (2 ^ b * Z ^ c * m - 1) % 3 = 1 →
    2 ^ b * Z ^ c * m - 1 ∈ cl K last Z fuel m := by
  intro c
  induction c with
  | zero =>
    intro fuel m hc b hb hb64 h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [pow_zero, mul_one] at h1 h2 h3 ⊢
    have h2b : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    have hm : 2 * m ≤ K + 1 := le_trans (Nat.mul_le_mul_right _ h2b) h1
    simp only [cl, if_pos hm]
    apply List.mem_append_left
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
    have hlog : Nat.log2 ((last + 1) / m) ≤ b := by
      by_cases h0 : (last + 1) / m = 0
      · rw [h0]
        exact (Nat.log2_le_self 0).trans (Nat.zero_le b)
      · have hlt : (last + 1) / m < 2 ^ b := by
          rw [Nat.div_lt_iff_lt_mul hm0]
          omega
        exact le_of_lt ((Nat.log2_lt h0).mpr hlt)
    have hs0 : max 1 (Nat.log2 ((last + 1) / m)) ≤ b := max_le hb hlog
    have he : 2 ^ b * m = 2 ^ max 1 (Nat.log2 ((last + 1) / m)) *
        2 ^ (b - max 1 (Nat.log2 ((last + 1) / m))) * m := by
      rw [← pow_add, Nat.add_sub_cancel' hs0]
    rw [he] at h1 h2 h3 ⊢
    exact mem_bl K last m _ 128 _ (by omega) h1 h2 h3
  | succ c ih =>
    intro fuel m hc b hb hb64 h1 h2 h3
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have he : 2 ^ b * Z ^ (c + 1) * m = 2 ^ b * Z ^ c * (m * Z) := by ring
    rw [he] at h1 h2 h3 ⊢
    have h2b : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    have hZc : 1 ≤ Z ^ c := Nat.one_le_pow _ _ (by omega)
    have hm : 2 * m ≤ K + 1 := by
      have : 2 * m ≤ 2 ^ b * Z ^ c * (m * Z) := by
        calc 2 * m = 2 * 1 * (m * 1) := by ring
          _ ≤ 2 ^ b * Z ^ c * (m * Z) := by gcongr
      omega
    simp only [cl, if_pos hm]
    exact List.mem_append_right _ (ih f (m * Z) (by omega) b hb hb64 h1 h2 h3)

lemma mem_sl (K last Z : ℕ) (hZ : 1 ≤ Z) (b c : ℕ) (hb : 1 ≤ b) (hb64 : b < 128)
    (hc64 : c < 128) : ∀ (slots : List ℕ) (m : ℕ) (F : Finset ℕ), F ⊆ slots.toFinset →
    (∀ p ∈ F, 1 ≤ p) → 2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) ≤ K + 1 →
    last < 2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) - 1 →
    (2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) - 1) % 3 = 1 →
    2 ^ b * Z ^ c * (m * ∏ p ∈ F, p) - 1 ∈ sl K last Z slots m := by
  intro slots
  induction slots with
  | nil =>
    intro m F hF _ h1 h2 h3
    have hF0 : F = ∅ := by
      simpa using hF
    subst hF0
    simp only [Finset.prod_empty, mul_one] at h1 h2 h3 ⊢
    exact mem_cl K last Z hZ c 128 m hc64 b hb hb64 h1 h2 h3
  | cons s rest ih =>
    intro m F hF hF1 h1 h2 h3
    by_cases hs : s ∈ F
    · have hprod : m * ∏ p ∈ F, p = (m * s) * ∏ p ∈ F.erase s, p := by
        rw [← Finset.mul_prod_erase F (fun p => p) hs]
        ring
      have hF' : F.erase s ⊆ rest.toFinset := by
        intro x hx
        have hxF := Finset.mem_of_mem_erase hx
        have hxs := Finset.ne_of_mem_erase hx
        have := hF hxF
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd h hxs
        · exact List.mem_toFinset.mpr h
      rw [hprod] at h1 h2 h3 ⊢
      have hP1 : 1 ≤ ∏ p ∈ F.erase s, p :=
        Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
          (fun p hp => Nat.one_le_iff_ne_zero.mp (hF1 p (Finset.mem_of_mem_erase hp))))
      have h2b : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
      have hZc : 1 ≤ Z ^ c := Nat.one_le_pow _ _ (by omega)
      have hcond : 2 * m * s ≤ K + 1 := by
        have : 2 * m * s ≤ 2 ^ b * Z ^ c * (m * s * ∏ p ∈ F.erase s, p) := by
          calc 2 * m * s = 2 * 1 * (m * s * 1) := by ring
            _ ≤ 2 ^ b * Z ^ c * (m * s * ∏ p ∈ F.erase s, p) := by gcongr
        omega
      simp only [sl, if_pos hcond]
      exact List.mem_append_right _ (ih (m * s) (F.erase s) hF'
        (fun p hp => hF1 p (Finset.mem_of_mem_erase hp)) h1 h2 h3)
    · have hF' : F ⊆ rest.toFinset := by
        intro x hx
        have := hF hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rcases this with h | h
        · exact absurd (h ▸ hx) hs
        · exact List.mem_toFinset.mpr h
      simp only [sl]
      exact List.mem_append_left _ (ih m F hF' hF1 h1 h2 h3)

/-- What a checked node rules out. -/
def Sem (Q six : Finset ℕ) (z : ℕ) (x : ℕ × ℕ × ℕ × List ℕ) : Prop :=
  0 < x.2.1 → (x.1 : ℚ) / x.2.1 = ∏ q ∈ Q.filter (fun q => q ≤ x.2.2.1), (1 + 1 / (q : ℚ)) →
    151 ≤ x.2.2.1 →
    (∀ s, s.Prime → s ≠ 2 → s ≠ z → ((s ∈ Q ∧ s ≤ x.2.2.1) ∨ s ∈ six) →
      ∀ p ∈ Q, x.2.2.1 < p → s ∣ p + 1 → s ∈ x.2.2.2) → False

lemma exists_zip {α β : Type} : ∀ (l1 : List α) (l2 : List β) (x : α), x ∈ l1 →
    l1.length = l2.length → ∃ y, (x, y) ∈ l1.zip l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 x hx; simp at hx
  | cons a t ih =>
    intro l2 x hx hlen
    cases l2 with
    | nil => simp at hlen
    | cons b u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases List.mem_cons.mp hx with h | h
      · exact ⟨b, by rw [h]; simp⟩
      · obtain ⟨y, hy⟩ := ih u x h hlen
        exact ⟨y, by simp [hy]⟩

theorem chk_sound (Z : ℕ) (z : ℕ) (Q six : Finset ℕ)
    (hz : z.Prime) (hz2 : z ≠ 2) (hZ5 : 5 ≤ Z)
    (hzZ : z = Z)
    (hQp : ∀ q ∈ Q, q.Prime) (hQ3 : ∀ q ∈ Q, q % 3 = 1)
    (hdiv : ∀ q ∈ Q, ∀ r, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ z → r ∈ Q ∨ r ∈ six)
    (hsqf : ∀ q ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ q + 1)
    (hPU : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → r ∣ q' + 1 → q = q')
    (hlow : (lowN Z : ℚ) / (lowD Z) ≤ ∏ q ∈ Q, (1 + 1 / (q : ℚ)))
    (hup : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) < 131719 / 131072)
    (T : List (ℕ × ℕ × ℕ × List ℕ)) (hT : ∀ x ∈ T, Sem Q six z x) :
    ∀ fuel cert Pn Pd last slots, chk Z T fuel cert Pn Pd last slots = true → 0 < Pd →
      (Pn : ℚ) / Pd = ∏ q ∈ Q.filter (fun q => q ≤ last), (1 + 1 / (q : ℚ)) → 151 ≤ last →
      (∀ s, s.Prime → s ≠ 2 → s ≠ z → ((s ∈ Q ∧ s ≤ last) ∨ s ∈ six) →
        ∀ p ∈ Q, last < p → s ∣ p + 1 → s ∈ slots) → False := by
  have hQodd : ∀ q ∈ Q, ¬ 2 ∣ q := by
    intro q hq h2
    have := (Nat.Prime.eq_one_or_self_of_dvd (hQp q hq) 2 h2)
    have := hQ3 q hq
    omega
  have hQ1 : ∀ q ∈ Q, 1 ≤ 1 + 1 / (q : ℚ) := fun q _ => by
    have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith
  have h2le : ∀ q ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ∣ q + 1 → 2 * r ≤ q + 1 := by
    intro q hq r hr hr2 hrd
    have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
    have h2 : 2 ∣ q + 1 := by have := hQodd q hq; omega
    exact Nat.le_of_dvd (Nat.succ_pos q) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hrd)
  intro fuel
  induction fuel with
  | zero => intro cert Pn Pd last slots h; simp [chk] at h
  | succ fuel ih =>
    intro cert Pn Pd last slots h hPd hP hlast hI
    cases cert with
    | comp d => simp [chk] at h
    | prune => simp [chk] at h
    | hole => simp [chk] at h
    | node K acts =>
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨⟨hnode, hlen⟩, hall⟩ := h
      simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at hnode
      obtain ⟨⟨hineq, hK⟩, hK63⟩ := hnode
      have hlen' : (cands K last Z slots).length = acts.length := by
        have := beq_iff_eq.mp hlen
        exact this.symm
      rw [List.all_eq_true] at hall
      have hsplit : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) =
          (Pn : ℚ) / Pd * ∏ q ∈ Q.filter (fun q => ¬ q ≤ last), (1 + 1 / (q : ℚ)) := by
        rw [hP, Finset.prod_filter_mul_prod_filter_not]
      by_cases hbig : ∀ q ∈ Q.filter (fun q => ¬ q ≤ last), K < q
      · have hXQ : ∀ q ∈ Q.filter (fun q => ¬ q ≤ last), q ∈ Q :=
          fun q hq => (Finset.mem_filter.mp hq).1
        have hXl : ∀ q ∈ Q.filter (fun q => ¬ q ≤ last), last < q :=
          fun q hq => by have := (Finset.mem_filter.mp hq).2; omega
        have hcb := chain_bound z K hz hz2 hK (by omega) (Q.filter (fun q => ¬ q ≤ last)) slots
          hbig (fun q hq => hQodd q (hXQ q hq))
          (by
            intro q hq r hr hrd hr2 hrz
            rcases hdiv q (hXQ q hq) r hr hrd hr2 hrz with hrQ | hr6
            · by_cases hrl : r ≤ last
              · exact Or.inr (hI r hr hr2 hrz (Or.inl ⟨hrQ, hrl⟩) q (hXQ q hq) (hXl q hq) hrd)
              · exact Or.inl (Finset.mem_filter.mpr ⟨hrQ, hrl⟩)
            · exact Or.inr (hI r hr hr2 hrz (Or.inr hr6) q (hXQ q hq) (hXl q hq) hrd))
          (fun q hq q' hq' r hr hr2 hrz h1 h2 =>
            hPU q (hXQ q hq) q' (hXQ q' hq') r hr hr2 hrz h1 h2)
        rw [hzZ, ← ub_cast, ← m_cast K hK, ← g_cast K Z hK hZ5] at hcb
        have hV : 128 ≤ 2 ^ Nat.log2 (K + 1) := by
          have : 7 ≤ Nat.log2 (K + 1) := (Nat.le_log2 (by omega)).mpr (by omega)
          calc 128 = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ Nat.log2 (K + 1) := Nat.pow_le_pow_right (by omega) this
        have hubD : 0 < ubD K slots := by
          unfold ubD
          apply List.prod_pos
          intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
          have := le_max_left (K + 1) (2 * y - 1)
          omega
        have hmD : 0 < mD K := by unfold mD; omega
        have hgD : 0 < gD K Z := by
          unfold gD
          have hZ9 : 5 ≤ Z ^ 9 := le_trans hZ5 (Nat.le_self_pow (by norm_num) Z)
          exact Nat.mul_pos (gpD_pos _ _ (by omega) 8) (by omega)
        have hlowD : 0 < lowD Z := by unfold lowD; positivity
        have hineqQ : (Pn : ℚ) * (ubN K slots * mN K * gN K Z) * lowD Z <
            Pd * (ubD K slots * mD K * gD K Z) * lowN Z := by exact_mod_cast hineq
        have hPpos : 0 ≤ (Pn : ℚ) / Pd := by positivity
        have h1 := mul_le_mul_of_nonneg_left hcb hPpos
        rw [← hsplit] at h1
        have h2 : (Pn : ℚ) / Pd * ((ubN K slots : ℚ) / (ubD K slots) *
            ((mN K : ℚ) / (mD K) * ((gN K Z : ℚ) / (gD K Z)))) < (lowN Z : ℚ) / (lowD Z) := by
          have hD1 : (0 : ℚ) < ubD K slots := by exact_mod_cast hubD
          have hD2 : (0 : ℚ) < mD K := by exact_mod_cast hmD
          have hD3 : (0 : ℚ) < gD K Z := by exact_mod_cast hgD
          have hD4 : (0 : ℚ) < lowD Z := by exact_mod_cast hlowD
          have hD5 : (0 : ℚ) < Pd := by exact_mod_cast hPd
          rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
            div_lt_div_iff₀ (by positivity) hD4]
          calc (Pn : ℚ) * (ubN K slots * (mN K * gN K Z)) * lowD Z
              = (Pn : ℚ) * (ubN K slots * mN K * gN K Z) * lowD Z := by ring
            _ < Pd * (ubD K slots * mD K * gD K Z) * lowN Z := hineqQ
            _ = lowN Z * (Pd * (ubD K slots * (mD K * gD K Z))) := by ring
        linarith
      · obtain ⟨q0, hq0X, hq0K⟩ : ∃ q0 ∈ Q.filter (fun q => ¬ q ≤ last), q0 ≤ K := by
          by_contra hc
          apply hbig
          intro q hq
          by_contra hq'
          exact hc ⟨q, hq, by omega⟩
        have hXne : (Q.filter (fun q => ¬ q ≤ last)).Nonempty := ⟨q0, hq0X⟩
        have hqsX := (Q.filter (fun q => ¬ q ≤ last)).min'_mem hXne
        set qs := (Q.filter (fun q => ¬ q ≤ last)).min' hXne with hqsdef
        have hqsQ : qs ∈ Q := (Finset.mem_filter.mp hqsX).1
        have hqsl : last < qs := by have := (Finset.mem_filter.mp hqsX).2; omega
        have hqsK : qs ≤ K := le_trans ((Q.filter (fun q => ¬ q ≤ last)).min'_le q0 hq0X) hq0K
        have hmin : ∀ q ∈ Q, last < q → qs ≤ q := fun q hq hql =>
          (Q.filter (fun q => ¬ q ≤ last)).min'_le q (Finset.mem_filter.mpr ⟨hq, by omega⟩)
        have hqsp := hQp qs hqsQ
        have hnot : qs ∉ Q.filter (fun q => q ≤ last) := by
          simp only [Finset.mem_filter, not_and, not_le]
          intro _
          exact hqsl
        -- completeness of the candidate list
        have hmem : qs ∈ cands K last Z slots := by
          have hN0 : qs + 1 ≠ 0 := Nat.succ_ne_zero qs
          have hdec := dpart_decomp z (qs + 1)
          have ha1 : 1 ≤ (qs + 1).factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd hN0 (by have := hQodd qs hqsQ; omega)
          have hsqd : Squarefree (dpart z (qs + 1)) := by
            rw [Nat.squarefree_iff_prime_squarefree]
            intro r hr hrr
            have hrd : r ∣ dpart z (qs + 1) := (dvd_mul_right r r).trans hrr
            have hr2 : r ≠ 2 := fun h => dpart_not_two z hN0 (h ▸ hrd)
            have hrz : r ≠ z := fun h => dpart_not_z hz hN0 (h ▸ hrd)
            apply hsqf qs hqsQ r hr hr2 hrz
            rw [pow_two]
            exact hrr.trans (dpart_dvd z (qs + 1))
          have hF : (dpart z (qs + 1)).primeFactors ⊆ slots.toFinset := by
            intro r hr
            have hrp := Nat.prime_of_mem_primeFactors hr
            have hrd := Nat.dvd_of_mem_primeFactors hr
            have hrN : r ∣ qs + 1 := hrd.trans (dpart_dvd z (qs + 1))
            have hr2 : r ≠ 2 := fun h => dpart_not_two z hN0 (h ▸ hrd)
            have hrz : r ≠ z := fun h => dpart_not_z hz hN0 (h ▸ hrd)
            apply List.mem_toFinset.mpr
            rcases hdiv qs hqsQ r hrp hrN hr2 hrz with hrQ | hr6
            · have hlt : r < qs := by
                have := h2le qs hqsQ r hrp hr2 hrN
                have := hrp.two_le
                omega
              have hrl : r ≤ last := by
                by_contra hc
                have := hmin r hrQ (by omega)
                omega
              exact hI r hrp hr2 hrz (Or.inl ⟨hrQ, hrl⟩) qs hqsQ hqsl hrN
            · exact hI r hrp hr2 hrz (Or.inr hr6) qs hqsQ hqsl hrN
          have hprodF : ∏ p ∈ (dpart z (qs + 1)).primeFactors, p = dpart z (qs + 1) :=
            Nat.prod_primeFactors_of_squarefree hsqd
          have hF1 : ∀ p ∈ (dpart z (qs + 1)).primeFactors, 1 ≤ p :=
            fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
          have hdpos : 1 ≤ dpart z (qs + 1) := Nat.one_le_iff_ne_zero.mpr (dpart_ne_zero z hN0)
          have h2a : 2 ^ (qs + 1).factorization 2 ≤ qs + 1 := by
            have : 2 ^ (qs + 1).factorization 2 ∣ qs + 1 := Nat.ordProj_dvd (qs + 1) 2
            exact Nat.le_of_dvd (Nat.succ_pos qs) this
          have ha64 : (qs + 1).factorization 2 < 128 := by
            by_contra hc
            have : 2 ^ 128 ≤ 2 ^ (qs + 1).factorization 2 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hzb : z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z ≤ qs + 1 := by
            have : z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z ∣ qs + 1 := by
              conv_rhs => rw [hdec]
              exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
            exact Nat.le_of_dvd (Nat.succ_pos qs) this
          have hq3 : (qs + 1 - 1) % 3 = 1 := by simpa using hQ3 qs hqsQ
          unfold cands
          rw [List.mem_filter]
          refine ⟨?_, cands_filter qs hqsp⟩
          · have hc64 : ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z < 128 := by
              by_contra hc
              have h1 : 2 ^ 128 ≤ 2 ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z ≤
                  z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z :=
                Nat.pow_le_pow_left hz.two_le _
              omega
            have heq : 2 ^ (qs + 1).factorization 2 *
                Z ^ ((qs + 1) / 2 ^ (qs + 1).factorization 2).factorization z *
                (1 * ∏ p ∈ (dpart z (qs + 1)).primeFactors, p) = qs + 1 := by
              rw [hprodF, one_mul, ← hzZ]
              exact hdec.symm
            have key := mem_sl K last Z (by omega) _ _ ha1 ha64 hc64 slots 1 _ hF hF1
              (by rw [heq]; omega) (by rw [heq]; omega) (by rw [heq]; exact hq3)
            rw [heq] at key
            simpa using key
        obtain ⟨act, hact⟩ := exists_zip _ _ qs hmem hlen'
        have hx := hall (qs, act) hact
        cases act with
        | comp dd =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
          obtain ⟨⟨h1, h2⟩, h3⟩ := hx
          have : dd ∣ qs := Nat.dvd_of_mod_eq_zero h3
          rcases hqsp.eq_one_or_self_of_dvd dd this with h | h <;> omega
        | prune =>
          simp only [decide_eq_true_eq] at hx
          have hxQ : (Pd : ℚ) * qs * 131719 ≤ Pn * (qs + 1) * 131072 := by exact_mod_cast hx
          have hsub : insert qs (Q.filter (fun q => q ≤ last)) ⊆ Q := by
            intro q hq
            rcases Finset.mem_insert.mp hq with h | h
            · rw [h]; exact hqsQ
            · exact (Finset.mem_filter.mp h).1
          have h1 := prod_mono_set (fun q => 1 + 1 / (q : ℚ)) hsub hQ1
          rw [Finset.prod_insert hnot, ← hP] at h1
          have hqpos : (0 : ℚ) < qs := by exact_mod_cast hqsp.pos
          have hPdpos : (0 : ℚ) < Pd := by exact_mod_cast hPd
          have h2 : (131719 : ℚ) / 131072 ≤ (1 + 1 / (qs : ℚ)) * ((Pn : ℚ) / Pd) := by
            rw [show (1 + 1 / (qs : ℚ)) * ((Pn : ℚ) / Pd) = (Pn * (qs + 1)) / (Pd * qs) by
              field_simp]
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          linarith
        | node K' acts' =>
          dsimp only at hx
          apply ih (Cert.node K' acts') (Pn * (qs + 1)) (Pd * qs) qs
            (slots.filter (fun s => (qs + 1) % s != 0) ++ [qs]) hx
          · exact Nat.mul_pos hPd hqsp.pos
          · have hfilt : Q.filter (fun q => q ≤ qs) = insert qs (Q.filter (fun q => q ≤ last)) := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hq, hqq⟩
                by_cases hql : q ≤ last
                · exact Or.inr ⟨hq, hql⟩
                · left
                  have := hmin q hq (by omega)
                  omega
              · rintro (h | ⟨hq, hql⟩)
                · rw [h]; exact ⟨hqsQ, le_rfl⟩
                · exact ⟨hq, by omega⟩
            rw [hfilt, Finset.prod_insert hnot, ← hP]
            have hqpos : (0 : ℚ) < qs := by exact_mod_cast hqsp.pos
            have hPdpos : (0 : ℚ) < Pd := by exact_mod_cast hPd
            push_cast
            field_simp
          · omega
          · intro s hs hs2 hsz hscase p hp hqp hsp
            simp only [List.mem_append, List.mem_filter, List.mem_singleton, bne_iff_ne, ne_eq]
            by_cases hseq : s = qs
            · exact Or.inr hseq
            left
            have hsn : ¬ s ∣ qs + 1 := fun hd => by
              have := hPU qs hqsQ p hp s hs hs2 hsz hd hsp
              omega
            have hsslot : s ∈ slots := by
              rcases hscase with ⟨hsQ, hsle⟩ | hs6
              · by_cases hsl : s ≤ last
                · exact hI s hs hs2 hsz (Or.inl ⟨hsQ, hsl⟩) p hp (by omega) hsp
                · exfalso
                  have := hmin s hsQ (by omega)
                  omega
              · exact hI s hs hs2 hsz (Or.inr hs6) p hp (by omega) hsp
            refine ⟨hsslot, ?_⟩
            intro h0
            exact hsn (Nat.dvd_of_mod_eq_zero h0)
        | hole =>
          dsimp only at hx
          obtain ⟨t, ht, hte⟩ := List.any_eq_true.mp hx
          have hte' := of_decide_eq_true hte
          have hS := hT t ht
          rw [hte'] at hS
          dsimp only [Sem] at hS
          apply hS
          · exact Nat.mul_pos hPd hqsp.pos
          · have hfilt : Q.filter (fun q => q ≤ qs) = insert qs (Q.filter (fun q => q ≤ last)) := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hq, hqq⟩
                by_cases hql : q ≤ last
                · exact Or.inr ⟨hq, hql⟩
                · left
                  have := hmin q hq (by omega)
                  omega
              · rintro (h | ⟨hq, hql⟩)
                · rw [h]; exact ⟨hqsQ, le_rfl⟩
                · exact ⟨hq, by omega⟩
            rw [hfilt, Finset.prod_insert hnot, ← hP]
            have hqpos : (0 : ℚ) < qs := by exact_mod_cast hqsp.pos
            have hPdpos : (0 : ℚ) < Pd := by exact_mod_cast hPd
            push_cast
            field_simp
          · omega
          · intro s hs hs2 hsz hscase p hp hqp hsp
            simp only [List.mem_append, List.mem_filter, List.mem_singleton, bne_iff_ne, ne_eq]
            by_cases hseq : s = qs
            · exact Or.inr hseq
            left
            have hsn : ¬ s ∣ qs + 1 := fun hd => by
              have := hPU qs hqsQ p hp s hs hs2 hsz hd hsp
              omega
            have hsslot : s ∈ slots := by
              rcases hscase with ⟨hsQ, hsle⟩ | hs6
              · by_cases hsl : s ≤ last
                · exact hI s hs hs2 hsz (Or.inl ⟨hsQ, hsl⟩) p hp (by omega) hsp
                · exfalso
                  have := hmin s hsQ (by omega)
                  omega
              · exact hI s hs hs2 hsz (Or.inr hs6) p hp (by omega) hsp
            refine ⟨hsslot, ?_⟩
            intro h0
            exact hsn (Nat.dvd_of_mod_eq_zero h0)


/-- The hypotheses of the search, bundled. -/
structure Ctx (Z z : ℕ) (Q six : Finset ℕ) : Prop where
  hz : z.Prime
  hz2 : z ≠ 2
  hZ5 : 5 ≤ Z
  hzZ : z = Z
  hQp : ∀ q ∈ Q, q.Prime
  hQ3 : ∀ q ∈ Q, q % 3 = 1
  hdiv : ∀ q ∈ Q, ∀ r, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ z → r ∈ Q ∨ r ∈ six
  hsqf : ∀ q ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ q + 1
  hPU : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → r ∣ q' + 1 → q = q'
  hlow : (lowN Z : ℚ) / (lowD Z) ≤ ∏ q ∈ Q, (1 + 1 / (q : ℚ))
  hup : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) < 131719 / 131072

/-- A checked piece of the search, with its open holes already ruled out. -/
theorem chkT_sound (Z z : ℕ) (Q six : Finset ℕ) (hc : Ctx Z z Q six)
    (T : List (ℕ × ℕ × ℕ × List ℕ)) (hT : ∀ x ∈ T, Sem Q six z x) (cert : Cert)
    (x : ℕ × ℕ × ℕ × List ℕ) (h : chk Z T 64 cert x.1 x.2.1 x.2.2.1 x.2.2.2 = true) :
    Sem Q six z x :=
  chk_sound Z z Q six hc.hz hc.hz2 hc.hZ5 hc.hzZ hc.hQp hc.hQ3 hc.hdiv hc.hsqf hc.hPU hc.hlow
    hc.hup T hT 64 cert _ _ _ _ h

/-- Every odd prime p != 5 dividing n with p % 3 = 2 must equal the unique repeated prime z. -/
lemma two_mod_three_eq_z {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ q, q.Prime → q ≠ 2 → q ≠ z → ¬ q ^ 2 ∣ n)
    (h5 : 5 ∣ n) (h3sq : ¬ 3 ^ 2 ∣ n) (h5sq : ¬ 5 ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp3 : p % 3 = 2) (hpn : p ∣ n) :
    p = z := by
  by_contra hpz
  have h1 : n.factorization p % 2 ≠ 1 :=
    no_second_source hn hp hpn hp5 (by decide) h5 h5sq (by decide : (3 ^ 2 : ℕ).Coprime 2)
      (by decide) h3sq (d := 1) (by simp; omega)
  have hsq : p ^ 2 ∣ n := power_divides hn hp hpn (lift_power_of_two (by decide) (one_dvd _) h1)
  exact huniq p hp hp2 hpz hsq


/-- Exact six-prime residual Euler-product identity on the 607 branch. -/
lemma residual_euler_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h607 : 607 ∣ n)
    (hsq : ∀ p ∈ ([3, 5, 7, 19, 31, 607] : List ℕ), ¬ p ^ 2 ∣ n) :
    (∏ p ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607},
      (1 + 1 / ((p : ℚ) ^ n.factorization p))) = 131719 / 131072 := by
  obtain ⟨hpos, hprod_nat⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod_nat
  have hself_nat : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hpos.ne'
  have hfull : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors,
        (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
          ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      have hpow_ne : ((p : ℚ) ^ n.factorization p) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hnum : (∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ)) = (2 * n : ℚ) := by
      rw [← Nat.cast_prod, hprod_nat]
      push_cast
      rfl
    have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = (n : ℚ) := by
      rw [← Nat.cast_prod, hself_nat]
    rw [hnum, hden]
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  let F : Finset ℕ := {3, 5, 7, 19, 31, 607}
  have hFsub : F ⊆ n.primeFactors := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h31, hpos.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h607, hpos.ne'⟩
  have hfac1 (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n) :
      n.factorization p = 1 := by
    have hge := hp.factorization_pos_of_dvd hpos.ne' hpn
    have hlt := mt (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hpsq
    omega
  have hf3 : n.factorization 3 = 1 := hfac1 3 (by norm_num) h3 (hsq 3 (by decide))
  have hf5 : n.factorization 5 = 1 := hfac1 5 (by norm_num) h5 (hsq 5 (by decide))
  have hf7 : n.factorization 7 = 1 := hfac1 7 (by norm_num) h7 (hsq 7 (by decide))
  have hf19 : n.factorization 19 = 1 := hfac1 19 (by norm_num) h19 (hsq 19 (by decide))
  have hf31 : n.factorization 31 = 1 := hfac1 31 (by norm_num) h31 (hsq 31 (by decide))
  have hf607 : n.factorization 607 = 1 := hfac1 607 (by norm_num) h607 (hsq 607 (by decide))
  have hFprod : ∏ p ∈ F, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 262144 / 131719 := by
    simp only [F, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      hf3, hf5, hf7, hf19, hf31, hf607]
    norm_num
  have hsplit := Finset.prod_sdiff (f := fun p : ℕ => (1 + 1 / ((p : ℚ) ^ n.factorization p))) hFsub
  rw [hfull, hFprod] at hsplit
  dsimp only [F] at hsplit
  linarith

lemma fac_one {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have hge := hp.factorization_pos_of_dvd hn0 hpn
  have hlt := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hpsq
  omega

set_option maxHeartbeats 4000000 in
/-- The Euler-product search excludes every configuration accepted by a checked certificate. -/
theorem search_n (Z : ℕ) (hZ5 : 5 ≤ Z) (n z : ℕ)
    (hroot : ∀ Q six : Finset ℕ, Ctx Z z Q six → Sem Q six z (1, 1, 151, [7, 31, 607]))
    (hn : Erdos1052.IsUnitaryPerfect n)
    (huniq : ∀ p, p.Prime → p ≠ 2 → p ≠ z → ¬ p ^ 2 ∣ n)
    (hzp : z.Prime) (hz2100 : 2100 ≤ z) (hzZ : z = Z)
    (hzn : z ∣ n) (hz16 : z ^ 16 ∣ n)
    (hv256 : 256 ≤ padicValNat 2 n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h607 : 607 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hres : (∏ p ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607},
      (1 + 1 / ((p : ℚ) ^ n.factorization p))) = 131719 / 131072) : False := by
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hz2 : z ≠ 2 := by omega
  have hZz : Z ≤ z := by omega
  have hapos : padicValNat 2 n ≠ 0 := by omega
  have h3sq : ¬ 3 ^ 2 ∣ n := huniq 3 (by norm_num) (by decide) (by omega)
  have h5sq : ¬ 5 ^ 2 ∣ n := huniq 5 (by norm_num) (by decide) (by omega)
  have h19sq : ¬ 19 ^ 2 ∣ n := huniq 19 (by norm_num) (by decide) (by omega)
  have h607sq : ¬ 607 ^ 2 ∣ n := huniq 607 (by norm_num) (by decide) (by omega)
  have hodd : ∀ r, r.Prime → r ≠ 2 → Nat.Coprime r 2 :=
    fun r hr hr2 => (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hQmem : ∀ q ∈ ((n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2).erase z,
      q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5, 7, 19, 31, 607} : Finset ℕ) := by
    intro q hq
    simp only [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors] at hq
    exact ⟨hq.2.2.1.1, hq.2.2.1.2.1, hq.2.1, hq.1, hq.2.2.2⟩
  have hQin : ∀ r, r.Prime → r ∣ n → r ≠ 2 → r ≠ z →
      r ∉ ({3, 5, 7, 19, 31, 607} : Finset ℕ) →
      r ∈ ((n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2).erase z := by
    intro r hr hrn hr2 hrz hr6
    simp only [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors]
    exact ⟨hrz, hr2, ⟨hr, hrn, hn0⟩, hr6⟩
  set Q := ((n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2).erase z with hQdef
  have hQsq : ∀ q ∈ Q, ¬ q ^ 2 ∣ n := fun q hq =>
    huniq q (hQmem q hq).1 (hQmem q hq).2.2.1 (hQmem q hq).2.2.2.1
  have hQf : ∀ q ∈ Q, n.factorization q = 1 := fun q hq =>
    fac_one hn0 (hQmem q hq).1 (hQmem q hq).2.1 (hQsq q hq)
  have hQ3 : ∀ q ∈ Q, q % 3 = 1 := by
    intro q hq
    obtain ⟨hqp, hqn, hq2, hqz, hq6⟩ := hQmem q hq
    have hq3 : q ≠ 3 := fun h => hq6 (by rw [h]; decide)
    have hq5 : q ≠ 5 := fun h => hq6 (by rw [h]; decide)
    have hmod : q % 3 ≠ 0 := by
      intro h
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
      exact hq3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqp).mp h3q).symm
    by_contra h1
    have h2 : q % 3 = 2 := by omega
    exact hqz (two_mod_three_eq_z hn huniq h5 h3sq h5sq hqp hq2 hq5 h2 hqn)
  have hdiv : ∀ q ∈ Q, ∀ r, r.Prime → r ∣ q + 1 → r ≠ 2 → r ≠ z →
      r ∈ Q ∨ r ∈ ({3, 5, 7, 19, 31, 607} : Finset ℕ) := by
    intro q hq r hr hrd hr2 hrz
    have hrn : r ∣ n :=
      next_prime hn (hQmem q hq).1 (hQmem q hq).2.1 (hQsq q hq) (hodd r hr hr2) hrd
    by_cases hr6 : r ∈ ({3, 5, 7, 19, 31, 607} : Finset ℕ)
    · exact Or.inr hr6
    · exact Or.inl (hQin r hr hrn hr2 hrz hr6)
  have hsqf : ∀ q ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → ¬ r ^ 2 ∣ q + 1 := by
    intro q hq r hr hr2 hrz hrd
    have hc : Nat.Coprime (r ^ 2) 2 := Nat.Coprime.pow_left 2 (hodd r hr hr2)
    exact huniq r hr hr2 hrz (next_prime hn (hQmem q hq).1 (hQmem q hq).2.1 (hQsq q hq) hc hrd)
  have hPU : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ r, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → r ∣ q' + 1 →
      q = q' := by
    intro q hq q' hq' r hr hr2 hrz h1 h2
    by_contra hne
    have := no_second_source hn (hQmem q hq).1 (hQmem q hq).2.1 hne (hQmem q' hq').1
      (hQmem q' hq').2.1 (hQsq q' hq') (Nat.Coprime.pow_left 2 (hodd r hr hr2))
      (by rw [add_comm]; exact h2) (huniq r hr hr2 hrz) (d := 1) (by rw [pow_one]; exact h1)
    rw [hQf q hq] at this
    exact this (by norm_num)
  have hno5 : ∀ p ∈ Q, ¬ 5 ∣ p + 1 := by
    intro p hp h
    have hp19 : p ≠ 19 := fun e => (hQmem p hp).2.2.2.2 (by rw [e]; decide)
    have := no_second_five hn (hQmem p hp).1 (hQmem p hp).2.1 hp19 h19 h19sq h5sq (d := 1)
      (by rw [pow_one]; exact h)
    rw [hQf p hp] at this
    exact this (by norm_num)
  have hno19 : ∀ p ∈ Q, ¬ 19 ∣ p + 1 := by
    intro p hp h
    have hp607 : p ≠ 607 := fun e => (hQmem p hp).2.2.2.2 (by rw [e]; decide)
    have := no_second_source hn (hQmem p hp).1 (hQmem p hp).2.1 hp607 (by norm_num) h607 h607sq
      (s := 19) (by decide) (by norm_num) h19sq (d := 1) (by rw [pow_one]; exact h)
    rw [hQf p hp] at this
    exact this (by norm_num)
  have hQ151 : ∀ q ∈ Q, 151 < q := by
    intro q hq
    by_contra hle
    obtain ⟨hqp, hqn, hq2, hqz, hq6⟩ := hQmem q hq
    rcases hgap q hqp hqn (by omega) with h | h | h | h | h | h
    · exact hq2 h
    all_goals exact hq6 (by rw [h]; decide)
  -- the Euler product over Q
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors \ {3, 5, 7, 19, 31, 607} := by
    simp only [Finset.mem_sdiff, Nat.mem_primeFactors]
    exact ⟨⟨Nat.prime_two, dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr hapos), hn0⟩, by decide⟩
  have hzmem : z ∈ (n.primeFactors \ {3, 5, 7, 19, 31, 607}).erase 2 := by
    simp only [Finset.mem_erase, Finset.mem_sdiff, Nat.mem_primeFactors, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨hz2, ⟨hzp, hzn, hn0⟩, by omega⟩
  rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ hzmem] at hres
  have hQprod : ∏ p ∈ Q, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = ∏ q ∈ Q, (1 + 1 / (q : ℚ)) :=
    Finset.prod_congr rfl (fun q hq => by rw [hQf q hq, pow_one])
  rw [hQprod, hfac2] at hres
  have hw2 : 16 ≤ n.factorization z := (hzp.pow_dvd_iff_le_factorization hn0).mp hz16
  have hApos : 0 < ∏ q ∈ Q, (1 + 1 / (q : ℚ)) := Finset.prod_pos (fun q _ => by positivity)
  have ha1 : (0 : ℚ) < 1 / (2 : ℚ) ^ padicValNat 2 n := by positivity
  have hzpos : (0 : ℚ) < z := by exact_mod_cast hzp.pos
  have hb1 : (0 : ℚ) < 1 / (z : ℚ) ^ n.factorization z := by positivity
  have hup : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) < 131719 / 131072 := by
    rw [← hres]
    nlinarith [mul_pos ha1 hApos, mul_pos hb1 hApos, mul_pos (mul_pos ha1 hb1) hApos]
  have hZpos : (0 : ℚ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have ha' : 1 / (2 : ℚ) ^ padicValNat 2 n ≤ 1 / (2 : ℚ) ^ 256 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) hv256
  have hb' : 1 / (z : ℚ) ^ n.factorization z ≤ 1 / (Z : ℚ) ^ 16 := by
    apply one_div_le_one_div_of_le (by positivity)
    have hzZ' : (Z : ℚ) ≤ z := by exact_mod_cast hZz
    calc (Z : ℚ) ^ 16 ≤ (z : ℚ) ^ 16 := by gcongr
      _ ≤ (z : ℚ) ^ n.factorization z :=
        pow_le_pow_right₀ (by exact_mod_cast hzp.one_lt.le) hw2
  have hL : (lowN Z : ℚ) / (lowD Z) * ((1 + 1 / (2 : ℚ) ^ 256) * (1 + 1 / (Z : ℚ) ^ 16)) =
      131719 / 131072 := by
    unfold lowN lowD
    push_cast
    field_simp
    ring
  have hlow : (lowN Z : ℚ) / (lowD Z) ≤ ∏ q ∈ Q, (1 + 1 / (q : ℚ)) := by
    have hLpos : 0 ≤ (lowN Z : ℚ) / (lowD Z) := by positivity
    have hab : (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (1 + 1 / (z : ℚ) ^ n.factorization z) ≤
        (1 + 1 / (2 : ℚ) ^ 256) * (1 + 1 / (Z : ℚ) ^ 16) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have key : (lowN Z : ℚ) / (lowD Z) *
        ((1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (1 + 1 / (z : ℚ) ^ n.factorization z)) ≤
        (∏ q ∈ Q, (1 + 1 / (q : ℚ))) *
        ((1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (1 + 1 / (z : ℚ) ^ n.factorization z)) := by
      calc _ ≤ (lowN Z : ℚ) / (lowD Z) * ((1 + 1 / (2 : ℚ) ^ 256) * (1 + 1 / (Z : ℚ) ^ 16)) :=
            mul_le_mul_of_nonneg_left hab hLpos
        _ = 131719 / 131072 := hL
        _ = _ := by rw [← hres]; ring
    exact le_of_mul_le_mul_right key (by positivity)
  have hR := hroot Q {3, 5, 7, 19, 31, 607}
    ⟨hzp, hz2, hZ5, hzZ, fun q hq => (hQmem q hq).1, hQ3, hdiv, hsqf, hPU, hlow, hup⟩
  dsimp only [Sem] at hR
  apply hR one_pos
  · have hemp : Q.filter (fun q => q ≤ 151) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq
      have := hQ151 q hq
      omega
    rw [hemp, Finset.prod_empty]
    norm_num
  · exact le_rfl
  · intro s hs hs2 hsz hcase p hp hlp hsp
    rcases hcase with ⟨hsQ, hsle⟩ | hs6
    · have := hQ151 s hsQ
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs6
      rcases hs6 with h | h | h | h | h | h <;> subst h
      · have := hQ3 p hp
        omega
      · exact absurd hsp (hno5 p hp)
      · simp
      · exact absurd hsp (hno19 p hp)
      · simp
      · simp

theorem final
    (hroot : ∀ Q six : Finset ℕ, Ctx 65537 65537 Q six → Sem Q six 65537 (1, 1, 151, [7, 31, 607])) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H1 := by
  refine ⟨255, fun n hn _ S hS _ _ _ h3 h5 h7 h19 _ _ _ h31 hgap h607 hSeq _ h16 _ => ?_⟩
  by_contra hA
  have hv256 : 256 ≤ padicValNat 2 n := Nat.not_le.mp hA
  have huniq : ∀ p, p.Prime → p ≠ 2 → p ≠ 65537 → ¬ p ^ 2 ∣ n := by
    intro p hp hp2 hpz hsq
    have hpS : p ∈ S := (hS p).mpr ⟨hp, hp2, hsq⟩
    rw [hSeq] at hpS
    exact hpz (Finset.mem_singleton.mp hpS)
  have hzp : Nat.Prime 65537 := by norm_num
  have hzn : 65537 ∣ n := (dvd_pow_self 65537 (by norm_num)).trans h16
  have hsq6 : ∀ p ∈ ([3, 5, 7, 19, 31, 607] : List ℕ), ¬ p ^ 2 ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact huniq _ (by norm_num) (by norm_num) (by norm_num)
  have hres := residual_euler_product hn h3 h5 h7 h19 h31 h607 hsq6
  exact search_n 65537 (by norm_num) n 65537 hroot hn huniq hzp (by norm_num) rfl hzn h16
    hv256 h3 h5 h7 h19 h31 h607 hgap hres

noncomputable def a0 : ℕ × ℕ × ℕ × List ℕ :=
  (737291060384000928916994369374591786056800661695782040033491419136,
    733669512701431568799350714308457327258641379319420379263184962253,
    69304831, [3967, 262147, 1048573, 33548287, 33554167, 69304831])

noncomputable def c0 : Cert :=
  .node 2853490106 [.node 3421840682 [], .node 3849559068 [.node 4294967295 [.comp 9241, .node
    4294967295 [.comp 9241]], .node 4272893752 [.node 4750370893 [.node 5341105154 [], .comp
    9241, .node 4826512200 [.node 5515133480 [], .comp 9241]], .node 4289559352 []], .node
    3769253194 [.node 4294967295 [.comp 9241], .node 4289561763 [.node 4826514574 [.node
    5515136579 [], .comp 9241]]]], .node 3421846065 [.node 4272915321 [.node 4289584195 []],
    .node 4294967295 [.node 5341123881 [.node 6099651075 [], .comp 9241, .node 5515155665
    [.node 6432983477 [], .comp 9241]], .node 4807013203 [.node 6099666771 [.node 7109307661
    [], .comp 9241, .node 6433002875 [.node 7717316394 [], .comp 9241]], .node 5489688198 [],
    .node 4902362592 [.node 5718210257 []]], .node 4294967295 [], .node 4294967295 [.node
    5515158764 [.node 6432987693 [], .comp 9241], .node 4902365347 [.node 6433007092 [.node
    7717322463 [], .comp 9241], .node 5718214005 []]]], .node 3738803566 [.node 4294967295
    [.comp 9241, .node 4294967295 [.comp 9241]]], .node 3230807211 [.node 4289586605 [], .node
    3593352112 [.node 4294967295 [.comp 9241]]]], .node 2994112303 [.node 3738796222 []], .node
    4294967295 [.node 4886055295 [.node 5593016311 [], .comp 9241, .node 4995083580 [.node
    5844758629 [], .comp 9241]], .node 5593003963 [.node 7265738869 [.node 8589934591 [], .comp
    9241, .node 7923088847 [.node 8731003199 [], .comp 9241]], .node 6539148103 [], .node
    5844743459 [.node 7042723615 []], .node 6539168147 [.node 8589934591 [.node 9445501673
    [.node 9496752136 []], .comp 9241, .node 8742983909 [.node 10349366155 [.node 10495116351
    []], .comp 9241]], .node 7870608878 [], .node 7042749771 [.node 8589934591 []]]], .node
    4294967295 [], .node 4971592393 [.node 6539216214 [.node 7870678512 [], .comp 9241, .node
    7042812497 [.node 8589934591 [], .comp 9241]], .node 7870654060 [.node 9524592573 [.node
    11368775512 [.node 11641937812 []], .comp 9241, .node 10529128513 [.node 12704221361 [.node
    13178771407 []], .comp 9241, .node 10711133226 []], .node 9588816038 []], .node 8718943699
    [], .node 8589934591 [.node 9553283971 [.node 9620548662 []]], .node 8730881142 [.node
    11683777383 [.node 14275493101 [.node 15039008816 []], .comp 9241, .node 13232411881 [.node
    16446315390 [.node 17179869183 []], .comp 9241, .node 13851505143 []], .node 12030555795
    []], .node 10494260433 [.node 10671783225 []], .node 9651706778 [.node 11726981199 [.node
    12080549294 []], .node 9737400158 []]]], .node 5812621631 [], .node 5114190816 [.node
    6162441661 []], .node 5812639448 [.node 7870707551 [.node 8718992931 [], .comp 9241, .node
    8589934591 [.node 9553343075 [.node 9620614051 []], .comp 9241]], .node 6996162753 [],
    .node 6162464549 [.node 7751233417 []]]], .node 4343161833 [.node 5593030975 [.node
    6539185026 [], .comp 9241, .node 5844776644 [.node 7042771797 [], .comp 9241]], .node
    4971572113 [], .node 4370699950 [.node 5114166289 []]]], .node 2583104954 [.node 3230800813
    [], .node 2692335942 [.node 3593342615 []]]]

theorem ok0 : chk 65537 [] 64 c0 a0.1 a0.2.1 a0.2.2.1 a0.2.2.2 = true := by
  decide +kernel

noncomputable def a1 : ℕ × ℕ × ℕ × List ℕ :=
  (1243799087039896130495885064645110360662543455644943672148756529152,
    1237689597068664747439968944867593539904242666453323308625903852749,
    116916223, [607, 3967, 262147, 1048573, 33548287, 33554167, 116916223])

noncomputable def c1 : Cert :=
  .node 1705882776 [.node 2071559779 [.node 2147483647 [.node 2236223249 [], .node 2147483647
    [.node 2247834883 []], .node 2079874298 []]], .node 1841395611 [.node 2147483647 [.node
    2301738800 [], .node 2147483647 [.node 2320257996 []], .node 2079874298 [], .node
    2236225292 [.node 2528815909 [], .node 2247837205 [.node 2581683646 []], .node 2147483647
    [.node 2274071309 [], .node 2147483647 [.node 2296635757 []]]]], .node 1966862778 []],
    .node 2086108446 [.node 2317894456 [.node 2598348127 [], .node 2338514124 [.node 2660410659
    []], .node 2550058644 [.node 2893671613 [], .node 2604305455 [.node 3009877882 []]]], .node
    2147483647 [.node 2338519866 [], .node 2598350610 [.node 2956013892 [], .node 2660413551
    [.node 3085074621 []], .node 2893674692 [.node 3344311381 [], .node 3009881584 [.node
    3565077118 []]]], .node 2147483647 [.node 2364817012 []], .node 2267132983 [.node
    2604312577 [], .node 2285323862 [.node 2675456655 []]]], .node 2147483647 [.node 2267130621
    [], .node 2147483647 [.node 2285321119 []]]], .node 1781619316 [], .node 2147483647 [.node
    2159389177 [], .node 2429308165 [.node 2778552015 [], .node 2469825029 [.node 2884510098
    []]], .node 2159391321 [.node 2469832235 [], .node 2778555169 [.node 3245076605 [], .node
    2884513923 [.node 3466550566 []]], .node 2161104095 [.node 2523956149 []]], .node
    2147483647 [.node 2161101641 []], .node 2493139914 [.node 2916361894 [], .node 3280898632
    [.node 3951719470 [], .node 3512641583 [.node 4294967295 [.comp 9241, .node 4294967295
    [.comp 9241]]]], .node 2916365803 [.node 3512656159 [], .node 3951725851 [.node 4390806501
    [.node 4890791481 [], .comp 9241, .node 4418079899 [.node 4988203073 [], .comp 9241]],
    .node 4294967295 [.node 4890801572 [.node 5519289156 [], .comp 9241, .node 4988214737
    [.node 5727283456 [], .comp 9241]], .node 4294967295 []]], .node 3073575937 [.node
    3863526557 []]], .node 2551817896 [.node 3073570975 []]]]]

theorem ok1 : chk 65537 [] 64 c1 a1.1 a1.2.1 a1.2.2.1 a1.2.2.2 = true := by
  decide +kernel

noncomputable def a2 : ℕ × ℕ × ℕ × List ℕ :=
  (58164840440457822450765861088508685136799177518841500729119620473078000123904,
    57879136405319129194955271268524679257763678074761809223760562098089117093569,
    4295032831, [223, 3967, 262147, 1048573, 19886533, 33554167, 2147483647, 4295032831])

noncomputable def c2 : Cert :=
  .node 105239850717 [.node 141001166961 [.node 180304682414 [.node 171101604455 [], .node
    204553880477 [.node 196287115411 []], .node 173175731214 [.node 161861554444 []]], .node
    167426374994 [.node 221889041191 [.node 215897163189 [], .node 265299685444 [.node
    265133020361 []]], .node 156843758111 [], .node 188819791205 [.node 178443715959 []]],
    .comp 220543, .node 137438953471 [], .node 153640494736 [.node 141659456599 []], .node
    137438953471 [.node 133110050912 []]], .node 130687709947 [.node 137438953471 [.node
    133110050912 []], .node 120718336167 []], .node 120635145773 [.node 141000912283 [.node
    137438953471 [], .node 153640167155 [.node 141659122420 []]], .node 128835658923 []], .comp
    220543, .comp 7027, .node 110075029891 [], .node 201910206199 [.node 413589795803 [.node
    798438807167 [.comp 204331, .comp 64231], .node 737033001229 [.node 4201317991239 [.comp
    13367, .comp 84463, .comp 204331, .comp 13807, .node 4076874601159 [.comp 84463]], .comp
    204331]], .node 275443074413 [], .node 274877906943 [.node 413587422000 []], .comp 7027],
    .node 201906663623 [.node 413576170475 [.node 798391934756 [.comp 447263, .comp 204331,
    .node 898797927894 [.comp 204331], .node 957973750450 [.comp 229153, .comp 447263, .comp
    204331]], .comp 535361, .node 433458629777 [], .comp 150889, .node 435489702681 [.comp
    1161757, .comp 535361]], .node 275437031090 [.comp 447263, .node 275487662191 [], .node
    276306680305 [.comp 1161757, .comp 447263]], .comp 150889, .node 191619670317 []]]

theorem ok2 : chk 65537 [] 64 c2 a2.1 a2.2.1 a2.2.2.1 a2.2.2.2 = true := by
  decide +kernel

noncomputable def a3 : ℕ × ℕ × ℕ × List ℕ :=
  (13542350597905236793022461600709990832684553857874095228597223555072,
    13475830961656071493474288478267671537098822720212591833331334574399,
    2147483647, [223, 3967, 262147, 1048573, 19886533, 33554167, 2147483647])

noncomputable def c3 : Cert :=
  .node 50952610576 [.hole, .node 64245506521 [.node 69599133259 [.node 69358133971 []], .node
    68719476735 [.node 75479503920 [.node 75882716709 []], .node 68719476735 []], .comp 220543,
    .node 63053025616 []], .node 58891574297 [.node 56747564159 []], .comp 9241, .node
    266422192467 [.prune, .node 680216826191 [.node 2918590710057 [.comp 13367, .node
    4541308035910 [.comp 13367, .node 4933134848408 [.node 4983648600738 [.comp 9029], .comp
    306253, .comp 9029], .node 4553656942034 [.comp 9029], .comp 306253, .comp 64231, .comp
    12497, .comp 9029, .comp 173617], .node 11549848087801 [.comp 13367, .node 14049655355674
    [.node 16017619721406 [.comp 180797, .comp 9029, .node 15324322285568 []], .comp 306253,
    .comp 9029], .comp 229153, .comp 895861, .node 12968888322856 [.comp 180797, .comp 9029],
    .comp 306253, .comp 12497, .comp 9029], .comp 64231, .node 17756158575227 [.comp 13367,
    .node 23126045376253 [.node 28988520362008 [.comp 180797, .node 33196309127072 [.comp
    180797]], .node 25727638521619 []], .node 21347052935139 [.comp 180797, .node
    23748507876142 [.comp 180797]], .node 19386787132856 [], .prune, .node 21347131160462
    [.node 28988653518365 [.node 35793970240632 [.comp 180797]], .node 26758653587971 [.comp
    180797]], .prune], .comp 173617], .node 758415243415 [.comp 64231], .node 2694251614815
    [.comp 13367, .prune, .node 4398046511103 [.comp 13367, .comp 12497, .comp 173617], .node
    10590189767587 [.comp 13367, .node 12972803925030 [.comp 9029], .comp 1161757, .comp
    1188667, .comp 12497, .comp 9029], .comp 173617], .comp 150889, .node 792213646770 [.comp
    229153], .comp 64231, .node 816923869081 [.node 944515698995 [], .node 1029987396423 [.comp
    229153]]], .node 395070059503 [.node 411423729559 [], .node 413253115941 [.comp 229153],
    .node 419878212683 [.node 443259677609 [], .node 445597403199 [.comp 229153]]], .comp 9241,
    .node 362150863719 [.node 680210405257 [.node 758407261317 [], .node 792204145634 [.comp
    229153]], .node 374025455037 [], .node 375688568172 [.comp 229153]], .prune, .comp 150889,
    .node 266442418408 [.comp 229153], .comp 7027, .prune, .prune, .node 269457780903 [.node
    269822390781 [.comp 229153]]], .node 53537953923 [.node 63419407863 [.node 61779106209 []],
    .node 50442455803 []], .node 99782583289 [.node 1606736617869 [.prune, .prune, .comp
    204331, .node 2124048823682 [.comp 204331], .prune, .prune, .prune, .prune, .node
    2935669945935 [.comp 13367, .comp 204331, .comp 13807, .node 5103408857186 [.comp 13367,
    .node 5705240765807 [.comp 143333], .comp 2690557, .comp 13807]]], .node 137438953471
    [.node 176006807331 [.node 200778452145 [], .node 167917893283 []], .node 162468432661
    [.node 219190902423 [.node 265395005169 []], .node 184047769147 []], .node 148010919673 [],
    .node 137393362393 []], .node 125407301575 [.node 134812514917 [], .node 119723583488 []],
    .comp 9241, .node 114957026548 [.node 137438953471 [.node 148010588021 []], .node
    122557248625 []], .node 104008195312 [], .node 197261632667 [.node 436011580505 [.node
    960291470875 [], .node 880286733280 [.prune]], .node 276516673701 [], .node 274877906943
    [.node 436008702515 []]], .node 197257913207 [.node 435995061276 [.node 960218020411 [.comp
    447263, .node 1099511627775 []], .comp 447263, .node 463140717269 []], .node 276510029506
    [.comp 447263, .node 276673963149 []]]], .comp 150889, .comp 7027, .node 47948839733 [],
    .node 67084677681 [.node 81775956962 [.node 100031348639 [], .node 91695615069 [.node
    113840495249 []]], .node 73792925613 [], .node 68719476735 [.node 81775855723 []], .comp
    7027], .node 67084247504 [.node 81775375852 [.node 100030551581 [], .comp 220543], .node
    73792452421 [], .comp 150889]]

theorem ok3 : chk 65537 [a2] 64 c3 a3.1 a3.2.1 a3.2.2.1 a3.2.2.2 = true := by
  decide +kernel

noncomputable def a4 : ℕ × ℕ × ℕ × List ℕ :=
  (16052150849271549126938304445967200763456753425889641321220471259136,
    15973303147608441225176370799750825821892237969434620806194614547391,
    2545476223, [223, 3967, 262147, 1048573, 33554167, 2545476223])

noncomputable def c4 : Cert :=
  .node 39636827933 [.node 73124201827 [.node 98907397988 [.node 121752332779 [.node 119723583488
    []], .node 112387060857 [.node 137438953471 [.node 133110050912 []]], .comp 220543], .node
    88314828609 [], .node 80955424921 [.node 98907262230 []], .comp 220543, .comp 7027, .node
    119606565360 [.node 178051086413 [.node 254083596362 [], .node 232911332079 [.node
    330443961081 []]], .node 144107439543 [], .node 137438953471 [.node 178050606477 []], .comp
    7027], .node 119605197921 [.node 178048331597 [.node 254078453959 [.comp 447263, .node
    251781823302 [.comp 447263]], .comp 150889, .node 165842377919 []], .node 144105634957
    [.node 137438953471 []], .comp 150889]], .node 49285972543 [.node 56676404739 [], .node
    51524151671 [.node 60613115017 []], .comp 150889], .node 44805340435 [], .node 40324906685
    [.node 46371630403 []], .node 68719476735 [.node 274877906943 [.node 865837189161 [.node
    12830002904899 [.comp 13367, .node 15563080090068 [.node 17592186044415 [.comp 180797,
    .node 17814394413154 [.comp 180797, .node 17592186044415 []], .comp 9029, .node
    16652194211024 []], .node 16542014119211 [.node 15324322285568 []], .comp 306253, .comp
    9029, .node 15324322285568 []], .node 14451403644981 [.comp 180797, .node 15269517790262
    [.comp 180797], .comp 9029], .comp 204331, .comp 13807, .node 13339813481850 [], .prune,
    .node 14451436737427 [.node 17592186044415 [.node 19203349468702 [.comp 180797, .comp 9029,
    .node 18078176978334 []], .comp 306253, .comp 9029, .node 16652241811807 []], .node
    16541941092453 [.comp 180797, .comp 9029, .node 15324322285568 []], .comp 306253, .comp
    9029], .comp 306253, .comp 12497, .comp 9029, .prune], .comp 204331, .node 996640350573
    [.comp 204331], .node 11846324527141 [.comp 13367, .node 14455891664806 [.node
    15274946129318 [], .comp 9029], .prune, .comp 204331, .comp 13807, .node 12231936350927 [],
    .prune, .node 13343904824541 [.node 16547821767131 [.comp 9029, .node 15324322285568 []],
    .comp 9029], .comp 12497, .comp 9029], .node 1099511627775 [.comp 204331, .node
    1253752741697 [.comp 204331]]], .node 451257694037 [.node 479210734702 [], .node
    490719649406 [.node 532534558629 []]], .node 413657203591 [.node 865826785773 [.comp
    204331, .node 996626566471 [.comp 2690557]], .node 435651390025 []], .prune, .prune, .node
    274877906943 []], .node 93585132055 [.node 116517787747 [], .node 106808259942 [.node
    135690091736 []]], .node 83275322317 [], .node 75704997539 [.node 93584999465 []], .node
    112751036261 [.node 172430280941 [.node 253205449367 [], .node 230188242773 [.node
    338157581801 []]], .node 137842873513 [], .node 137438953471 [.node 172429785816 []]],
    .node 112749686066 [.node 172427438949 [.node 253199878193 [.comp 447263]], .node
    137841057304 []]], .comp 150889, .comp 7027, .node 48525608469 [.node 63952646609 [.node
    70347711482 [], .node 68719476735 [.node 77566176547 []]], .node 57557218487 [], .node
    51162153612 [.node 62862124563 []], .comp 7027], .node 48525358377 [.node 63952255663
    [.node 70347281443 [], .comp 220543], .node 57556866637 [], .comp 150889]]

theorem ok4 : chk 65537 [] 64 c4 a4.1 a4.2.1 a4.2.2.1 a4.2.2.2 = true := by
  decide +kernel

noncomputable def a5 : ℕ × ℕ × ℕ × List ℕ :=
  (13542311852929389819879476192513730256462612812435735374580265517056,
    13475792406994412449463297736586642812332042721926163444913332345151,
    2147477503, [223, 3967, 262147, 19886533, 33554167, 2147477503])

noncomputable def c5 : Cert :=
  .node 46320697995 [.node 1063787734213 [.prune, .prune, .prune, .comp 9241, .prune, .prune,
    .prune, .comp 7027, .comp 64231, .prune, .prune, .node 1413703941468 []], .node 96470426738
    [.node 137438953471 [.node 167427212902 [.node 188820945737 [], .node 158745946338 []],
    .node 154548748965 [.node 206041999299 [.node 244895346508 []], .node 173086622835 []],
    .node 140838321355 [], .node 130601802709 []], .node 120635617029 [.node 128836245291 [],
    .node 119723583488 []], .node 110582957489 [.node 137438953471 [.node 140838021067 []],
    .node 117124240097 []], .comp 7027, .node 100068876041 [], .node 183553756701 [.node
    379120193503 [.node 737007321932 [.comp 535361, .comp 204331], .comp 535361], .node
    274877906943 [.comp 447263]]], .node 58891924340 [.node 68719476735 [.node 68719476735 []],
    .node 63419854395 [.node 69673657708 [.node 69422893990 []], .node 61779635875 []], .node
    56747961407 []], .node 53537985750 [.node 50442491120 []], .node 242205900887 [.prune,
    .node 623555635965 [.node 2694486698551 [.comp 13367, .comp 64231, .node 17592186044415
    [.comp 13367, .node 21372445296118 [.node 26798440767511 [.comp 180797, .comp 203821],
    .comp 203821], .node 19591347660508 [.comp 180797, .comp 203821], .comp 203821], .comp
    173617], .node 2470100078631 [.comp 13367, .prune, .comp 173617], .comp 64231, .node
    742694804734 []], .node 362155496924 [.node 381717171959 []], .node 329235278404 [.node
    623549749665 []], .prune, .comp 7027, .prune, .node 242516355871 []], .node 48184330373
    [.node 57077708206 [.node 54056996010 []], .node 44137334213 []], .node 90711987491 [.node
    1472973277226 [.prune, .prune, .comp 2690557, .prune, .prune, .prune, .node 2669265395783
    [.comp 13367, .comp 204331, .comp 13807]], .node 135575460623 [.node 162469287430 [.node
    184048965779 [], .node 152654182557 []], .node 148930739788 [.node 202332336292 [.node
    243282338877 []], .node 167318018617 []], .node 137438953471 [], .node 123655157877 []],
    .node 114957493390 [.node 122557832299 []], .node 104507115302 [.node 135575182359 [.node
    137438953471 []], .node 110302424269 []], .node 93608024331 [], .node 177534454699 [.node
    396369611921 [.node 880246771801 [.comp 447263], .comp 447263], .node 274877906943 [.comp
    535361]]], .comp 7027, .node 42621342134 [], .node 60376092558 [.node 74341618925 [.node
    91695181450 []], .node 68719476735 []]]

theorem ok5 : chk 65537 [] 64 c5 a5.1 a5.2.1 a5.2.2.1 a5.2.2.2 = true := by
  decide +kernel

noncomputable def a6 : ℕ × ℕ × ℕ × List ℕ :=
  (187939346688413939845405055991449242804958368104448,
    187016199688949547275534972450237601679457957190151,
    19886533, [223, 3967, 262147, 1048573, 4194271, 19886533])

noncomputable def c6 : Cert :=
  .node 602244959 [.node 23831443585 [.hole, .node 1062988843709 [.prune, .prune, .prune, .prune,
    .prune, .prune, .node 1165413747095 [.comp 64231, .comp 283369], .prune, .prune, .comp
    150889, .node 1333087254195 [.comp 1161757, .comp 1188667, .comp 283369], .prune, .comp
    7027, .comp 64231, .comp 283369, .prune, .comp 6917, .prune, .prune, .node 1412152496675
    [.node 1900265937560 [], .node 2381049903195 [.comp 13367, .comp 229153, .comp 1188667]]],
    .node 34359738367 [.node 39577759479 [.node 43780018283 [.node 40665147199 []], .node
    40131764700 [.node 44899031322 [.node 41511511597 []], .node 36598715093 []], .comp 220543,
    .node 36361815649 []], .comp 150889, .comp 7027, .node 37667275580 [.node 46535427376
    [.node 53069310557 [], .node 48244956981 [.node 56125350136 []]], .node 42304854501 [],
    .node 38074458463 [.node 43420368257 []], .comp 7027], .node 37667139958 [.node 46535239195
    [.node 53069065822 [], .comp 220543], .node 42304683429 [], .comp 220543]], .node
    27669641893 [], .node 967361499743 [.prune, .prune, .prune, .prune, .prune, .prune, .prune,
    .node 1099511627775 [.comp 64231], .prune, .prune, .comp 220543, .node 1201505648556 [.comp
    229153, .comp 1188667], .prune, .comp 7027, .comp 64231, .prune, .comp 6917, .prune,
    .prune, .node 1272875478221 [.node 1713750904228 [], .node 2199023255551 [.comp 13367,
    .comp 229153, .comp 895861]]], .hole, .hole, .prune, .node 33398507458 [.node 51861140158
    [.node 65573241577 [.node 71037505993 [.node 71044377644 []], .node 68719476735 [.node
    77174157124 [.node 77741978180 []], .node 68719476735 []], .node 64593367465 []], .node
    60108658918 [.node 58133863966 []], .node 54644401132 [.node 64977923884 [.node 63637721531
    []], .node 51674731029 []], .node 48934839979 [], .node 68719476735 [.node 84141699545
    [.node 103287665029 [], .node 94680585796 [.node 118076963581 []]], .node 75713897023 [],
    .node 68830946969 [.node 84141592364 []]], .node 68719476735 [.node 84141084327 [.node
    103286815233 []], .node 75713398874 []]], .node 36738303715 [.node 40693704953 [.node
    37170842929 []], .node 36994353199 [.node 41457894745 [.node 37554848439 []], .node
    35477574872 []], .node 35477574872 []], .node 34390935332 [.node 42993466585 [.node
    49142334207 [], .node 44228221435 [.node 51609339756 []]], .node 38694046050 [], .node
    34394789685 [.node 39313888815 []]], .node 34390809715 [.node 42993289897 [.node
    49142103367 []], .node 38693887032 []]], .node 43203101441 [.node 2417317463046 [.comp
    13367, .prune, .prune, .prune, .comp 9241, .prune, .node 4314342740025 [.comp 13367, .comp
    12497], .prune, .prune], .node 93934863227 [.node 137438953471 [.node 171238136471 [.node
    196483173898 []], .node 141771760923 []], .node 119688449425 [.node 128515102647 []], .node
    97441260103 [], .node 191851990061 [.node 466292734585 [.node 1143122168529 [.comp
    204331]], .node 277795751361 []]], .node 55798903490 [.node 66616904311 [.node 65613983573
    []], .node 52970249915 []], .node 50218888704 [.node 46348832395 []], .node 266909044821
    [.prune, .node 992759437411 [.prune, .node 1099511627775 []], .node 438483802256 [.node
    469534371253 []], .prune], .node 2199023255551 [.prune, .comp 13367, .prune, .prune,
    .prune, .prune, .prune], .node 38860486603 [], .node 56538366781 [.node 70896641446 [.node
    88972805280 []], .node 68719476735 []]], .comp 7027, .prune, .comp 6917, .node 25510771785
    [.node 30551414723 [], .comp 7027], .prune, .node 25510702665 [.node 30551315589 []],
    .prune], .node 616174610 [], .node 888191672 [.node 988163259 []], .node 777163490 [.node
    846991227 []], .node 541720867 []]

theorem ok6 : chk 65537 [a3, a4, a5] 64 c6 a6.1 a6.2.1 a6.2.2.1 a6.2.2.2 = true := by
  decide +kernel

noncomputable def a7 : ℕ × ℕ × ℕ × List ℕ :=
  (2253211839580287597067902695061323776,
    2242144843080453602742682315258276357,
    1048573, [607, 223, 3967, 16381, 131071, 262147, 1048573])

noncomputable def c7 : Cert :=
  .node 67108863 [.node 268435455 [.node 415467391 [.node 517664334 [.node 491450011 [], .node
    491471109 []], .node 460144779 [.node 421259503 []], .node 377967087 [], .node 377979565
    [], .node 527235714 [.node 626980984 [], .node 548606257 [], .node 467579264 []], .node
    536870911 [.node 536870911 []]], .node 415517489 [.node 1043949745 [.node 1073741823 [.node
    1073741823 []], .hole, .node 1516326179 [.node 1841365727 [.node 1966823813 []], .node
    1611203009 [.node 2050818457 [.node 2147483647 [.node 2247805453 [], .node 2147483647
    [.node 2262908420 []]]], .node 1685859198 []], .node 1854297584 [.node 2147483647 [.node
    2338483577 [], .node 2147483647 [.node 2364775263 []], .node 2267094612 [.node 2604267570
    [], .node 2285279303 [.node 2675403217 []]]], .node 2069186385 [.node 2338485811 [.node
    2660374015 [], .node 2364777834 [.node 2742242547 []], .node 2604270341 [.node 3009830980
    [], .node 2675406508 [.node 3168896005 []]]], .node 2147483647 [.node 2285286354 [], .node
    2147483647 [.node 2309992661 []]]], .node 1983711780 []], .node 1558899911 []], .node
    1064226553 [], .node 1073741823 [.node 1073741823 [], .node 1139648179 [.node 1313973709
    [], .node 1149731068 [.node 1357359383 []]], .node 1073741823 [.node 1073741823 []]], .node
    2266791400 [.node 2611344236 [], .node 2937755452 [.node 3464333800 [], .node 3079409401
    [.node 3751923803 []], .comp 6917], .node 2611347371 [.node 3079420604 [], .node 3464338704
    [.node 4220918921 [], .node 3751930274 [.node 4294967295 [.comp 9241]], .comp 6917], .node
    2694494410 [.node 3282949929 []], .comp 6917], .node 2284927201 [.node 2694490595 []],
    .prune, .comp 6917, .prune], .hole], .node 517742111 [.node 491540141 []], .node 460213914
    [], .node 378020396 [], .node 527326480 [.node 627109346 [], .node 548718573 []], .node
    536870911 [.node 536870911 []]], .node 278749425 [], .node 268435455 [], .prune, .hole,
    .node 268435455 [.node 310099261 [], .node 271336338 []], .node 836098017 [.comp 5821,
    .prune, .prune, .node 915626221 []], .node 272580535 []], .node 67108863 [], .node 69394069
    [.node 69690779 [.node 69304832 []], .node 69304832 []], .prune, .prune, .node 108184367
    [.node 118550508 [], .node 134217727 [.node 135492426 []], .node 134217727 [.node 143427520
    []]], .node 67108863 [.node 67108863 []], .node 69120470 [.comp 5821, .node 69417808 [],
    .node 79336695 [.comp 5821, .node 81457116 []]]]

theorem ok7 : chk 65537 [a1, a0, a6] 64 c7 a7.1 a7.2.1 a7.2.2.1 a7.2.2.2 = true := by
  decide +kernel

noncomputable def a8 : ℕ × ℕ × ℕ × List ℕ :=
  (241759014306519910418598971882159052337471115789605605680737185125131768359874383783474273255318283600394946320580243603891940853970632704,
    240571500870679982363770138872178484484060294814293555921384249288613142326330389632714701413211419077230360316919430825550398388171233369,
    4398113619967, [607, 16381, 262147, 116916223, 2147483647, 4295032831, 17180131327, 34360786951, 274881314803, 4259499997183, 4398113619967])

noncomputable def c8 : Cert :=
  .node 1248989886965747 [.node 2590014072575377 [.comp 9014141, .comp 31489, .comp 2167447,
    .comp 7331, .comp 12041, .comp 79159, .comp 5416303, .comp 8338021, .node 3479528871253621
    [.comp 9014141, .comp 6551, .comp 7331, .comp 12041, .comp 3456227, .node 3842706635233676
    [.comp 12041], .comp 2113393, .comp 4240207, .node 3842709117485551 [.comp 12041], .comp
    5897], .comp 17911, .comp 1107269, .comp 314339, .comp 644383, .comp 23933983, .comp
    3456227, .node 2741661256449793 [.comp 12041, .comp 8338021, .comp 23933983], .node
    13182870296303150 [.comp 6361, .comp 31226411, .node 15273242928137476 [.comp 6361, .node
    16861625729103319 [], .node 17798354470638279 [.comp 6361, .node 18735080238596053 [.node
    18774580112002178 [], .node 18014604659523488 []], .node 18014398509481983 [.node
    19762735549369924 [.node 19864166923720316 [], .node 18818705285260647 [.node
    18868224513930671 []]], .node 18774614485721224 [.node 20909667909833003 [.node
    21088010676741297 [], .node 19978138855097151 [.node 20107031602964551 []]], .node
    18014604659523488 []]], .node 18014398509481983 [.node 19762732448200777 [.node
    19864163625737117 [], .node 18818702160848593 [.node 18868221188296511 []]]]], .node
    15924898753435759 [.node 17773283629197086 [], .node 16727825983498915 [.node
    18014398509481983 []]], .node 15924894015428685 [.node 17773277727489699 []], .node
    16861625729511598 [.comp 6361, .node 18014398509481983 [], .node 18774580112481709 [.comp
    6361, .node 20909627405989348 [.node 21087967310724291 [], .node 19978097771405535 [.node
    20106987539478591 []]], .comp 358703, .node 19864166924257122 [.node 22197885107843587
    [.node 22472514077599322 [], .node 21289776839823230 [.node 21519892795895029 []]], .comp
    358703, .node 18868224514471978 []], .node 18014604659523488 []], .comp 358703, .node
    17773283629677391 [.node 18774630199087783 [.node 18818717783169532 [], .node
    18014604659523488 []], .comp 358703]]], .comp 31489, .node 14424708698141423 [], .node
    15273199021265983 [.comp 6361, .node 16861572214940589 [], .node 15924848212091587 [.node
    17773220674431486 [], .node 16727766731744941 [.node 18014398509481983 []]], .node
    15924843474114588 [.node 17773214772765908 []]], .comp 1762517, .comp 2167447, .comp 7331,
    .node 13576219595138530 [.node 14988116218852492 [], .node 14051381253371791 [.node
    15682309085009469 []]], .node 13576215936419966 [.node 14988111759565871 []], .node
    14424708698457794 [.comp 6361, .node 15924843473728987 [], .node 16861572215348865 [.comp
    6361, .node 18014398509481983 [], .comp 358703, .node 17773220674911787 [.node
    18774567345299817 [.node 18818651125558727 [], .node 18014604659523488 []], .comp 358703]],
    .comp 358703, .node 14988116219215407 [.node 16727766731292884 [], .comp 358703]], .comp
    12041, .comp 79159, .comp 5416303, .comp 8338021, .prune, .comp 17911, .comp 1107269, .comp
    314339, .comp 644383, .comp 23933983, .comp 5689, .comp 1045393], .comp 949973, .comp
    2113393, .comp 4240207, .node 2741662520018601 [.comp 12041, .comp 8338021, .comp
    23933983], .comp 21529], .comp 31226411, .comp 31489, .comp 2167447, .comp 7331, .prune,
    .comp 12041, .comp 306253, .comp 81371, .comp 79159, .comp 559201, .comp 5416303, .node
    1436497045356789 [.comp 31226411, .comp 6551, .comp 7331, .comp 12041, .comp 3456227, .node
    1443366604105802 [.comp 12041], .comp 2113393, .comp 4240207, .node 1443366976200483 [.comp
    12041]], .comp 17911, .comp 1107269, .comp 314339, .comp 644383, .comp 47033281, .prune,
    .comp 21521, .comp 3456227, .comp 19913, .node 1238369561486803 [.comp 12041, .comp
    47033281], .node 2100367348671661 [.comp 31226411, .comp 31489, .comp 1762517, .comp
    2167447, .comp 7331, .comp 12041, .comp 79159, .comp 5416303, .node 2545683391178485 [.comp
    9014141, .comp 6551, .comp 1762517, .comp 7331, .comp 12041], .comp 17911, .comp 1107269,
    .comp 314339, .comp 644383, .comp 47033281], .comp 4622693, .comp 949973, .comp 69193,
    .comp 2113393, .comp 15131, .node 1238370145818583 [.comp 12041, .comp 47033281], .comp
    21529]

theorem ok8 : chk 65537 [] 64 c8 a8.1 a8.2.1 a8.2.2.1 a8.2.2.2 = true := by
  decide +kernel

noncomputable def a9 : ℕ × ℕ × ℕ × List ℕ :=
  (12904988128529153226399353359946048096767091624650521172950809646664750025815243651279171584924584134732826017792,
    12841599192093805169246746177001371164174897798112560211123799142038733730333847835155335894493159660380353597529,
    274881314803, [607, 16381, 262147, 116916223, 2079833983, 2147483647, 4295032831, 17180131327, 34360786951, 274881314803])

noncomputable def c9 : Cert :=
  .node 65544700720698 [.comp 13367, .node 131440080682475 [.node 140737488355327 [.comp 17911,
    .comp 314339, .node 140737488355327 [.comp 17911, .comp 314339]], .node 1035062953567903
    [.node 1763498877801599 [.comp 9014141, .comp 31489, .comp 2167447, .comp 7331, .comp
    12041, .comp 16921, .comp 79159, .comp 5416303, .node 2135148694004188 [.comp 31226411,
    .comp 6551, .comp 7331, .comp 12041, .comp 16921, .comp 3456227, .comp 2113393, .comp
    4240207, .node 2213203258837839 [.comp 12041]], .comp 17911, .comp 1107269, .comp 314339,
    .comp 644383, .comp 23933983, .comp 3456227, .node 3649802230783788 [.comp 31226411, .comp
    31489, .comp 1762517, .comp 2167447, .comp 7331, .comp 12041, .comp 16921, .comp 79159,
    .comp 5416303, .comp 8338021, .node 5478258093025265 [.comp 9014141, .node 5900452509611140
    [.node 6393139290224691 [], .node 6017079939669031 [.node 6565280437630697 []]], .node
    5900438632648491 [], .comp 6551, .comp 1762517, .comp 7331, .node 5553360537576087 [.node
    6017064606772784 []], .comp 12041, .comp 16921, .node 5219366736106609 [.node
    5656384484793290 [.node 6173255606209873 [], .node 5761713266274897 [.node 6341158742280020
    []]], .node 5656370031753458 [], .node 5279285441097990 [.node 5761697198795187 []]]],
    .comp 17911, .comp 1107269, .comp 314339, .comp 644383, .comp 23933983], .comp 949973,
    .comp 157900399, .comp 4240207, .node 1797452604053396 [.comp 12041, .comp 47033281], .comp
    21529], .comp 9014141, .comp 31489, .comp 180797, .comp 64933369, .comp 7331, .comp 12041,
    .comp 81371, .comp 79159, .comp 62907487, .comp 5416303, .node 1125899906842623 [.comp
    9014141, .comp 6551, .comp 7331, .comp 12041, .comp 16921, .comp 3456227, .comp 2113393,
    .node 1125899906842623 [.comp 12041]], .comp 17911, .comp 1107269, .comp 314339, .comp
    644383, .prune, .comp 21521, .comp 3456227, .node 1413550392095019 [.comp 9014141, .comp
    31489, .comp 1762517, .comp 2167447, .comp 7331, .comp 12041, .comp 16921, .comp 79159,
    .comp 5416303, .node 1676733828935721 [.comp 9014141, .comp 6551, .comp 1762517, .comp
    7331, .comp 12041, .comp 16921], .comp 17911, .comp 1107269, .comp 314339, .comp 644383,
    .comp 23933983], .comp 2255867, .comp 949973, .comp 69193, .comp 2113393, .comp 15131,
    .node 1004970048225719 [.comp 12041], .comp 21529], .comp 306253, .comp 81371, .comp
    559201, .node 158027312942898 [.node 184078529292442 [.comp 31489, .comp 2167447, .node
    185445993167397 [.comp 31489, .comp 2167447], .comp 949973], .comp 31489, .comp 2167447,
    .comp 19913, .node 156646281276022 [.comp 31489, .comp 2167447], .comp 15131], .comp 21521,
    .comp 19913, .node 127283922105479 [], .comp 2255867, .comp 69193, .comp 15131], .node
    122675543929449 [.node 140123956457277 [.node 136480000611455 []], .comp 180797, .comp
    81371, .comp 559201, .node 146736774576324 [.node 171802970055341 [.comp 31489, .node
    172195894141468 [.comp 31489], .comp 949973], .comp 31489, .node 143589173055777 [.comp
    31489], .comp 15131], .comp 21521, .node 117490855680236 [], .comp 2255867, .comp 69193,
    .comp 15131], .comp 204331, .comp 13807, .node 126787621013911 [.hole, .node
    140737488355327 [.comp 17911, .comp 314339, .node 140737488355327 [.comp 17911, .comp
    314339]], .node 1175370097409389 [.node 2445513999879397 [.comp 31226411, .comp 31489,
    .comp 7331, .comp 12041, .comp 79159, .comp 5416303, .comp 8338021, .node 3285120133447161
    [.comp 9014141, .comp 6551, .comp 7331, .comp 12041, .comp 3456227, .comp 2113393, .comp
    4240207, .node 3615249839375465 [.comp 12041], .comp 5897], .comp 17911, .comp 1107269,
    .comp 314339, .comp 644383, .comp 47033281, .comp 3456227, .node 12390739684144987 [.comp
    6361, .comp 9014141, .node 14403529042580723 [.comp 6361, .node 15899033424670399 [], .node
    16834244014771813 [.comp 6361, .node 18014398509481983 [], .node 17741077478573485 [.node
    18742472515567967 [.node 18784617344922665 [], .node 18014604659523488 []], .node
    18014398509481983 [.node 19828224724409086 [.node 19939725444456529 [], .node
    18831985007478285 [.node 18885517500964325 []]]]], .node 17741071598235141 [.node
    18742469579531157 [.node 18784614231819392 [], .node 18014604659523488 []]]], .node
    14963824316858607 [.node 16697514204150079 [], .node 15653947240864825 [.node
    17705260055442459 []]], .node 14963819872014995 [.node 16697508669694423 []], .node
    15899033425054745 [.comp 6361, .node 17741071597756568 [], .node 18014398509481983 [.comp
    6361, .node 19828186384945855 [.node 19939684518602025 [], .node 18831946355191696 [.node
    18885476199100399 []]], .comp 358703, .node 18784617345429379 [.node 21047468220974117
    [.node 21246159395832706 [], .node 20065842284044955 [.node 20209638934565347 []]], .comp
    358703, .node 18014604659523488 []]], .comp 358703, .node 16697514204600495 [.node
    18014398509481983 [], .comp 358703]]], .comp 31489, .node 13556243171288481 [], .node
    14403487696782083 [.comp 6361, .node 15898983047371826 [], .node 14963776902752131 [.node
    16697455166936317 [], .node 15653891893281227 [.node 17705189251840436 []]], .node
    14963772457936687 [.node 16697449632519797 []]], .comp 1762517, .comp 7331, .node
    12708999634293753 [.node 14028563071487757 [], .node 13093346277567807 [.node
    14610324929025439 []]], .node 12708996214320149 [.node 14028558904460075 []], .node
    13556243171585367 [.comp 6361, .node 14963772457574945 [], .node 15898983047756171 [.comp
    6361, .node 17741008870980313 [], .comp 358703, .node 16697455167386730 [.node
    18014398509481983 [], .comp 358703]], .comp 358703, .node 14028563071826887 [.node
    15653891892858957 [], .comp 358703]], .comp 12041, .comp 79159, .comp 5416303, .comp
    8338021, .prune, .comp 17911, .comp 1107269, .comp 314339, .comp 644383, .comp 23933983,
    .comp 5689, .comp 1045393], .comp 949973, .comp 2113393, .comp 4240207, .node
    2579666573878976 [.comp 12041, .comp 8338021, .comp 23933983], .comp 21529], .comp 9014141,
    .comp 31489, .comp 180797, .comp 7331, .comp 12041, .comp 81371, .comp 79159, .comp 559201,
    .comp 5416303, .node 1351799073695615 [.comp 31226411, .comp 6551, .comp 7331, .comp 12041,
    .comp 3456227, .comp 2113393, .comp 4240207, .node 1352944824499284 [.comp 12041]], .comp
    17911, .comp 1107269, .comp 314339, .comp 644383, .comp 47033281, .prune, .comp 21521,
    .comp 3456227, .node 1968646099328951 [.comp 9014141, .comp 31489, .comp 1762517, .comp
    7331, .comp 12041, .comp 79159, .comp 5416303, .node 2385919678289393 [.comp 31226411,
    .comp 6551, .comp 1762517, .comp 7331, .comp 12041], .comp 17911, .comp 1107269, .comp
    314339, .comp 644383, .comp 23933983], .comp 2255867, .comp 175637507, .comp 69193, .comp
    2113393, .comp 15131, .node 1155646635163858 [.comp 12041, .comp 47033281], .comp 21529],
    .comp 306253, .comp 81371, .comp 559201, .node 153134461591740 [.node 179977746388073
    [.comp 31489, .node 181073347682428 [.comp 31489], .comp 949973], .comp 31489, .comp 19913,
    .node 150878912258708 [.comp 31489], .comp 15131], .comp 21521, .comp 19913, .node
    121908716368461 [], .comp 2255867, .comp 69193, .comp 15131], .comp 306253, .comp 81371,
    .comp 18719, .comp 559201, .node 70368744177663 [.comp 19913, .comp 15131], .node
    915757665790487 [.comp 13367, .prune, .node 1574378757857981 [.comp 9014141, .comp 31489,
    .comp 7331, .comp 12041, .comp 3456227, .node 1593441023883364 [.comp 12041], .node
    3251296544057739 [.comp 9014141, .comp 31489, .comp 1762517, .comp 7331, .comp 12041],
    .comp 949973], .comp 31226411, .comp 31489, .comp 7331, .prune, .comp 13807, .prune, .comp
    21521, .comp 3456227, .comp 19913, .node 873563088334601 [], .node 1241710051801279 [.comp
    9014141, .comp 31489, .comp 1762517, .comp 7331, .comp 12041], .comp 2255867, .comp 949973,
    .comp 69193], .comp 21521, .comp 19913, .comp 4622693, .comp 69193, .comp 15131]

theorem ok9 : chk 65537 [a8] 64 c9 a9.1 a9.2.1 a9.2.2.1 a9.2.2.2 = true := by
  decide +kernel

noncomputable def a10 : ℕ × ℕ × ℕ × List ℕ :=
  (16993651374161174823954425090232565067600312800146386617574232065048030131602652408961607232573883014896727814297918128891890108336936871700116655704399690456607783485553585168201757621861358951548787674754115717562368,
    16910179039577080813078207054899208434365025615182773948468098776296764967905935242910295233809818669031352910375610375741356720185176157718447087576889237852639105305171078703081611453438881766189967464830290576401343,
    1366863343268115487, [16381, 116916223, 2147483647, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369549481983, 72059793061183231, 144119586155921407, 1366863343268115487])

noncomputable def c10 : Cert :=
  .node 82007094949015188274 [.node 748915082802239261261 [.comp 193707721, .comp 570166963,
    .comp 22901, .comp 3811751191, .comp 2157523, .comp 16693, .comp 530543131, .comp
    119894771, .comp 132523, .node 761336007717659410235 [.comp 119894771], .node
    51728456002943991393892 [.comp 193707721, .comp 228479, .node 55530039880422158035421
    [.comp 15881], .comp 22901, .comp 3811751191, .prune, .comp 15881, .prune, .comp 14771,
    .comp 16693, .comp 590983, .comp 119894771, .comp 19031, .comp 132523, .comp 39464983,
    .comp 125597221, .comp 20539751, .comp 165559, .comp 4485001, .comp 68713, .comp 32531,
    .comp 24697, .prune, .comp 51991, .comp 23279, .prune, .comp 5783, .node
    106338449749881993886675 [.comp 228479, .node 114387658725245691227302 [.node
    123754907503186703178573 []], .node 120106902939844119414482 [.node
    129942815248134369591506 [.node 141533022661795177675963 []], .node
    129942490506485927210827 [], .comp 15881, .comp 61861], .node 114387394495826085847244 [],
    .comp 15881, .comp 61861, .comp 14771, .comp 590983, .comp 19031, .comp 125597221, .comp
    20539751, .comp 4485001, .comp 32531, .comp 24697, .comp 51991], .comp 88873, .comp 636469,
    .node 101021527288873772831504 [.comp 228479, .node 108668275819630696629990 [.node
    117567162163899616169436 []], .node 114387526641635582528431 [.comp 191842828699, .node
    123754752901080097519503 [], .comp 15881], .node 108668024801681929931872 [], .comp 15881,
    .node 213961814540381972632077 [.comp 191842828699, .node 264667873163836010437735 [.node
    302231454903657293676543 [.node 319075663559242551377814 [.node 335158978636417765384439
    [], .comp 5209, .comp 2343989, .node 306979865927310169642783 [.node
    323403861090801348797961 []], .comp 29059], .node 335158205311463366343863 [.node
    352948891927556940825215 [], .node 368991724515279204973518 [.node 389676294085384388750087
    [], .comp 5209, .comp 2343989, .node 358767619131966722641396 [.node
    380262296034760983350625 []], .comp 29059], .node 352948891927556940825215 [.node
    372734165334215284693575 [], .node 389676294085384388750087 [.node 412817611455389739082747
    [], .comp 5209, .comp 2343989, .node 380262296034760983350625 [.node
    404496719162685749064937 []], .comp 29059], .comp 5209, .node 355791456010015225913373
    [.node 376920491891732717059483 [.comp 4275797], .node 394868728935469639448121 [.node
    419798888412590384889167 [.comp 4275797], .comp 4275797, .comp 5209, .comp 2343989, .node
    385234666256015800436116 [.node 411457141341799810250555 [.comp 4275797], .comp 4275797],
    .comp 29059], .comp 4275797, .comp 5209, .comp 2343989, .node 344046898243557761886678
    [.node 365973288830038247427604 [.comp 4275797], .comp 4275797], .comp 29059], .comp
    2343989, .node 341683741495929470451257 [.node 362154898726468651659735 []], .comp 29059],
    .comp 5209, .comp 346147, .node 336905538766262778497715 [.node 355791456010015225913373
    [.comp 4275797], .node 372733587478888910582865 [.node 394868728935469639448121 [.comp
    4275797], .comp 4275797, .comp 5209, .comp 2343989, .node 362154298656237288999358 [.node
    385234666256015800436116 [.comp 4275797], .comp 4275797], .comp 29059], .comp 4275797,
    .comp 5209, .comp 2343989, .node 324599326948055151661347 [.node 344046898243557761886678
    [.comp 4275797], .comp 4275797], .comp 29059], .comp 2343989, .node
    323403069057699067313208 [.node 341683741495929470451256 []], .comp 29059], .node
    304572447318824327546761 [.node 319924725668689736246806 [], .node 335158978636417765384439
    [.node 352949749530002819685317 [], .comp 5209, .comp 2343989, .node
    323403861090801348797961 [.node 341684625600726752812035 []], .comp 29059], .comp 5209,
    .node 304690024519109679231429 [.node 320863457392864838149220 [.comp 4275797], .node
    336906357385701867074223 [.node 355792368980715492093970 [.comp 4275797], .comp 4275797,
    .comp 5209, .comp 2343989, .node 324600166846435398124047 [.node 344047841797806807763591
    [.comp 4275797], .comp 4275797], .comp 29059], .comp 4275797, .comp 5209, .comp 2343989,
    .node 302231454903657293676543 [], .comp 29059], .comp 2343989, .node
    302231454903657293676543 [], .comp 29059], .comp 5209, .comp 346147, .node
    302231454903657293676543 [.node 319924279684172643256474 [.node 336906357385701867074223
    [.comp 4275797], .comp 4275797, .comp 5209, .comp 2343989, .node 307233464251458554738649
    [.node 324600166846435398124047 [.comp 4275797], .comp 4275797], .comp 29059], .comp 5209,
    .node 290432025704103122947827 [], .comp 29059], .node 291631324606065957040569 [], .comp
    29059], .node 290068785057097717046212 [.comp 5209, .node 276281879337845929920277 [],
    .comp 29059], .node 302231454903657293676543 [.node 319074729042166661009821 [.node
    335157947534649398657515 [], .comp 5209, .comp 2343989, .node 306978914419681891445233
    [.node 323402805044841440868153 []], .comp 29059], .comp 5209, .comp 346147, .node
    302231454903657293676543 [.node 319923295451896583218785 [.node 336905265891224672044295
    [.comp 4275797], .comp 4275797, .comp 5209, .comp 2343989, .node 307232461009127521151209
    [.node 324599046980046343962499 [.comp 4275797], .comp 4275797], .comp 29059], .comp 5209,
    .node 290431023716334046700519 [], .comp 29059], .node 291630420671017231848037 [], .comp
    29059], .comp 15881, .comp 5209, .comp 346147, .node 261061978235626584754215 [.node
    288776687724890081334109 [.comp 5209, .node 273347317369912583893523 [], .comp 29059],
    .comp 5209], .node 263274942068641885126688 [], .comp 29059], .node
    231189539587196336544380 [.comp 5209], .node 243357111106962609102690 [.node
    264667519523005404620406 [.comp 5209, .node 263274942068641885126688 [], .comp 29059],
    .comp 5209, .comp 346147, .node 238200827249901593028625 [.node 261061595935333354429733
    [.comp 5209], .comp 5209]], .comp 15881, .comp 14771, .comp 5209, .comp 125597221, .comp
    20539751, .comp 346147, .node 206853846230686939228520 [.node 224967748553097031425483
    [.comp 5209], .comp 5209], .comp 32531, .comp 51991], .node 117570688711001806781832 [.comp
    393858958189, .node 134797758880083473507153 [.node 147999346971528983728285 [.node
    155199123101573490854885 [.node 162798795106745860505784 [.comp 5209], .node
    155398965985731869241683 [.node 163400229476231045973301 [.comp 5209], .comp 5209, .node
    151119906804927012274592 []], .comp 5209, .comp 346147, .node 151119906804927012274592
    []]], .node 147998904645870903694253 [], .comp 15881], .node 128057696643506511634521 [],
    .comp 15881, .comp 14771, .comp 125597221, .comp 51991], .comp 14771, .comp 19031, .comp
    125597221, .comp 20539751, .comp 4485001, .comp 32531, .comp 24697, .comp 51991], .comp
    25307, .comp 39089, .comp 265241, .comp 6827, .comp 68146733, .prune, .prune, .node
    53334393375044576427881 [.node 57615224429317334790783 [.comp 15881], .comp 15881, .comp
    14771, .comp 125597221], .comp 5400079], .comp 165559, .comp 68713, .comp 146423, .node
    1003890619514449142459 [.comp 193707721, .comp 3811751191, .comp 16693, .comp 119894771,
    .comp 132523, .node 1047900898844740827315 [.comp 119894771], .comp 68713, .comp 23279,
    .node 1102598891257283445835 [.comp 3811751191, .comp 119894771, .node
    1161551627489919090135 [.comp 119894771]]], .comp 23279, .node 799649846396786785451 [.comp
    3811751191, .comp 119894771, .node 816790488399971555081 [.comp 119894771]], .comp 88873,
    .prune, .node 767361019723062911121 [.comp 77434596697, .comp 119894771, .node
    782234037508466058151 [.comp 119894771]], .node 832780707875581276931 [.comp 193707721,
    .comp 3811751191, .comp 119894771, .node 854458961591869340531 [.comp 119894771]]], .comp
    570166963, .comp 22901, .comp 2157523, .comp 16693, .comp 530543131, .comp 132523, .node
    93273960002238178818 [.comp 22901, .comp 16693, .comp 132523, .comp 165559, .comp 68713,
    .node 90356732866974298169 [.comp 16693, .comp 132523, .comp 68713], .comp 88873], .comp
    165559, .comp 68713, .comp 146423, .node 78656580660621084441 [.comp 16693, .comp 132523,
    .comp 68713], .comp 140663, .node 712528890169880721766 [.prune, .comp 193707721, .comp
    570166963, .comp 22901, .comp 3811751191, .comp 84787, .comp 680516063, .comp 2157523,
    .comp 16693, .comp 530543131, .comp 119894771, .comp 132523, .node 722415249255650012038
    [.comp 119894771], .node 54767283242180615235471 [.comp 193707721, .comp 228479, .node
    59290977889566338958129 [.comp 15881], .comp 22901, .comp 3811751191, .prune, .comp 15881,
    .prune, .comp 14771, .comp 680516063, .comp 14563, .comp 16693, .comp 590983, .comp
    119894771, .comp 19031, .comp 132523, .comp 39464983, .comp 125597221, .comp 20539751,
    .comp 165559, .comp 4485001, .comp 68713, .comp 32531, .comp 24697, .prune, .comp 51991],
    .comp 165559, .comp 68713, .comp 146423, .node 953054001374711190975 [.comp 193707721,
    .comp 3811751191, .comp 680516063, .comp 16693, .comp 119894771, .comp 132523, .node
    991977533920208648555 [.comp 119894771], .comp 68713]], .comp 88873, .node
    101426819245010547807 [.comp 22901, .comp 16693, .comp 132523, .node 120416161955778029821
    [.comp 22901, .comp 16693, .comp 132523, .comp 165559, .comp 68713, .node
    119470985410180007289 [.comp 16693, .comp 132523, .comp 68713]], .comp 165559, .comp 68713,
    .comp 146423, .node 98820338895332983315 [.comp 16693, .comp 132523, .comp 68713]], .node
    674943607140761292037 [.prune, .comp 193707721, .comp 570166963, .comp 22901, .comp
    3811751191, .comp 2157523, .comp 16693, .comp 530543131, .comp 119894771, .node
    682190463509253519407 [.comp 119894771], .node 51394544369430159184556 [.comp 193707721,
    .comp 228479, .node 55596265314497535415523 [.comp 15881], .comp 22901, .comp 3811751191,
    .prune, .comp 15881, .prune, .comp 14771, .comp 16693, .comp 842981, .comp 119894771, .comp
    20539751, .comp 165559, .comp 4485001, .comp 68713, .comp 32531, .comp 24697, .prune, .comp
    51991], .comp 165559, .comp 68713, .comp 146423, .node 899948869787441483271 [.comp
    193707721, .comp 3811751191, .comp 16693, .comp 119894771, .node 933445664311679538423
    [.comp 119894771], .comp 68713]], .comp 42509]

theorem ok10 : chk 65537 [] 64 c10 a10.1 a10.2.1 a10.2.2.1 a10.2.2.2 = true := by
  decide +kernel

noncomputable def a11 : ℕ × ℕ × ℕ × List ℕ :=
  (12432589883879711975079393712831985416365235839255905939016059550092595529860892401799040340604145703572329303560465528097109672626579905606789648569601992550487502017315613918638973512984083495387136,
    12371521354245641175449781195512123632308756979447434516911249758999861848656698265427829446562735799121686245661330384894715467522221843955979068613148039708325475252486931278582565596351781395029089,
    144119586155921407, [607, 16381, 116916223, 2147483647, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369549481983, 70369817919487, 72059793061183231, 144119586155921407])

noncomputable def c11 : Cert :=
  .node 35812065062479341968 [.comp 179951, .node 57205849705431908783 [.comp 570166963, .comp
    22901, .comp 2157523, .comp 530543131, .node 61926978959926894320 [.comp 22901, .comp
    165559, .comp 88873, .node 63241806116317104843 [], .comp 98849, .comp 157559, .comp
    1329533, .comp 110597, .node 60729485284657238246 [], .node 63242713211034894499 [], .comp
    80257967], .comp 165559, .comp 146423, .comp 88873, .node 63923106319760790843 [.comp
    22901, .node 70202620569177146584 [.comp 22901, .comp 165559, .node 66832067462989637499
    [], .node 72511587477152208203 [.node 68974129602605820203 []], .comp 98849, .comp 157559,
    .comp 1329533, .comp 110597, .node 69593878926316209333 []], .comp 165559, .comp 146423,
    .node 65514226470979742155 [.node 64276170200081498138 []], .comp 98849, .node
    73786976294838206463 [.comp 22901, .node 79139454828932953437 [.comp 22901, .comp 16693,
    .comp 132523, .comp 165559, .comp 68713, .node 75897942184212086603 [.comp 16693, .comp
    132523, .comp 68713]], .comp 165559, .node 71543747751002127634 []], .comp 157559, .comp
    1329533, .comp 9397, .comp 110597, .node 62798796775917176775 []], .node
    58100222369880596061 [], .comp 98849, .node 65344916669244234337 [.comp 22901, .node
    71578219955409800013 [.comp 22901, .comp 165559, .node 68387766196041029021 [], .comp
    88873], .comp 165559, .node 64276170200081498138 [], .comp 88873], .comp 157559, .comp
    21163, .comp 1329533, .node 101140586002464058625 [.comp 570166963, .comp 22901, .node
    101978874777139015561 [], .comp 2157523, .comp 16693, .comp 132523, .node
    117814567439005046750 [.comp 22901, .node 120004922975377403826 [], .comp 16693, .comp
    132523, .comp 165559, .comp 68713, .node 116731192853606658425 [.node 119073491119176499539
    [], .comp 16693, .comp 132523, .comp 68713], .comp 88873], .comp 165559, .comp 68713, .node
    98799754253636000015 [.node 99557710896899395864 [], .comp 16693, .comp 132523, .comp
    68713], .comp 88873, .node 132380991738560664885 [.comp 22901, .node 136266927110620192413
    [], .comp 16693, .comp 132523, .node 155336450931393484305 [.comp 193707721, .comp 22901,
    .node 156089335189048927267 [.comp 193707721], .node 162332266683924039201 [.comp
    193707721, .node 163639148791407883809 [.comp 193707721]], .comp 16693, .comp 132523, .comp
    165559, .comp 68713, .node 157155541978425721562 [.comp 193707721, .node
    158081237150855157891 [.comp 193707721], .node 164880856975630570585 [.comp 193707721,
    .node 166479051671121119179 [.comp 193707721]], .comp 16693, .comp 132523, .comp 68713]],
    .comp 165559, .comp 68713, .node 132600392502416462525 [.node 136749663482379335717 [],
    .comp 16693, .comp 132523, .comp 68713]]], .comp 9397, .comp 110597, .node
    55743140733617394921 [], .node 58100987965062922290 [], .comp 30697423, .comp 80257967],
    .prune, .comp 570166963, .comp 22901, .comp 2157523, .comp 530543131, .comp 4206611, .node
    36893488147419103231 [.comp 22901, .comp 165559, .comp 88873, .comp 98849, .comp 110597,
    .node 36893488147419103231 []], .comp 165559, .comp 146423, .comp 140663, .node
    54487656034818035266 [.node 128230409557365357346 [.comp 8088678277, .comp 22901, .comp
    84787, .comp 680516063, .comp 2157523, .comp 16693, .comp 530543131, .comp 132523, .node
    147573952589676412927 [.comp 193707721, .comp 22901, .node 147573952589676412927 [.comp
    193707721], .comp 680516063, .comp 16693, .comp 132523, .comp 165559, .comp 68713, .node
    148391314570276960884 [.comp 193707721, .node 148690491144515816491 [.comp 193707721],
    .comp 680516063, .comp 16693, .comp 132523, .comp 68713, .node 154036583572137853866 [.comp
    193707721, .node 154704623360976348351 [.comp 193707721]], .comp 4613074307], .node
    152524756570740802618 [.comp 193707721, .node 153065717719835867936 [.comp 193707721]],
    .node 160150781362587986632 [.comp 193707721, .node 161121581717476613481 [.comp
    193707721], .comp 680516063, .comp 16693, .comp 132523, .comp 68713, .node
    162143542891293088539 [.comp 193707721, .node 163299079848599736143 [.comp 193707721],
    .comp 680516063, .comp 16693, .comp 132523, .comp 68713]], .comp 98849, .comp 167633, .comp
    157559, .comp 4613074307, .comp 1329533, .comp 110597, .node 154518184800667736049 [.comp
    193707721, .node 155180531975883171243 [.comp 193707721], .comp 680516063, .comp 16693,
    .comp 132523, .comp 68713]], .comp 165559, .comp 68713, .comp 146423, .node
    128196615872148108187 [.comp 680516063, .comp 16693, .comp 132523, .comp 68713, .node
    131435754257034793995 [], .comp 4613074307], .node 131288514960532324703 [], .node
    137852782864850190888 [.comp 680516063, .comp 16693, .comp 132523, .comp 68713, .node
    138353258592220653420 [.comp 680516063, .comp 16693, .comp 132523, .comp 68713]], .comp
    98849, .node 168241948287940019467 [.comp 193707721, .comp 22901, .comp 680516063, .comp
    16693, .comp 132523, .node 216866024455585934543 [.comp 193707721, .comp 22901, .node
    222624395775747414687 [.comp 193707721], .comp 680516063, .comp 16693, .comp 132523, .comp
    165559, .comp 68713, .node 224580199362823622467 [.comp 193707721, .node
    231542184321083109690 [.comp 193707721], .comp 680516063, .comp 16693, .comp 132523, .comp
    68713]], .comp 165559, .comp 68713, .node 170879844258338573395 [.comp 193707721, .comp
    680516063, .comp 16693, .comp 132523, .comp 68713]], .comp 167633, .comp 157559, .comp
    21163, .comp 18963330773, .comp 1329533, .prune, .comp 9397, .comp 110597, .node
    132762808055792709681 [.comp 680516063, .comp 16693, .comp 132523, .comp 68713]], .comp
    570166963, .comp 22901, .comp 84787, .comp 2157523, .comp 530543131, .node
    58984982736122493649 [.comp 22901, .comp 165559, .node 60087261132717231535 [], .comp
    98849, .comp 157559, .comp 1329533, .comp 110597, .node 57540500248795962126 []], .comp
    165559, .comp 146423, .node 55201579505968076155 [], .comp 98849, .node
    62240945094570769747 [.comp 22901, .node 68178961832935566590 [.comp 22901, .comp 165559,
    .node 64797672092352872527 []], .comp 165559], .comp 526871, .comp 21163, .comp 1329533,
    .node 96102856505505072416 [.comp 570166963, .comp 22901, .node 96632162362883473713 [],
    .comp 84787, .comp 680516063, .comp 2157523, .comp 16693, .comp 132523, .node
    111950027789707152401 [.comp 22901, .node 113717397285029240219 [], .comp 680516063, .comp
    16693, .comp 132523, .comp 165559, .comp 68713, .node 110274526086429539458 [.node
    112100349414130333013 [], .comp 680516063, .comp 16693, .comp 132523, .comp 68713]], .comp
    165559, .comp 68713, .node 93331222786905877493 [.node 93723171828680197482 [], .comp
    680516063, .comp 16693, .comp 132523, .comp 68713]], .comp 9397, .comp 110597, .node
    52815444688486788829 []], .comp 88873, .comp 144361937, .node 36893488147419103231 [.comp
    22901, .node 37868966977895668797 [.comp 22901, .comp 165559, .comp 98849, .comp 110597],
    .comp 165559, .comp 146423, .comp 98849, .node 39256797587354182449 [.comp 22901, .node
    41666086190956015852 [.comp 22901, .comp 165559], .comp 165559], .comp 9397, .comp 110597],
    .node 51762806553087526961 [.node 122121731846838976970 [.comp 570166963, .comp 22901,
    .comp 2157523, .comp 16693, .comp 530543131, .node 147291938937704143579 [.comp 22901,
    .node 147529053781684996248 [], .comp 16693, .comp 165559, .comp 68713, .node
    147573952589676412927 [.comp 193707721, .node 147573952589676412927 [.comp 193707721],
    .comp 16693, .comp 68713, .node 147573952589676412927 [.comp 193707721, .node
    147573952589676412927 [.comp 193707721]], .comp 4613074307], .node 147573952589676412927
    [.comp 193707721, .node 147573952589676412927 [.comp 193707721]], .node
    152520704466898017851 [.comp 193707721, .node 153061422044065255813 [.comp 193707721],
    .comp 16693, .comp 68713, .node 154032233231062356371 [.comp 193707721, .node
    154699991425548855498 [.comp 193707721], .comp 16693, .comp 68713]], .comp 98849, .comp
    167633, .comp 526871, .comp 18963330773, .comp 1329533, .comp 110597, .node
    147573952589676412927 [.comp 193707721, .node 147573952589676412927 [.comp 193707721],
    .comp 16693, .comp 68713]], .comp 165559, .comp 68713, .comp 146423, .node
    121446713861084751313 [.comp 16693, .comp 68713, .node 124285637534551466575 [], .comp
    18963330773], .node 124721379826513359615 [], .node 131285512654466612037 [.comp 16693,
    .comp 68713, .node 131432586846217783289 [.comp 16693, .comp 68713]], .comp 98849, .node
    160226178968322376189 [.comp 193707721, .comp 22901, .comp 16693, .node
    206532012728373849911 [.comp 193707721, .comp 22901, .node 211485385648014071525 [.comp
    193707721], .comp 16693, .comp 165559, .comp 68713, .node 213343261577409767507 [.comp
    193707721, .node 219346907682624552995 [.comp 193707721], .comp 16693, .comp 68713]], .comp
    165559, .comp 68713, .node 162331262219193343460 [.comp 193707721, .comp 16693, .comp
    68713]], .comp 167633, .comp 157559, .comp 21163, .comp 4613074307, .comp 1329533, .prune,
    .comp 9397, .comp 110597, .node 126121897076399412095 [.comp 16693, .comp 68713]], .comp
    570166963, .comp 22901, .comp 2157523, .comp 530543131, .node 56035186702345129213 [.comp
    22901, .comp 165559, .node 56924177961869719685 [], .comp 98849, .comp 157559, .comp
    1329533, .comp 110597, .node 54343230907064661449 []], .comp 165559, .comp 146423, .node
    52295730413747045531 [], .comp 98849, .node 59128288899526490599 [.comp 22901, .node
    64769283068873298969 [.comp 22901, .comp 165559, .node 64276170200081498138 []], .comp
    165559], .comp 526871, .comp 21163, .comp 1329533, .node 91043287500330281843 [.comp
    570166963, .comp 22901, .node 91262087563026455511 [], .comp 2157523, .comp 16693, .node
    106055853121329831739 [.comp 22901, .node 107397518763692725930 [], .comp 16693, .comp
    165559, .comp 68713, .node 103785561353928593211 [.node 105091640952457488463 [], .comp
    16693, .comp 68713]], .comp 165559, .comp 68713, .node 87839554973990193117 [.node
    87863770372068105740 [], .comp 16693, .comp 68713]], .comp 9397, .comp 110597, .node
    49880768971916613149 []], .prune, .comp 42509, .comp 107485517, .comp 98849, .node
    37160076248741494903 [.comp 22901, .node 39198333792105586614 [.comp 22901, .comp 165559,
    .comp 88873], .comp 165559, .comp 88873], .hole, .comp 3264073, .comp 142873, .comp 21163,
    .node 47377710944949642145 [.comp 570166963, .comp 22901, .comp 2157523, .node
    50932029120431103883 [.comp 22901, .comp 165559, .comp 88873], .comp 165559, .comp 88873,
    .node 51901161977875099279 [.comp 22901, .node 56456988004786447529 [.comp 22901, .comp
    165559], .comp 165559]], .comp 9397, .comp 110597, .comp 5441, .comp 307577, .node
    35019392591138119697 [], .comp 37353083, .comp 30697423, .comp 30097]

theorem ok11 : chk 65537 [a10] 64 c11 a11.1 a11.2.1 a11.2.2.1 a11.2.2.2 = true := by
  decide +kernel

noncomputable def a12 : ℕ × ℕ × ℕ × List ℕ :=
  (11611252861878090986725775604238630511259133660335415584312673879497266474002720844006255510677077370986112249766143379631607963037671874391283917714672004226538386889535589345130206627916750673869923120706508991624410499052196568498176,
    11554218716450057643084450064901072776459863373705421746134520888198981337999914412184412257239287537258491740282638101987780341833330433163359505132935702054736081680353702763119493351076139384061409893906528477278879550198174836368673,
    2305420796748627967, [116916223, 2147483647, 4295032831, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369817919487, 170857266142254721, 288234774198222847, 2305420796748627967])

noncomputable def c12 : Cert :=
  .node 72762378361886633064 [.node 295147905179352825855 [.comp 193707721, .comp 570166963,
    .comp 22901, .comp 84787, .comp 680516063, .node 443087689072200571445 [.comp 193707721,
    .comp 3811751191, .comp 8363, .comp 680516063, .comp 132523, .comp 68713, .comp 5195929957,
    .node 455092395859671307465 [.comp 3811751191], .node 508580836724689434847 [.comp
    193707721, .comp 3811751191, .comp 680516063, .comp 132523, .comp 68713, .node
    529866342358003557423 [.comp 3811751191]], .node 508580533773482872857 [.comp 193707721,
    .comp 77434596697, .comp 680516063, .comp 132523, .comp 68713]], .comp 132523, .node
    499822766107230455510 [.comp 193707721, .comp 22901, .comp 3811751191, .node
    547706595215407760397 [.comp 193707721, .comp 3811751191, .node 573535162529246818905
    [.comp 3811751191]], .comp 680516063, .node 1061255739296660900123 [.comp 193707721, .comp
    3811751191, .comp 8363, .node 1234998666839025961899 [.comp 193707721, .comp 3811751191,
    .node 1303156121742876771189 [], .comp 39464983, .comp 54982309, .node
    1483642327516078700400 [.comp 3811751191, .node 1588718174938623353057 [], .node
    1505103055442437060349 [.node 1619823792694712980379 [], .comp 39464983], .comp 39464983]],
    .comp 680516063, .comp 132523, .comp 68713, .comp 5195929957, .node 1180591620717411303423
    [.comp 3811751191], .node 1594802730890799715037 [.comp 193707721, .comp 3811751191, .node
    1716861520804527494032 [], .node 2257761017969726103102 [.comp 193707721, .comp 3811751191,
    .node 2376585070332282819135 [.comp 228479, .comp 30161, .comp 19031, .comp 9381391], .comp
    39464983, .comp 54982309, .node 3302204019624013136729 [.comp 228479, .comp 3811751191,
    .node 3779283636629358908923 [.comp 228479, .comp 30161, .comp 19031], .node
    3580378573723765132481 [.comp 228479, .node 4126932056323944307645 [.comp 228479, .comp
    30161, .comp 19031], .comp 30161, .comp 19031, .comp 39464983], .comp 30161, .comp 19031,
    .comp 39464983]], .comp 680516063, .comp 132523, .comp 39464983, .comp 68713, .comp
    54982309, .node 2111270823920055968391 [.comp 3811751191, .node 2344153933483541376429 [],
    .node 2213926885768527419452 [.node 2361183241434822606847 [.comp 228479], .comp 39464983],
    .comp 39464983]], .node 1594799751921062344527 [.comp 193707721, .comp 3811751191, .node
    1716858068392490435891 [], .node 2257755047510270701875 [.comp 193707721, .comp 3811751191,
    .node 2376578785667074988789 [.comp 228479, .comp 30161, .comp 19031, .comp 4485001], .comp
    39464983], .comp 680516063, .comp 132523, .comp 39464983, .comp 68713]], .comp 132523,
    .comp 165559, .comp 68713, .comp 5195929957, .node 518754966809621617381 [.comp
    3811751191], .node 589416845452139201024 [.comp 193707721, .comp 3811751191, .node
    624362604249190374183 [.comp 193707721, .comp 3811751191, .node 665606474262339604061
    [.comp 3811751191]], .comp 680516063, .comp 132523, .comp 68713, .node
    590295810358705651711 [.comp 3811751191]], .node 589416438542714490816 [.comp 193707721,
    .comp 3811751191, .node 624362147659174693861 [.comp 193707721, .comp 3811751191], .comp
    680516063, .comp 132523, .comp 68713]], .comp 165559, .comp 68713, .comp 7100567443,
    .prune, .node 295147905179352825855 [], .comp 146423, .node 315501885339296154729 [.comp
    193707721, .comp 3811751191, .comp 680516063, .comp 132523, .comp 68713, .node
    316714715241218142937 [.comp 3811751191]], .node 315501768750526748351 [.comp 193707721,
    .comp 3811751191, .comp 680516063, .comp 132523, .comp 68713]], .comp 570166963, .comp
    22901, .comp 84787, .node 75452567103748521237 [.comp 8363, .comp 680516063, .comp 132523,
    .comp 68713, .comp 7100567443, .node 73786976294838206463 [.comp 680516063], .node
    73786976294838206463 [.comp 680516063]], .node 77019671793308434059 [.comp 22901, .comp
    680516063, .node 84886771625897389971 [.comp 8363, .comp 680516063, .comp 132523, .comp
    68713, .comp 5195929957, .node 81624928849918217833 [.comp 680516063, .comp 132523, .comp
    68713], .node 81624911406436471083 [.comp 680516063, .comp 132523, .comp 68713]], .comp
    132523, .comp 165559, .comp 68713, .comp 7100567443, .node 73786976294838206463 [.comp
    680516063], .node 73786976294838206463 [.comp 680516063]], .comp 165559, .comp 5195929957,
    .node 114279133629568474445 [.comp 570166963, .comp 22901, .comp 680516063, .node
    132499356698446207870 [.comp 8363, .comp 680516063, .comp 132523, .comp 68713, .node
    132725754199433124394 [.comp 680516063, .comp 132523, .comp 68713]], .comp 132523, .node
    137409015645176052269 [.comp 22901, .comp 680516063, .node 155499450326129480224 [.comp
    193707721, .comp 8363, .node 156263073039025501947 [.comp 193707721], .comp 680516063,
    .comp 132523, .comp 68713, .node 157331662792580216139 [.comp 193707721, .node
    158269935102201714251 [.comp 193707721], .comp 680516063, .comp 132523, .comp 68713]],
    .comp 132523, .comp 165559, .comp 68713, .node 137936973090863171396 [.comp 680516063,
    .comp 6383261, .comp 68713]], .comp 165559, .comp 68713, .comp 146423, .node
    112805622601015963809 [.comp 680516063, .comp 132523, .comp 68713]], .comp 146423, .node
    69227799470926562633 [], .node 69227786923674813988 []]

theorem ok12 : chk 65537 [] 64 c12 a12.1 a12.2.1 a12.2.2.1 a12.2.2.2 = true := by
  decide +kernel

noncomputable def a13 : ℕ × ℕ × ℕ × List ℕ :=
  (17473604481051726683703225200695747659230581555179894709055810021774416994002697269239150754317313703001772080275163639228379610757544247434033725118222284053926144270128332350540833481725180047785984,
    17387774630390542975166910713655113992451728915051746081984976185167771130304295123600621618297595213219120228436097642368203246591446176964653853596070558685280630314147491263524620340424422795814177,
    170857266142254721, [16381, 116916223, 2147483647, 4295032831, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369817919487, 170857266142254721])

noncomputable def c13 : Cert :=
  .node 8126947273898258601 [.comp 179951, .node 9223372036854775807 [.comp 570166963, .node
    9703629455844181414 [.comp 570166963, .comp 146423]], .node 39748612930261595917 [.comp
    179951, .node 73786976294838206463 [.comp 570166963, .comp 22901, .node
    79411231411134694043 [.comp 8363, .comp 132523, .comp 68713, .comp 5195929957, .node
    76175747957430704633 [.comp 132523, .comp 68713], .node 76175733609230584505 [.comp 132523,
    .comp 68713]], .node 81060289726900732813 [.comp 22901, .node 89338645804953048475 [.comp
    8363, .comp 132523, .comp 68713, .comp 5195929957, .node 86409918994032548281 [.comp
    6383261, .comp 68713], .node 86409900531505015631 [.comp 132523, .comp 68713]], .comp
    132523, .comp 165559, .comp 68713, .comp 5195929957, .node 77864077786763895015 [.comp
    132523, .comp 68713], .node 77864062795499710637 [.comp 132523, .comp 68713], .comp 88873],
    .comp 165559, .comp 5195929957, .node 120265098945437894598 [.comp 570166963, .comp 22901,
    .node 139434392482084198707 [.comp 8363, .comp 132523, .comp 68713, .node
    140058395021023311434 [.comp 132523, .comp 68713], .node 132688272215811007971 []], .comp
    132523, .node 144599540274283094116 [.comp 22901, .node 144688638397294250413 [], .node
    163630450432799808866 [.comp 193707721, .comp 8363, .node 164887509814668567719 [.comp
    193707721, .comp 23279], .comp 132523, .comp 68713, .node 166014685684388890151 [.comp
    193707721, .node 167517996862912151905 [.comp 193707721, .comp 23279], .comp 132523, .comp
    68713, .comp 23279], .comp 23279, .node 157278997840718802912 [.comp 193707721, .node
    158213506357489483031 [.comp 193707721]]], .comp 132523, .comp 165559, .comp 68713, .node
    145555842830430990521 [.node 145704711625198311446 [], .comp 132523, .comp 68713], .comp
    88873, .node 137896490459806102191 []], .comp 165559, .comp 68713, .comp 146423, .node
    119409781365453612087 [.comp 132523, .comp 68713], .comp 88873], .comp 146423, .node
    73288171106754546056 [], .node 73288157825725019329 [], .comp 88873], .comp 570166963,
    .comp 22901, .node 41639793596521212958 [.comp 5195929957], .comp 4206611, .node
    42220548210224662211 [.comp 22901, .node 44480320926599415463 [.comp 8363, .comp
    5195929957], .comp 165559, .comp 5195929957, .comp 88873], .comp 165559, .prune, .comp
    5195929957, .node 51408707819997370385 [.comp 570166963, .comp 22901, .node
    54798543811316898087 [.comp 8363], .node 55620456899793262287 [.comp 22901, .node
    59610034393353679950 [.comp 8363], .comp 165559, .comp 88873], .comp 165559, .comp 146423,
    .comp 88873], .comp 146423, .comp 140663, .hole, .comp 88873, .comp 144361937, .node
    68931905912440820390 [.node 294046546351998873917 [.comp 193707721, .comp 570166963, .comp
    22901, .node 420902446149855686466 [.comp 193707721, .comp 3811751191, .comp 8363, .comp
    68713, .comp 7100567443, .node 431105993059291233142 [.comp 3811751191], .node
    481770748624535179563 [.comp 193707721, .comp 3811751191, .comp 68713, .node
    500380578626267907559 [.comp 3811751191]], .node 481770461668968709831 [.comp 193707721,
    .comp 3811751191, .comp 68713]], .node 474792361229294335190 [.comp 193707721, .comp 22901,
    .comp 3811751191, .node 520274115266695784137 [.comp 193707721, .comp 3811751191, .node
    543294829415032964320 [.comp 3811751191]], .node 1008015945229634153541 [.comp 193707721,
    .comp 3811751191, .comp 8363, .node 1180591620717411303423 [.comp 193707721, .comp
    3811751191, .node 1405192773752419741252 [.comp 3811751191, .node 1504685065909908602280
    [], .node 1421092986476474612987 [.node 1529378129187790267603 []]]], .comp 68713, .comp
    7100567443, .node 1164228701406210851880 [.comp 3811751191], .node 1510446187195095395540
    [.comp 193707721, .comp 3811751191, .node 1626014160960128206386 [], .node
    2138090708080922860607 [.comp 193707721, .comp 3811751191, .node 2361183241434822606847
    [.comp 228479], .comp 54982309, .node 3116855978330496064828 [.comp 228479, .comp
    3811751191, .node 3578018750179118885557 [.comp 228479, .comp 30161], .node
    3379244271511702129527 [.comp 228479, .node 3906916821399510318177 [.comp 228479, .comp
    30161], .comp 30161], .comp 30161]], .comp 68713, .comp 54982309, .node
    1993204329050931296922 [.comp 3811751191, .node 2212969436366884852359 [], .node
    2082798267787725701387 [.node 2340899726664301104303 []]]], .node 1510443366580423942725
    [.comp 193707721, .comp 3811751191, .node 1626010892209187972037 [], .node
    2138085056302053920708 [.comp 193707721, .comp 3811751191, .node 2361183241434822606847
    [.comp 228479]], .comp 68713]], .comp 165559, .comp 68713, .comp 5195929957, .node
    491407673731225447732 [.comp 3811751191], .node 558337587160111069907 [.comp 193707721,
    .comp 3811751191, .node 591437097655618134721 [.comp 193707721, .comp 3811751191, .node
    628551420380418214513 [.comp 3811751191]], .comp 68713, .node 589243901141646650252 [.comp
    3811751191]], .node 558337201746109275277 [.comp 193707721, .comp 3811751191, .node
    591436665190719345391 [.comp 193707721, .comp 3811751191], .comp 68713]], .comp 165559,
    .comp 68713, .comp 7100567443, .prune, .node 293916464057530055029 [], .comp 146423, .node
    298880098966110238200 [.comp 193707721, .comp 3811751191, .comp 68713, .node
    299102037286337065204 [.comp 3811751191]], .node 298879988525729970591 [.comp 193707721,
    .comp 77434596697, .comp 68713]], .comp 570166963, .comp 22901, .node 73786976294838206463
    [.comp 8363, .comp 7100567443, .node 71843355178212618751 [], .node 71843340820353061799
    []], .node 73786976294838206463 [.comp 22901, .node 80417857830049930963 [.comp 8363, .comp
    68713, .comp 5195929957, .node 76822241788692597931 [.comp 68713], .node
    76822225371819724919 [.comp 68713]], .comp 165559, .comp 7100567443, .node
    73535109499044322360 [], .node 73535094457030851419 []], .comp 165559, .comp 5195929957,
    .node 108262287502527661167 [.comp 570166963, .comp 22901, .node 125522809562289089689
    [.comp 8363, .comp 68713, .node 125154128708997263431 [.comp 68713]], .node
    130173846755843316413 [.comp 22901, .node 147573952589676412927 [.comp 193707721, .comp
    8363, .node 147577551481431493369 [.comp 193707721], .comp 68713, .node
    148586716954295179944 [.comp 193707721, .node 148955349700092331689 [.comp 193707721],
    .comp 68713]], .comp 165559, .comp 68713, .node 130270504318712001945 [.comp 68713]], .comp
    165559, .comp 68713, .comp 146423, .node 106167666392922251762 [.comp 68713]], .comp
    146423, .node 65154697940169366745 [], .node 65154686131309527693 []], .prune, .comp
    42509], .comp 570166963, .comp 4206611, .node 13224991542272993732 [.node
    17120007712008439777 [.comp 8088678277, .comp 146423], .comp 570166963, .comp 4206611,
    .comp 146423, .comp 1911841, .node 16113592854124111102 [.node 20474029938112993809 [.comp
    570166963, .comp 22901, .comp 84787, .node 20662553805239002010 [.comp 22901, .comp
    165559], .comp 165559, .comp 146423], .comp 570166963, .comp 84787, .comp 146423], .comp
    144361937, .node 15106442954407384450 [.node 19269598436031812635 [.comp 570166963, .comp
    22901, .node 19371061407599603885 [.comp 22901, .comp 165559], .comp 165559, .comp 146423],
    .comp 570166963, .comp 146423], .comp 42509], .node 8562009820522635937 [.comp 570166963],
    .comp 140663, .node 9133051996304234487 [.node 10344039316109896993 [.comp 570166963, .comp
    84787, .node 11074618034591824067 [.comp 570166963, .comp 146423], .comp 146423], .comp
    570166963, .comp 84787, .node 9223372036854775807 [.comp 570166963]], .comp 144361937,
    .node 8562220072604902781 [.node 9735546811607752499 [.comp 570166963, .node
    10423147444450622975 [.comp 570166963, .comp 146423], .comp 146423], .comp 570166963, .node
    9120234356226944913 [.comp 570166963]], .node 12696357916927733624 [.comp 179951, .node
    16587173686009496506 [.comp 570166963, .comp 216911, .node 18446744073709551615 [.comp
    570166963, .comp 146423], .comp 146423], .comp 570166963, .comp 216911, .node
    37810157284554746741 [.node 73786976294838206463 [.comp 570166963, .comp 22901, .comp
    216911, .node 80549860136007731620 [.comp 8363, .comp 132523, .comp 68713, .node
    76957778282723009238 [.comp 132523, .comp 68713]], .comp 165559, .comp 146423, .node
    73659285879624070412 []], .comp 570166963, .comp 22901, .comp 216911, .node
    39614812130615947938 [], .comp 165559, .comp 146423, .comp 140663], .node
    13979180608724636233 [.comp 570166963, .comp 146423], .comp 146423, .comp 140663], .comp
    42509]

theorem ok13 : chk 65537 [a12] 64 c13 a13.1 a13.2.1 a13.2.2.1 a13.2.2.2 = true := by
  decide +kernel

noncomputable def a14 : ℕ × ℕ × ℕ × List ℕ :=
  (102270186545670874352868754590346032298647941883447384441665161295500387187666515973428304160085945117354871296480824219683583038579051208258567829732424802567054535421672397914243072,
    101767838283878354540220002060650053482036464743206006106371087203172593185181293754262434123614913082967166619529973649153754420919546703470177111738699961605999491840021141539749537,
    85428633071127361, [16381, 116916223, 2147483647, 4295032831, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369817919487, 85428633071127361])

noncomputable def c14 : Cert :=
  .node 3420018119924458041 [.comp 179951, .node 3769444813093832525 [], .node
    5378927716472580131 [.comp 179951, .node 6114876558521442598 [.comp 570166963, .node
    6234398046738354417 [.comp 8088678277]], .comp 570166963, .comp 4206611, .node
    7413439231544101605 [.node 8669299696893902928 [.comp 570166963], .comp 570166963, .comp
    4206611, .comp 140663, .node 8187828539419422473 [.node 9223372036854775807 [.comp
    570166963, .comp 84787], .comp 8088678277, .comp 84787], .comp 144361937, .node
    7706179283860016833 [.node 9142658302085165711 [.comp 570166963], .comp 570166963], .comp
    42509], .node 5435433611055667971 [.comp 570166963], .comp 140663, .node
    5775239106503448921 [.node 6601239500440239494 [.comp 570166963, .comp 84787, .node
    6773105849989556117 [.comp 8088678277]], .comp 570166963, .comp 84787, .node
    5867754205098434293 [.comp 570166963]], .comp 144361937, .node 5435513048307730633 [.node
    6234496406267606972 [.comp 570166963, .node 6374679453952866092 [.comp 570166963]], .comp
    570166963, .node 5501012891103011549 [.comp 8088678277]], .node 7064818517289196921 [.comp
    179951, .node 8301175197122163258 [.comp 570166963, .comp 216911, .node 8738065073753770507
    [.comp 570166963]], .comp 570166963, .comp 216911, .node 10625475546246961643 [.node
    13188778914292288843 [.comp 570166963, .comp 216911, .node 13360902226412154269 [], .comp
    146423], .comp 570166963, .comp 216911, .comp 146423, .comp 140663], .node
    7324542683127131255 [.comp 570166963], .comp 1911841], .comp 42509], .node
    11080279236857228471 [.comp 179951, .node 13663100583089891472 [.comp 570166963, .comp
    2157523, .node 13866612523649172738 [], .node 14888337227825619695 [.comp 570166963, .comp
    2157523, .node 15211855284740652633 [], .comp 146423], .comp 146423], .prune, .comp
    570166963, .comp 2157523, .prune, .node 11089496144467581859 [], .comp 4206611, .node
    23574473503561224485 [.node 35694559276734628127 [.comp 570166963, .comp 22901, .comp
    2157523, .node 37046292695301035865 [.comp 22901, .node 39071746946245437173 [.comp 22901,
    .comp 165559, .comp 88873], .comp 165559, .comp 88873], .node 36893488147419103231 [.comp
    22901, .comp 165559, .comp 88873], .comp 165559, .comp 146423, .comp 88873], .comp
    570166963, .comp 22901, .comp 2157523, .node 25170505508659910364 [.comp 22901, .node
    25830567857634800067 [.comp 22901, .comp 165559, .comp 88873], .comp 165559, .comp 88873],
    .comp 4206611, .node 24054852896351688787 [.comp 22901, .comp 165559, .comp 88873], .comp
    165559, .comp 146423, .comp 140663, .node 33714183198158071011 [.node 54243136651314679199
    [.comp 570166963, .comp 22901, .comp 84787, .comp 2157523, .node 61922391841648896787
    [.comp 22901, .node 67796913377406079630 [.comp 22901, .comp 165559, .node
    64414355426352806766 []], .comp 165559], .node 58698539137651366123 [.comp 22901, .comp
    165559], .comp 165559, .comp 146423], .comp 8088678277, .comp 22901, .comp 84787, .comp
    2157523, .node 36893488147419103231 [.comp 22901, .node 37121039476839592901 [.comp 22901,
    .comp 165559], .comp 165559], .node 35693068800021600067 [.comp 22901, .comp 165559], .comp
    165559, .comp 146423], .comp 88873, .comp 144361937, .node 31730787704660874735 [.node
    51530517317898470507 [.comp 570166963, .comp 22901, .comp 2157523, .node
    58825669526461213841 [.comp 22901, .node 64406345201940735172 [.comp 22901, .comp 165559,
    .node 64276170200081498138 []], .comp 165559], .node 55763070582570121249 [.comp 22901,
    .comp 165559], .comp 165559, .comp 146423], .comp 570166963, .comp 22901, .comp 2157523,
    .node 34895120485337367543 [.comp 22901, .node 36893488147419103231 [.comp 22901, .comp
    165559], .comp 165559], .node 33462004970360729070 [.comp 22901, .comp 165559], .comp
    165559, .comp 146423], .comp 42509], .node 11922792589699211208 [.comp 570166963, .comp
    2157523, .node 11990498868041446704 [], .comp 146423], .comp 146423, .comp 140663, .node
    12904428427981659677 [.node 16355655074985917890 [.comp 570166963, .comp 84787, .comp
    2157523, .node 16846925818708205143 [], .node 18142968896429132229 [.comp 570166963, .comp
    2157523, .node 18446744073709551615 [.node 18446744073709551615 []], .node
    18159534298173052631 [], .comp 146423], .comp 146423], .comp 570166963, .comp 84787, .comp
    2157523, .node 13051352198103743538 [], .node 14061669264522988934 [.comp 570166963, .comp
    2157523, .node 14317549039820417701 [], .comp 146423], .comp 146423], .comp 15969971189,
    .node 12145313893535353001 [.node 15446961122316616398 [.comp 570166963, .comp 2157523,
    .node 15855878183279483728 [], .node 17134969025200432842 [.comp 570166963, .comp 2157523,
    .node 17764502177500893357 [], .comp 146423], .comp 146423], .comp 570166963, .comp
    2157523, .node 12235609656802161590 [], .node 13234476022332185269 [.comp 8088678277, .comp
    2157523, .node 13422662476344817176 [], .comp 146423], .comp 146423], .node
    23097038591824451031 [.comp 179951, .node 35722611055591204826 [.comp 570166963, .comp
    22901, .comp 216911, .comp 2157523, .node 37147420735562374241 [.comp 22901, .comp 165559,
    .comp 5195929957], .comp 165559, .node 42336624113928337146 [.comp 570166963, .comp 22901,
    .comp 2157523, .node 47139534588952676387 [.comp 22901, .comp 165559], .comp 165559, .comp
    146423], .comp 146423], .comp 8088678277, .comp 22901, .comp 216911, .comp 2157523, .node
    24729360382541322083 [.comp 22901, .comp 165559], .comp 165559, .prune, .node
    27382603473783449153 [.comp 570166963, .comp 22901, .comp 2157523, .node
    29707347895705773437 [.comp 22901, .comp 165559], .comp 165559, .comp 146423], .comp
    146423, .comp 140663], .comp 42509], .hole, .comp 14249, .comp 4206611, .node
    4198384937097080893 [.node 4611686018427387903 [], .comp 4206611, .comp 140663, .node
    4441511086490854225 [.node 4729962100593645345 [.comp 570166963, .comp 84787]], .comp
    144361937, .node 4145402223401147625 [.node 4611686018427387903 []], .comp 42509], .comp
    140663, .node 10433539010516230673 [.comp 179951, .node 12911304211431775835 [.comp
    570166963, .node 13058825316518374150 [], .node 14069833944258001235 [.comp 570166963,
    .node 14326543028356388851 [], .comp 146423], .comp 146423], .prune, .prune, .comp
    570166963, .prune, .comp 4206611, .node 22210570924426709575 [.node 33761155652152270947
    [.comp 570166963, .comp 22901, .node 36893488147419103231 [.comp 22901, .node
    37171989520277139515 [.comp 22901, .comp 165559], .comp 165559], .node 35748005510486601904
    [.comp 22901, .comp 165559], .comp 165559, .comp 146423], .comp 8088678277, .comp 22901,
    .node 23715916570656948440 [.comp 22901, .node 24245171816543263693 [.comp 22901, .comp
    165559], .comp 165559], .comp 4206611, .node 22576584905452455310 [.comp 22901, .comp
    165559], .comp 165559, .comp 146423, .comp 140663], .node 11227288706263626520 [.comp
    570166963, .node 11247340706128910591 [], .comp 146423], .comp 146423, .comp 140663], .node
    3533920637218021762 [.node 3936081578323760633 []], .comp 144361937, .node
    3298320785009403344 [.node 3673669759541194010 []], .node 3965526551377147304 [.comp
    179951, .node 4479057343999746054 [.comp 216911], .node 4789131741980270005 [.node
    5488377601055163700 [.comp 570166963, .comp 216911], .comp 570166963, .comp 216911, .comp
    1911841], .comp 140663], .comp 42509, .node 9781105110599207418 [.comp 179951, .node
    12151327085610711383 [.comp 570166963, .node 12242119695651573403 [], .comp 146423],
    .prune, .prune, .comp 570166963, .prune, .comp 4206611, .comp 146423, .comp 140663]]

theorem ok14 : chk 65537 [a13] 64 c14 a14.1 a14.2.1 a14.2.2.1 a14.2.2.2 = true := by
  decide +kernel

noncomputable def a15 : ℕ × ℕ × ℕ × List ℕ :=
  (172531579064120713556212314116926513520409999451226902739947799671211012702848942275558388634339386489930375642480539616816187104030732209645248698632871506088484626012101457423106048,
    171684108830862901393873784375158028805873375760502526159166499755557653720306562690796289556865155596840498763698853240948306849093820279902687505019300465766199958374927988387906719,
    144119586155921407, [607, 16381, 116916223, 2147483647, 4295032831, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369549481983, 70369817919487, 144119586155921407])

noncomputable def c15 : Cert :=
  .node 2548912462937870443 [.comp 179951, .node 2715688084101615571 [.comp 530543131], .node
    3566642907295436771 [.comp 179951, .node 3882735326661245231 [.comp 530543131, .node
    3754706505192165451 []], .comp 530543131, .comp 4206611, .node 4260290486198909083 [.node
    4611686018427387903 [.comp 530543131, .node 4611686018427387903 []], .comp 530543131, .comp
    4206611, .comp 140663, .node 4470906143701667867 [.node 4713746389695506563 [.comp
    570166963, .comp 84787, .comp 2157523, .comp 530543131, .node 4642641632870661455 [.comp
    570166963, .comp 84787, .comp 2157523]], .comp 530543131, .node 4371318483705411188 []],
    .comp 144361937, .node 4222515527484368531 [.node 4611686018427387903 [.comp 530543131,
    .node 4611686018427387903 []], .comp 530543131, .node 4098103668125257877 []], .comp 42509,
    .node 4396690124914417145 [.node 4640950687409662541 [.comp 570166963, .comp 2157523, .comp
    530543131], .comp 530543131, .comp 140663, .node 4611686018427387903 [.node
    4900559112713349070 [.comp 570166963, .comp 84787, .comp 2157523, .comp 530543131], .comp
    84787, .comp 530543131], .node 4371303913094099137 [.node 4642630986202426231 [.comp
    570166963, .comp 2157523, .comp 530543131], .comp 530543131], .comp 42509], .node
    4152435223957469842 [], .comp 307577], .comp 1911841, .node 3678440539180372515 [.node
    4036148527764057837 [.comp 530543131, .node 3908262783422485317 []], .comp 530543131, .node
    3533903408253136039 []], .comp 144361937, .node 3474078032571595743 [.node
    3811912396809251173 [.comp 530543131, .node 3663990435918444431 []], .comp 530543131, .node
    3313029602139526326 []], .node 4061921447558440374 [.comp 179951, .node 4502567081907314823
    [.comp 216911, .comp 530543131, .node 4405392048381637015 []], .comp 530543131, .node
    4760781003009197145 [.node 5331011158526352683 [.comp 570166963, .comp 216911, .comp
    2157523, .comp 4346243053, .node 5315414811020196751 [.comp 8088678277, .comp 216911, .comp
    2157523]], .comp 570166963, .comp 216911, .comp 2157523, .comp 530543131, .comp 140663,
    .node 4977905079075255319 [.node 5628076447891970275 [.comp 570166963, .comp 216911, .comp
    2157523, .comp 530543131], .comp 570166963, .comp 216911, .comp 2157523, .comp 530543131,
    .comp 140663], .node 4685094790875953277 [.comp 570166963, .comp 216911, .comp 2157523],
    .comp 307577], .comp 140663, .node 4181425352663194163 [.node 4611686018427387903 [.comp
    216911, .comp 530543131], .comp 530543131, .comp 140663], .node 3935464558630534677 [],
    .comp 307577], .comp 42509, .node 3628054092049665976 [.node 3975566692511184685 [.comp
    530543131], .comp 530543131, .comp 140663, .node 3754767742174949640 [.node
    4152523545591810923 [.comp 4346243053], .comp 530543131], .node 3533893885500539287 [.node
    3908251136249064140 [.comp 530543131], .comp 530543131], .comp 42509], .comp 3264073, .comp
    142873, .comp 14347, .node 3426499386431321141 [], .comp 5441, .comp 307577, .comp
    37353083, .comp 1527430237], .comp 4346243053, .comp 4206611, .node 2905809730451948371
    [.node 3124562819086914581 [.comp 530543131, .node 2965709360018116210 []], .comp
    530543131, .comp 4206611, .comp 140663, .node 2951016681292243607 [.node
    3191262319725705437 [.comp 530543131, .node 3023438277863687330 []], .comp 530543131, .node
    2780393457300346985 []], .comp 144361937, .node 2777424273735389196 [.node
    3003537275073887937 [.comp 4346243053, .node 2821871961479405619 []], .comp 530543131,
    .node 2733684972540919808 []], .comp 42509, .node 2916609446673177234 [.node
    3151062934821728930 [.comp 530543131], .comp 530543131, .comp 140663, .node
    2965749952608828188 [.node 3224997201302367346 [.comp 530543131], .comp 530543131], .node
    2780387169560287800 [.node 3023430842808578283 [.comp 530543131], .comp 530543131], .comp
    42509], .node 2745046813902932916 [], .comp 307577], .comp 140663, .node
    2564847257938190324 [.node 2744416908072867472 [.comp 530543131, .node 2733684972540919808
    []], .comp 4346243053], .comp 144361937, .node 2413971479319660213 [.node
    2582977859515243012 [.comp 530543131], .comp 4346243053], .node 2757011299249938582 [.comp
    179951, .node 2965590537178226601 [.comp 530543131, .node 2795060642442870537 []], .comp
    530543131, .node 3208304558217077923 [.node 3494298571478416081 [.comp 530543131, .node
    3333880567296760367 []], .comp 530543131, .comp 7469009, .node 3243496714013999982 [.node
    3556134859989154853 [.comp 4346243053], .comp 530543131, .comp 140663], .node
    3040781610168400720 [], .comp 307577], .comp 140663, .node 2758479764745159529 [.node
    2981394917634670789 [.comp 530543131], .comp 530543131, .comp 140663], .node
    2733684972540919808 [], .comp 307577], .comp 42509, .comp 107485517, .node
    2527552987551274657 [.node 2713449983374621961 [.comp 4346243053], .comp 530543131, .comp
    140663, .node 2543893624505047085 [.node 2745087823647494132 [.comp 4346243053], .comp
    530543131], .node 2374298051149849932 [.node 2562788913544167260 [.comp 530543131], .comp
    530543131], .comp 42509], .comp 3264073, .comp 142873, .comp 14347, .comp 5441, .comp
    307577, .comp 37353083, .comp 894713899, .comp 30097]

theorem ok15 : chk 65537 [] 64 c15 a15.1 a15.2.1 a15.2.2.1 a15.2.2.2 = true := by
  decide +kernel

noncomputable def a16 : ℕ × ℕ × ℕ × List ℕ :=
  (86265789511975343949021371897476120199367818968014763070677227225216971878958416109628836481260327531141072111904246781415719257539171154977974103620101027257346220416590794868129792,
    85842054395445094286778257211132956425096935468414613869955462576992769714979196392094022316842571024247826898858688770672863438726563090951947802553716529157888372972653772511847327,
    72059793061183231, [607, 16381, 116916223, 2147483647, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369549481983, 70369817919487, 72059793061183231])

noncomputable def c16 : Cert :=
  .node 4611686018427387903 [.comp 179951, .node 5010446474386713533 [.comp 570166963, .comp
    530543131, .node 4958645482172461759 [.comp 570166963]], .node 8676213899940385929 [.comp
    179951, .node 9663224270945776082 [.comp 570166963, .comp 530543131, .comp 146423, .node
    9223372036854775807 [], .comp 21163, .node 10093566623292970457 [.comp 570166963, .node
    9552950003974354045 []]], .comp 570166963, .comp 530543131, .comp 4206611, .comp 140663,
    .node 9223372036854775807 [.node 10861255956195486767 [.comp 570166963, .comp 84787, .comp
    4346243053, .comp 146423, .comp 21163, .node 11491068355086420531 [.comp 8088678277, .comp
    84787]], .comp 570166963, .comp 84787, .comp 530543131, .comp 21163, .node
    9533025209294083615 [.comp 570166963, .comp 84787]], .comp 144361937, .node
    9150801276280764222 [.node 10289591440716826961 [.comp 570166963, .comp 530543131, .comp
    146423, .comp 21163, .node 10852652741174693287 [.comp 570166963]], .comp 570166963, .comp
    530543131, .comp 21163, .node 9223372036854775807 [.comp 570166963]], .node
    13205730817906574504 [.comp 179951, .node 16814895265862300027 [.comp 570166963, .comp
    216911, .comp 530543131, .comp 146423, .node 17364090306770640208 [], .comp 21163, .node
    18446744073709551615 [.comp 8088678277, .comp 216911], .comp 9397], .comp 570166963, .comp
    216911, .comp 530543131, .comp 146423, .comp 140663, .node 13379353504287670654 [], .node
    17362639422199632091 [.node 22401181242828348713 [.comp 570166963, .comp 22901, .comp
    216911, .comp 530543131, .comp 165559, .comp 146423], .comp 570166963, .comp 216911, .comp
    4346243053, .comp 146423, .comp 140663], .comp 21163, .node 14487286834807206923 [.comp
    570166963, .comp 216911], .comp 9397, .comp 307577], .comp 42509, .node 9354759074321844817
    [.node 11247072846259927986 [.comp 570166963, .comp 530543131, .comp 146423, .node
    10724021720258170891 [.comp 146423]], .comp 570166963, .comp 530543131, .comp 146423, .comp
    140663, .node 10622499047346499183 [.node 13010139606363747822 [.comp 570166963, .comp
    84787, .comp 530543131, .comp 146423], .comp 570166963, .comp 84787, .comp 530543131, .comp
    146423], .node 9223372036854775807 [], .node 9997625489000317187 [.node
    12287324682647509169 [.comp 8088678277, .comp 530543131, .comp 146423], .comp 570166963,
    .comp 530543131, .comp 146423], .comp 42509], .comp 3264073, .comp 142873, .comp 21163,
    .node 8986462612035906483 [.comp 570166963], .comp 5441, .comp 307577, .comp 37353083],
    .hole, .comp 23663, .comp 4346243053, .comp 14249, .comp 4206611, .comp 140663, .node
    33872460863750523295 [.comp 179951, .node 54591998079874314285 [.comp 570166963, .comp
    22901, .comp 530543131, .node 59107279412817870855 [.comp 22901, .comp 165559, .node
    60220870855777683149 [], .comp 98849, .comp 157559, .comp 1329533, .comp 110597, .node
    57669834053707601491 []], .comp 165559, .comp 146423, .node 55314324623126988288 [], .comp
    98849, .node 62377131515589222287 [.comp 22901, .node 68342407301738290265 [.comp 22901,
    .comp 165559, .node 64961733611810872746 []], .comp 165559], .comp 157559, .comp 21163,
    .comp 1329533, .node 96445092001616855574 [.comp 8088678277, .comp 22901, .node
    96997481037587437312 [], .comp 132523, .node 112414709921895296269 [.comp 22901, .node
    114223656204738038755 [], .comp 132523, .comp 165559, .comp 68713, .node
    110778658480426130311 [.node 112654076951129032823 [], .comp 132523, .comp 68713]], .comp
    165559, .comp 68713, .node 93692086463450537450 [.node 94109916740690722019 [], .comp
    132523, .comp 68713]], .comp 9397, .comp 110597, .node 52924389491285405011 []], .prune,
    .prune, .comp 570166963, .comp 22901, .comp 23663, .comp 530543131, .comp 4206611, .node
    35872821088851542219 [.comp 22901, .comp 165559, .comp 98849, .comp 110597], .comp 165559,
    .comp 146423, .comp 140663, .comp 107485517, .comp 98849, .node 36893488147419103231 [.comp
    22901, .node 37292596645864565117 [.comp 22901, .comp 165559], .comp 165559], .node
    77940296763930212264 [.node 731781632848542060052 [.comp 193707721, .comp 570166963, .comp
    22901, .comp 3811751191, .comp 530543131, .comp 119894771, .comp 132523, .node
    743345148394351587932 [.comp 119894771], .prune, .comp 165559, .comp 68713, .comp 146423,
    .node 989821502335626467803 [.comp 193707721, .comp 3811751191, .comp 119894771, .comp
    132523, .node 1034319381285651340780 [.comp 119894771], .comp 68713]], .comp 570166963,
    .comp 22901, .comp 4346243053, .comp 132523, .node 88687538062739175378 [.comp 22901, .comp
    132523, .comp 165559, .comp 68713, .node 85378012931870087417 [.comp 132523, .comp 68713]],
    .comp 165559, .comp 68713, .comp 146423, .node 74284499522487048267 [.comp 132523, .comp
    68713], .comp 140663], .comp 3264073, .comp 142873, .comp 21163, .node 44967264629932684751
    [.comp 570166963, .comp 22901, .node 48347465656217846831 [.comp 22901, .comp 165559],
    .comp 165559], .comp 9397, .comp 110597, .comp 5441, .comp 307577], .node
    4732140646674971929 [.node 5332363121648558020 [.comp 8088678277, .comp 84787, .comp
    4346243053, .node 5315954634662351981 [.comp 570166963, .comp 84787]], .comp 570166963,
    .comp 84787, .comp 530543131, .node 4648787353742132952 [.comp 570166963, .comp 84787]],
    .comp 144361937, .node 4611686018427387903 [.node 5036115788853352335 [.comp 570166963,
    .comp 530543131, .node 4983701990424654145 [.comp 570166963]], .comp 530543131, .node
    4611686018427387903 []], .node 5491494443979544575 [.comp 179951, .node 6303869697396587420
    [.comp 570166963, .comp 216911, .comp 530543131, .comp 21163, .node 6364731874850523967
    [.comp 570166963, .comp 216911]], .comp 570166963, .comp 216911, .comp 530543131, .comp
    140663, .node 5887442306315315923 [.node 6864138690552164327 [.comp 570166963, .comp
    216911, .comp 530543131], .comp 570166963, .comp 216911, .comp 530543131, .comp 140663],
    .comp 21163, .node 5493110315780052171 [.comp 570166963, .comp 216911], .comp 307577],
    .comp 42509, .comp 107485517, .node 4646389923734746654 [.node 5268551710734162908 [.comp
    570166963, .comp 530543131], .comp 570166963, .comp 530543131, .comp 140663, .node
    4958697932495054753 [.node 5648191324452205871 [.comp 570166963, .comp 84787, .comp
    530543131], .comp 570166963, .comp 84787, .comp 530543131], .node 4648774543899187673
    [.node 5315938931100642269 [.comp 570166963, .comp 530543131], .comp 570166963, .comp
    530543131], .comp 42509], .prune, .prune, .comp 3264073, .comp 142873, .node
    4611686018427387903 [], .comp 5441, .comp 307577, .comp 13099, .comp 37353083, .comp 30097]

theorem ok16 : chk 65537 [a11] 64 c16 a16.1 a16.2.1 a16.2.2.1 a16.2.2.2 = true := by
  decide +kernel

noncomputable def a17 : ℕ × ℕ × ℕ × List ℕ :=
  (102270576673961846436109818434476269866706351184693835805221218343727851311887595520021230347223963001621661476412379759325300062831568481750448732885203516657863039356285642392731648,
    101768226495870203042681299501685482921186439422677320731971996160325954688372966009784637625514514797579738850010976715125900339437027065114813754699786696060189363168192362310345919,
    85428958954239007, [16381, 116916223, 2147483647, 4295032831, 17180131327, 274881314803, 4259499997183, 70369549481983, 70369817919487, 85428958954239007])

noncomputable def c17 : Cert :=
  .node 3420001798500490315 [.comp 179951, .node 3769424986148957355 [.comp 530543131], .node
    5378889718299698130 [.comp 179951, .node 6114830179361618167 [.comp 570166963, .comp
    530543131, .node 6234347000955998573 [.comp 570166963]], .comp 570166963, .comp 530543131,
    .comp 4206611, .node 7413367052753393973 [.node 8669206475810537431 [.comp 570166963, .comp
    4346243053], .comp 570166963, .comp 530543131, .comp 4206611, .comp 140663, .node
    8187740493917200891 [.node 9223372036854775807 [.comp 570166963, .comp 84787, .comp
    4346243053], .comp 570166963, .comp 84787, .comp 530543131], .comp 144361937, .comp 42509],
    .node 5435392385321172717 [.comp 570166963], .comp 140663, .node 5775195302781736506 [.node
    6601185450128168332 [.comp 570166963, .comp 84787, .comp 530543131, .node
    6773045601490990607 [.comp 570166963]], .comp 570166963, .comp 84787, .comp 4346243053,
    .node 5867706160609779213 [.comp 570166963]], .comp 144361937, .node 7064748870509017325
    [.comp 179951, .node 8301084697078058152 [.comp 570166963, .comp 216911, .comp 4346243053,
    .node 8737958529861451261 [.comp 570166963]], .comp 570166963, .comp 216911, .comp
    530543131, .node 10625318005239724327 [.node 13188550472257484729 [.comp 570166963, .comp
    216911, .comp 530543131, .comp 146423], .comp 570166963, .comp 216911, .comp 4346243053,
    .comp 146423, .comp 140663], .node 7324462830663079731 [.comp 570166963], .comp 140663],
    .comp 42509], .node 11080117998094555803 [.comp 179951, .node 13662869034599874494 [.comp
    570166963, .comp 2157523, .comp 4346243053, .node 14888062289580282838 [.comp 570166963,
    .comp 2157523, .comp 146423, .node 14537742748963219921 [.comp 146423]], .comp 146423,
    .node 13234073124217621275 [.comp 146423]], .prune, .comp 570166963, .comp 2157523, .comp
    153589, .comp 530543131, .comp 4206611, .node 23573743634550363567 [.node
    35692978991061826285 [.comp 570166963, .comp 22901, .comp 2157523, .comp 530543131, .node
    36893488147419103231 [.comp 22901, .comp 165559, .comp 88873], .comp 165559, .comp 146423,
    .comp 88873, .node 36893488147419103231 [.comp 22901, .node 37742817491533230988 [.comp
    22901, .comp 165559], .comp 165559, .comp 146423]], .comp 570166963, .comp 22901, .comp
    2157523, .comp 4346243053, .comp 4206611, .node 24054045486325556843 [.comp 22901, .comp
    165559, .comp 88873], .comp 165559, .comp 146423, .comp 140663, .node 33712690471043661054
    [.node 54239852247222578570 [.comp 570166963, .comp 22901, .comp 84787, .comp 2157523,
    .comp 52257721, .comp 530543131, .node 58694693047849060625 [.comp 22901, .comp 52257721,
    .comp 165559], .comp 165559, .comp 146423], .comp 570166963, .comp 22901, .comp 84787,
    .comp 2157523, .comp 530543131, .node 35691291136941472245 [.comp 22901, .comp 165559],
    .comp 165559, .comp 146423], .comp 88873, .comp 144361937, .node 23990815895392364426
    [.comp 22901, .node 24551953040407673322 [.comp 22901, .comp 165559], .comp 165559, .comp
    146423], .comp 42509], .node 11922605898629733648 [.comp 570166963, .comp 2157523, .comp
    146423, .node 11385856479482267655 [.comp 146423]], .comp 146423, .comp 140663, .node
    12904209730112188230 [.node 16355323273857946894 [.comp 570166963, .comp 84787, .comp
    2157523, .comp 530543131, .node 18142560616791043730 [.comp 570166963, .comp 2157523, .node
    18159101212893820271 [], .comp 146423], .comp 146423], .comp 570166963, .comp 84787, .comp
    2157523, .comp 530543131, .node 14061409583565607662 [.comp 570166963, .comp 2157523, .comp
    146423], .comp 146423], .comp 144361937, .node 10520108134969601866 [.comp 146423], .node
    23096294199463545623 [.comp 179951, .node 35720935185379935243 [.comp 570166963, .comp
    22901, .comp 216911, .comp 2157523, .comp 530543131, .comp 165559, .node
    42334518006447264241 [.comp 570166963, .comp 22901, .comp 2157523, .comp 165559, .comp
    146423], .comp 146423], .comp 570166963, .comp 22901, .comp 216911, .comp 2157523, .comp
    530543131, .comp 165559, .prune, .node 27381557222062019802 [.comp 8088678277, .comp 22901,
    .comp 2157523, .comp 165559, .comp 146423], .comp 146423, .comp 140663], .comp 42509],
    .comp 153589, .comp 4346243053, .comp 14249, .comp 4206611, .node 4198360341052538631
    [.node 4611686018427387903 [.comp 4346243053], .comp 530543131, .comp 4206611, .comp
    140663, .node 4441481724151192517 [.node 4729932718212367667 [.comp 570166963, .comp 84787,
    .comp 530543131], .comp 530543131], .comp 144361937, .comp 42509], .comp 140663, .node
    10433387109643089968 [.comp 179951, .node 12911085280447439571 [.comp 570166963, .comp
    530543131, .node 14069573961656804617 [.comp 570166963, .comp 146423], .comp 146423],
    .prune, .prune, .comp 570166963, .comp 153589, .comp 530543131, .comp 4206611, .node
    22209882574470035499 [.node 33759658762733575787 [.comp 570166963, .comp 22901, .comp
    530543131, .node 35746327256802440848 [.comp 22901, .comp 165559], .comp 165559, .comp
    146423], .comp 8088678277, .comp 22901, .comp 530543131, .comp 4206611, .node
    22575826268608603761 [.comp 22901, .comp 165559], .comp 165559, .comp 146423, .comp
    140663], .node 11227112814184740439 [.comp 570166963, .comp 146423], .comp 146423, .comp
    7469009], .node 3533902048761573964 [.node 3936058518410686241 [.comp 530543131], .comp
    530543131], .comp 144361937, .node 3965503145162195253 [.comp 179951, .node
    4479027483135147685 [.comp 216911, .comp 530543131], .comp 530543131, .node
    4789097603632318965 [.node 5488335568291571141 [.comp 570166963, .comp 216911, .comp
    530543131], .comp 570166963, .comp 216911, .comp 530543131, .comp 140663], .comp 140663],
    .comp 42509, .node 9780962713363821582 [.comp 179951, .node 12151121049490475234 [.comp
    570166963, .comp 530543131, .comp 146423], .prune, .prune, .comp 570166963, .comp 153589,
    .comp 530543131, .comp 4206611, .comp 146423, .comp 140663]]

theorem ok17 : chk 65537 [] 64 c17 a17.1 a17.2.1 a17.2.2.1 a17.2.2.2 = true := by
  decide +kernel

noncomputable def a18 : ℕ × ℕ × ℕ × List ℕ :=
  (168306601818836321788797850004266193289267677183606304854141902590796400399622242654046637597098465664621543859979160722951551006394366796586223179317302423984212679877816581199110218504441179300034812449681380980966111886945062035063191115923456,
    167479884554229188478181094468387415439364041519428854132645620107749546708222213355581678264265761353070186026560034980176919776710846575646484938684488910882085417027375761747366710128782039452536610353878184843699753879007578683929755068932847,
    144119586155921407, [16381, 116916223, 2147483647, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 4503805788946447, 72059793061183231, 144119586155921407])

noncomputable def c18 : Cert :=
  .node 8298761893481134197 [.comp 179951, .node 9223372036854775807 [.comp 570166963, .comp
    2157523, .node 10118883450527452100 [.comp 570166963, .comp 2157523, .comp 146423]], .node
    31829444228790316088 [.comp 179951, .node 47680662365950958938 [.comp 570166963, .comp
    22901, .comp 2157523, .node 75328275855659824830 [.comp 570166963, .comp 22901, .comp
    2157523, .comp 16693, .comp 132523, .node 83311638813442667468 [.comp 22901, .comp 16693,
    .comp 132523, .comp 165559, .node 80479373519817827395 [.comp 16693, .comp 132523], .comp
    88873], .comp 165559, .comp 146423, .node 73786976294838206463 [], .comp 88873], .comp
    2099359, .node 50759462255180559337 [.comp 22901, .comp 2099359, .comp 165559, .comp
    88873], .comp 165559, .comp 146423, .comp 88873], .comp 570166963, .comp 22901, .comp
    2157523, .prune, .node 42394873261502620228 [.comp 570166963, .comp 22901, .comp 2157523,
    .node 44933563786382753085 [.comp 22901, .comp 165559, .comp 88873], .comp 165559, .comp
    146423, .comp 88873], .comp 2099359, .comp 4206611, .node 33274237784857777306 [.comp
    22901, .comp 2099359, .comp 165559, .comp 88873], .comp 165559, .comp 146423, .comp 140663,
    .node 45517277103129972753 [.node 85246415657893519183 [.comp 570166963, .comp 22901, .comp
    84787, .comp 680516063, .comp 2157523, .comp 16693, .node 268452699123062963101 [.comp
    193707721, .comp 570166963, .comp 22901, .comp 84787, .comp 680516063, .comp 2157523, .comp
    16693, .comp 132523, .node 383589383170716787113 [.comp 193707721, .comp 22901, .comp
    3811751191, .node 408506496582689061565 [.comp 193707721, .comp 3811751191], .comp
    680516063, .comp 16693, .comp 132523, .comp 165559, .node 423608616757221845921 [.comp
    193707721, .comp 3811751191, .node 455770905995458868602 [.comp 193707721, .comp
    3811751191], .comp 680516063, .comp 16693, .comp 132523]], .comp 165559, .comp 146423,
    .node 283124983635153817347 [.comp 193707721, .comp 680516063, .comp 16693, .comp 132523]],
    .comp 2099359, .comp 132523, .node 95615130192891552903 [.comp 22901, .comp 680516063,
    .comp 16693, .comp 2099359, .comp 132523, .comp 165559, .node 93226514554154004341 [.comp
    680516063, .comp 16693, .comp 132523]], .comp 165559, .comp 146423, .node
    82468274943225079990 [.comp 680516063, .comp 16693, .comp 132523]], .comp 570166963, .comp
    22901, .comp 84787, .comp 2157523, .node 73786976294838206463 [.comp 570166963, .comp
    22901, .comp 84787, .comp 108408117761, .comp 2157523, .node 79536707256526767033 [.comp
    22901, .comp 680516063, .comp 16693, .comp 132523, .comp 165559, .node 76467624340079569727
    [.comp 680516063, .comp 16693, .comp 132523]], .comp 165559, .comp 146423, .node
    72269478207167183491 []], .comp 2099359, .node 48456653826659212520 [.comp 22901, .comp
    2099359, .comp 165559], .comp 165559, .comp 146423], .comp 88873, .node
    43349476779071486935 [.node 81370535175278004456 [.comp 8088678277, .comp 22901, .comp
    2157523, .comp 16693, .node 256239956452716037095 [.comp 193707721, .comp 570166963, .comp
    22901, .comp 2157523, .comp 16693, .node 366132376215261413717 [.comp 193707721, .comp
    22901, .comp 3811751191, .node 389914059928565354317 [.comp 193707721, .comp 3811751191],
    .comp 16693, .comp 165559, .node 403409848554291021815 [.comp 193707721, .comp 3811751191,
    .node 434036355941881677357 [.comp 193707721, .comp 3811751191], .comp 16693]], .comp
    165559, .comp 146423, .node 269630811667391077540 [.comp 193707721, .comp 16693]], .comp
    2099359, .node 91267675245620944585 [.comp 22901, .comp 16693, .comp 2099359, .comp 165559,
    .node 88563822674391688685 [.comp 16693]], .comp 165559, .comp 146423, .node
    78343792154137968506 [.comp 16693]], .comp 570166963, .comp 22901, .comp 2157523, .node
    71822034226344040039 [.comp 570166963, .comp 22901, .comp 2157523, .node
    75748295594881645621 [.comp 22901, .comp 16693, .comp 165559, .node 73786976294838206463
    []], .comp 165559, .comp 146423, .node 68464959666527580749 []], .comp 2099359, .node
    46148841726903842817 [.comp 22901, .comp 2099359, .comp 165559], .comp 165559, .comp
    146423], .prune], .comp 8088678277, .comp 2157523, .node 12765324060031406695 [.node
    15923172849265105518 [.comp 570166963, .comp 2157523, .node 18446744073709551615 [.comp
    570166963, .comp 2157523, .node 18446744073709551615 [.comp 88873], .comp 146423, .comp
    88873], .comp 146423], .comp 570166963, .comp 2157523, .node 14667900962790573973 [.comp
    570166963, .comp 2157523, .comp 146423], .comp 4206611, .comp 146423, .comp 140663, .node
    15085613185521228096 [.node 18446744073709551615 [.comp 570166963, .comp 84787, .comp
    2157523, .node 22414674337943664711 [.comp 570166963, .comp 22901, .comp 84787, .comp
    2157523, .node 22736273581777086299 [.comp 22901, .comp 165559], .comp 165559, .comp
    146423], .node 18469362452575219522 [.comp 22901, .comp 165559], .comp 146423], .comp
    570166963, .comp 84787, .comp 2157523, .node 17816678732025279788 [.comp 570166963, .comp
    84787, .comp 2157523, .comp 146423], .comp 146423], .node 14247484049113421435 [.node
    18435960893769488516 [.comp 570166963, .comp 2157523, .node 21234871734576468401 [.comp
    570166963, .comp 22901, .comp 2157523, .node 21473057513526334897 [.comp 22901, .comp
    165559], .comp 165559, .comp 146423], .node 18446744073709551615 [], .comp 146423], .comp
    570166963, .comp 2157523, .node 16826808129449613383 [.comp 570166963, .comp 2157523, .comp
    146423], .comp 146423]], .node 9062998082517387744 [.comp 570166963, .comp 2157523], .comp
    4206611, .comp 140663, .node 9220753597829591901 [.node 10305376043985283269 [.comp
    570166963, .comp 84787, .comp 2157523, .node 11440287829650651097 [.comp 570166963, .comp
    84787, .comp 2157523, .comp 146423], .comp 146423], .comp 570166963, .comp 84787, .comp
    2157523, .node 9586513387307347309 [.comp 570166963, .comp 84787, .comp 2157523, .comp
    146423]], .node 8708474746244075083 [.node 9762970307458650703 [.comp 570166963, .comp
    2157523, .node 10838145821650534165 [.comp 570166963, .comp 2157523, .comp 146423], .comp
    146423], .comp 570166963, .comp 2157523, .node 9223372036854775807 [.comp 570166963, .comp
    2157523]], .node 12303857573040749817 [.comp 179951, .node 15452765266133938537 [.comp
    570166963, .comp 216911, .comp 2157523, .node 18331067313657064551 [.comp 570166963, .comp
    216911, .comp 2157523, .comp 146423], .comp 146423], .comp 570166963, .comp 216911, .comp
    2157523, .node 29901039946929331574 [.node 46187934442817789947 [.comp 570166963, .comp
    22901, .comp 216911, .comp 2157523, .node 75853675059950476453 [.comp 570166963, .comp
    22901, .comp 216911, .comp 2157523, .comp 16693, .comp 132523, .comp 165559, .comp 146423,
    .node 73786976294838206463 []], .comp 2099359, .comp 165559, .comp 146423], .comp
    570166963, .comp 22901, .comp 216911, .comp 2157523, .node 40689281154578620635 [.comp
    570166963, .comp 22901, .comp 216911, .comp 2157523, .comp 165559, .comp 146423], .comp
    2099359, .comp 165559, .comp 146423, .comp 140663], .node 14181084278459872323 [.comp
    570166963, .comp 216911, .comp 2157523, .comp 146423], .comp 146423, .comp 140663]]

theorem ok18 : chk 65537 [] 64 c18 a18.1 a18.2.1 a18.2.2.1 a18.2.2.2 = true := by
  decide +kernel

noncomputable def a19 : ℕ × ℕ × ℕ × List ℕ :=
  (2335652028252892453811664104164965670912632461602034594037947463320451724687518245267372351356489756516396270822107078233041037323269398574541736025118002976731560641254671724676712120026569832961320665955946496396248815457271808,
    2324179371595313701503835540463087344439098257629395910204859702320132368664704861044936379488774238728452215670228150618799737805214473413358470337149305083871550985323927914752894428840607295307782413762650099823655525201464337,
    144119586155921407, [16381, 116916223, 2147483647, 4295032831, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 4503805788946447, 144119586155921407])

noncomputable def c19 : Cert :=
  .node 2128374291679074679 [.comp 179951, .node 2655061547984051066 [.comp 179951, .node
    2826345429409604945 [.node 2831675276311253223 []], .node 3021246780520535980 [.node
    3245026714080240956 [.node 3279099117020742956 []], .node 3039003873064652867 [], .comp
    4206611, .comp 140663, .node 3074277536581177152 [.node 3320204204988140883 [.node
    3362639543516449619 []], .node 3096971753383299919 []], .node 2903481057997007073 [.node
    3135744587608186389 [.node 3164833074136284927 []], .node 2914793429894847621 []]], .comp
    4206611, .node 3021246780617552464 [.node 3245026714192161467 [.node 3279099117141375174
    []], .node 3504600095729042841 [.node 3809321346611008643 [.node 3894448278398060643 []],
    .node 3560376614878304861 [], .comp 4206611, .comp 140663, .node 3608888216423957277 [.node
    3952565013037377205 [.node 4059019312461987985 []], .node 3678153246135438219 []], .node
    3408389903759709879 [.node 3732972642558694938 [.node 3820247433472631535 []], .node
    3461786333189713795 []]], .node 3039003873168266460 [], .comp 4206611, .comp 7469009, .node
    3074277536687209987 [.node 3320204205111816423 [.node 3362639543650768926 []], .node
    3096971753497233645 []], .node 2903481058097148967 [.node 3135744587724990781 [.node
    3164833074262702767 []], .node 2914793430002079103 []]], .comp 140663, .node
    2677622042113788411 [.node 2862275964605885920 [.node 2870215225849581879 []]], .node
    2528862772191772019 [.node 2703257788190282195 []], .node 2875213350792387432 [.comp
    179951, .node 3089214391387623927 [.node 3113026805759775145 []], .node 3337624972850385249
    [.node 3629489153153550240 [.node 3700821579270236759 []], .node 3381566763421293807 [],
    .comp 140663], .node 2883993578587886986 [], .node 3337624972975362020 [.node
    3629489153301340302 [.node 3700821579432931722 []], .node 3977278268670419564 [.node
    4398797835602183283 [.node 4562256708729015629 [.comp 216911]], .node 4086629856696579163
    [], .comp 140663], .node 3381566763557129449 [], .comp 140663], .comp 140663]], .node
    2305843009213693951 [.node 2371600684995345977 [], .comp 4206611, .comp 140663, .node
    2305843009213693951 [.node 2375612144740139773 []], .node 2305455974677741664 []], .comp
    4206611, .node 2305843009213693951 [.node 2371600685058447139 [], .node 2515321466582187262
    [.node 2677590406889534102 [], .comp 4206611, .comp 140663, .node 2528865262072323604
    [.node 2703260633325699203 []], .node 2380106138604931530 [.node 2544242624260789608 []]],
    .comp 4206611, .comp 140663, .node 2305843009213693951 [.node 2375612144807178982 []],
    .node 2305455974677741664 []], .comp 140663, .node 2248254623019122346 [.comp 179951, .node
    2385043200936314771 [.node 2539560139500444716 [], .comp 1911841], .node
    2385043201003887321 [.node 2539560139577056366 [], .node 2715479275835959355 [.node
    2917591369744984832 [.node 2929907581999899711 []], .comp 140663], .comp 140663], .comp
    140663]]

theorem ok19 : chk 65537 [] 64 c19 a19.1 a19.2.1 a19.2.2.1 a19.2.2.2 = true := by
  decide +kernel

noncomputable def a20 : ℕ × ℕ × ℕ × List ℕ :=
  (1167826013854544693249186368283939976708156879022558940684570442745163680192732002768410341941920560521703384849342783977162939213794865251367810383203289961977382857414235022268378252137390183386968136382289498840938295257464832,
    1162089685527090881669681923604610553547292679034521640776733873672747216055749770699703394768568330178790359621505438892641589231443171339416816135598282800779752281177771971636588570175611362848607194676064522274473258223131921,
    72059793061183231, [16381, 116916223, 2147483647, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 4503805788946447, 72059793061183231])

noncomputable def c20 : Cert :=
  .node 3135664204983136535 [.comp 179951, .node 3408303978958277535 [.node 3461692155379733701
    []], .node 4611686018427387903 [.comp 179951, .node 5153518038659185386 [.comp 570166963,
    .node 5420052788794189163 [.comp 570166963]], .node 5928280038708873989 [.node
    6738894903734196133 [.comp 570166963, .node 7206379290701826576 [.comp 570166963]], .comp
    570166963, .node 6308278628357644858 [.comp 570166963], .comp 4206611, .comp 140663, .node
    6384306147406622521 [.node 7300467003168077421 [.comp 570166963, .comp 84787, .node
    7852301601080456572 [.comp 570166963, .comp 84787]], .comp 570166963, .comp 84787, .node
    6827199001880053701 [.comp 570166963, .comp 84787]], .node 6029615395308724471 [.node
    6916223103478818647 [.comp 570166963, .node 7439012395441029555 [.comp 570166963]], .comp
    570166963, .node 6447902075215229304 [.comp 570166963]]], .node 4805190103455318701 [.comp
    570166963], .comp 4206611, .comp 1911841, .node 4882332836608876740 [.node
    5475627824502738471 [.comp 570166963, .comp 84787, .node 5780309492891419948 [.comp
    570166963, .comp 84787]], .comp 570166963, .comp 84787, .node 5118999957068252000 [.comp
    570166963, .comp 84787]], .node 4611686018427387903 [.node 5187431939096988539 [.comp
    570166963, .node 5476077164320042680 [.comp 570166963]], .node 4817877511606824908 [.comp
    570166963]], .node 5651775472969730984 [.comp 179951, .node 6449153648783524436 [.comp
    570166963, .comp 216911, .node 6901408088976456798 [.comp 570166963, .comp 216911]], .comp
    8088678277, .comp 216911, .node 7941862422737952420 [.node 9223372036854775807 [.comp
    570166963, .comp 216911, .node 9733754158502944465 [.comp 570166963, .comp 216911, .comp
    146423]], .comp 570166963, .comp 216911, .node 8683857526728159164 [.comp 570166963, .comp
    216911], .comp 1911841], .node 6017690942686584789 [.comp 570166963, .comp 216911], .comp
    140663]], .hole, .comp 23663, .node 3732858725451709180 [.node 4125743422152765540 [.node
    4261361556393537903 []], .node 3820120671175909163 [], .comp 4206611, .comp 1911841, .node
    3883127481622900330 [.node 4339913737041152471 [.node 4516836680669945851 []], .node
    3995110969168566581 []], .node 3640426166428667998 [.node 4068661824220882986 [.node
    4215705833408417815 []], .node 3728763664859739825 []]], .node 3164746075875128373 [],
    .comp 14249, .comp 4206611, .comp 140663, .node 7840399067986232456 [.comp 179951, .node
    9223372036854775807 [.comp 570166963, .node 9590096606573942436 [.comp 570166963, .comp
    146423]], .node 30191702283325215152 [.comp 179951, .node 45586596755374529307 [.comp
    570166963, .comp 22901, .node 73786976294838206463 [.comp 570166963, .comp 22901, .node
    79748608571513244964 [.comp 22901, .comp 132523, .comp 165559, .node 76684141229841747963
    [.comp 132523]], .comp 165559, .comp 146423, .node 72462843673926363665 []], .comp 2099359,
    .node 48535223216727780435 [.comp 22901, .comp 2099359, .comp 165559], .comp 165559, .comp
    146423], .comp 570166963, .comp 22901, .prune, .node 40436582063245794163 [.comp 570166963,
    .comp 22901, .node 42861852848679115241 [.comp 22901, .comp 165559], .comp 165559, .comp
    146423], .comp 2099359, .comp 4206611, .node 31468790211600657974 [.comp 22901, .comp
    2099359, .comp 165559], .comp 165559, .comp 146423, .comp 140663], .prune, .comp 570166963,
    .comp 23663, .node 12062480584494045496 [.node 15094488241080696285 [.comp 570166963, .node
    17829059423489926235 [.comp 8088678277, .comp 146423], .comp 146423], .comp 570166963,
    .node 13861390504185008621 [.comp 570166963, .comp 146423], .comp 4206611, .comp 146423,
    .comp 140663], .node 8562694028203525769 [.comp 570166963], .comp 4206611, .comp 140663],
    .node 3207866590303955101 [.node 3513350282915670060 [.node 3581442361234380260 []], .node
    3245392163884696385 []], .node 3007370937733271102 [.node 3293761103306547811 [.node
    3342674254840770567 []], .node 3029028348762381851 []], .node 3535317108964342317 [.comp
    179951, .node 3909991938904148203 [.node 4025463437711844989 []], .node 4373481770743973770
    [.node 4646824381415472131 [.comp 8088678277, .comp 216911, .node 4859364823208665808
    [.comp 570166963, .comp 216911]], .node 4555654521758124195 [.comp 216911], .comp 140663],
    .node 3605803988214390729 [], .comp 140663]]

theorem ok20 : chk 65537 [a18] 64 c20 a20.1 a20.2.1 a20.2.2.1 a20.2.2.2 = true := by
  decide +kernel

noncomputable def a21 : ℕ × ℕ × ℕ × List ℕ :=
  (21037623013944620160819595515041525849844663244342507319081795121453740985894589236850678902507051637751040219867866317089761806618760532545410185853754391361011013158725328348661224406444443373104274572828091228877013670661527383151396171808768,
    20934286805121123651816810349340252360372209937262800787121890632319906984887895136038958006965115230254118778718586315026677997664653721448699753344303725922455239528943747835774851334076330773308035610719599280992738814062605928480593943245023,
    72059793061183231, [16381, 116916223, 2147483647, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 9007310923464703, 9007474134745087, 72059793061183231])

noncomputable def c21 : Cert :=
  .node 3137226489329233713 [.comp 179951, .node 3410149829110692703 [.node 3463715380647624210
    []], .node 4614269496242672145 [.comp 179951, .node 5157294679866824401 [.comp 570166963,
    .node 5424462613359988613 [.comp 570166963]], .comp 570166963, .node 5933556039290390347
    [.node 6745354024603252242 [.comp 570166963, .node 7213766138577901870 [.comp 570166963]],
    .comp 8088678277, .node 6314253023235517827 [.comp 570166963], .comp 4206611, .comp 140663,
    .node 6390425487008661943 [.node 7308048099573424655 [.comp 570166963, .comp 84787, .node
    7861072796157731847 [.comp 570166963, .comp 84787]], .comp 570166963, .comp 84787, .node
    6834197279212496261 [.comp 570166963, .comp 84787]], .node 6035394758026012165 [.node
    6923405176536108461 [.comp 570166963, .node 7447321925930278073 [.comp 570166963]], .comp
    570166963, .node 6454511542761982795 [.comp 570166963]]], .node 4808859860852492793 [.comp
    570166963], .comp 4206611, .comp 140663, .node 4885910784333330321 [.node
    5479891516875918296 [.comp 570166963, .comp 84787, .node 5785061083564691845 [.comp
    570166963, .comp 84787]], .comp 570166963, .comp 84787, .node 5123164891027407759 [.comp
    570166963, .comp 84787]], .node 4614467151283456207 [.node 5191471218900865005 [.comp
    8088678277, .node 5480578662205983054 [.comp 570166963]], .comp 570166963, .node
    4821797441635275117 [.comp 570166963]], .node 5656852908831808039 [.comp 179951, .node
    6455397992817280883 [.comp 570166963, .comp 216911, .node 6908559410114981213 [.comp
    570166963, .comp 216911]], .comp 570166963, .comp 216911, .node 7951891881233629327 [.node
    9223372036854775807 [.comp 570166963, .comp 216911, .node 9747985844034744342 [.comp
    8088678277, .comp 216911, .comp 146423]], .comp 570166963, .comp 216911, .node
    8695850017408061661 [.comp 570166963, .comp 216911], .comp 140663], .node
    6023447458013435051 [.comp 570166963, .comp 216911], .comp 140663]], .node
    8309104466579374394 [.comp 179951, .node 9232810687508848989 [.comp 570166963, .comp
    2157523, .node 10133453803257331489 [.comp 570166963, .comp 2157523, .comp 146423], .comp
    146423], .node 31974057044058157354 [.comp 179951, .node 47961298840296222859 [.comp
    570166963, .comp 22901, .comp 2157523, .node 76031122098069229810 [.comp 570166963, .comp
    22901, .comp 2157523, .comp 16693, .comp 132523, .node 84172207010127413842 [.comp 22901,
    .comp 16693, .comp 132523, .comp 88873], .comp 146423, .comp 88873], .comp 2099359, .node
    51077631843551756338 [.comp 22901, .comp 2099359, .comp 88873], .comp 146423, .comp 88873],
    .comp 570166963, .comp 22901, .comp 2157523, .prune, .node 42627208196637165841 [.comp
    570166963, .comp 22901, .comp 2157523, .node 45194642888317291524 [.comp 22901, .comp
    88873], .comp 146423, .comp 88873], .comp 2099359, .comp 4206611, .node
    33441135428951751913 [.comp 22901, .comp 2099359, .comp 88873], .comp 146423, .comp 140663,
    .node 45785203627518140028 [.node 86147634753959846932 [.comp 570166963, .comp 22901, .comp
    84787, .comp 680516063, .comp 2157523, .comp 16693, .node 277597934884115538661 [.comp
    193707721, .comp 570166963, .comp 22901, .comp 84787, .comp 680516063, .comp 2157523, .comp
    16693, .comp 132523, .node 402538313602136434023 [.comp 193707721, .comp 22901, .comp
    3811751191, .node 430066325275733657347 [.comp 193707721, .comp 3811751191], .comp
    680516063, .comp 16693, .comp 132523], .comp 146423], .comp 2099359, .comp 132523, .node
    96750376729267325447 [.comp 22901, .comp 680516063, .comp 16693, .comp 2099359, .comp
    132523], .comp 146423], .comp 8088678277, .comp 22901, .comp 84787, .comp 2157523, .node
    73786976294838206463 [.comp 570166963, .comp 22901, .comp 84787, .comp 680516063, .comp
    2157523, .node 80358407117086795649 [.comp 22901, .comp 680516063, .comp 16693, .comp
    132523], .comp 146423], .comp 2099359, .node 48760416997693811779 [.comp 22901, .comp
    2099359], .comp 146423], .comp 88873, .node 43604641226250208817 [.node
    82230767588849091651 [.comp 570166963, .comp 22901, .comp 2157523, .comp 16693, .node
    264968782697208271913 [.comp 193707721, .comp 570166963, .comp 22901, .comp 2157523, .comp
    16693, .node 384217852943944124449 [.comp 193707721, .comp 22901, .comp 3811751191, .node
    410491300722247421181 [.comp 193707721, .comp 3811751191], .comp 16693], .comp 146423],
    .comp 2099359, .node 92351288311105952265 [.comp 22901, .comp 16693, .comp 2099359], .comp
    146423], .comp 570166963, .comp 22901, .comp 2157523, .node 72525187735424734309 [.comp
    570166963, .comp 22901, .comp 2157523, .node 76530847172563298053 [.comp 22901, .comp
    16693], .comp 146423], .comp 2099359, .node 46438135553057057567 [.comp 22901, .comp
    2099359], .comp 146423], .prune], .comp 570166963, .comp 2157523, .node
    12789812272801805104 [.node 15959282471998930883 [.comp 570166963, .comp 2157523, .node
    18446744073709551615 [.comp 570166963, .comp 2157523, .node 18446744073709551615 [.comp
    88873], .comp 146423, .comp 88873], .comp 146423], .comp 570166963, .comp 2157523, .node
    14700241969026586530 [.comp 570166963, .comp 2157523, .comp 146423], .comp 4206611, .comp
    146423, .comp 140663, .node 15119824581522326277 [.node 18485013505988524267 [.comp
    570166963, .comp 22901, .comp 84787, .comp 2157523, .node 22486293674174059265 [.comp
    570166963, .comp 22901, .comp 84787, .comp 2157523, .node 22814074229458307968 [.comp
    22901], .comp 146423], .node 18520668627958101098 [.comp 22901], .comp 146423], .comp
    570166963, .comp 84787, .comp 2157523, .node 17864418103758352714 [.comp 570166963, .comp
    84787, .comp 2157523, .comp 146423], .comp 146423], .node 14279794632574913532 [.node
    18446744073709551615 [.comp 570166963, .comp 2157523, .node 21302721101439886099 [.comp
    570166963, .comp 22901, .comp 2157523, .node 21546535287671290151 [.comp 22901], .comp
    146423], .node 18446744073709551615 [], .comp 146423], .comp 570166963, .comp 2157523,
    .node 16871895018097054552 [.comp 570166963, .comp 2157523, .comp 146423], .comp 146423]],
    .node 9075334686228067881 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663,
    .node 9223372036854775807 [.node 10320488814624268682 [.comp 570166963, .comp 84787, .comp
    2157523, .node 11458915581810114545 [.comp 570166963, .comp 84787, .comp 2157523, .comp
    146423], .comp 146423], .comp 570166963, .comp 84787, .comp 2157523, .node
    9600317463680060773 [.comp 570166963, .comp 84787, .comp 2157523, .comp 146423]], .node
    8720535373748206208 [.node 9777287617682243020 [.comp 8088678277, .comp 2157523, .node
    10855793095416937189 [.comp 570166963, .comp 2157523, .comp 146423], .comp 146423], .comp
    570166963, .comp 2157523, .node 9223372036854775807 [.comp 570166963, .comp 2157523]],
    .node 12327946457812278268 [.comp 179951, .node 15488664174856117923 [.comp 570166963,
    .comp 216911, .comp 2157523, .node 18381606972262561466 [.comp 570166963, .comp 216911,
    .comp 2157523, .comp 146423], .comp 146423], .comp 8088678277, .comp 216911, .comp 2157523,
    .node 30043707257465707033 [.node 46477720137393831733 [.comp 570166963, .comp 22901, .comp
    216911, .comp 2157523, .node 76638416769830485165 [.comp 570166963, .comp 22901, .comp
    216911, .comp 2157523, .comp 16693, .comp 132523, .comp 146423], .comp 2099359, .comp
    146423], .comp 570166963, .comp 22901, .comp 216911, .comp 2157523, .node
    40925904880104136007 [.comp 570166963, .comp 22901, .comp 216911, .comp 2157523, .comp
    146423], .comp 2099359, .comp 146423, .comp 140663], .node 14213094061293445141 [.comp
    570166963, .comp 216911, .comp 2157523, .comp 146423], .comp 146423, .comp 1911841]], .comp
    23663, .node 3735072968571954535 [.node 4128448462472838801 [.node 4264427913698350387 []],
    .node 3822584711430156489 [], .comp 4206611, .comp 140663, .node 3885673500106651899 [.node
    4343094226403066053 [.node 4520511739629485979 []], .node 3997985800809038938 []], .node
    3642813051086590591 [.node 4071643522287972173 [.node 4219135874759631021 []], .node
    3731446831594377943 []]], .node 3166436996881730101 [], .comp 14249, .comp 4206611, .comp
    140663, .node 7850173737810681493 [.comp 179951, .node 9223372036854775807 [.comp
    570166963, .node 9603911011605934363 [.comp 570166963, .comp 146423]], .node
    30329045564831402255 [.comp 179951, .node 45855342377286149915 [.comp 570166963, .comp
    22901, .node 73786976294838206463 [.comp 570166963, .comp 22901, .node 80574715339889718750
    [.comp 22901, .comp 132523], .comp 146423], .comp 2099359, .node 48839975349416792875
    [.comp 22901, .comp 2099359], .comp 146423], .comp 570166963, .comp 22901, .prune, .node
    40658518996086028862 [.comp 570166963, .comp 22901, .node 43111292545551659455 [.comp
    22901], .comp 146423], .comp 2099359, .comp 4206611, .node 31626849725416237455 [.comp
    22901, .comp 2099359], .comp 146423, .comp 140663], .prune, .comp 570166963, .comp 23663,
    .node 12085632699873072403 [.node 15128739948608091748 [.comp 570166963, .node
    17876865254830654495 [.comp 570166963, .node 17877510071484765687 [], .comp 146423], .comp
    146423], .comp 570166963, .node 13891971762419974556 [.comp 570166963, .comp 146423], .comp
    4206611, .comp 146423, .comp 7469009], .node 8574353972979844237 [.comp 570166963], .comp
    4206611, .comp 140663], .node 3209603916379056926 [.node 3515434361270052872 [.node
    3583752501218711702 []], .node 3247289002781688413 []], .node 3008999676604945958 [.node
    3295714921083003191 [.node 3344830378676115775 []], .node 3030798726661105195 []], .node
    3537427337546051217 [.comp 179951, .node 3912573318953853088 [.node 4028382133755385865
    []], .node 4376711669102909901 [.node 4650256148421841770 [.comp 570166963, .comp 216911,
    .node 4863352581804029242 [.comp 570166963, .comp 216911]], .node 4559393045441277415
    [.comp 216911], .comp 140663], .node 3608145673353290289 [], .comp 140663]]

theorem ok21 : chk 65537 [] 64 c21 a21.1 a21.2.1 a21.2.2.1 a21.2.2.2 = true := by
  decide +kernel

noncomputable def a22 : ℕ × ℕ × ℕ × List ℕ :=
  (42075246037685497459467165021101699405593917675193997691076839240180068883688265182170147731640244542596414153689613337294394083520900282696042226900079805867132132397108241116250644125052368742392826216717423234019512064402236123397069410926592,
    41868573619990385794173586770859121198608517943928107146059664784852444299941284512047595778932058924307619719787077731044078903130043495794240997377329919446076385217108773499694104154967326020792160433756938664595725567635451549918770299851231,
    144119586155921407, [16381, 116916223, 2147483647, 4295032831, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 9007310923464703, 9007474134745087, 144119586155921407])

noncomputable def c22 : Cert :=
  .node 2129053957997397483 [.comp 179951, .node 2656063606409861152 [.comp 179951, .node
    2827480975877356720 [.node 2832878461472537948 []], .node 3022544374632257309 [.node
    3246523696959943391 [.node 3280712672179464423 []], .node 3040389740173562670 [], .comp
    4206611, .comp 140663, .node 3075695769373177501 [.node 3321858477285658586 [.node
    3364436250595906793 []], .node 3098495710699021681 []], .node 2904820497049425235 [.node
    3137306952073456967 [.node 3166524088135188442 []], .node 2916227739202941305 []]], .comp
    4206611, .node 3022544374729357147 [.node 3246523697071967187 [.node 3280712672300215391
    []], .node 3506346212340651338 [.node 3811384399407544847 [.node 3896724458978128395 []],
    .node 3562278940858410276 [], .comp 4206611, .comp 140663, .node 3610842749757687041 [.node
    3954909655710328535 [.node 4061637537316754172 []], .node 3680303046144166249 []], .node
    3410235847007845512 [.node 3735187020866930969 [.node 3822711637309839871 []], .node
    3463809668577854006 []]], .node 3040389740277270785 [], .comp 4206611, .comp 1911841, .node
    3075695769479308188 [.node 3321858477409457399 [.node 3364436250730369676 []], .node
    3098495710813067563 []], .node 2904820497149659546 [.node 3137306952190377782 [.node
    3166524088261741412 []], .node 2916227739310278347 []]], .comp 140663, .node
    2678697848403590725 [.node 2863505300524051327 [.node 2871524141303367151 []]], .node
    2529878809464382071 [.node 2704418825224152317 []], .node 2876453827343922723 [.comp
    179951, .node 3090646442277494204 [.node 3114566608694629101 []], .node 3339296654651157221
    [.node 3631466070760965669 [.node 3702997967061008711 []], .node 3383383759064895830 [],
    .comp 140663], .node 2885315093889857253 [], .node 3339296654776259214 [.node
    3631466070908916773 [.node 3702997967223895086 []], .node 3979652331378556207 [.node
    4401701963319972635 [.node 4565564658265689405 [.comp 216911]], .node 4089283834087219916
    [], .comp 140663], .node 3383383759200877487 [], .comp 140663], .comp 140663]], .node
    2305843009213693951 [.node 2372444600027370723 [], .comp 4206611, .comp 140663, .node
    2305843009213693951 [.node 2376508746554493918 []], .node 2305455974677741664 []], .comp
    4206611, .node 2305843009213693951 [.node 2372444600090516802 [], .node 2516270785090903037
    [.node 2678666187753784640 [], .comp 4206611, .comp 140663, .node 2529881301346086845
    [.node 2704421672804041115 []], .node 2381062408979210221 [.node 2545335364998619917 []]],
    .comp 4206611, .comp 140663, .node 2305843009213693951 [.node 2376508746621583741 []],
    .node 2305455974677741664 []], .comp 140663, .node 2249057651119219548 [.comp 179951, .node
    2385946937160440331 [.node 2540584792593848778 [], .comp 140663], .node 2385946937228064099
    [.node 2540584792670522263 [], .node 2716650837023596063 [.node 2918943862252178309 [.node
    2931356808291634173 []], .comp 1911841], .comp 140663], .comp 140663]]

theorem ok22 : chk 65537 [] 64 c22 a22.1 a22.2.1 a22.2.2.1 a22.2.2.2 = true := by
  decide +kernel

noncomputable def a23 : ℕ × ℕ × ℕ × List ℕ :=
  (291946758660302755713692971918075356838890360029009406103392302246103784541222596784132355193152273297010440640725565516764957724418251307246140036625008406500621321821553190855078822249987276720272302533584461445657050033946624,
    290512724444637476597819381848609737533544029704589994715015337684668958329977288444425358581257759842845968038115482168149465090669690881291042724139941405334482825948437748499205243047666721322825595530263808792124072709926433,
    9007474134745087, [16381, 116916223, 2147483647, 4295032831, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 9007310923464703, 9007474134745087])

noncomputable def c23 : Cert :=
  .node 1425719945712546255 [.comp 179951, .node 1766593131711371863 [.comp 179951, .node
    1930966893261122115 [.comp 4206611], .comp 4206611, .node 1930966893302953658 [.node
    2129067289290430618 [.comp 4206611, .comp 140663], .comp 4206611], .node
    1829261984568068510 [.comp 179951, .node 2017560639496683090 [.comp 140663], .node
    2017560639545036934 [.node 2249073402695488698 [.comp 1911841], .comp 140663]]], .hole,
    .prune, .node 1537563788314087206 [.comp 4206611], .comp 10103, .comp 14249, .comp 4206611,
    .node 1537563788342170245 [.node 1668449068871585613 [.comp 4206611], .comp 4206611],
    .hole, .node 2010949498028514735 [.comp 179951, .node 2516531557859660878 [.comp 179951,
    .node 2678961708233920629 [], .node 2863800796371730334 [.node 3076043640922853884 [.node
    3098869529223213923 []], .node 2871838776060249619 [], .comp 4206611, .comp 140663], .comp
    4206611, .node 2863800796463741353 [.node 3076043641029008580 [.node 3098869529337287325
    []], .node 3322256149237484937 [.node 3611322215805398414 [.node 3680830441159507413 []],
    .node 3364868181883319367 [], .comp 4206611, .comp 140663], .node 2871838776158220704 [],
    .comp 4206611, .comp 140663], .comp 140663], .node 3322223688513379991 [.comp 179951, .node
    3611283860620078305 [.node 3680788251458394339 []], .node 4871543503574153626 [.comp
    179951, .node 5429823759052993664 [.comp 570166963, .comp 2157523, .node
    5713534311649155894 [.comp 570166963, .comp 2157523, .node 5786285416700994985 [.comp
    570166963, .comp 2157523]], .node 5480990074340377242 [.comp 570166963, .comp 2157523]],
    .comp 8088678277, .comp 2157523, .node 6264728843329825773 [.node 7102241706766341967
    [.comp 570166963, .comp 2157523, .node 7595575723662812027 [.comp 570166963, .comp 2157523,
    .node 7863333690810284816 [.comp 8088678277, .comp 2157523]], .node 7310002037207828096
    [.comp 570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node
    6666778420965483569 [.comp 570166963, .comp 2157523, .node 6836000971821114516 [.comp
    570166963, .comp 2157523]], .comp 4206611, .node 6392002515759846517 [.comp 570166963,
    .comp 2157523], .comp 140663], .node 5092801854458069029 [.comp 570166963, .comp 2157523,
    .node 5124238050129325821 [.comp 570166963, .comp 2157523]], .comp 4206611, .node
    6264728843746961787 [.node 7102241707275658334 [.comp 570166963, .comp 2157523, .node
    7595575724245341805 [.comp 570166963, .comp 2157523]], .comp 8088678277, .comp 2157523,
    .node 8773938066147830305 [.node 9722500331339338759 [.comp 570166963, .comp 2157523, .node
    10671313639093708904 [.comp 570166963, .comp 2157523, .comp 146423], .comp 146423], .comp
    570166963, .comp 2157523, .node 9223372036854775807 [.comp 570166963, .comp 2157523], .comp
    4206611, .comp 140663], .node 6666778421437878439 [.comp 570166963, .comp 2157523], .comp
    4206611, .comp 140663], .node 4886832603839784079 [.comp 570166963, .comp 2157523], .comp
    140663], .node 3955427338771388723 [.node 4372085419166728436 [.node 4531850003444687473
    []], .node 4062215662251301229 [], .comp 4206611, .comp 140663], .node 3364832924395622939
    [], .comp 4206611, .node 3955427338946914558 [.node 4372085419381181129 [.node
    4531850003688653225 []], .node 4615146477309211255 [.node 5158332571383152595 [.comp
    570166963, .comp 2157523, .node 5425674640205793553 [.comp 570166963, .comp 2157523]],
    .comp 570166963, .comp 2157523, .node 4809868418374105322 [.comp 570166963, .comp 2157523],
    .comp 4206611, .comp 140663], .node 4062215662447322753 [], .comp 4206611, .comp 140663],
    .comp 140663], .node 2240861056448388174 [.comp 4206611, .comp 140663], .comp 4206611,
    .node 2240861056508037792 [.node 2376724249156781837 [.node 2530130502296968956 [], .comp
    4206611, .comp 140663], .comp 4206611, .comp 140663], .comp 140663], .comp 39799, .node
    1450844168067016434 [.comp 179951, .node 1574692505106673337 [], .node 1574692505137970017
    [.node 1721658338454416845 []]], .node 1892646496992273855 [.comp 179951, .node
    2376706655597411121 [.comp 179951, .node 2530110564289530519 [], .node 2704677967998324503
    [.node 2905126041110956347 [.node 2916554936799035385 []], .comp 4206611, .comp 140663],
    .comp 4206611, .comp 140663], .node 3137625043569303680 [.comp 179951, .node
    3410620749406610063 [.node 3464231581326190812 []], .node 4615083824459311748 [.comp
    179951, .node 5158258422077848346 [.comp 8088678277, .comp 2157523, .node
    5425588048496933912 [.comp 570166963, .comp 2157523]], .comp 8088678277, .comp 2157523,
    .node 5934902660910474062 [.node 6747002761945090427 [.comp 570166963, .comp 2157523, .node
    7215651842338755672 [.comp 570166963, .comp 2157523]], .comp 570166963, .comp 2157523,
    .node 6315778008936586729 [.comp 8088678277, .comp 2157523], .comp 4206611, .comp 140663],
    .node 4809796364188023272 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663],
    .node 3735637911247671983 [.node 4129138681384375847 [.node 4265210389097401904 []], .node
    3823213428306131347 [], .comp 4206611, .comp 1911841], .node 3166868387128923811 [], .comp
    4206611, .comp 140663], .node 2109030980601797909 [.comp 4206611, .comp 140663], .comp
    4206611]]

theorem ok23 : chk 65537 [a22, a21] 64 c23 a23.1 a23.2.1 a23.2.2.1 a23.2.2.2 = true := by
  decide +kernel

noncomputable def a24 : ℕ × ℕ × ℕ × List ℕ :=
  (2335616388487482952152799887362957438836261502204681507606661527260987188749606119839098350337505214197483673477540386901413831132908560332561637828918757034289822683751678366186213152225833395031672143654070040070352724262125568,
    2324143906891423190624194299453941871654204754317479830837436327343528832946749812924238191913426185585457637331700315400931975838289604743981178026313025462861283069463413419210393443553992440414196540202993848020240985159104593,
    144119586122366431, [16381, 116916223, 2147483647, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 144119586122366431])

noncomputable def c24 : Cert :=
  .node 1892267290709452129 [.comp 179951, .node 2376143870079912692 [.comp 179951, .node
    2529472794254278683 [], .node 2703949167461002814 [.node 2904285229223072610 [.node
    2915654548661166991 []], .comp 4206611, .comp 140663, .node 2733482011693500185 [.node
    2952215107892729872 [.node 2968029418957339776 []]], .node 2562636488309014291 [.node
    2767698283701659787 [.node 2770157163216453621 []]]], .comp 4206611, .comp 140663, .node
    2380708411393717003 [.node 2544930840981578314 []], .node 2305843009213693951 [.node
    2385870151730234001 []], .node 2556436951887208257 [.comp 179951, .node 2746766920869075129
    [.node 2747640694611366984 []], .node 2967709942133197299 [.node 3227314961282440501 [.node
    3266635472624760067 []], .node 2984741136269113509 [], .comp 140663], .comp 1911841]],
    .node 3136644287711232377 [.comp 179951, .node 3409461935031633505 [.node
    3462961363803904435 []], .node 4613080083380062781 [.comp 179951, .node 5155887067971687890
    [.comp 570166963, .comp 2157523, .comp 142343273, .node 5422818921123778991 [.comp
    570166963, .comp 2157523, .comp 142343273]], .comp 570166963, .comp 2157523, .comp
    142343273, .node 5931589399555500150 [.node 6742946271050565399 [.comp 570166963, .comp
    2157523, .comp 142343273, .node 7211012443242758244 [.comp 570166963, .comp 2157523, .comp
    142343273]], .comp 8088678277, .comp 2157523, .comp 142343273, .node 6312025975945401541
    [.comp 570166963, .comp 2157523, .comp 142343273], .comp 4206611, .comp 140663, .node
    6388144393019190657 [.node 7305221967860098761 [.comp 570166963, .comp 84787, .comp
    2157523, .comp 142343273, .node 7857802850530179009 [.comp 570166963, .comp 84787, .comp
    2157523, .comp 142343273]], .comp 570166963, .comp 84787, .comp 2157523, .comp 142343273,
    .node 6831588436556696615 [.comp 570166963, .comp 84787, .comp 2157523, .comp 142343273]],
    .node 6033240396541697273 [.node 6920727795411723394 [.comp 570166963, .comp 2157523, .comp
    142343273, .node 7444224091185421282 [.comp 570166963, .comp 2157523, .comp 142343273]],
    .comp 570166963, .comp 2157523, .comp 142343273, .node 6452047641999684664 [.comp
    570166963, .comp 2157523, .comp 142343273]]], .node 4807492059712797907 [.comp 570166963,
    .comp 2157523, .comp 142343273], .comp 4206611, .comp 140663, .node 4884577228529334881
    [.node 5478302327907285404 [.comp 570166963, .comp 84787, .comp 2157523, .comp 142343273,
    .node 5783289994083118035 [.comp 570166963, .comp 84787, .comp 2157523, .comp 142343273]],
    .comp 570166963, .comp 84787, .comp 2157523, .comp 142343273, .node 5121612477875224279
    [.comp 8088678277, .comp 84787, .comp 2157523, .comp 142343273]], .node 4613207684175388034
    [.node 5189965674330405169 [.comp 570166963, .comp 2157523, .comp 142343273, .node
    5478900791341006547 [.comp 570166963, .comp 2157523, .comp 142343273]], .comp 570166963,
    .comp 2157523, .comp 142343273, .node 4820336349817640677 [.comp 570166963, .comp 2157523,
    .comp 142343273]], .node 5654960274520102329 [.comp 179951, .node 6453070286961371337
    [.comp 8088678277, .comp 216911, .comp 2157523, .comp 142343273, .node 6905893496615518856
    [.comp 570166963, .comp 216911, .comp 2157523, .comp 142343273]], .comp 570166963, .comp
    216911, .comp 2157523, .comp 142343273, .node 7948152507073070117 [.node
    9223372036854775807 [.comp 570166963, .comp 216911, .comp 2157523, .comp 142343273, .node
    9742679053244531091 [.comp 570166963, .comp 216911, .comp 2157523, .comp 142343273, .comp
    146423]], .comp 570166963, .comp 216911, .comp 2157523, .comp 142343273, .node
    8691378417233860345 [.comp 570166963, .comp 216911, .comp 2157523, .comp 142343273], .comp
    140663], .node 6021301615856491613 [.comp 570166963, .comp 216911, .comp 2157523, .comp
    142343273], .comp 140663]], .node 3734247758568152816 [.node 4127440301381466508 [.node
    4263285044964961399 []], .node 3821666376522187751 [], .comp 4206611, .comp 140663, .node
    3884724606009016800 [.node 4341908809397909977 [.node 4519141919611638997 []], .node
    3996914316014403795 []], .node 3641923465729454912 [.node 4070532197838226201 [.node
    4217857381175750245 []], .node 3730446782647207050 []]], .node 3165806843214484637 [],
    .comp 4206611, .comp 140663, .node 3208956466029222445 [.node 3514657661410837085 [.node
    3582891524128244215 []], .node 3246582087684361031 []], .node 3008392693513577991 [.node
    3294986767082509813 [.node 3344026802599407442 []], .node 3030138941127441905 []], .node
    3536640890120859981 [.comp 179951, .node 3911611242960133301 [.node 4027294296432442650
    []], .node 4375507832328795537 [.node 4648977071849345257 [.comp 570166963, .comp 216911,
    .comp 2157523, .comp 142343273, .node 4861866201430370725 [.comp 570166963, .comp 216911,
    .comp 2157523, .comp 142343273]], .node 4557999563840972555 [.comp 216911], .comp 140663],
    .node 3607272937146594707 [], .comp 140663]], .node 2108560119858048381 [.comp 4206611,
    .comp 140663], .comp 4206611, .node 1984198606976184951 [.comp 179951, .node
    2241355560169236255 [.comp 140663]]]

theorem ok24 : chk 65537 [] 64 c24 a24.1 a24.2.1 a24.2.2.1 a24.2.2.2 = true := by
  decide +kernel

noncomputable def a25 : ℕ × ℕ × ℕ × List ℕ :=
  (16206347038257353896853045485527220774289377823691393370530565162083245906491504425477468699485521451724714852115836011995122628480801972392247862275579864666923648572918363855764130203506952453604675922402738176,
    16126741920288401404140767846423616535814695230506023925076853398305534985842759985201512873016823494337936564447253879937163679884584464851685481299762119203842651849964805142412975780784859710260918480859050991,
    4503805788946447, [16381, 116916223, 2147483647, 4295032831, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 4503805788946447])

noncomputable def c25 : Cert :=
  .node 1425397204231566471 [.comp 6361, .comp 179951, .node 1766125160549533419 [.comp 179951,
    .node 1930407799086688425 [.comp 4206611], .comp 4206611, .node 1930407799128495747 [.node
    2128387614461836943 [.comp 4206611, .comp 140663], .comp 4206611], .node
    1828730720639860205 [.comp 179951, .node 2016914392227100628 [.comp 140663], .node
    2016914392275423500 [.node 2248270363349130681 [.comp 1911841], .comp 140663]]], .prune,
    .hole, .node 1537188430977356751 [.comp 4206611], .comp 10103, .comp 14249, .comp 4206611,
    .prune, .prune, .node 1537188431005426080 [.node 1668007096107609565 [.comp 4206611], .comp
    4206611], .hole, .node 2010307478391361249 [.comp 179951, .node 2515582042613346435 [.comp
    179951, .node 2677885690035908524 [], .node 2862571206775382673 [.node 3074625087372882819
    [.node 3097345204259599169 []], .node 2870529573818712947 [], .comp 4206611, .comp 140663],
    .comp 4206611, .node 2862571206867314697 [.node 3074625087478939629 [.node
    3097345204373560374 []], .node 3320601480936807725 [.node 3609367163511993022 [.node
    3678680025145090881 []], .node 3363071013569653137 [], .comp 4206611, .comp 140663], .node
    2870529573916594727 [], .comp 4206611, .comp 140663], .comp 1911841], .node
    3320569052538984032 [.comp 179951, .node 3609328849843709151 [.node 3678637884725458828
    []], .node 4868173637624453573 [.comp 179951, .node 5425846747599400733 [.comp 8088678277,
    .comp 2157523, .node 5709131010038685859 [.comp 570166963, .comp 2157523, .node
    5781531815416153291 [.comp 570166963, .comp 2157523]], .node 5476724672970716027 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node 6259157010165694348
    [.node 7095439053935253620 [.comp 570166963, .comp 2157523, .node 7587795718000034189
    [.comp 570166963, .comp 2157523, .node 7854557452520565230 [.comp 570166963, .comp
    2157523]], .node 7302416888480354467 [.comp 570166963, .comp 2157523]], .comp 570166963,
    .comp 2157523, .node 6660468835875487806 [.comp 570166963, .comp 2157523, .node
    6828999001899774951 [.comp 570166963, .comp 2157523]], .comp 4206611, .node
    6385880156971529054 [.comp 570166963, .comp 2157523], .comp 140663], .node
    5088914599573452811 [.comp 570166963, .comp 2157523, .node 5120071371823684075 [.comp
    570166963, .comp 2157523]], .comp 4206611, .node 6259157010582088692 [.node
    7095439054443594789 [.comp 8088678277, .comp 2157523, .node 7587795718581371230 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node 8763012901380507820
    [.node 9709756796694216581 [.comp 570166963, .comp 2157523, .node 10655963433692968969
    [.comp 570166963, .comp 2157523, .comp 146423], .comp 146423], .comp 570166963, .comp
    2157523, .node 9223372036854775807 [.comp 570166963, .comp 2157523], .comp 4206611, .comp
    140663], .node 6660468836346988929 [.comp 570166963, .comp 2157523], .comp 4206611, .comp
    140663], .node 4883253306387433671 [.comp 8088678277, .comp 2157523], .comp 140663], .node
    3953082082430133477 [.node 4369220227695580533 [.node 4528590711539798815 []], .node
    4059596692238565946 [], .comp 4206611, .comp 140663], .node 3363035793733587314 [], .comp
    4206611, .node 3953082082605451228 [.node 4369220227909752240 [.node 4528590711783413774
    []], .node 4611953972724954404 [.node 5154554410501825182 [.comp 570166963, .comp 2157523,
    .node 5421262845583328958 [.comp 570166963, .comp 2157523]], .comp 570166963, .comp
    2157523, .node 4806197122093770637 [.comp 570166963, .comp 2157523], .comp 4206611, .comp
    1911841], .node 4059596692434334796 [], .comp 4206611, .comp 140663], .comp 140663], .node
    2240063869848383187 [.comp 4206611, .comp 140663], .comp 4206611, .node 2240063869907990372
    [.node 2375827484757434235 [.node 2529114262887674226 [], .comp 4206611, .comp 140663],
    .comp 4206611, .comp 140663], .comp 140663], .comp 39799, .node 1450489069575805270 [.comp
    179951, .node 1574274203302591351 [], .node 1574274203333871406 [.node 1721158325345493185
    []]], .node 1892042250784019137 [.comp 179951, .node 2375809904471999597 [.comp 179951,
    .node 2529094340893354473 [], .node 2703516708495823761 [.node 2903786320330426907 [.node
    2915120305696149851 []], .comp 4206611, .comp 7469009], .comp 4206611, .comp 140663], .node
    3136062362350664142 [.comp 179951, .node 3408774389556355474 [.node 3462207753143309227
    []], .node 4611891406524080859 [.comp 179951, .node 5154480369775560635 [.comp 570166963,
    .comp 2157523, .node 5421176394637231113 [.comp 570166963, .comp 2157523]], .comp 2157523,
    .node 5929624266343808763 [.node 6740540484653410372 [.comp 570166963, .comp 2157523, .node
    7208261134040367063 [.comp 570166963, .comp 2157523]], .comp 570166963, .comp 2157523,
    .node 6309800729266289592 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663],
    .node 4806125177860521935 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663],
    .node 3733422998451548143 [.node 4126432736795204173 [.node 4262142906808707380 []], .node
    3820748577704047811 [], .comp 4206611, .comp 140663], .node 3165177005477312769 [], .comp
    4206611, .comp 140663], .node 2108280697802293914 [.comp 4206611, .comp 140663], .comp
    4206611]]

theorem ok25 : chk 65537 [a19, a20] 64 c25 a25.1 a25.2.1 a25.2.2.1 a25.2.2.2 = true := by
  decide +kernel

noncomputable def a26 : ℕ × ℕ × ℕ × List ℕ :=
  (16206099749026481031026094746626686297847191040042478742717830698450384553562099692624646593994035586734761432410589217527455772502718231605246892161035366570197859510535152132929109129845187050939015963160346624,
    16126495845735231639128129557737924017962461805088959163224925979422034910686573566386170613727747731848976736007248877426665245755230759469262494333281805494083670306381556414114358203427398141465753738813796303,
    4503737066323951, [16381, 116916223, 2147483647, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 4503737066323951])

noncomputable def c26 : Cert :=
  .node 1341740887828359279 [.comp 6361, .comp 179951, .node 1668284387285049691 [.comp 179951,
    .node 1823494203475434247 [.comp 4206611], .comp 4206611, .node 1721472027718090985 [.comp
    179951, .node 1898653963042423024 []]], .prune, .node 2010533996186724962 [.comp 179951,
    .node 2515917038624088757 [.comp 179951, .node 2678265311241457876 [], .node
    2863005000473227157 [.node 3075125536400070137 [.node 3097882957496492899 []], .node
    2870991446569738939 [], .comp 4206611, .comp 140663, .node 2904324637023548923 [.node
    3136728551668520901 [.node 3165898046381824114 []], .node 2915696747949666245 []], .node
    2733478920485730583 [.node 2952211502175100529 [.node 2968025531543250453 []]]], .comp
    4206611, .comp 7469009, .node 2529502686801804219 [.node 2703989018195517331 []], .node
    2380706066580616070 [.node 2544928161518609855 []], .node 2716214261029600636 [.comp
    179951, .node 2918439853018692052 [.node 2930816740485142530 []], .node 3153191813044097227
    [.node 3429022145803900865 [.node 3484411170186801570 []], .node 3183723878175335188 [],
    .comp 140663], .comp 140663]], .node 2240345127110690971 [.comp 4206611, .comp 140663],
    .comp 4206611, .comp 140663, .node 2116478513881784741 [.comp 179951, .node
    2305843009213693951 [.node 2390779263891956165 [], .comp 7469009], .comp 140663]], .prune,
    .comp 358703, .hole, .node 1446987228112306537 [.comp 4206611], .comp 10103, .comp 14249,
    .comp 4206611, .prune, .node 1892433195027282831 [.comp 179951, .node 2376390086025332426
    [.comp 179951, .node 2529751813165242410 [], .node 2704268008315266661 [.node
    2904653069469341165 [.node 2916048448181052984 []], .comp 4206611, .comp 7469009], .comp
    4206611, .comp 140663], .node 3137073345365027255 [.comp 179951, .node 3409968881349044303
    [.node 3463517037224665583 []], .node 4613956613062414084 [.comp 179951, .node
    5156924393800173545 [.comp 8088678277, .comp 2157523, .node 5424030214464984071 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node 5933038673173540505
    [.node 6744720602270571027 [.comp 570166963, .comp 2157523, .node 7213041694009329376
    [.comp 570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node
    6313667142230360245 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663], .node
    4808500044344623995 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663], .node
    3734855897335804309 [.node 4128183261462171139 [.node 4264127272001737803 []], .node
    3822343140279442661 [], .comp 4206611, .comp 1911841], .node 3166271237833433730 [], .comp
    4206611, .comp 140663], .node 2952539619607185531 [.comp 179951, .node 3209382477083807065
    [.node 3247047222965886707 []], .node 4611686018427387903 [.comp 179951, .node
    4885507321513364092 [.comp 570166963, .comp 142343273, .node 5122695203797155300 [.comp
    570166963, .comp 142343273]], .node 5603425415044686468 [.node 6389735309246430569 [.comp
    570166963, .comp 142343273, .node 6833407922735895337 [.comp 570166963, .comp 142343273]],
    .comp 570166963, .comp 142343273, .node 5962907858240356899 [.comp 570166963, .comp
    142343273], .comp 4206611, .comp 140663], .node 4611686018427387903 [], .comp 4206611,
    .comp 140663], .node 7846529395701669630 [.comp 179951, .node 9223372036854775807 [.comp
    570166963, .comp 2157523, .comp 142343273, .node 9598759888417296364 [.comp 8088678277,
    .comp 2157523, .comp 142343273, .comp 146423]], .node 30277733347236168035 [.comp 179951,
    .node 45754853267578661412 [.comp 570166963, .comp 22901, .comp 2157523, .comp 142343273,
    .node 73786976294838206463 [.comp 8088678277, .comp 22901, .comp 2157523, .comp 142343273,
    .node 80264961518515685921 [.comp 22901, .comp 16693, .comp 132523, .comp 165559, .node
    77212043883151784607 [.comp 16693, .comp 132523]], .comp 165559, .comp 146423, .node
    72934047629029089933 []], .comp 2099359, .node 48725995508075313033 [.comp 22901, .comp
    2099359, .comp 165559], .comp 165559, .comp 146423], .comp 570166963, .comp 22901, .comp
    2157523, .comp 142343273, .prune, .node 40575553560249264015 [.comp 570166963, .comp 22901,
    .comp 2157523, .comp 142343273, .node 43018026681351265661 [.comp 22901, .comp 165559],
    .comp 165559, .comp 146423], .comp 2099359, .comp 4206611, .node 31567780368069664700
    [.comp 22901, .comp 2099359, .comp 165559], .comp 165559, .comp 146423, .comp 1911841],
    .comp 570166963, .comp 2157523, .comp 142343273, .node 12076997137622648467 [.node
    15115961526899288894 [.comp 570166963, .comp 2157523, .comp 142343273, .node
    17859025544185006204 [.comp 570166963, .comp 2157523, .comp 142343273, .comp 146423], .comp
    146423], .comp 570166963, .comp 2157523, .comp 142343273, .node 13880563139069625203 [.comp
    570166963, .comp 2157523, .comp 142343273, .comp 146423], .comp 4206611, .comp 146423,
    .comp 140663], .node 8570006420628791947 [.comp 570166963, .comp 2157523, .comp 142343273],
    .comp 4206611, .comp 1911841], .node 3515158492233976509 [.node 3885348952726512230 [.node
    3997619318362211739 []], .node 3583446694703476504 [], .comp 4206611, .comp 140663], .node
    2968379285943335636 [], .comp 4206611, .comp 140663], .node 2108766120727480641 [.comp
    4206611, .comp 140663], .comp 4206611], .comp 39799, .node 1360042366905166825 [.comp
    179951, .node 1476128103201055717 []]]

theorem ok26 : chk 65537 [a24] 64 c26 a26.1 a26.2.1 a26.2.2.1 a26.2.2.2 = true := by
  decide +kernel

noncomputable def a27 : ℕ × ℕ × ℕ × List ℕ :=
  (32411612211480956376428829508917993981746544722205231323888678829199757167987867364921218110040020764142550869923166473141231166734805042703666077157232418026912907917623414195701827792086357297811837685069774848,
    32252407289633481084344154090902994181655608457699820065460889821030364816798400035702116299172553040588546863626495488659772425221670586514714919951326280408357260530304406236606610045476286245183660700667924959,
    9007310923464703, [16381, 116916223, 2147483647, 4295032831, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231, 9007310923464703])

noncomputable def c27 : Cert :=
  .node 260748860898567395 [.hole, .node 288230376151711743 [], .comp 10103, .comp 14249, .node
    1341949393375937551 [.comp 179951, .node 1668587778517799497 [.comp 179951, .node
    1823856679242809633 [.comp 4206611], .comp 4206611, .node 1721815268866680020 [.comp
    179951, .node 1899071504842352220 []]], .prune, .node 2010974654432074543 [.comp 179951,
    .node 2516568765179815126 [.comp 179951, .node 2679003873714637659 [], .node
    2863848981179031879 [.node 3076099232634034113 [.node 3098929267920452281 []], .node
    2871890082119812579 [], .comp 4206611, .comp 140663, .node 2905244263982543647 [.node
    3137801271364170509 [.node 3167059136474128927 []], .node 2916681539212570071 []], .node
    2734344449783581657 [.node 2953221118245847797 [.node 2969114050653202401 []], .node
    2734385643938028007 []]], .comp 4206611, .comp 140663, .node 2530200234515440131 [.node
    2704786134583243743 []], .node 2381362580782549301 [.node 2545678387127246459 []], .node
    2717018602609505077 [.comp 179951, .node 2919368442028113839 [.node 2931811773680849209
    []], .node 3154275824671403878 [.node 3430304142188903023 [.node 3485817693350534867 []],
    .node 3184898082716533827 [], .comp 140663], .comp 1911841]], .node 2240892293979691379
    [.comp 4206611, .comp 140663], .comp 4206611, .comp 140663, .node 2116997370073889215
    [.comp 179951, .node 2305843009213693951 [.node 2391441346280217503 [], .comp 140663],
    .comp 140663]], .node 1447229729928135505 [.comp 4206611], .comp 10103, .comp 14249, .comp
    4206611, .node 1892848004934682947 [.comp 179951, .node 2377005733133681788 [.comp 179951,
    .node 2530449498305139409 [], .node 2705065289224264078 [.node 2905572904463095030 [.node
    2917033477075465858 []], .comp 4206611, .comp 140663], .comp 4206611, .comp 7469009], .node
    3138146300943744178 [.comp 179951, .node 3411236667927991481 [.node 3464906739279282533
    []], .node 4616148981909832680 [.comp 179951, .node 5159519046217484945 [.comp 570166963,
    .comp 2157523, .node 5427060245256659311 [.comp 570166963, .comp 2157523]], .comp
    570166963, .comp 2157523, .node 5936664273840121883 [.node 6749159681235600087 [.comp
    570166963, .comp 2157523, .node 7218118863660036106 [.comp 570166963, .comp 2157523]],
    .comp 570166963, .comp 2157523, .node 6317773019844953647 [.comp 570166963, .comp 2157523],
    .comp 4206611, .comp 140663], .node 4811021380747704961 [.comp 570166963, .comp 2157523],
    .comp 4206611, .comp 1911841], .node 3736376824450644135 [.node 4130041482040181263 [.node
    4266233898984151842 []], .node 3824035779659582881 [], .comp 4206611, .comp 140663], .node
    3167432601727298863 [], .comp 4206611, .comp 140663], .node 2109281201951926252 [.comp
    4206611, .comp 140663], .comp 4206611], .comp 39799, .node 1360270884363460675 [.comp
    179951, .node 1476397299345794660 []]], .node 288230376151711743 [.node 312367076775986179
    [.node 333635861849559656 []], .comp 23663, .comp 14249, .node 293996547213083682 [.node
    314014791158315722 [], .node 333640368968019735 [.node 358017798750756028 []], .comp
    23663]], .node 275626053425787860 [.node 293651518809649913 [.node 312371635255793707 []]],
    .comp 39799, .node 257250482630883131 [.node 288230376151711743 []]]

theorem ok27 : chk 65537 [a23] 64 c27 a27.1 a27.2.1 a27.2.2.1 a27.2.2.2 = true := by
  decide +kernel

noncomputable def a28 : ℕ × ℕ × ℕ × List ℕ :=
  (21038265036146715821013963408743630313533160836466064598308592290558880152521725333557069685938942129794338642714515797338046310983302949028406922634795158836354057492939451688277602261319412342489936432028679725372434388485045501594990440087552,
    20934925673728333563770858874513768810189798978747135849168094638220945717260957383555698878731292719438886812465487153690305608414838838492304888499338678902088179471068487229626176986509096142212399866668903846277295562398367521972230262989551,
    72059793061183231, [16381, 116916223, 2147483647, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503805788946447, 9007310923464703, 9007474134745087, 72059793061183231])

noncomputable def c28 : Cert :=
  .node 3135266222894495025 [.comp 179951, .node 3407833785826846185 [.node 3461176807228511539
    []], .node 4611686018427387903 [.comp 179951, .node 5152556246090662002 [.comp 570166963,
    .node 5418929857934316841 [.comp 570166963]], .node 4804255567035691500 [.comp 570166963],
    .comp 4206611, .comp 1911841, .node 4881421645074213026 [.node 5474542057613724907 [.comp
    570166963, .comp 84787, .node 5779099546460195921 [.comp 570166963, .comp 84787]], .comp
    570166963, .comp 84787, .node 5117939385894684507 [.comp 570166963, .comp 84787]], .node
    4611686018427387903 [.node 5186403319795515406 [.comp 570166963, .node 5474930901587743610
    [.comp 570166963]], .node 4816879328962015930 [.comp 8088678277]], .node
    5650482676959791700 [.comp 179951, .node 6447563878595600756 [.comp 570166963, .comp
    216911, .node 6899587563292464505 [.comp 570166963, .comp 216911]], .comp 570166963, .comp
    216911, .node 6016225349189038995 [.comp 570166963, .comp 216911], .comp 7469009]], .node
    8296129657592836753 [.comp 179951, .node 9223372036854775807 [.comp 570166963, .comp
    2157523, .node 10115176123323441354 [.comp 570166963, .comp 2157523, .comp 146423]], .node
    31792790970655117801 [.comp 179951, .node 47609651782612509953 [.comp 570166963, .comp
    22901, .comp 2157523, .node 75151191704355638879 [.comp 570166963, .comp 22901, .comp
    2157523, .comp 16693, .comp 132523, .node 83095084515893926873 [.comp 22901, .comp 16693,
    .comp 132523, .comp 88873], .comp 146423, .comp 88873], .comp 2099359, .node
    50678992851415672985 [.comp 22901, .comp 2099359, .comp 88873], .comp 146423, .comp 88873],
    .comp 570166963, .comp 22901, .comp 2157523, .node 42336054901864502561 [.comp 570166963,
    .comp 22901, .comp 2157523, .node 44867495677477458844 [.comp 22901, .comp 88873], .comp
    146423, .comp 88873], .comp 2099359, .comp 4206611, .node 33231961184274205459 [.comp
    22901, .comp 2099359, .comp 88873], .comp 146423, .comp 140663, .node 45449482612925484603
    [.node 85019700012687262099 [.comp 570166963, .comp 22901, .comp 84787, .comp 680516063,
    .comp 2157523, .comp 16693, .node 266217122522831139425 [.comp 193707721, .comp 570166963,
    .comp 22901, .comp 84787, .comp 680516063, .comp 2157523, .comp 16693, .comp 132523, .node
    379041191252878414733 [.comp 193707721, .comp 22901, .comp 3811751191, .node
    403352202479060652544 [.comp 193707721, .comp 3811751191], .comp 680516063, .comp 16693,
    .comp 132523], .comp 146423], .comp 2099359, .comp 132523, .node 95330000784673387660
    [.comp 22901, .comp 680516063, .comp 16693, .comp 2099359, .comp 132523], .comp 146423],
    .comp 570166963, .comp 22901, .comp 84787, .comp 2157523, .node 73786976294838206463 [.comp
    570166963, .comp 22901, .comp 84787, .comp 680516063, .comp 2157523, .node
    79329934230566697516 [.comp 22901, .comp 680516063, .comp 16693, .comp 132523], .comp
    146423], .comp 2099359, .node 48379828056499058863 [.comp 22901, .comp 2099359], .comp
    146423], .comp 88873, .node 43284911523468410138 [.node 81154130329208307894 [.comp
    570166963, .comp 22901, .comp 2157523, .comp 16693, .node 254106168586053380055 [.comp
    193707721, .comp 570166963, .comp 22901, .comp 2157523, .comp 16693, .node
    361791418286182517125 [.comp 193707721, .comp 22901, .comp 3811751191, .node
    384994652702725786913 [.comp 193707721, .comp 3811751191], .comp 16693], .comp 146423],
    .comp 2099359, .node 90995514082198472139 [.comp 22901, .comp 16693, .comp 2099359], .comp
    146423], .comp 570166963, .comp 22901, .comp 2157523, .node 71644973635422988514 [.comp
    570166963, .comp 22901, .comp 2157523, .node 75551373833447561963 [.comp 22901, .comp
    16693], .comp 146423], .comp 2099359, .node 46075675443268971805 [.comp 22901, .comp
    2099359], .comp 146423], .prune], .comp 570166963, .comp 2157523, .node 9059858808043208409
    [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663, .node 9217504103918931576
    [.node 10301530830243260105 [.comp 570166963, .comp 84787, .comp 2157523, .node
    11435549242693064619 [.comp 570166963, .comp 84787, .comp 2157523, .comp 146423], .comp
    146423], .comp 570166963, .comp 84787, .comp 2157523, .node 9583001034047513806 [.comp
    570166963, .comp 84787, .comp 2157523, .comp 146423]], .node 8705405790176208501 [.node
    9759327486461928111 [.comp 570166963, .comp 2157523, .node 10833656651892911050 [.comp
    570166963, .comp 2157523, .comp 146423], .comp 146423], .comp 570166963, .comp 2157523,
    .node 9223372036854775807 [.comp 570166963, .comp 2157523]], .node 12297732293904756560
    [.comp 179951, .node 15443641127408370649 [.comp 570166963, .comp 216911, .comp 2157523,
    .node 18318229022883470663 [.comp 570166963, .comp 216911, .comp 2157523, .comp 146423],
    .comp 146423], .comp 570166963, .comp 216911, .comp 2157523, .node 14172947936658666167
    [.comp 570166963, .comp 216911, .comp 2157523, .comp 146423], .comp 146423, .comp 140663]],
    .comp 23663, .node 3164315343891870574 [], .comp 14249, .comp 4206611, .comp 140663, .node
    7837911367613088500 [.comp 179951, .node 9220816730247483976 [.comp 570166963, .node
    9586581627630263833 [.comp 570166963, .comp 146423]], .node 30156891792318687657 [.comp
    179951, .node 45518595769577251609 [.comp 570166963, .comp 22901, .node
    73786976294838206463 [.comp 570166963, .comp 22901, .node 79540733750251837517 [.comp
    22901, .comp 132523], .comp 146423], .comp 2099359, .node 48458148306500840871 [.comp
    22901, .comp 2099359], .comp 146423], .comp 570166963, .comp 22901, .node
    40380396660196654159 [.comp 570166963, .comp 22901, .node 42798730912352015325 [.comp
    22901], .comp 146423], .comp 2099359, .comp 4206611, .node 31428752730364867932 [.comp
    22901, .comp 2099359], .comp 146423, .comp 140663], .prune, .comp 570166963, .comp 23663,
    .node 8559726943864267188 [.comp 570166963], .comp 4206611, .comp 140663], .node
    3207424041499188135 [.node 3512819440309792159 [.node 3580853975960689199 []], .node
    3244909008389395660 []], .node 3006956049329811827 [.node 3293263439809969159 [.node
    3342125096987480975 []], .node 3028577404924830957 []], .node 3534779608047414077 [.comp
    179951, .node 3909334482158351921 [.node 4024720129741937368 []], .node 3605207571773973469
    [], .comp 140663]]

theorem ok28 : chk 65537 [] 64 c28 a28.1 a28.2.1 a28.2.2.1 a28.2.2.2 = true := by
  decide +kernel

noncomputable def a29 : ℕ × ℕ × ℕ × List ℕ :=
  (32412601342935193983595728796984242951905215160858176448964973719990976757235067927013489352056327208130341937045222957177177139300533615623016729559436700125532184937510525963308840841080291275163849655081500672,
    32253391562502010542456430639777654435963268637912266993556027757258979349649170873097940294617556593540854508609047953913683874134342951180843624307573523789203440942808451174091098420020354238584864955036185583,
    9007310923464703, [16381, 116916223, 2147483647, 4295032831, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503805788946447, 9007310923464703])

noncomputable def c29 : Cert :=
  .node 260734464806789060 [.node 1425314959838331096 [.comp 179951, .node 1766005912961896839
    [.comp 179951, .comp 4206611, .node 1930265336141369037 [.comp 4206611], .node
    1828595349238007151 [.comp 179951, .node 2016749728136696645 [.comp 140663]]], .node
    2128201112115276447 [.comp 179951, .node 2654806241233389021 [.comp 179951, .node
    2826056121107508351 [.node 2831368744286702028 []], .comp 4206611, .node
    3020916198198143241 [.node 3244645349584960331 [.node 3278688070961912911 []], .node
    3038650813571625539 [], .comp 4206611, .comp 140663, .node 3073916234100034347 [.node
    3319782789679479619 [.node 3362181864560044609 []], .node 3096583531983200484 []], .node
    2903139828647337100 [.node 3135346585232843549 [.node 3164402318599217899 []], .node
    2914428045928752349 []]], .comp 140663, .node 2677347954088267155 [.node
    2861962772032669293 [.node 2869881770242611197 []]], .node 2528603911788478511 [.node
    2702961995827047186 []], .node 2874897320738202017 [.comp 179951, .node 3088849569590239041
    [.node 3112634548898607695 []], .node 2883656914003931293 [], .node 3337199123978764983
    [.node 3628985575339315319 [.node 3700267220830628179 []], .node 3381103918063055687 [],
    .comp 140663], .comp 140663]], .comp 4206611, .node 2305843009213693951 [.node
    2371385664627275623 [], .comp 4206611, .comp 140663, .node 2305843009213693951 [.node
    2375383706535942793 []], .node 2305455974677741664 []], .comp 1911841, .node
    2248050020479409381 [.comp 179951, .node 2384812945444230443 [.node 2539299084638900321 [],
    .comp 140663], .comp 140663]], .prune, .comp 10103, .comp 14249, .comp 4206611, .node
    1537092780615480279 [.comp 4206611], .hole, .node 2010143891240123281 [.comp 179951, .node
    2515340122946684667 [.comp 179951, .node 2677611548035184146 [], .comp 4206611, .node
    2862257949683002753 [.node 3074263703200559334 [.node 3096956889231733202 []], .node
    2870196045269265049 [], .comp 4206611, .comp 140663], .comp 140663], .node
    3320147544491244778 [.comp 179951, .node 3608830850293271877 [.node 3678090151654158933
    []], .node 4867315394319523322 [.comp 179951, .node 5424833927174204369 [.comp 570166963,
    .comp 2157523, .node 5708009680686177553 [.comp 570166963, .comp 2157523, .node
    5780321357266206857 [.comp 570166963, .comp 2157523]], .node 5475638471091252143 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node 5087924675679476486
    [.comp 570166963, .comp 2157523, .node 5119010356691230735 [.comp 570166963, .comp
    2157523]], .comp 4206611, .node 6257738318583289573 [.node 7093707121758203892 [.comp
    570166963, .comp 2157523, .node 7585815120451382057 [.comp 570166963, .comp 2157523]],
    .comp 8088678277, .comp 2157523, .node 6658862414072310568 [.comp 570166963, .comp
    2157523], .comp 4206611, .comp 140663], .node 4882341771277243407 [.comp 570166963, .comp
    2157523], .comp 140663], .node 3362578006778956781 [], .comp 4206611, .node
    3952484714539540159 [.node 4368490482619754481 [.node 4527760658278201375 []], .node
    4058929649222595419 [], .comp 4206611, .comp 1911841], .comp 140663], .comp 4206611, .node
    2239860755385228250 [.comp 4206611, .comp 140663], .comp 140663], .comp 39799, .node
    1450398581715188657 [.comp 179951, .node 1574167612503531128 []], .node 1891888288334301857
    [.comp 179951, .node 2375581428167969218 [.comp 179951, .node 2528835433082471975 [], .comp
    4206611, .comp 1911841], .node 3135664279192844140 [.comp 179951, .node 3408304066633780858
    [.node 3461692251476207551 []], .node 4611686018427387903 [.comp 179951, .node
    5153518218010494093 [.comp 570166963, .comp 2157523, .node 5420052998198240277 [.comp
    570166963, .comp 2157523]], .node 4805190277725377239 [.comp 570166963, .comp 2157523],
    .comp 4206611, .comp 1911841], .node 3164746156192280927 [], .comp 4206611, .comp 1911841],
    .comp 4206611]], .node 288230376151711743 [], .comp 10103, .comp 14249, .node
    1341568176049452935 [.comp 179951, .node 1668033090828983564 [.comp 179951, .comp 4206611,
    .node 1721187733015317110 [.comp 179951]], .prune, .node 2010169027491773015 [.comp 179951,
    .node 2515377295043808533 [.comp 179951, .node 2677653671024621653 [], .comp 4206611, .comp
    140663, .node 2528925012945125395 [.node 2703328909537920490 []], .node 2380162374609773441
    [.node 2544306884089970643 []], .node 2715548170663065983 [.comp 179951, .node
    2917670902015441377 [.node 2929992800134693627 []], .comp 140663]], .comp 4206611, .comp
    140663, .node 2116048799293083652 [.comp 179951, .comp 140663]], .comp 10103, .comp 14249,
    .comp 4206611, .node 1892089634849217430 [.comp 179951, .node 2375880222563081446 [.comp
    179951, .node 2529174025527749300 [], .comp 4206611, .comp 140663], .node
    3136184885228571421 [.comp 179951, .node 3408919148631850661 [.node 3462366419895447876
    []], .node 4612141665100054450 [.comp 179951, .node 5154776526020005544 [.comp 570166963,
    .comp 2157523, .node 5421522192286258955 [.comp 570166963, .comp 2157523]], .comp
    570166963, .comp 2157523, .node 4806412948843727777 [.comp 570166963, .comp 2157523], .comp
    4206611, .comp 140663], .node 3165309614776295328 [], .comp 4206611, .comp 140663], .comp
    4206611], .comp 39799, .node 1359853082991738464 [.comp 179951]], .node 288230376151711743
    [.node 312347632208920170 [.node 333613679303988143 []], .comp 23663, .comp 14249, .node
    293978245945556314 [.node 313993912860921865 [], .node 333618185823131879 [.node
    357992255682940803 []], .comp 23663]], .node 275608895453337449 [.node 293634334428612950
    [.node 312352190121218759 []]], .comp 39799, .node 257234468585582190 [.node
    288230376151711743 []]]

theorem ok29 : chk 65537 [a28] 64 c29 a29.1 a29.2.1 a29.2.2.1 a29.2.2.2 = true := by
  decide +kernel

noncomputable def a30 : ℕ × ℕ × ℕ × List ℕ :=
  (32412106765888450380424181296421306076986208628556049255666199643310997284421574450565988549760929286925579316543324489523672396523510741255386454391128473105632509357266222933505384589945698757958199670030204928,
    32252899414803722690452109532759828615643176529768230107442952218707554271608889357139295012877803609681567405720836625357758179759157204036208626816864286671765852943184653007322516033938788026233517809378521039,
    9007310923464703, [16381, 116916223, 2147483647, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503737066323951, 9007310923464703])

noncomputable def c30 : Cert :=
  .node 244445308789579657 [.node 1341663459347258129 [.comp 179951, .node 1668171727116511497
    [.comp 179951, .comp 4206611, .node 1721344572893855420 [.comp 179951]], .node
    2010370372169504156 [.comp 179951, .node 2515675054524130745 [.comp 179951, .node
    2677991091513618191 [], .comp 4206611, .comp 140663, .node 2529243695382283427 [.node
    2703693065795998758 []], .node 2380462310430558187 [.node 2544649618670200900 []], .node
    2715915626615351444 [.comp 179951, .node 2918095098677788848 [.node 2930447328418871432
    []], .comp 140663]], .comp 4206611, .comp 140663, .node 2116285860477417527 [.comp 179951,
    .comp 140663]], .prune, .node 1892113291634391360 [.comp 179951, .node 2375915329541011855
    [.comp 179951, .node 2529213808955701175 [], .comp 4206611, .comp 140663, .node
    2380464654763521196 [.node 2544652297546665733 []], .node 2305843009213693951 [.node
    2385609017809783508 []], .node 2556155884203136472 [.comp 179951, .node 2746442446195193894
    [.node 2747294370799135351 []], .comp 140663]], .node 3136246056813066071 [.comp 179951,
    .node 3408991422375943917 [.node 3462445637713009697 []], .node 4612266613702499586 [.comp
    179951, .node 5154924391026447791 [.comp 570166963, .comp 2157523, .comp 142343273, .node
    5421694843911279225 [.comp 570166963, .comp 2157523, .comp 142343273]], .comp 570166963,
    .comp 2157523, .comp 142343273, .node 4806556627774864013 [.comp 570166963, .comp 2157523,
    .comp 142343273], .comp 4206611, .comp 140663, .node 4883665199137019386 [.node
    5477215500205400709 [.comp 570166963, .comp 84787, .comp 2157523, .comp 142343273, .node
    5782078799691484161 [.comp 570166963, .comp 84787, .comp 2157523, .comp 142343273]], .comp
    570166963, .comp 84787, .comp 2157523, .comp 142343273, .node 5120550823996440607 [.comp
    570166963, .comp 84787, .comp 2157523, .comp 142343273]], .node 4612346324629544143 [.node
    5188936050051193052 [.comp 570166963, .comp 2157523, .comp 142343273, .node
    5477753346333995855 [.comp 570166963, .comp 2157523, .comp 142343273]], .comp 570166963,
    .comp 2157523, .comp 142343273, .node 4819337148159204399 [.comp 570166963, .comp 2157523,
    .comp 142343273]], .node 5653666021273446764 [.comp 179951, .node 6451478585457403490
    [.comp 570166963, .comp 216911, .comp 2157523, .comp 142343273, .node 6904070604059474054
    [.comp 570166963, .comp 216911, .comp 2157523, .comp 142343273]], .comp 570166963, .comp
    216911, .comp 2157523, .comp 142343273, .node 6019834263304997615 [.comp 570166963, .comp
    216911, .comp 2157523, .comp 142343273], .comp 140663]], .node 3165375822454896381 [],
    .comp 4206611, .comp 140663, .node 3208513616481373909 [.node 3514126423689864407 [.node
    3582302662639425418 []], .node 3246098577852349023 []], .node 3007977523164602254 [.node
    3294488733167145013 [.node 3343477200280772673 []], .node 3029687666577048034 []], .node
    3536102986630330495 [.comp 179951, .node 3910953241582396757 [.node 4026550312229539671
    []], .node 3606676034705697605 [], .comp 140663]], .comp 4206611, .node 1984017994409552095
    [.comp 179951]], .comp 10103, .comp 14249, .comp 4206611, .node 1892279168948434797 [.comp
    179951, .node 2376161498123530471 [.comp 179951, .node 2529492770730583840 [], .comp
    4206611, .comp 140663], .node 3136675005519313305 [.comp 179951, .node 3409498228773371919
    [.node 3463001145624025251 []], .node 4613142834248588437 [.comp 179951, .node
    5155961329485373861 [.comp 570166963, .comp 2157523, .node 5422905635078928971 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node 4807564220140584483
    [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663], .node 3165840090619653931
    [], .comp 4206611, .comp 140663], .node 2952164711516990053 [.comp 179951, .node
    3208939509953618934 [.node 3246563574590117271 []], .node 4611686018427387903 [.comp
    179951, .node 4884594944793680161 [.comp 570166963, .comp 142343273, .node
    5121633101043141826 [.comp 570166963, .comp 142343273]], .node 4611686018427387903 [],
    .comp 4206611, .comp 140663], .node 7844037804210923275 [.comp 179951, .node
    9223372036854775807 [.comp 570166963, .comp 2157523, .comp 142343273, .node
    9595238557208759199 [.comp 570166963, .comp 2157523, .comp 142343273, .comp 146423]], .node
    30242724304055037561 [.comp 179951, .node 45686349760082992953 [.comp 570166963, .comp
    22901, .comp 2157523, .comp 142343273, .node 73786976294838206463 [.comp 570166963, .comp
    22901, .comp 2157523, .comp 142343273, .node 80054389658149414357 [.comp 22901, .comp
    16693, .comp 132523], .comp 146423], .comp 2099359, .node 48648313991483260012 [.comp
    22901, .comp 2099359], .comp 146423], .comp 570166963, .comp 22901, .comp 2157523, .comp
    142343273, .node 40518981570366711243 [.comp 570166963, .comp 22901, .comp 2157523, .comp
    142343273, .node 42954444258982232763 [.comp 22901], .comp 146423], .comp 2099359, .comp
    4206611, .node 31527490763189649493 [.comp 22901, .comp 2099359], .comp 146423, .comp
    140663], .comp 570166963, .comp 2157523, .comp 142343273, .node 8567034267327893757 [.comp
    570166963, .comp 2157523, .comp 142343273], .comp 4206611, .comp 140663], .node
    2967975085430287861 [], .comp 4206611, .comp 140663], .comp 4206611], .comp 39799, .node
    1359957508474926251 [.comp 179951]], .node 275609966389340580 [], .comp 358703, .node
    257235968637686863 [.node 288230376151711743 []], .comp 10103, .comp 14249, .node
    257242975955449370 [.node 288230376151711743 [], .node 273773128885556305 [.node
    293987396359947867 [.node 314004351737232879 []]]], .comp 39799]

theorem ok30 : chk 65537 [] 64 c30 a30.1 a30.2.1 a30.2.2.1 a30.2.2.2 = true := by
  decide +kernel

noncomputable def a31 : ℕ × ℕ × ℕ × List ℕ :=
  (3598367202696016086428060350580897630748990107844382294430646357232300249217963907285077008157034431944849645028809345088238090216853109204869575245292407558664281379052144881946003170836309082112,
    3580692124839790290855792746499757386578552740927138845598149850618226270234255400005963257234345822422097225621605162127224554071903769959805907583822683561251381486405496597036868665041359121953,
    4503668346847231, [16381, 116916223, 2147483647, 4295032831, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503668346847231])

noncomputable def c31 : Cert :=
  .node 144115188075855871 [.comp 6361, .node 277041123525161429 [.node 293337154072309281 [.node
    310916038864242989 []], .node 458499713351711633 [.node 505831108583241106 [], .node
    535585036046178051 [.node 576460752303423487 [.comp 179951, .node 564428876463599313 []]],
    .comp 10103, .comp 14249, .node 564057572888679398 [.node 597236905594048986 [.comp 179951,
    .node 598505211096460609 [], .node 576460752303423487 [.comp 179951]], .node
    633710218911348799 [.comp 179951, .node 712425565436789267 [.comp 179951, .node
    721883949453981377 [], .node 683335308514131424 [.comp 179951, .node 691345396767594454
    []]], .node 637433400653969353 [], .node 601217302473934931 [.comp 179951, .node
    602942919277174795 []]], .comp 23663, .comp 14249, .node 598519715305515668 [.comp 179951,
    .node 674948242986512930 [.comp 179951, .node 681799554332963427 []], .node
    721903877780514913 [.comp 179951, .node 818987740412861239 [.comp 179951, .node
    838587180509630447 []], .node 732778504579928489 []], .comp 23663, .node 599953993765789280
    []], .node 558198955630837784 []], .node 505841468770821317 [.node 564072437087442645 [],
    .node 576460752303423487 [.comp 179951, .node 630432239215781027 [.comp 179951, .node
    633727938481052509 [], .node 633727938490063861 [.node 637452383703347647 []]]]], .comp
    39799, .node 476085338193325728 [.node 530890772803182173 [], .node 564070455304255108
    [.node 597250545774816944 [.comp 179951, .node 598519715067179265 []]]]], .comp 10103,
    .comp 14249, .node 293642657094446286 [.node 312361607687406555 [], .node
    330735498200205231 [.node 353254527559120945 []], .comp 23663, .comp 14249, .node
    312365558336403321 [.node 333634129592588051 [], .node 353259299613793056 [.node
    379069639613998439 []], .comp 23663]], .node 288230376151711743 [.node 310919735575125843
    [.node 330740324647480412 []]], .comp 39799, .node 275620423073845705 [.node
    293646148368747863 [.node 312365558271486125 []]]], .hole, .comp 10103, .comp 14249, .hole,
    .node 260748186082937637 [.node 1425700957890832175 [.comp 179951, .node
    1766565598605719606 [.comp 179951, .node 1930933998165602150 [.comp 4206611], .comp
    4206611, .node 1829230726878377239 [.comp 179951, .node 2017522615524215430 [.comp
    140663]]], .node 2129013967751587073 [.comp 179951, .node 2656004644017001151 [.comp
    179951, .node 2827414157347091379 [.node 2832807661363667499 []], .node 3022468018802906060
    [.node 3246435605629537191 [.node 3280617718299138603 []], .node 3040308187958374380 [],
    .comp 4206611, .comp 140663, .node 3075612312163410581 [.node 3321761126733477677 [.node
    3364330514459606251 []], .node 3098406029437884621 []], .node 2904741676529590028 [.node
    3137215010109885989 [.node 3166424572032312900 []], .node 2916143333513745400 []]], .comp
    4206611, .comp 140663, .node 2678634545141683473 [.node 2863432961290007385 [.node
    2871447117355846623 []]], .node 2529819023168130319 [.node 2704350504980311703 []], .node
    2876380832415348379 [.comp 179951, .node 3090562171751311678 [.node 3114475994738964383
    []], .node 3339198279343160241 [.node 3631349728108063786 [.node 3702869880252921619 []],
    .node 3383276828644779961 [], .comp 140663], .node 2885237328336175314 [], .comp 140663]],
    .node 2305843009213693951 [.node 2372394944000844775 [], .comp 4206611, .comp 140663, .node
    2305843009213693951 [.node 2376455989362599296 []], .node 2305455974677741664 []], .comp
    4206611, .comp 140663, .node 2249010400823555221 [.comp 179951, .node 2385893760095805785
    [.node 2540524499223676252 [], .comp 1911841], .comp 140663]], .prune, .node
    1537541704579181828 [.comp 4206611], .comp 10103, .comp 14249, .comp 4206611, .node
    2010911722839294480 [.comp 179951, .node 2516475687172285892 [.comp 179951, .node
    2678898392500421474 [], .node 2863728442207191133 [.node 3075960164833692561 [.node
    3098779826321863788 []], .node 2871761735232903323 [], .comp 4206611, .comp 1911841], .comp
    4206611, .comp 140663], .node 3322126316554538771 [.comp 179951, .node 3611168807523443534
    [.node 3680661696485785465 []], .node 4871345157647226443 [.comp 179951, .node
    5429589668359900745 [.comp 570166963, .comp 2157523, .node 5713275119775117337 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node 6264400831417944835
    [.node 7101841211109946481 [.comp 570166963, .comp 2157523, .node 7595117659191507423
    [.comp 570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node
    6666406957896903996 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663], .node
    5092573040274990358 [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663], .node
    3955289312879697347 [.node 4371916783505464141 [.node 4531658160802350541 []], .node
    4062061519910006137 [], .comp 4206611, .comp 140663], .node 3364727163325238252 [], .comp
    4206611, .comp 7469009], .node 2240814149924924652 [.comp 4206611, .comp 140663], .comp
    4206611, .comp 140663], .comp 39799, .node 1450823276226585663 [.comp 179951, .node
    1574667894282912577 []]], .node 288230376151711743 [], .comp 10103, .comp 14249, .node
    275625249141829206 [.node 293650713290647506 [.node 312370723760578049 []]], .comp 39799],
    .hole, .node 145542524226294084 [.node 155347612235285174 [], .comp 23663, .comp 14249,
    .node 145640482859283377 [.node 156161086698165447 [], .comp 23663]], .node
    144115188075855871 [], .comp 39799, .node 144090998383843328 []]

theorem ok31 : chk 65537 [a25, a27, a26] 64 c31 a31.1 a31.2.1 a31.2.2.1 a31.2.2.2 = true := by
  decide +kernel

noncomputable def a32 : ℕ × ℕ × ℕ × List ℕ :=
  (3598422108584321291212144476686214386838727545292548042138743809625339662665649563251632690987949652783704084986222926060108279210078533165935224562779946406254462671943688282958861158222902853632,
    3580746761031926123991788660847860069988303812399044389123024291758304779256028558802830256592048585703348507779576897342002130510182321590291945496205321647232178193317477212655258577753245323313,
    4503737066323951, [16381, 116916223, 2147483647, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863, 4503737066323951])

noncomputable def c32 : Cert :=
  .node 136444276780108161 [.comp 6361, .node 260737388893500639 [.node 288230376151711743 [],
    .node 431509427247144799 [.node 476052342435707121 [], .node 505804817156402299 [.node
    564026861698398124 [.node 558198955630837784 []]], .node 476051592629231531 [.node
    530848811024483707 [], .node 564025871071007829 [.node 597203339022531267 [.comp 179951,
    .node 576460752303423487 [.comp 179951]], .node 558198955630837784 []]], .comp 10103, .comp
    14249, .node 476062092217593055 [.node 530861866930901349 [], .node 564039742922847507
    [.node 597218026839857597 [.comp 179951]], .node 530860934529848482 [.node
    576460752303423487 [.comp 179951], .node 598484021510494367 [.comp 179951, .node
    674905373184502623 [.comp 179951]]]], .comp 39799], .node 275604872941635467 [.node
    293634065232550605 [.node 312351885511246817 []]], .comp 10103, .comp 14249, .node
    275612380504594289 [.node 293637824854243757 [.node 312356139730704073 []], .node
    288230376151711743 [.node 312355835914319951 [.node 333623038145579914 []]]], .comp 39799],
    .node 1341359788939225823 [.comp 6361, .comp 179951, .node 1667729901256731045 [.comp
    179951, .comp 4206611, .node 1720844741992771995 [.comp 179951]], .prune, .node
    2009728722205798834 [.comp 179951, .node 2514726185382375235 [.comp 179951, .node
    2676915852723881821 [], .comp 4206611, .comp 140663, .node 2528228168085931291 [.node
    2702532651697986175 []], .node 2379506521915948943 [.node 2543557466523763181 []], .node
    2714744699327210666 [.comp 179951, .node 2916743392423250090 [.node 2928999001036517593
    []], .comp 140663]], .comp 4206611, .comp 140663, .node 2115530407911475676 [.comp 179951,
    .comp 140663]], .comp 358703, .node 1891509385786082761 [.comp 179951, .node
    2375019175351373797 [.comp 179951, .node 2528198305654039463 [], .comp 4206611, .comp
    140663, .node 2379508864366724798 [.node 2543560143101196870 []], .node 2305843009213693951
    [.node 2384585125172235132 []], .node 2555053834990484309 [.comp 179951, .node
    2745170252072922355 [.node 2745936563877776970 []], .comp 140663]], .node
    3134684748548160304 [.comp 179951, .node 3407146825719051019 [.node 3460423895104684862
    []], .node 4611686018427387903 [.comp 179951, .node 5151151219234203498 [.comp 570166963,
    .comp 2157523, .comp 142343273, .node 5417289516494274079 [.comp 570166963, .comp 2157523,
    .comp 142343273]], .node 4802890383501687620 [.comp 570166963, .comp 2157523, .comp
    142343273], .comp 4206611, .comp 140663, .node 4880090538333377662 [.node
    5472955969407888197 [.comp 570166963, .comp 84787, .comp 2157523, .comp 142343273, .node
    5777332104775027551 [.comp 570166963, .comp 84787, .comp 2157523, .comp 142343273]], .comp
    570166963, .comp 84787, .comp 2157523, .comp 142343273, .node 5116390137496871883 [.comp
    570166963, .comp 84787, .comp 2157523, .comp 142343273]], .node 4611686018427387903 [.node
    5184900712781403941 [.comp 570166963, .comp 2157523, .comp 142343273, .node
    5473256486519448846 [.comp 570166963, .comp 2157523, .comp 142343273]], .node
    4815421215727824856 [.comp 570166963, .comp 2157523, .comp 142343273]], .node
    5648594302160848382 [.comp 179951, .node 6445241817989991332 [.comp 570166963, .comp
    216911, .comp 2157523, .comp 142343273, .node 6896928568177149868 [.comp 570166963, .comp
    216911, .comp 2157523, .comp 142343273]], .comp 570166963, .comp 216911, .comp 2157523,
    .comp 142343273, .node 6014084648759012655 [.comp 570166963, .comp 216911, .comp 2157523,
    .comp 142343273], .comp 140663]], .node 3163686034319513375 [], .comp 4206611, .comp
    140663, .node 3206777470223129125 [.node 3512043895374337351 [.node 3579994390849915088
    []], .node 3244203129020366248 []], .node 3006349890366827259 [.node 3292536368545780444
    [.node 3341322820085659922 []], .node 3027918586066759179 []], .node 3533994337347245635
    [.comp 179951, .node 3908373998127101327 [.node 4023634269052257903 []], .node
    3604336256149619605 [], .comp 140663]], .comp 4206611, .node 1983309757628830299 [.comp
    179951]], .comp 10103, .comp 14249, .comp 4206611, .prune, .node 1891675157226252359 [.comp
    179951, .node 2375265158258233467 [.comp 179951, .node 2528477043449959634 [], .comp
    4206611, .comp 140663], .node 3135113270246960267 [.comp 179951, .node 3407653083760814153
    [.node 3460978754424370409 []], .node 4611686018427387903 [.comp 179951, .node
    5152186640112004751 [.comp 570166963, .comp 2157523, .node 5418498340616820559 [.comp
    570166963, .comp 2157523]], .node 4803896439192494064 [.comp 570166963, .comp 2157523],
    .comp 4206611, .comp 140663], .node 3164149806895152271 [], .comp 4206611, .comp 140663],
    .node 2950694843024925637 [.comp 179951, .node 3207202902882413812 [.node
    3244667582839778101 []], .node 4609851205320472391 [.comp 179951, .node 4881018923280500179
    [.comp 570166963, .comp 142343273, .node 5117470656271347690 [.comp 570166963, .comp
    142343273]], .node 4611686018427387903 [], .comp 4206611, .comp 140663], .node
    7834278399272423341 [.comp 179951, .node 9216068259643657927 [.comp 570166963, .comp
    2157523, .comp 142343273, .node 9581449072169432919 [.comp 570166963, .comp 2157523, .comp
    142343273, .comp 146423]], .node 30106159951257441780 [.comp 179951, .node
    45419575565171491171 [.comp 570166963, .comp 22901, .comp 2157523, .comp 142343273, .node
    73786976294838206463 [.comp 570166963, .comp 22901, .comp 2157523, .comp 142343273, .node
    79238863910394769175 [.comp 22901, .comp 16693, .comp 132523, .comp 165559, .node
    76163415550571595473 [.comp 16693, .comp 6383261]], .comp 165559, .comp 146423, .node
    71997695847335681482 []], .comp 2099359, .node 48345941622183176741 [.comp 22901, .comp
    2099359, .comp 165559], .comp 165559, .comp 146423], .comp 570166963, .comp 22901, .comp
    2157523, .comp 142343273, .node 40298561240882253043 [.comp 570166963, .comp 22901, .comp
    2157523, .comp 142343273, .node 42706811079615914284 [.comp 22901, .comp 165559], .comp
    165559, .comp 146423], .comp 2099359, .comp 4206611, .node 31370420343331164815 [.comp
    22901, .comp 2099359, .comp 165559], .comp 165559, .comp 146423, .comp 140663], .comp
    570166963, .comp 2157523, .comp 142343273, .node 8555394208132026212 [.comp 570166963,
    .comp 2157523, .comp 142343273], .comp 4206611, .comp 140663], .node 2966390444438061154
    [], .comp 4206611, .comp 140663], .comp 4206611], .comp 39799, .node 1359624705876418351
    [.comp 179951]], .comp 358703, .comp 10103, .hole, .comp 39799]

theorem ok32 : chk 65537 [a30] 64 c32 a32.1 a32.2.1 a32.2.2.1 a32.2.2.2 = true := by
  decide +kernel

noncomputable def a33 : ℕ × ℕ × ℕ × List ℕ :=
  (798985832341547319106624671584898671175990994445798627691476883519165535427784418025510700006692933013939827532216573464458028332669193608628478036217031167481987944092729885065216,
    795061236546522061408303868450694013827634278667183728730248982002274795161723065969809638893351591447947189370495759176328580730083744532301385991084799121804298162598343173034463,
    562956395855863, [16381, 116916223, 2147483647, 4295032831, 274881314803, 4259499997183, 4398113619967, 83426717723911, 562956395855863])

noncomputable def c33 : Cert :=
  .node 72057594037927935 [.comp 6361, .hole, .node 96709200048939961 [.node 116203303577410601
    [.comp 10103, .node 121151077875252080 [], .comp 39799], .comp 10103, .node
    98966080615710903 [], .comp 39799], .node 144115188075855871 [.comp 6361, .node
    277025828179071169 [.node 293320959055863447 [.node 310897844702121099 []], .node
    458457821142752750 [.node 505780121273503636 [], .node 535531049652992199 [.node
    576460752303423487 [.comp 179951, .node 564361425168743648 []]], .comp 10103, .comp 14249,
    .node 563994172363199121 [.node 597169775743800420 [.comp 179951, .node 576460752303423487
    [.comp 179951]], .node 633634639962961779 [.comp 179951, .node 712335072652538658 [.comp
    179951, .node 683242261296804083 [.comp 179951]], .node 601140772528954714 [.comp 179951]],
    .comp 23663, .comp 14249, .node 598448331462033679 [.comp 179951, .node 674862508214816040
    [.comp 179951], .node 721805799924188771 [.comp 179951, .node 818868154090715658 [.comp
    179951]], .comp 23663], .node 558198955630837784 []], .node 505790479372573001 [.node
    564009033220610319 [], .node 576460752303423487 [.comp 179951, .node 630361376443894808
    [.comp 179951, .node 633652355315246706 []]]], .comp 39799, .node 476037348322651345 [.node
    530831098785239247 [], .node 564007051882916752 [.node 597183412858373784 [.comp
    179951]]]], .comp 10103, .comp 14249, .node 293625473750532087 [.node 312342163801204995
    [], .node 330714910596041425 [.node 353231041085149024 []], .comp 23663, .comp 14249, .node
    312346113958373941 [.node 333611947277354438 [], .node 353235812505288467 [.node
    379042595158493203 []], .comp 23663]], .node 288230376151711743 [.node 310901540980366323
    [.node 330719736442458102 []]], .comp 39799, .node 275603265802355373 [.node
    293628964616239293 [.node 312346113893464826 []]]], .comp 10103, .comp 14249, .hole, .node
    260733790065671053 [.node 1425295982802264297 [.comp 179951, .node 1765978398157168029
    [.comp 179951, .comp 4206611, .node 1828564114326360437 [.comp 179951]], .node
    2128161153900937459 [.comp 179951, .node 2654747334651609097 [.comp 179951, .node
    2825989369903311520 [.node 2831298019619349120 []], .comp 4206611, .comp 140663, .node
    2677284714611212205 [.node 2861890510712828549 [.node 2869804834376558950 []]], .node
    2528544185733298201 [.node 2702893749168610557 []], .node 2874824404785279663 [.comp
    179951, .node 3088765397022415465 [.node 3112544047327590999 []], .node 2883579237806512824
    [], .comp 140663]], .comp 4206611, .comp 140663, .node 2248002812512300359 [.comp 179951,
    .comp 1911841]], .prune, .comp 10103, .comp 14249, .comp 4206611, .node 2010106146310805251
    [.comp 179951, .node 2515284305149400749 [.comp 179951, .node 2677548296105383179 [], .comp
    4206611, .comp 140663], .node 3320050294193136492 [.comp 179951, .node 3608715953443613227
    [.node 3677963782145594095 []], .node 4867117392532918300 [.comp 179951, .node
    5424600266517669282 [.comp 8088678277, .comp 2157523, .node 5707750989803175268 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .node 5087696299529656804
    [.comp 570166963, .comp 2157523], .comp 4206611, .comp 140663], .node 3362472387408831576
    [], .comp 4206611, .comp 140663], .comp 4206611, .comp 140663], .comp 39799, .node
    1450377702705388029 [.comp 179951]], .node 288230376151711743 [], .comp 10103, .comp 14249,
    .node 275608091269510349 [.node 293633529003885019 [.node 312351278739480558 []]], .comp
    39799], .node 145538038940023072 [.node 155342502262064791 [], .comp 23663, .comp 14249,
    .node 145635692121474165 [.node 156155578839392937 [], .comp 23663]], .node
    144115188075855871 [], .comp 39799, .node 144090998383843328 []], .comp 1762517, .comp
    10103, .comp 7331, .node 90665426248806783 [.node 144115188075855871 [.node
    179536944569863288 [.node 194695838334494292 [], .comp 10103, .comp 14249, .node
    194695838338321692 [.node 212650629232799289 [], .comp 23663, .comp 14249, .node
    199363893148307070 [.node 219617336039512751 [], .comp 23663]], .node 182530641331191675
    [.node 199363893144026395 []], .comp 39799, .node 170361712379500463 [.node
    186072705047081281 []]], .comp 10103, .comp 14249, .node 145541613127271805 [.node
    155346574241492542 [], .comp 23663, .comp 14249, .node 145639509712087589 [.node
    156159967879377652 [], .comp 23663]], .node 144115188075855871 [], .comp 39799, .node
    144090998383843328 []], .comp 10103, .node 136446576418297080 [.node 260745261754048300
    [.node 288230376151711743 [], .node 431530990540934934 [.node 476078587411509852 [], .node
    505832702355347539 [.node 564061536194330573 [.node 558198955630837784 []]], .comp 10103,
    .comp 14249, .node 476088338268455988 [.node 530894503355940737 [], .node
    564074419002636418 [.node 597254742624554601 [.comp 179951]]], .comp 39799], .comp 10103,
    .comp 14249, .node 275621763765125243 [.node 293647222558606221 [.node 312366773782268809
    []]], .comp 39799], .comp 10103, .comp 39799], .node 92368954883529736 [], .comp 39799],
    .node 90665339221981823 [.node 144115188075855871 [.node 179536624644771559 [.node
    194695462104067759 [], .comp 10103, .comp 14249, .node 182530288602440319 [.node
    199363472357102076 []], .comp 39799], .comp 10103, .comp 14249, .node 144115188075855871
    [], .comp 39799], .comp 10103, .comp 39799], .hole, .comp 12041, .comp 8338021, .comp
    39799, .comp 23933983, .comp 5689]

theorem ok33 : chk 65537 [a31, a29, a32] 64 c33 a33.1 a33.2.1 a33.2.2.1 a33.2.2.2 = true := by
  decide +kernel

noncomputable def a34 : ℕ × ℕ × ℕ × List ℕ :=
  (1197141788052740315167096482761954885551213454523820549984439519402330400441160494018965772306108793347175487879960359610565581623062774039875299794086742781597843456,
    1191261461472139797960989533902663372676465374008378633956101382086848001288878432766914490497446649546928945930401017544230637183246519996139686935872587853433240417,
    70369817919487, [607, 16381, 116916223, 2147483647, 4295032831, 17180131327, 274881314803, 4259499997183, 4398113619967, 70369549481983, 70369817919487])

noncomputable def c34 : Cert :=
  .node 1683585795540197133 [.comp 6361, .comp 179951, .comp 9014141, .prune, .node
    2152389538855999368 [.comp 179951, .comp 4206611, .node 2305843009213693951 [.node
    2401456886001132017 [.comp 530543131], .comp 4206611, .comp 140663, .node
    2305843009213693951 [.node 2407355848426306367 [.comp 530543131]], .comp 144361937, .node
    2305455974677741664 [], .comp 42509, .node 2305843009213693951 [.node 2365517393748028734
    [.comp 530543131], .comp 140663, .node 2305843009213693951 [.node 2369635427949560076
    [.comp 530543131]], .node 2305455974677741664 [], .comp 42509], .comp 307577], .comp
    140663, .node 2276665622519103981 [.comp 179951, .node 2417041144030026770 [.node
    2575869968715284197 [.comp 530543131], .comp 4346243053, .comp 140663, .node
    2380275755946485799 [.node 2556189305640721621 [.comp 530543131], .comp 4346243053, .comp
    140663], .comp 307577], .comp 140663, .node 2227019885154589945 [.comp 140663], .comp
    307577], .node 2096656805363593241 [.comp 140663], .comp 3264073, .comp 142873, .comp
    14347, .comp 5441, .comp 307577, .comp 37353083, .comp 1527430237], .comp 31489, .prune,
    .hole, .prune, .prune, .comp 2167447, .comp 14249, .comp 4206611, .comp 7331, .prune,
    .prune, .node 1841790818743104516 [.comp 4206611, .node 1765008016959633838 [], .comp
    307577], .prune, .hole, .comp 12041, .comp 5416303, .comp 8338021, .node
    2407558931991149335 [.comp 179951, .node 2565103395346143918 [.comp 530543131], .node
    3379395100122988670 [.comp 179951, .node 3678938126458221002 [.comp 530543131, .node
    3534420072496093512 []], .comp 4346243053, .comp 4206611, .node 4036735622474653719 [.node
    4471641242224277771 [.comp 4346243053, .node 4372109051286980921 []], .comp 530543131,
    .comp 4206611, .comp 140663, .node 4153181547759105846 [.node 4611686018427387903 [.comp
    530543131], .comp 530543131, .comp 1911841], .node 3908882081268843849 [], .comp 307577],
    .comp 140663, .node 3427007556674474435 [.node 3755316696579426937 [.comp 530543131], .comp
    530543131, .comp 140663], .comp 3264073, .comp 142873, .comp 14347, .node
    3225422506237902998 [], .comp 5441, .comp 307577], .node 4726154294631315772 [.comp 179951,
    .node 5289896115582434093 [.comp 570166963, .comp 2157523, .comp 530543131, .node
    5333461120152358009 [.comp 570166963, .comp 2157523], .node 5269771448073826133 [.comp
    570166963, .comp 2157523, .node 5317182323308490129 [.comp 570166963, .comp 2157523]]],
    .node 9161499178545004787 [.comp 179951, .node 10175651253760447660 [.comp 570166963, .comp
    2157523, .comp 530543131, .node 10769715578076883513 [.comp 570166963, .comp 2157523, .comp
    146423, .comp 21163], .comp 146423, .comp 21163, .node 10658750823325593830 [.comp
    570166963, .comp 2157523, .node 11349002415003053322 [.comp 570166963, .comp 2157523]]],
    .comp 570166963, .comp 2157523, .comp 4346243053, .comp 4206611, .node 14449019760701535873
    [.node 18212818696701326763 [.comp 570166963, .comp 2157523, .comp 530543131, .node
    18231450592704445067 [], .comp 146423, .node 18446744073709551615 [.node
    18446744073709551615 []], .comp 21163, .node 19599055502681402983 [.comp 570166963, .comp
    22901, .comp 2157523, .node 19705254223754603137 [.comp 22901, .comp 165559], .comp
    165559], .comp 9397], .comp 570166963, .comp 2157523, .comp 530543131, .comp 4206611, .comp
    146423, .comp 140663, .node 14711644023382930731 [], .node 18446744073709551615 [.node
    24156531671201541510 [.comp 570166963, .comp 22901, .comp 2157523, .comp 530543131, .node
    24638490535181751487 [.comp 22901, .comp 165559], .comp 165559, .comp 146423], .comp
    570166963, .comp 2157523, .comp 530543131, .node 18446744073709551615 [], .comp 146423,
    .comp 140663], .comp 21163, .node 15900149931729590529 [.comp 570166963, .comp 2157523],
    .comp 9397, .comp 307577], .node 9223372036854775807 [.comp 570166963, .comp 2157523, .comp
    21163], .comp 140663, .node 9909080972521651964 [.node 11877411496662440399 [.comp
    570166963, .comp 2157523, .comp 530543131, .node 12740918703200382689 [.comp 570166963,
    .comp 2157523, .comp 146423], .comp 146423], .comp 570166963, .comp 2157523, .comp
    530543131, .node 10538032884071774524 [.comp 570166963, .comp 2157523, .comp 146423], .comp
    146423, .comp 140663], .comp 3264073, .comp 142873, .comp 21163, .comp 14347, .node
    9223372036854775807 [.comp 570166963, .comp 2157523, .node 9518791299745292626 [.comp
    570166963, .comp 2157523]], .comp 5441, .comp 307577], .comp 570166963, .comp 2157523,
    .comp 530543131, .comp 4206611, .node 6119857646416371759 [.node 6974001233871993816 [.comp
    570166963, .comp 2157523, .comp 530543131, .comp 21163, .node 7082428425801492729 [.comp
    570166963, .comp 2157523]], .comp 570166963, .comp 2157523, .comp 530543131, .comp 4206611,
    .comp 140663, .node 6600803925675765258 [.node 7631634779154661256 [.comp 570166963, .comp
    2157523, .comp 530543131], .comp 570166963, .comp 2157523, .comp 530543131, .comp 140663],
    .comp 21163, .node 6163123554365251402 [.comp 570166963, .comp 2157523], .comp 307577],
    .node 4733056225605424949 [.comp 570166963, .comp 2157523], .comp 140663, .comp 107485517,
    .node 4937852231931434095 [.node 5579748349211393703 [.comp 570166963, .comp 2157523, .comp
    530543131, .node 5649495738799950457 [.comp 570166963, .comp 2157523]], .comp 570166963,
    .comp 2157523, .comp 4346243053, .node 4959766136675933792 [.comp 570166963, .comp
    2157523], .comp 140663], .comp 3264073, .comp 142873, .comp 14347, .node
    4647397870831301639 [.comp 570166963, .comp 2157523, .node 4649788798626915374 [.comp
    570166963, .comp 2157523]], .comp 5441, .comp 307577], .comp 530543131, .comp 4206611,
    .node 2744704303566546460 [.node 2951355759481341420 [.comp 530543131, .node
    2780734595291606198 []], .comp 4346243053, .comp 4206611, .comp 140663, .node
    2745393332684568380 [.node 2966113832379815427 [.comp 530543131], .comp 530543131, .comp
    140663], .node 2733684972540919808 [], .comp 307577], .comp 140663, .comp 107485517, .node
    2369858435291380909 [.node 2544179193421353153 [.comp 530543131], .comp 530543131, .comp
    140663], .comp 3264073, .comp 142873, .comp 14347, .comp 5441, .comp 307577], .prune, .comp
    39799, .comp 17911, .comp 1107269, .node 1738798261520657314 [.comp 179951, .node
    1919752191765961413 [.node 1841425148212677613 [], .comp 307577], .node 1652862217266397220
    [], .comp 307577], .comp 314339, .comp 644383, .node 2305843009213693951 [.comp 179951,
    .node 2414195672866703452 [.comp 530543131], .node 3191619201250299844 [.comp 179951, .node
    3474515074734616464 [.comp 530543131, .node 3313480062840227975 []], .comp 530543131, .comp
    4206611, .comp 140663, .node 3225384450262852755 [.node 3534374375729789429 [.comp
    530543131], .comp 530543131, .comp 140663], .comp 3264073, .comp 142873, .node
    3023801324581112063 [], .comp 5441, .comp 307577], .node 4611686018427387903 [.comp 179951,
    .node 5011406655162206890 [.comp 570166963, .comp 2157523, .comp 530543131, .node
    4959703488412970071 [.comp 570166963, .comp 2157523]], .node 8679093429545052660 [.comp
    179951, .node 9666608283904116130 [.comp 570166963, .comp 2157523, .comp 530543131, .comp
    146423, .comp 21163, .node 10097464013611536906 [.comp 570166963, .comp 2157523]], .comp
    570166963, .comp 2157523, .comp 530543131, .comp 4206611, .comp 140663, .node
    9358303699023715523 [.node 11251912148809163040 [.comp 570166963, .comp 2157523, .comp
    530543131, .comp 146423], .comp 8088678277, .comp 2157523, .comp 530543131, .comp 146423,
    .comp 140663], .comp 3264073, .comp 142873, .comp 21163, .node 8989733578643664700 [.comp
    570166963, .comp 2157523], .comp 5441, .comp 307577], .comp 530543131, .comp 4206611, .comp
    140663, .comp 107485517, .node 4647318863556860202 [.node 5269675838475024786 [.comp
    8088678277, .comp 2157523, .comp 530543131], .comp 570166963, .comp 2157523, .comp
    530543131, .comp 140663], .comp 3264073, .comp 142873, .node 4611686018427387903 [], .comp
    5441, .comp 307577], .comp 4206611, .comp 140663, .comp 107485517, .node
    2305843009213693951 [.node 2374545922460033663 [.comp 530543131], .comp 140663], .comp
    3264073, .comp 142873, .comp 5441, .comp 307577], .comp 23933983, .comp 5689, .comp
    1589590139, .node 1601555692103331044 [], .hole, .hole, .comp 3264073, .comp 142873, .comp
    3456227, .prune, .comp 14347, .comp 949973, .comp 5764721, .comp 13751, .comp 5441, .comp
    307577, .comp 15649, .comp 13099, .comp 21529, .comp 37353083, .comp 894713899, .comp 8849,
    .comp 7302187, .comp 30097]

theorem ok34 : chk 65537 [a15, a16, a14, a17] 64 c34 a34.1 a34.2.1 a34.2.2.1 a34.2.2.2 = true := by
  decide +kernel

noncomputable def a35 : ℕ × ℕ × ℕ × List ℕ :=
  (17012213334678692956598618200163915942724154630945007255098951146620501020809795583668971044663131965735072289678981417685814669654669469333093072502784,
    16928649824270130958346755983981350843234506882141326547097500780304180757155747564770037278296181378708289809793201462051064401442850608514063690992799,
    70369817919487, [607, 16381, 116916223, 2147483647, 4295032831, 17180131327, 34360131583, 274881314803, 4259499997183, 4398113619967, 70369817919487])

noncomputable def c35 : Cert :=
  .node 2547876972225843 [.comp 31226411, .comp 31489, .comp 2167447, .comp 7331, .comp 12041,
    .comp 5416303, .comp 8338021, .node 3472529585808249 [.comp 9014141, .comp 6551, .comp
    7331, .comp 12041, .comp 3456227], .comp 17911, .comp 1107269, .comp 314339, .comp 644383,
    .comp 23933983, .comp 3456227, .node 4353068299190993 [.comp 9014141, .comp 7331, .comp
    12041, .comp 5416303, .comp 8338021, .node 7543761277466131 [.comp 9014141, .node
    8425856820423355 [.node 9007199254740991 [.comp 6361], .node 8945190079261235 [.node
    9479055098232124 [.comp 6361, .node 10067651629135176 [], .comp 358703, .node
    9508348347989014 [.node 10137853285638018 [], .comp 358703]]]], .node 8425826754098805 [],
    .comp 6551, .comp 7331, .node 7899226675639642 [.node 8945153933293499 []], .comp 12041],
    .comp 1107269, .comp 644383, .comp 47033281, .comp 5689], .node 15810202498853961 [.comp
    6361, .comp 9014141, .node 18014398509481983 [.comp 6361, .node 19978116550988521 [.node
    20107007681140599 [], .node 20107032860493642 [.node 20254039820981311 []]], .node
    21289730182955815 [.comp 6361, .node 24051588476196451 [.node 24507829804741033 [], .node
    24507865134110733 [.node 25038712785081258 []]], .node 22785744410349209 [.node
    25869411332536093 [.node 26511576175932824 [], .node 26511617518489063 [.node
    27268140803809462 []]], .node 23146348769513781 [], .node 24507891631597373 [.node
    27984476430974050 [.node 28872139280404491 [], .node 28872188312924891 [.node
    29933378527668743 []]], .node 25038781115663869 []]], .node 21519871162974371 [], .node
    22785739829824285 [.node 25869405739072733 [.node 26511569974959118 [], .node
    26511611317496017 [.node 27268133857991074 []]], .node 23146343764821608 []]], .node
    18868242250784399 [.node 21289798166339628 [.node 21519915867697451 [], .node
    21519944710061616 [.node 21784849087554261 []]], .node 18924288735017350 [], .node
    20107051745329559 [.node 22785817703169034 [.node 23146395482490470 [], .node
    23146428849439677 [.node 23565970435927425 []]], .node 20254087326407417 []]], .node
    18868238925143986 [.node 21289794167519204 [.node 21519911541627581 [], .node
    21519940383980150 [.node 21784844377234017 []]], .node 18924285180501404 []], .node
    20107007681755318 [.comp 6361, .node 22785764260453486 [.node 23146337091004728 [], .node
    23146370457785586 [.node 23565906125367113 []]], .node 24507829805603551 [.comp 6361, .node
    27984400062802941 [.node 28872053474546817 [], .node 28872102506775776 [.node
    29933280872790846 []]], .comp 358703, .node 26511576176942145 [.node 30476105613818400
    [.node 31694059146367703 [], .node 31694118232027514 [.node 33175958113369721 []]], .comp
    358703, .node 27268140804940019 []], .node 25038712786034505 []], .comp 358703, .node
    21519915868401597 [.node 24507919894731629 [.node 25038773305937002 [], .node
    25038812351879404 [.node 25664202256331375 []]], .comp 358703, .node 21784849088320950 []],
    .node 20254039821644037 []]], .comp 31489, .node 17758325823355644 [], .node
    18014398509481983 [.comp 6361, .node 19978041426993597 [.node 20106927108433771 [], .node
    20106952287585017 [.node 20253952955905761 []]], .node 18868171300186336 [.node
    21289712853858827 [.node 21519823573567049 [], .node 21519852415683817 [.node
    21784748595701480 []]], .node 18924212901511155 [], .node 20106971172269585 [.node
    22785719979762575 [.node 23146288709958455 [], .node 23146322076599825 [.node
    23565852840012555 []]], .node 20254000460924387 []]], .node 18868167974570934 [.node
    21289708855070451 [.node 21519819247534285 [], .node 21519848089639457 [.node
    21784743885424693 []]], .node 18924209347023696 []]], .comp 1762517, .comp 2167447, .comp
    7331, .node 16648467630742739 [.node 18014398509481983 [], .node 17722344225641719 [.node
    18868224513220189 [.node 18924246078504936 [], .node 18924269776728468 [.node
    18988166149913815 []]]]], .node 16648461761953471 [.node 18014398509481983 []], .node
    17758325823865109 [.comp 6361, .node 18868185712028843 [.node 18924204607071836 [], .node
    18924228305191501 [.node 18988121614389151 []]], .node 20106927109048485 [.comp 6361, .node
    22785666537505433 [.node 23146230319011422 [], .node 23146263685484445 [.node
    23565788530094069 []]], .comp 358703, .node 21519823574271188 [.node 24507806841723188
    [.node 25038648360978877 [], .node 25038687406531597 [.node 25664062787576512 []]], .comp
    358703, .node 21784748596468163 []], .node 20253952956568481 []], .comp 358703, .node
    18014398509481983 [.node 20106991315320355 [.node 20253995031421519 [], .node
    20254022177059605 [.node 20423248914276865 []]], .comp 358703]], .comp 12041, .comp
    5416303, .comp 8338021, .prune, .comp 17911, .comp 1107269, .comp 314339, .comp 644383,
    .comp 23933983, .comp 5689], .comp 949973, .comp 21529]

theorem ok35 : chk 65537 [] 64 c35 a35.1 a35.2.1 a35.2.2.1 a35.2.2.2 = true := by
  decide +kernel

noncomputable def a36 : ℕ × ℕ × ℕ × List ℕ :=
  (46946595839455245261178039257099783824415230860066299457844749396887315326711204138582921267973718016,
    46715995489598936036890712432441729105232487692274586174969262417979676001333612258122493340164477019,
    34360131583, [607, 16381, 1048573, 116916223, 2079833983, 2147483647, 4295032831, 17180131327, 34360131583])

noncomputable def c36 : Cert :=
  .node 7090914137665 [.comp 13367, .node 8094837509945 [.comp 21521], .prune, .comp 204331,
    .comp 13807, .node 7506743452002 [.node 8733171791169 [.comp 21521], .node 8022218144775
    [.node 8796093022207 [.comp 21521], .comp 21521], .comp 21521], .node 60942125311037 [.comp
    13367, .node 122976494567519 [.node 140516742122939 [.node 136914892856162 []], .node
    130479902964321 [.node 140737488355327 [.comp 17911, .comp 314339, .node 140737488355327
    [.comp 17911, .comp 314339]], .node 125505396076879 []], .comp 559201, .node
    147200807731373 [.node 172393806796571 [.comp 31489, .comp 2167447, .node 166852798967048
    [], .node 172835268197620 [.comp 31489, .comp 2167447], .comp 949973], .comp 31489, .comp
    2167447, .node 160080016882429 [.node 188923501986654 [.comp 31489, .comp 2167447, .node
    190865517122716 [.comp 31489, .comp 2167447], .comp 949973], .comp 31489, .comp 2167447,
    .node 158907137168423 [.comp 31489, .comp 2167447]], .node 144114560965731 [.comp 31489,
    .comp 2167447]], .comp 21521, .node 117813006515909 [], .comp 2255867, .comp 69193], .comp
    204331, .comp 13807, .node 118028030773834 [.node 1199989372280189 [.hole, .comp 9014141,
    .comp 31489, .comp 2167447, .comp 7331, .node 2398011597644705 [.hole, .comp 9014141, .comp
    31489, .node 2766239135927687 [.comp 7331, .comp 12041, .comp 8338021, .comp 47033281],
    .comp 2167447, .comp 7331, .comp 12041, .comp 5416303, .comp 8338021, .node
    3268281234578591 [.comp 9014141, .comp 6551, .node 3992642277991824 [.comp 7331, .comp
    12041], .comp 7331, .comp 12041, .comp 3456227], .comp 17911, .comp 1107269, .comp 314339,
    .comp 644383, .comp 23933983, .comp 3456227, .node 14822461832878271 [.comp 6361, .comp
    31226411, .node 17758893457594885 [.comp 6361, .node 18868788820598769 [.node
    18924849221965201 []], .node 20107612009628121 [.comp 6361, .node 22786497223822800 [.node
    23147137928240546 []], .node 21520608113346554 [.node 24508767842362673 [.node
    25039710451461638 []], .node 23147196324581586 [.node 26512667672769821 [.node
    27269317100369791 []]]], .node 21520603786998360 [.node 24508762542900985 [.node
    25039704594518846 []]]], .node 18014398509481983 [.node 20107676220274179 [.node
    20254733424306343 []], .node 18924890696802232 [.node 21520677339093383 [.node
    21785646790121391 []]]], .node 18014398509481983 [.node 20107672443368286 [.node
    20254729352431756 []]], .node 18924849222543797 [.comp 6361, .node 21520626861953803 [.node
    21785591829372438 []], .node 23147137929055205 [.comp 6361, .node 26512595318199273 [.node
    27269236054457289 []], .comp 358703, .node 25039710452414961 [.node 28873355348243099
    [.node 29934706721231025 []], .comp 358703]], .comp 358703, .node 20254733424969114 [.node
    23147223019511989 [.node 23566845110175548 []], .comp 358703]]], .comp 31489, .node
    16648931312531862 [], .node 17758826676441480 [.comp 6361, .node 18868717865890102 [.node
    18924773383966976 []], .node 18014398509481983 [.node 20107595642209339 [.node
    20254646553281282 []], .node 18924814858471601 [.node 21520585038431316 [.node
    21785546290909011 []]]], .node 18014398509481983 [.node 20107591865333717 [.node
    20254642481441623 []]]], .comp 1762517, .hole, .comp 2167447, .comp 7331, .node
    15539037253707571 [.node 17722914313030915 [], .node 16457027154578751 [.node
    18014398509481983 []]], .node 15539031775841341 [.node 17722907187233673 []], .node
    16648931313009514 [.comp 6361, .node 18014398509481983 [], .node 18924773384545567 [.comp
    6361, .node 21520534561724721 [.node 21785491330667133 []], .comp 358703, .node
    20254646553944047 [.node 23147116239345127 [.node 23566727505531161 []], .comp 358703]],
    .comp 358703, .node 17722914313610841 [.node 18924833817852623 [.node 18988771864717547
    []], .comp 358703]], .comp 12041, .comp 5416303, .comp 8338021, .prune, .comp 17911, .comp
    1107269, .comp 314339, .comp 644383, .comp 47033281, .comp 5689], .comp 949973, .comp
    21529], .comp 12041, .comp 559201, .comp 5416303, .node 1384466723091250 [.comp 31226411,
    .comp 6551, .comp 7331, .comp 12041, .comp 96552083], .comp 17911, .comp 1107269, .comp
    314339, .comp 644383, .comp 23933983, .prune, .comp 21521, .comp 3456227, .node
    1451126345610563 [.comp 9014141, .comp 7331, .comp 12041, .comp 5416303, .node
    1752307172369187 [.comp 9014141, .comp 6551, .comp 7331, .comp 12041], .comp 1107269, .comp
    644383, .comp 23933983], .node 2043550076588982 [.comp 9014141, .comp 31489, .comp 1762517,
    .comp 2167447, .comp 7331, .comp 12041, .comp 5416303, .node 2496836620397696 [.comp
    9014141, .comp 6551, .comp 1762517, .comp 7331, .comp 12041], .comp 17911, .comp 1107269,
    .comp 314339, .comp 644383, .comp 47033281], .comp 4622693, .comp 949973, .comp 69193,
    .comp 21529], .node 135511681221515 [.node 131036429094511 []], .node 125087776426796
    [.node 140737488355327 [.comp 17911, .comp 314339, .node 140737488355327 [.comp 17911,
    .comp 314339]], .node 119124103375175 []], .comp 559201, .node 141818547947127 [.node
    167720624734233 [.comp 31489, .node 166852798967048 [], .node 167793297571123 [.comp
    31489], .comp 949973], .comp 31489, .node 154819092355141 [.node 184647285066267 [.comp
    31489, .node 186302953068888 [.comp 31489], .comp 949973], .comp 31489, .node
    152617576666065 [.comp 31489]], .node 140737488355327 []], .comp 21521, .node
    112065639368333 [], .comp 4622693, .comp 69193], .comp 18719, .comp 559201, .node
    66414456391085 [], .comp 21521, .comp 4622693, .comp 69193], .node 7472160728173 [.node
    8704539850351 [.comp 21521], .comp 21521], .comp 18719, .comp 148139, .comp 21521, .prune]

theorem ok36 : chk 65537 [a35, a34, a33] 64 c36 a36.1 a36.2.1 a36.2.2.1 a36.2.2.2 = true := by
  decide +kernel

noncomputable def a37 : ℕ × ℕ × ℕ × List ℕ :=
  (960181732505093086437792959243297053369939045311304839656660063371888731416636061518921728,
    955465347039100183038901662709544375791905743859472377080129936341943325588807139570452559,
    10183886653, [16381, 1048573, 116916223, 2079833983, 2147483647, 10183886653])

noncomputable def c37 : Cert :=
  .node 768114574279 [.prune, .node 42637699694875 [.comp 13367, .node 75703377604565 [.node
    83158489671489 [], .node 231055998080331 [.node 281474976710655 [.comp 31489, .comp
    2167447, .node 281474976710655 [], .comp 17911], .comp 31489, .comp 180797, .comp 2167447,
    .node 2638636966855501 [.prune, .comp 9014141, .comp 31489, .comp 180797, .comp 2167447,
    .comp 12041, .comp 559201, .comp 5416303, .comp 8338021, .node 3967000647699709 [.comp
    9014141, .comp 6551, .comp 12041], .comp 17911, .comp 1107269, .comp 23933983, .prune],
    .comp 559201, .comp 17911, .node 481303811289581 [.node 664194083685697 [.comp 9014141,
    .comp 31489, .comp 2167447], .comp 9014141, .comp 31489, .comp 2167447], .node
    281474976710655 [.node 351191840721481 [.comp 9014141, .comp 31489, .comp 2167447], .comp
    31489, .comp 2167447]], .node 118029124337632 [.node 137206860466528 [], .comp 559201,
    .node 144467561142265 [.node 173821493450553 [.comp 31489, .comp 2167447], .comp 31489,
    .comp 2167447]], .comp 62907487, .node 87384939580716 [.node 98505248406963 []], .node
    76230126404441 [.node 84557321610579 []]], .node 70368744177663 [.comp 180797, .node
    108191518037239 [.node 125770460893767 [], .comp 180797, .comp 559201, .node
    140737488355327 [.node 159332365472595 [.comp 31489]]], .comp 559201, .node 79439759457024
    [.node 89548834774326 []], .node 70368744177663 []], .node 71053080650901 [.node
    248786333798831 [.node 290947794391159 [.comp 9014141, .comp 31489, .comp 2167447, .node
    291770288424806 [.comp 31226411], .comp 17911], .comp 31489, .comp 2167447, .prune, .node
    7664878391145778 [.prune, .comp 9014141, .node 8725613111597107 [.node 9326740654691897
    [.comp 6361, .node 9972087155957717 [], .comp 95549], .comp 95549], .comp 31489, .node
    8725576261744144 [.comp 95549], .comp 2167447, .comp 95549, .comp 12041, .comp 559201,
    .comp 5416303, .comp 8338021, .node 57342508297093311 [.comp 6361, .comp 9014141, .node
    102037931889235103 [.comp 6361, .node 162546135445644197 [.node 174873115917141715 [],
    .node 226376022471781245 [.node 251019053481404797 [], .comp 14249, .comp 17417, .node
    246814454732865350 [.node 276398936742009647 [], .comp 14249]], .comp 14249, .comp 17417,
    .node 172822097320421133 [.node 186824066005880435 [], .comp 14249]], .node
    344862697735276291 [.comp 6361, .node 372735499109187422 [], .prune, .node
    396030979401998055 [.node 430853786511625259 [], .comp 26881], .comp 26881, .comp 14249,
    .comp 17417, .comp 95549, .node 394648202502030706 [.node 431580431156792773 [], .node
    458553553318835311 [.node 505896639008066423 [], .comp 26881], .comp 26881, .comp 14249]],
    .comp 17417, .comp 95549, .node 103474925806954523 []], .node 74068475354642293 [.node
    85831714263137592 [.comp 17417, .node 85860651379097807 []], .comp 17417], .node
    102035580276760684 [.comp 6361, .node 162540540935127086 [.node 174866640708587007 [],
    .node 226365171621338497 [.node 251005711693356855 [], .comp 14249, .comp 17417, .node
    246801556143122375 [.node 276382760744775835 [], .comp 14249]], .comp 14249, .comp 17417,
    .node 172815773108781441 [.node 186816675533395069 [], .comp 14249]], .comp 17417, .comp
    95549, .node 103472334761304400 []], .comp 6551, .comp 17417, .comp 95549, .comp 12041],
    .comp 17911, .comp 1107269, .comp 47033281, .prune, .comp 5689], .comp 559201, .comp 17911,
    .node 562949953421311 [.node 805668451763073 [.comp 9014141, .comp 31489, .comp 2167447],
    .comp 9014141, .comp 31489, .comp 2167447], .node 292760487568368 [.node 393855105725529
    [.comp 31226411, .comp 31489, .comp 2167447], .comp 9014141, .comp 31489, .comp 2167447]],
    .node 78234351135716 [], .node 228045937995000 [.node 281474976710655 [.comp 31489, .node
    281474976710655 [], .comp 17911], .comp 31489, .comp 180797, .node 7110634000016515
    [.prune, .comp 31226411, .node 8093604669018306 [.node 9007199254740991 [.comp 6361, .comp
    95549], .comp 95549], .comp 31489, .node 8093570525166386 [.comp 95549], .comp 180797,
    .comp 95549, .comp 12041, .comp 559201, .comp 5416303, .comp 8338021, .node
    52870965992006645 [.comp 6361, .comp 9014141, .node 94124719753558221 [.comp 6361, .node
    149748034904806336 [.node 160893146229933100 [], .node 207143607577327923 [.node
    229095604151786963 [], .comp 14249, .node 225358233356757838 [.node 251584943099877847 [],
    .comp 14249]], .comp 14249, .node 158259002317179292 [.node 171670403764732690 [], .comp
    14249]], .node 311656300277307541 [.comp 6361, .node 335866896080501807 [], .prune, .node
    358257597828740239 [.node 388432405148210407 [], .comp 26881], .comp 26881, .comp 14249,
    .comp 95549, .node 354801970759689976 [.node 386521127012497167 [], .node
    412288639740056888 [.node 452765655562519456 [], .comp 26881], .comp 26881, .comp 14249]],
    .comp 95549, .node 94867558891447571 []], .node 72057594037927935 [.node 79322250169036893
    []], .node 94122575810768254 [.comp 6361, .node 149742970131122567 [.node
    160887299516941433 [], .node 207133916429434264 [.node 229083750190376928 [], .comp 14249,
    .node 225346762992167433 [.node 251570647674508245 [], .comp 14249]], .comp 14249, .node
    158252941434090132 [.node 171663747562832065 [], .comp 14249]], .comp 95549, .node
    94865213447332607 []], .comp 6551, .comp 95549, .comp 12041], .comp 17911, .comp 1107269,
    .comp 47033281, .prune, .comp 5689], .comp 559201, .comp 17911, .node 522056338918960
    [.node 748046030623343 [.comp 9014141, .comp 31489], .comp 9014141, .comp 31489], .node
    281474976710655 [.node 361013292997936 [.comp 9014141, .comp 31489], .comp 31489]], .node
    112278977083209 [.node 131328203216121 [], .comp 559201, .node 140737488355327 [.node
    168358478082949 [.comp 31489]]], .node 228055677159677 [.prune, .node 281474976710655
    [.comp 31489, .node 281474976710655 [], .comp 17911], .comp 31489, .prune, .comp 559201,
    .comp 17911, .node 522112486702742 [.node 748134708633563 [.comp 9014141, .comp 31489],
    .comp 31226411, .comp 31489]], .comp 559201, .node 81846289875925 [.node 92618654295033
    []], .node 71123584148431 [.node 79120371028163 []]], .node 54687170304891 [.comp 559201,
    .node 59343489563851 []], .prune, .node 70368744177663 [.node 231065162851789 [.node
    281474976710655 [.comp 31489, .comp 2167447, .node 281474976710655 [], .comp 17911], .comp
    31489, .comp 2167447, .prune, .comp 559201, .comp 17911, .node 481347195952487 [.node
    664259000257987 [.comp 9014141, .comp 31489, .comp 2167447], .comp 9014141, .comp 31489,
    .comp 2167447]], .node 211802658031781 [.node 267678982364861 [.comp 31489, .comp 17911],
    .comp 31489, .comp 180797, .comp 559201, .comp 17911, .node 437555146450085 [.node
    616761166357229 [.comp 9014141, .comp 31489], .comp 9014141, .comp 31489]], .comp 559201,
    .node 79441059429369 [.node 89550486656456 []]], .comp 18719, .comp 559201, .comp 148139,
    .node 44374615959745 [], .node 39205324556703 []], .node 892863181307 [.comp 18719], .comp
    18719, .comp 148139]

theorem ok37 : chk 65537 [] 64 c37 a37.1 a37.2.1 a37.2.2.1 a37.2.2.2 = true := by
  decide +kernel

noncomputable def a38 : ℕ × ℕ × ℕ × List ℕ :=
  (18516337080236254974883544586721362968966305197836646386902962496602112,
    18425385362534697479070893610239547031807910915829359441885394893514661,
    2147477503, [607, 16381, 262147, 116916223, 2079833983, 2147477503])

noncomputable def c38 : Cert :=
  .node 68719476735 [.prune, .node 274877906943 [.node 811205513721 [.node 7092417427764 [.comp
    13367, .node 8096796659773 [.node 8706968093362 [.comp 21521], .comp 306253, .comp 21521],
    .node 7473949997717 [.comp 21521], .comp 204331, .comp 13807, .node 7508568679991 [.node
    8735452152536 [.node 8796093022207 [.comp 21521], .comp 306253, .comp 21521], .node
    8024468124793 [.comp 21521], .comp 306253, .comp 21521], .comp 306253, .comp 18719, .comp
    148139, .node 7474164027366 [.comp 13367, .node 8707258568872 [.node 8796093022207 [.comp
    21521], .comp 21521], .node 7981633595439 [.comp 21521], .comp 13807, .node 8024737276269
    [.node 8796093022207 [.node 9458229534086 [.comp 180797, .comp 21521], .comp 21521], .node
    8724762395142 [.comp 21521], .comp 21521], .comp 21521], .comp 21521, .prune], .comp
    204331, .node 6547838341518 [.comp 13367, .node 7475258358394 [.comp 21521], .prune, .comp
    204331, .comp 13807, .node 6884050144445 [.node 8026113485801 [.comp 21521], .comp 21521],
    .comp 18719, .comp 148139, .comp 21521, .prune], .comp 18719, .comp 148139, .prune, .node
    1150151999228 [.node 1245427998811 [], .comp 204331]], .node 435955824519 [.comp 148139,
    .node 514321891244 []], .node 399630202029 [.node 811196381752 [.comp 204331, .comp 18719,
    .comp 148139, .node 1150131973006 [.node 1245402169249 [], .comp 204331]], .comp 148139,
    .node 467571423425 []], .comp 148139, .node 568554197466 [.node 2103291392413 [.comp
    204331, .comp 18719, .comp 148139], .comp 204331, .node 1928110906405 [.prune, .comp
    204331, .comp 18719, .comp 148139], .comp 18719, .comp 148139], .prune, .prune, .prune,
    .node 278250373961 []], .node 92847831479 [.node 115471277247 [.node 109116382581 []],
    .node 105848953503 [.node 134272947519 [.node 129712591133 []], .node 98205041737 []],
    .node 117115276159 [.node 138489705483 [], .node 137438953471 [.node 166441759728 []]],
    .node 84748365807 []], .node 82691015974 [.node 81455243264 []], .node 75173807730 [.node
    92847700970 [.node 84748232912 []]], .node 81282349561 [.node 101404481061 [], .node
    92186127741 [.node 117115068513 []]], .node 101543642465 [.node 143504974890 [.node
    193233840699 [], .node 177131812295 [.node 252370309180 []]], .node 131064171711 [], .node
    119149641032 [.node 143504663124 []]], .node 158846631251 [.node 320584563749 [.node
    595865687441 [.comp 18719, .comp 148139], .comp 148139], .node 237490461805 [], .node
    691338490467 [.prune, .node 38861888320968 [.comp 13367, .node 70368744177663 [.node
    214553238864711 [.node 271714473671187 [.comp 31489, .comp 2167447, .comp 17911], .comp
    31489, .comp 180797, .comp 2167447, .node 249072326982370 [.node 295484456082219 [.comp
    9014141, .comp 31489, .comp 2167447, .node 296832287908213 [.comp 31226411], .comp 17911],
    .comp 31489, .comp 2167447, .comp 17911], .comp 559201, .comp 17911, .node 450684895204130
    [.node 636879000080867 [.comp 31226411, .comp 31489, .comp 2167447], .comp 9014141, .comp
    31489, .comp 2167447, .node 587892015946953 [.node 976959323722715 [.comp 9014141, .comp
    31489, .comp 316321, .comp 2167447], .comp 9014141, .comp 31489, .comp 316321, .comp
    2167447]]], .node 70368744177663 [], .comp 559201, .node 79863478841558 [.node
    90087621950404 [], .node 81079047840045 [.node 92982751183297 []]]], .node 69619388687792
    [.comp 180797, .comp 559201, .node 71876135210154 [.node 81077592739237 [], .node
    72069138504925 [.node 82649853170011 []]]], .node 70368744177663 [.node 231247776398995
    [.node 281474976710655 [.comp 31489, .comp 2167447, .node 281474976710655 [], .comp 17911],
    .comp 31489, .comp 2167447, .prune, .node 271856138232892 [.node 325115391480505 [.comp
    9014141, .comp 31489, .comp 2167447, .node 329769208599131 [.comp 9014141], .comp 17911],
    .comp 31489, .comp 2167447, .comp 17911], .comp 559201, .comp 17911, .node 540916247723219
    [.node 777942840312719 [.comp 9014141, .comp 31489, .comp 2167447], .comp 9014141, .comp
    31489, .comp 2167447, .node 718106616139605 [.node 1238865690241045 [.comp 9014141, .comp
    31489, .comp 316321, .comp 2167447], .comp 9014141, .comp 31489, .comp 316321, .comp
    2167447]]], .node 210217585249177 [.node 271843619053112 [.comp 31489, .comp 17911], .comp
    31489, .comp 180797, .node 247131349103965 [.node 298008436613086 [.comp 31226411, .comp
    31489, .node 299774600270649 [.comp 9014141], .comp 17911], .comp 31489, .comp 17911],
    .comp 559201, .comp 17911, .node 486778948010585 [.node 718026548235813 [.comp 9014141,
    .comp 31489], .comp 9014141, .comp 31489, .node 658196073206229 [.node 1143379318322827
    [.comp 9014141, .comp 31489, .comp 316321], .comp 9014141, .comp 31489, .comp 316321]]],
    .node 70368744177663 [], .comp 559201, .node 74065471298780 [.node 83874264510395 [], .node
    74555080700523 [.node 85935958362693 []]]], .comp 18719, .comp 559201, .comp 1855229, .node
    40055556653725 []], .comp 18719, .comp 148139]], .node 158900217853 [.node 320781056959
    [.node 596483063858 [], .node 549755813887 [.node 2199023255551 [.comp 13367]]], .node
    237598278418 [], .node 213839860739 [.node 320779343381 []]]]

theorem ok38 : chk 65537 [] 64 c38 a38.1 a38.2.1 a38.2.2.1 a38.2.2.2 = true := by
  decide +kernel

noncomputable def a39 : ℕ × ℕ × ℕ × List ℕ :=
  (18516390056053142028779577243135136892278184198073724310842603045126144,
    18425438078135912982552380564643437386219210854744094073023652244500389,
    2147483647, [607, 16381, 262147, 1048573, 116916223, 2079833983, 2147483647])

noncomputable def c39 : Cert :=
  .node 74537122239 [.node 285185592577 [.node 878766401397 [.node 7635213179065 [.comp 13367,
    .node 8716010989294 [.node 8796093022207 [.node 8796093022207 [], .comp 21521], .comp
    306253, .comp 21521], .node 8093421294701 [.comp 21521], .comp 204331, .comp 13807, .node
    8130893694919 [.node 8796093022207 [.node 9360121661271 [.comp 180797, .node 9403192093953
    [.comp 180797], .comp 21521], .node 8796093022207 [], .comp 306253, .comp 21521], .node
    8731523435186 [.comp 21521], .node 8731547596417 [.node 9360133692873 [.node 10074836933659
    [.comp 180797, .comp 21521], .comp 306253, .comp 21521], .node 8796093022207 [.comp 21521],
    .comp 306253, .comp 21521], .comp 306253, .comp 21521], .hole, .node 8093442053548 [.node
    8796093022207 [.node 9338564923190 [.comp 180797, .comp 21521], .comp 306253, .comp 21521],
    .node 8702765847945 [.comp 21521], .comp 306253, .comp 21521], .comp 306253, .comp 18719,
    .comp 148139, .node 8093652967875 [.comp 13367, .node 8796093022207 [.node 9380138797346
    [.comp 180797, .node 9428296627841 [.comp 180797], .comp 21521], .node 8796093022207 [],
    .comp 21521], .node 8703030039013 [.comp 21521], .comp 13807, .node 8731793080254 [.node
    9403458514556 [.node 10180851491023 [.comp 180797, .node 10305654651664 [.comp 180797],
    .comp 21521], .node 9453673900183 [], .comp 21521], .node 8796093022207 [.node
    8796093022207 [], .comp 21521], .node 8796093022207 [.node 10180866741801 [.node
    11098382054989 [.comp 180797, .comp 21521, .comp 2255867], .comp 21521], .node
    9453650049144 [.comp 180797, .comp 21521], .comp 21521], .comp 21521], .node 8703056043133
    [.node 9380151743545 [.node 10153537440445 [.comp 180797, .comp 21521], .comp 21521], .node
    8796093022207 [.comp 21521], .comp 21521], .comp 21521], .comp 21521, .prune], .comp
    204331, .node 1001965536915 [.comp 204331, .comp 18719], .hole, .comp 18719, .comp 148139,
    .prune, .node 1254623886495 [.node 1364050710401 [], .comp 204331, .node 1549256164351
    [.node 1719601729901 [], .comp 204331]]], .node 472274047304 [.node 502334660731 [], .comp
    148139, .node 549755813887 [.node 561060360327 [.comp 204331]]], .node 286160783767 [],
    .node 435949670097 [.node 878756509321 [.comp 204331, .node 1001952676783 [.comp 204331,
    .comp 18719], .comp 18719, .comp 148139, .node 1254602042751 [.node 1364024890156 [], .comp
    204331, .node 1549222856649 [.node 1719560695044 [], .comp 2690557]]], .node 460478789066
    [], .comp 148139, .node 514312546679 [.node 549755813887 []]], .comp 148139, .node
    620219588290 [.node 2199023255551 [.comp 13367, .comp 204331, .node 2994156654178 [.comp
    13367, .comp 204331, .comp 13807, .comp 18719, .node 2829971626200 [.comp 13367, .comp
    13807]], .comp 18719, .comp 148139, .node 2198645763584 []], .comp 204331, .node
    684579085741 [.comp 204331, .comp 18719], .node 2103148147998 [.prune, .comp 204331, .node
    2764013600201 [.comp 13367, .comp 204331, .comp 13807, .comp 18719], .comp 18719, .comp
    1855229], .comp 18719, .comp 148139], .prune, .prune, .prune, .node 306069738278 [.node
    309582302954 []]], .node 101287973923 [.node 125093081842 [.node 120027148405 []], .node
    115470845474 [.node 137438953471 [.node 137438953471 []], .node 109115919915 []], .node
    127761213333 [.node 150029360887 [], .node 138489084413 [.node 180310240414 []]], .node
    94164260236 []], .node 90207929339 [.node 82816201801 []], .comp 9241, .node 82690774421
    [.node 101287831552 [.node 94164112577 []], .node 81455243264 []], .node 89410100406 [.node
    110622390935 [], .node 101404117807 [.node 127760986814 []]], .node 111697251170 [.node
    156549521229 [.node 209334415297 [], .node 193232631571 [.node 273397338144 []]], .node
    137438953471 [], .node 131063564886 [.node 156549181126 []]], .node 176494181895 [.node
    352635489493 [.node 650011840161 [.node 721056983304 [.comp 18719], .comp 18719, .comp
    148139], .node 362900662118 [], .comp 148139], .node 261235375219 [], .hole], .node
    176553721163 [.node 352851622790 [.node 650685293079 [.node 721885789636 []], .node
    363152472129 [], .node 596470495341 [.node 2283718372014 [.comp 13367, .node 3492817801884
    [.comp 13367]], .node 661739689214 []]], .node 261353969740 [], .node 237596084743 [.node
    352849737935 [.node 363150275967 []]]]]

theorem ok39 : chk 65537 [a9, a36, a37] 64 c39 a39.1 a39.2.1 a39.2.2.1 a39.2.2.2 = true := by
  decide +kernel

noncomputable def a40 : ℕ × ℕ × ℕ × List ℕ :=
  (8902795714793097146970911591144268449921772793686905342394368,
    8859065441347150773558109330228953678851352298453794156456667,
    2147477503, [607, 16381, 262147, 16248703, 116916223, 2147477503])

noncomputable def c40 : Cert :=
  .node 29042340784 [.node 70899146061 [.node 260799394971 [.node 581240459223 [.node
    1604771752987 [.comp 204331, .comp 18719, .comp 148139, .node 1512882710314 [], .node
    4275768448493 [.comp 13367, .node 5199021976877 [.comp 13367, .node 5719061857879 [.node
    5865867125450 [], .comp 306253], .node 5279125965355 [], .comp 13807, .comp 306253], .comp
    204331, .comp 13807]], .comp 204331, .node 1490192608656 [.prune, .comp 204331, .comp
    18719, .comp 148139, .node 1386857679214 [], .node 3947223512759 [.comp 13367, .node
    4799629959321 [.comp 13367, .node 5279778688228 [], .comp 13807], .comp 204331, .comp
    13807]], .comp 18719, .comp 148139, .prune, .node 739480052908 [.node 748654131905 [],
    .comp 204331]], .node 370382143034 [.comp 148139, .node 414356856394 []], .node
    341893912510 [.node 581236131555 [.comp 204331, .comp 18719, .comp 148139, .node
    739472464407 [.node 748645646869 [], .comp 204331]], .comp 148139, .node 379830758523 []],
    .node 478059265627 [.node 1051013909881 [.comp 204331, .comp 18719, .comp 148139], .node
    970188456049 [.prune, .comp 204331, .comp 18719, .comp 148139], .comp 148139], .node
    3211470820146 [.comp 13367, .prune, .prune, .comp 204331, .comp 13807, .prune, .comp 18719,
    .comp 148139, .node 3047126661053 [.comp 13367, .comp 13807]], .prune, .prune, .node
    274877906943 []], .node 95202901745 [.node 116597044870 [.node 110866503195 []], .node
    107628309340 [.node 134098923539 [.node 129921242735 []], .node 100788012115 []], .node
    118229264959 [.node 137971731475 [], .node 137438953471 [.node 163172165827 []]], .node
    87896712623 []], .node 85349420945 [.node 81455243264 []], .comp 9241, .node 78237123643
    [.node 95202775966 [.node 87896583966 []]], .node 84225937261 [.node 103404036584 [], .node
    94787260231 [.node 118229070979 []]], .node 103721740396 [.node 142474574000 [.node
    186583007215 [], .node 172231154283 [.node 235839067363 []]], .node 131145373673 [], .node
    120216957183 [.node 142474292303 []]], .node 155686645407 [.node 283752506045 [.node
    495566613662 [.comp 148139], .comp 1855229], .node 221416561767 [], .node 532697073591
    [.prune, .node 1582868600573 [.comp 18719, .comp 148139], .comp 148139]], .node
    155732971765 [.node 283892431607 [.node 495957960551 [], .node 454633345600 [.node
    1046861002045 []]], .node 221501752197 [], .node 201366354675 [.node 283891211489 []]]],
    .node 42799033850 [.node 52651955907 [.node 60359495459 [], .node 55329691990 [.node
    64818238486 []], .node 59007814303 [.node 68719476735 [], .node 63124285356 [.node
    68851705071 []]]], .node 48264198874 [], .node 43876651295 [.node 50299607637 []], .node
    47318690221 [.node 54090378329 [], .node 49173205431 [.node 57385567721 []]], .node
    52905430047 [.node 67108546667 [.node 72700745007 [], .node 68719476735 [.node 79141147962
    []]], .node 61516015007 [], .node 55923823611 [.node 66795034899 []]], .node 62964040901
    [.node 76246276993 [.node 92508458382 []], .node 69260251333 [], .node 80466346250 [.node
    115580005455 [.node 137438953471 []], .node 100251461789 []]], .node 62971616791 [.node
    76256376458 [.node 92522086687 [], .node 84812094289 [.node 104214601573 []]], .node
    69268584765 [], .node 68719476735 [.node 76256288425 []]]], .node 34359738367 [.node
    34359738367 []], .node 30485002969 [], .node 33872139569 [.node 37259297480 [.node
    41333900105 [], .node 37576351201 [.node 42190196787 []]]], .node 34359738367 [.node
    40628775891 [.node 46076998113 []], .node 39798850017 [.node 50752713260 [.node 59548316985
    []], .node 45677338987 []]], .node 34359738367 [.node 40631930151 [.node 46081055093 [],
    .node 41473055669 [.node 47896435735 []]]]]

theorem ok40 : chk 65537 [] 64 c40 a40.1 a40.2.1 a40.2.2.1 a40.2.2.2 = true := by
  decide +kernel

noncomputable def a41 : ℕ × ℕ × ℕ × List ℕ :=
  (4451478516119680424508604611782465666405854231072962705883136,
    4429612981140776252953565159996282485707363363011246821794523,
    1073758207, [607, 16381, 262147, 1048573, 16248703, 116916223, 1073758207])

noncomputable def c41 : Cert :=
  .node 70895594953 [.prune, .node 260755354209 [.node 581038569735 [.node 1603343490375 [.comp
    204331, .node 2025232497817 [.comp 204331, .comp 18719, .node 1960565904261 []], .comp
    18719, .comp 148139, .node 1511401897255 [], .node 4264867291182 [.comp 13367, .node
    5182913720276 [.comp 13367, .node 5699575967847 [.node 5843668157719 [], .comp 306253],
    .node 5261139044753 [], .comp 13807, .node 5261148547743 [.node 5843679881613 [.node
    6023654874741 [], .comp 306253], .node 5356697508148 [], .comp 306253], .comp 306253],
    .comp 2690557, .comp 13807, .node 8796093022207 [.comp 13367, .node 9611628065127 [.node
    10425310320715 [.comp 180797, .comp 663599], .comp 306253, .comp 663599], .node
    16190063911010 [.comp 13367, .node 18763739266122 [.node 22136607283516 [.comp 180797,
    .comp 12837719], .comp 306253, .comp 663599], .node 17592186044415 [.comp 180797, .comp
    663599], .comp 13807, .comp 306253, .comp 663599], .node 8925072574223 [.comp 180797, .comp
    663599], .comp 204331, .comp 13807, .comp 306253, .comp 663599]]], .comp 204331, .node
    632456817552 [.comp 204331, .comp 18719], .node 1488866280449 [.prune, .comp 204331, .node
    1880648541487 [.comp 204331, .comp 18719, .node 1797266910829 []], .comp 18719, .comp
    1855229, .node 1385500172289 [], .node 3937159070935 [.comp 13367, .node 4784757503049
    [.comp 13367, .node 5261787327044 [], .comp 13807, .node 4823306425583 [.node 5357430658977
    []]], .comp 204331, .comp 13807, .node 8240118299808 [.comp 13367, .node 8926784191423 [],
    .node 14949841863219 [.comp 13367, .node 17592186044415 [], .comp 13807], .comp 204331,
    .comp 13807]]], .comp 18719, .comp 148139, .prune, .node 739126088163 [.node 748258367818
    [], .comp 2690557, .node 832384025889 [.node 853915433425 [], .comp 2690557]]], .node
    370300153798 [.node 381331024727 [], .comp 148139, .node 414245696647 [.node 434261122699
    []]], .node 341818228942 [.node 581034245073 [.comp 204331, .node 632451693617 [.comp
    204331, .comp 18719], .comp 18719, .comp 148139, .node 739118506925 [.node 748249891751 [],
    .comp 204331, .node 832374410873 [.node 853904394667 [], .comp 204331]]], .node
    349556522347 [], .comp 148139, .node 379728860136 [.node 394787164539 []]], .node
    477911305717 [.node 1050353981119 [.comp 204331, .node 1133657553187 [.comp 204331, .comp
    18719], .comp 18719, .comp 148139], .node 512311117898 [], .node 969579263707 [.prune,
    .comp 204331, .node 1099511627775 [.comp 204331, .comp 18719], .comp 18719, .comp 148139],
    .comp 148139], .node 3204805505261 [.comp 13367, .prune, .prune, .comp 204331, .comp 13807,
    .node 5574177914559 [.comp 13367, .node 6232427121209 [.comp 306253], .comp 204331, .comp
    13807, .comp 306253, .comp 18719, .node 5713184325877 [.comp 13367, .node 6478206241156 [],
    .comp 13807]], .prune, .comp 18719, .comp 148139, .node 3039928027479 [.comp 13367, .comp
    13807]], .prune, .prune, .node 274877906943 []], .node 95197032413 [.node 116588918479
    [.node 110857820186 []], .node 107620808019 [.node 134088174524 [.node 129909318677 []],
    .node 100780118427 []], .node 118220213225 [.node 137960352652 [], .node 137438953471
    [.node 163156250971 []]], .node 87890709022 []], .node 85344703659 [.node 81455243264 []],
    .prune, .prune, .node 78232799447 [.node 95196906650 [.node 87890580382 []]], .comp 7247,
    .prune, .node 84220925741 [.node 103397112523 [], .node 94780913145 [.node 118220019275
    []]], .node 103714140435 [.node 142461429331 [.node 186562198338 [], .node 172211945936
    [.node 235805822605 []]], .node 131134236267 [], .node 120206747831 [.node 142461147686
    []]], .node 155667811239 [.node 283695634381 [.node 495407620028 [.node 534381525939 [],
    .comp 148139], .node 284608256664 [], .comp 148139], .node 221381931499 [], .node
    532476640328 [.prune, .node 1581100496141 [.node 2140822246838 [.comp 18719], .comp 18719,
    .comp 148139], .node 549755813887 [.comp 18719], .comp 148139]], .node 155714126388 [.node
    283835503846 [.node 495798715745 [.node 534878015045 []], .node 284763112455 [], .node
    454487367846 [.node 1046151753061 [.node 1136241077873 []], .node 486259303420 []]], .node
    221467095278 [], .node 201334848033 [.node 283834284217 [.node 284761762081 []]]]]

theorem ok41 : chk 65537 [] 64 c41 a41.1 a41.2.1 a41.2.2.1 a41.2.2.2 = true := by
  decide +kernel

noncomputable def a42 : ℕ × ℕ × ℕ × List ℕ :=
  (8902821185968822994662432269947531010378078425548855879663616,
    8859090787409214566407236439815127968422665615587306264830683,
    2147483647, [607, 16381, 262147, 1048573, 16248703, 116916223, 2147483647])

noncomputable def c42 : Cert :=
  .node 31946513058 [.node 46689734098 [.node 57039452185 [.node 65389234319 [], .node
    60359461746 [.node 68719476735 []], .node 63924922769 [.node 68842074192 [], .node
    68719476735 [.node 74147728480 []]]], .node 52651699428 [], .node 48264175359 [.node
    55329383013 []], .node 51620241414 [.node 59007492166 [], .node 54090348795 [.node
    63123883192 []]], .node 57714829688 [.node 68719476735 [.node 78292818345 [], .node
    72700587019 [.node 85228582948 []]], .node 67108130012 [], .node 61515976807 [.node
    68719476735 []]], .node 68719476735 [.node 83177372665 [.node 100216981940 []], .node
    75556320915 [], .node 88512506435 [.node 126086396166 [.node 147899839529 []], .node
    109364567090 []]], .node 68719476735 [.node 83188390161 [.node 100231745785 [], .node
    92521809484 [.node 112898498577 []]], .node 75565411856 [], .node 69268415265 [.node
    83188294125 []]]], .node 34850696570 [.node 38068284478 [], .node 34895988889 [.node
    38445470254 []], .node 37259307958 [.node 41283338641 [], .node 37576362925 [.node
    42053644961 []]]], .comp 9241, .node 33872149094 [], .node 34359738367 [.node 40646414629
    [.node 45091414520 [], .node 41333882859 [.node 46409086035 []]]], .node 36332585609 [.node
    44691532527 [.node 50684542355 []], .node 40628592630 [], .node 44220814202 [.node
    55827795843 [.node 65502888852 []], .node 50752427289 []]], .node 36335108038 [.node
    44695002193 [.node 50689005005 [], .node 46081031513 [.node 53218073267 []]], .node
    40631746861 [], .node 36568654653 [.node 41472843495 []]]]

theorem ok42 : chk 65537 [] 64 c42 a42.1 a42.2.1 a42.2.2.1 a42.2.2.2 = true := by
  decide +kernel

noncomputable def a43 : ℕ × ℕ × ℕ × List ℕ :=
  (19119465180087301866234140039427635869715187789816045780847270272434176,
    19025550910284688167272165349454732243132564698255183319162310942116291,
    4295032831, [607, 16381, 1048573, 16248703, 116917561, 1073758207, 4295032831])

noncomputable def c43 : Cert :=
  .node 238771815669 [.node 549755813887 [.node 1480520741485 [.comp 2690557, .node 1942458130323
    [.comp 6133, .comp 204331, .node 2439788164973 [.comp 13367, .comp 6133, .comp 204331,
    .comp 13807, .comp 18719, .node 2424922921960 [.comp 13367, .comp 13807]], .comp 18719,
    .comp 148139, .node 1864265803655 []], .node 1867352628093 [.comp 204331, .comp 18719,
    .node 1782929143495 []], .comp 18719, .comp 148139, .node 1376963983121 [], .node
    3874590664423 [.comp 13367, .node 4692664685550 [.comp 13367, .node 5150629535525 [.node
    5232002310741 []], .node 4721403376901 [], .comp 13807, .node 4721411725843 [.node
    5232012563133 [.node 5333120867312 []], .node 4756367208695 []]], .comp 204331, .comp
    13807, .node 8888766814131 [.comp 13367, .node 10514962717529 [.node 10851631723375 [.node
    11087174949627 []], .node 11579743643407 [.comp 180797, .node 12095053685117 [.comp 180797,
    .node 12521999617188 [.comp 180797]], .node 11893400568763 [.comp 180797]], .node
    10689030261951 []], .comp 6133, .node 9020019325374 [.node 9043043281761 []], .node
    18762622984046 [.comp 13367, .node 24720265366479 [.node 28222226998251 [.node
    32195250877354 []], .node 31538015317042 [.comp 180797, .node 35184372088831 [.comp 180797,
    .node 40813173871293 [.comp 180797]], .node 35184372088831 [.comp 180797]], .node
    27716142475896 []], .node 20894458827222 [.node 23189688967026 []], .node 22818631223239
    [.comp 180797, .node 26051188354811 [.comp 180797, .node 29718565446494 [.comp 180797]],
    .node 25584036898012 [.comp 180797]], .comp 13807, .node 20592874207374 [], .node
    22818720605390 [.node 31538172925204 [.node 35184372088831 [], .node 39762983849999 [.comp
    180797, .node 49678474018578 [.comp 180797]]], .node 26051304855083 [], .node
    29112037110329 [.comp 180797, .node 34587500136816 [.comp 180797]]]], .node 9706105813181
    [.comp 180797, .node 9947313475766 [.comp 180797, .node 10079232331531 [.comp 180797]],
    .node 9798262600246 [.comp 180797]], .comp 204331, .comp 13807, .node 8897290970123 [],
    .prune, .node 9706121985068 [.node 11579764890842 [.node 12095078797413 [], .node
    12884495130616 [.comp 180797, .node 13660336243390 [.comp 180797]]], .node 9947332005573
    [], .node 10688997229215 [.comp 180797, .node 11087136179420 [.comp 180797]]]], .node
    7970730527644 [.comp 13367, .node 8796093022207 [.node 9340244332774 [.comp 180797]], .node
    14086119297695 [.comp 13367, .node 17592186044415 [.node 19079000016729 [.comp 180797]],
    .node 16255336347127 [.comp 180797], .comp 13807], .node 8606246255863 [], .comp 204331,
    .comp 13807]]], .node 590129279472 [.comp 6133, .comp 204331, .node 648103522033 [.comp
    6133, .comp 204331, .comp 18719], .comp 18719, .comp 148139], .node 582419553061 [.comp
    204331, .comp 18719], .comp 18719, .comp 148139, .prune, .node 675495994874 [.node
    677977804973 [], .comp 204331, .node 774855945745 [.comp 6133, .node 789789471783 [], .comp
    204331, .node 888729436711 [.comp 6133, .node 922285017619 [], .comp 204331]], .node
    760437158998 [.node 773348640603 [], .comp 204331]]], .node 341339677863 [.node
    355075695347 [.node 365746037541 [], .comp 148139], .node 349010650175 [], .comp 148139,
    .node 379084772724 [.node 402560775766 [.node 424467516687 []], .node 394021549335 []]],
    .node 437233145529 [.node 965738750335 [.comp 204331, .node 1099511627775 [.comp 6133,
    .comp 204331, .node 1272790204807 [.comp 6133, .comp 204331, .comp 18719], .comp 18719,
    .comp 148139], .node 1099511627775 [.comp 204331, .comp 18719], .comp 18719, .comp 148139],
    .node 476600901997 [.node 514611746146 [.comp 6133], .comp 148139], .node 464678211557 [],
    .comp 148139], .node 2899836087895 [.comp 13367, .prune, .prune, .comp 204331, .comp 13807,
    .node 5691966703265 [.comp 13367, .node 6450939460157 [], .comp 6133, .comp 204331, .comp
    13807, .node 35196248101862 [.comp 13367, .node 60347538674847 [.node 81188279794580 [.node
    89824428880393 [], .node 96905915590561 [.node 109468264412650 [], .comp 559201], .comp
    559201], .node 68620414183582 [.comp 559201], .comp 559201], .comp 6133, .node
    44484195650008 [.node 49259826794384 [.comp 559201], .comp 559201], .node 37794745892309
    [.comp 559201], .comp 204331, .comp 13807, .comp 18719, .comp 559201], .node 5864492655587
    [.node 6766782860329 []], .comp 18719, .comp 148139], .node 4996083354719 [.comp 13367,
    .node 5571441285485 [], .comp 204331, .comp 13807, .comp 18719], .comp 18719, .comp
    148139], .prune, .node 250433571779 [.node 251716834953 []]]

theorem ok43 : chk 65537 [] 64 c43 a43.1 a43.2.1 a43.2.2.1 a43.2.2.2 = true := by
  decide +kernel

noncomputable def a44 : ℕ × ℕ × ℕ × List ℕ :=
  (79529413352357893016444228245710797075749130334588578939838173431916792385634304,
    79138767132110320011342834957171675823651224366410569945887003310342775544730813,
    4295032831, [607, 16381, 1048573, 116917561, 2079833983, 2147483647, 4295032831])

noncomputable def c44 : Cert :=
  .node 274877906943 [.node 808494264060 [.node 6905525480977 [.comp 13367, .node 7854129580861
    [.node 8404459029811 [.comp 21521], .comp 21521], .node 7249950570716 [.comp 21521], .comp
    204331, .comp 13807, .node 7282520736025 [.node 8448259644415 [.node 8796093022207 [.node
    8796093022207 [], .comp 21521], .comp 21521], .node 7744219092229 [.comp 21521], .node
    7744241554052 [.node 8796093022207 [.node 9103922357584 [.comp 180797, .comp 21521], .comp
    21521], .node 8381924026439 [.comp 21521], .comp 21521], .comp 21521], .node
    636754046942451 [.comp 13367, .prune, .node 972546390790801 [.comp 9014141, .comp 31489,
    .comp 5416303, .node 1090289435638129 [.comp 31226411, .comp 6551, .node 1062481160998861
    []], .comp 17911, .comp 1107269, .comp 314339, .comp 644383, .node 936244474921305 [],
    .node 1321987514508751 [.comp 9014141, .comp 31489, .comp 1762517, .comp 103917169, .node
    1567415006594415 [.comp 9014141, .comp 6551, .comp 1762517], .comp 17911, .comp 1107269,
    .comp 314339, .comp 644383, .comp 23933983], .comp 949973, .comp 21529], .comp 31226411,
    .comp 31489, .comp 6133, .prune, .prune, .comp 204331, .comp 13807, .prune, .prune, .prune,
    .prune, .comp 18719, .comp 559201, .comp 5416303, .comp 148139, .node 688695075706090
    [.comp 9014141, .comp 6551, .node 667423925736224 []], .comp 17911, .comp 1107269, .comp
    314339, .comp 644383, .node 1368302347189763 [.node 4201178108054808 [.comp 9014141, .comp
    31489, .node 4600235260273080 [.node 4962284163222738 [.node 5386175393159430 [], .node
    5001455098585843 [.node 5468597544366165 []]], .node 4962272245098575 [], .node
    4607829761041895 [.node 5001442060255281 []]], .prune, .comp 949973], .comp 9014141, .comp
    31489, .comp 19913, .node 1370945361504063 [], .node 2776317156877894 [.comp 9014141, .comp
    31489, .comp 1762517], .comp 949973], .comp 21521, .comp 19913, .node 797098903368240
    [.comp 9014141, .comp 31489, .comp 1762517, .comp 5416303, .node 886803498038957 [.comp
    9014141, .comp 6551, .comp 1762517], .comp 17911, .comp 1107269, .comp 314339, .comp
    644383], .comp 2255867, .comp 949973, .comp 21529], .node 49517103722840 [.comp 13367,
    .node 85857281644236 [.node 94053998523899 [.node 87678218375773 []], .node 247860611169909
    [.node 283389122694145 [.comp 31226411, .comp 31489, .comp 2167447, .node 286577824975268
    [.comp 9014141, .node 286981804403153 [.comp 9014141]], .node 283530268758570 [.comp
    9014141], .comp 17911, .comp 314339, .comp 93179, .node 298269163031412 [.comp 31226411,
    .comp 31489, .comp 2167447, .node 303319726440248 [.comp 31226411, .node 305298801689070
    [.comp 31226411]], .node 299648533501287 [.comp 9014141], .comp 17911, .comp 314339, .comp
    93179], .comp 949973, .comp 21529], .comp 31489, .comp 180797, .comp 2167447, .node
    248068147667193 [], .comp 559201, .comp 17911, .comp 314339, .comp 93179, .comp 21521,
    .node 257476342420109 [.comp 31489, .comp 2167447, .node 258555656863775 [], .comp 17911,
    .comp 314339, .comp 93179], .comp 2255867, .comp 949973, .comp 21529], .comp 559201, .comp
    21521, .comp 19913, .node 83426717723912 [], .comp 2255867], .node 79723770557853 [.node
    87334837994517 [.node 83426717723912 []], .comp 180797, .comp 559201, .comp 21521, .comp
    4622693], .comp 204331, .comp 13807, .node 81575417669479 [.node 265241646116576 [.node
    304695646752329 [.comp 9014141, .comp 31489, .comp 2167447, .node 310070322231793 [.comp
    9014141, .node 312516993922695 [.comp 9014141]], .node 306505740904692 [.comp 9014141],
    .comp 17911, .comp 314339, .comp 93179, .node 323802970931058 [.comp 9014141, .comp 31489,
    .comp 2167447, .node 331990354527539 [.comp 9014141, .node 337036483858543 [.comp
    9014141]], .node 327597364049323 [.comp 31226411], .comp 17911, .comp 314339, .comp 93179],
    .comp 949973, .comp 21529], .comp 31489, .comp 2167447, .prune, .node 266920428589980 [],
    .comp 559201, .comp 17911, .comp 314339, .comp 93179, .comp 21521, .comp 19913, .node
    277844422794225 [.comp 31489, .comp 2167447, .node 280962215217421 [], .comp 17911, .comp
    314339, .comp 93179], .comp 4622693, .comp 949973, .comp 21529], .node 89561845277398
    [.node 83426717723912 []], .node 246287720075707 [.node 284372583377879 [.comp 9014141,
    .comp 31489, .node 287911380746911 [.comp 9014141, .node 288465195872546 [.comp 9014141]],
    .node 284601665228035 [.comp 9014141], .comp 17911, .comp 314339, .comp 93179, .node
    300662124505290 [.comp 9014141, .comp 31489, .node 306439059868139 [.comp 9014141, .node
    308935058729439 [.comp 9014141]], .node 302384348608370 [.comp 9014141], .comp 17911, .comp
    314339, .comp 93179], .comp 949973, .comp 21529], .comp 31489, .comp 180797, .node
    246379312691809 [], .comp 559201, .comp 17911, .comp 314339, .comp 93179, .comp 21521,
    .node 256462266694129 [.comp 31489, .node 257538237454098 [], .comp 17911, .comp 314339,
    .comp 93179], .comp 2255867, .comp 949973, .comp 21529], .comp 559201, .comp 21521, .comp
    19913, .comp 4622693], .comp 18719, .comp 559201, .comp 21521, .comp 19913, .comp 2255867],
    .node 7249968616306 [.node 8404483280311 [.node 8796093022207 [.comp 21521], .comp 21521],
    .node 7704090953985 [.comp 21521], .comp 21521], .comp 18719, .comp 148139, .comp 21521,
    .prune], .comp 204331, .node 940861925460 [.comp 6133, .comp 204331, .node 1097364017947
    [.comp 6133, .comp 204331, .comp 18719], .comp 18719, .comp 148139], .node 921415610433
    [.comp 204331, .comp 18719], .comp 18719, .comp 148139, .prune, .node 1144217092413 [.node
    1237780749152 [], .comp 204331, .node 1461713026665 [.comp 6133, .node 1627670535209 [],
    .comp 204331, .node 1927643244887 [.comp 6133, .node 2199023255551 [.comp 13367], .comp
    204331]], .node 1411234606605 [.node 1565323607831 [], .comp 204331]]], .node 435171556222
    [.node 470104655548 [.node 503449668131 [.comp 6133], .comp 148139], .node 459531984723 [],
    .comp 148139, .node 513131707277 [.node 549755813887 [.comp 6133, .node 568508633407 [.comp
    6133, .comp 204331]], .node 549755813887 []]], .node 274877906943 [.comp 148139], .comp
    148139, .node 567100139036 [.node 2085161268694 [.comp 204331, .node 2911522770299 [.comp
    13367, .comp 6133, .comp 2690557, .comp 13807, .node 4743155369971 [.comp 13367, .node
    5211519974444 [.node 5300631438639 []], .comp 6133, .node 4777219445361 [], .comp 204331,
    .comp 13807, .node 4792627243917 [.node 5319607187345 [.node 5433438665631 []], .node
    4835998420245 []], .comp 18719], .comp 18719, .comp 148139], .node 2733030070574 [.comp
    13367, .comp 204331, .comp 13807, .comp 18719], .comp 18719, .comp 148139], .comp 204331,
    .node 635515482038 [.comp 6133, .comp 204331, .node 710143969218 [.comp 6133, .comp
    2690557, .comp 18719], .comp 18719, .comp 148139], .node 625783646460 [.comp 204331, .comp
    18719], .comp 18719, .comp 148139], .prune, .prune, .node 277866829794 [.node 282910544323
    [.node 283947299969 []], .node 278202561728 []]]

theorem ok44 : chk 65537 [] 64 c44 a44.1 a44.2.1 a44.2.2.1 a44.2.2.2 = true := by
  decide +kernel

noncomputable def a45 : ℕ × ℕ × ℕ × List ℕ :=
  (18516548982897543078997789622403126290228309664525159226941875112902656,
    18425596224337982652123627248886516499115527917661563512341325056930627,
    2147477503, [607, 16381, 116917561, 2079833983, 2147477503])

noncomputable def c45 : Cert :=
  .node 67631629469 [.prune, .node 259820177151 [.node 741153005429 [.node 6376587552623 [.comp
    13367, .node 7252884727380 [.node 7707683406119 [.comp 21521], .comp 21521], .node
    6648463725667 [.comp 21521], .comp 204331, .comp 13807, .node 6678343810429 [.node
    7747871557391 [.node 8386602112053 [.comp 21521], .comp 21521], .node 7043502385897 [.comp
    21521], .comp 21521], .node 611598335354719 [.comp 13367, .prune, .node 950237840169319
    [.comp 9014141, .comp 31489, .comp 5416303, .node 1070750434477415 [.comp 9014141, .comp
    6551, .node 1039121443506195 []], .comp 17911, .comp 1107269, .comp 314339, .comp 644383,
    .node 909903869946661 [], .node 1310810338309663 [.comp 9014141, .comp 31489, .comp
    1762517, .comp 5416303, .node 1572369219150573 [.comp 9014141, .comp 6551, .comp 1762517],
    .comp 17911, .comp 1107269, .comp 314339, .comp 644383], .comp 46309, .comp 21529], .comp
    9014141, .comp 31489, .comp 6133, .prune, .prune, .comp 204331, .comp 13807, .node
    886895884572603 [.node 1567684400675417 [.comp 9014141, .comp 31489, .comp 316321, .comp
    5416303, .node 1925150821082139 [.comp 9014141, .comp 6551, .comp 316321, .node
    1987945021523997 []], .comp 17911, .comp 1107269, .comp 314339, .comp 644383, .node
    1587462973747955 [], .node 3483403549218716 [.comp 9014141, .comp 31489, .comp 1762517,
    .comp 316321, .comp 103917169, .comp 8338021, .node 5680786934435056 [.comp 9014141, .node
    6243293812763899 [.node 6929418199185276 [], .node 6434470546563985 [.node 7228913748578350
    []]], .node 6243274947107397 [], .comp 6551, .comp 1762517, .comp 316321, .node
    5797335495708122 [.node 6434448966409501 []]], .comp 17911, .comp 1107269, .comp 314339,
    .comp 644383], .comp 21529], .comp 9014141, .comp 31489, .comp 316321, .comp 5416303, .node
    999376257105643 [.comp 9014141, .comp 6551, .comp 316321, .node 959198896232751 []], .comp
    17911, .comp 1107269, .comp 314339, .comp 644383, .node 839918833577345 [], .node
    1217195701531185 [.comp 31226411, .comp 31489, .comp 1762517, .comp 316321, .comp
    103917169, .node 1460078245182557 [.comp 31226411, .comp 6551, .comp 1762517, .comp
    316321], .comp 17911, .comp 1107269, .comp 314339, .comp 644383], .comp 21529], .prune,
    .comp 18719, .comp 559201, .comp 5416303, .comp 148139, .node 663061332542421 [.comp
    9014141, .comp 6551], .comp 17911, .comp 1107269, .comp 314339, .comp 644383, .comp 21521,
    .comp 19913, .node 769341994214425 [.comp 9014141, .comp 31489, .comp 1762517, .comp
    5416303, .node 859737088845607 [.comp 9014141, .comp 6551, .comp 1762517], .comp 17911,
    .comp 1107269, .comp 314339, .comp 644383], .comp 46309, .comp 21529], .comp 18719, .comp
    148139, .comp 21521, .prune], .comp 204331, .node 862501812162 [.comp 6133, .comp 204331,
    .comp 18719, .comp 148139], .comp 18719, .comp 1855229, .prune, .node 1099511627775 [.node
    1114094534671 [], .comp 204331, .node 1328947660182 [.comp 6133, .node 1479846352249 [],
    .comp 204331]]], .node 398916896483 [.node 427380035549 [.comp 148139], .comp 148139, .node
    466497866264 [.node 516844426478 [.comp 6133]]], .node 262299888576 [], .node 549755813887
    [.node 1911619099611 [.comp 204331, .node 2669327295974 [.comp 13367, .comp 6133, .comp
    204331, .comp 13807, .comp 18719, .comp 148139], .comp 18719, .comp 1855229], .node
    577763582778 [.comp 6133, .comp 204331, .comp 18719, .comp 148139], .comp 18719, .comp
    1855229], .prune, .prune, .node 274877906943 [.node 274877906943 []]], .node 84372265706
    [.node 105798846046 [.node 98152328530 []], .node 106412984720 [.node 137438953471 []],
    .node 81455243264 []], .node 75146004197 [], .node 361467425390 [.prune, .prune, .node
    821960995524 [.comp 18719, .comp 148139, .node 1297356795426 [.node 1458697158867 []]],
    .comp 21647, .comp 148139, .node 2547499990615 [.comp 13367, .prune, .comp 21647, .comp
    18719, .comp 148139], .prune, .prune, .node 426435393507 []], .node 73125025265 [.node
    92144319519 []], .node 91343883659 [.node 137438953471 [.node 176991536115 []], .node
    119079808399 []], .node 141122696898 [.node 288250418267 [.node 549755813887 [.node
    609673330309 [.comp 6133]], .node 295786176581 []], .node 213590082392 []]]

theorem ok45 : chk 65537 [] 64 c45 a45.1 a45.2.1 a45.2.2.1 a45.2.2.2 = true := by
  decide +kernel

noncomputable def a46 : ℕ × ℕ × ℕ × List ℕ :=
  (8902897599204506064556059115919862904898235216318669032259584,
    8859166825306163223761320400007386791080972503593121409412669,
    2147477503, [607, 16381, 16248703, 116917561, 2147477503])

noncomputable def c46 : Cert :=
  .node 26134392075 [.node 68719476735 [.node 238812100631 [.node 549755813887 [.node
    1481832235887 [.comp 204331, .node 1944716322157 [.comp 6133, .comp 204331, .comp 18719,
    .comp 148139, .node 1866724424828 []], .comp 18719, .comp 1855229, .node 1378304806041 [],
    .node 3884337368569 [.comp 13367, .node 4706969291566 [.comp 13367, .node 5167867528504
    [.node 5251413301413 []], .node 4737204823326 [], .comp 13807], .comp 204331, .comp 13807,
    .node 8940231019025 [.comp 13367, .node 10581475770991 [.node 10928432913519 [], .node
    11660461120082 [.comp 180797, .node 12190541024760 [.comp 180797]]], .comp 6133, .node
    9077868200023 [], .node 18993410073341 [.comp 13367, .node 25091052724321 [.node
    28706538762896 [], .node 32144036321120 [.comp 180797, .node 35364830845597 [.comp
    180797]]], .node 21181070615179 [], .node 23160894201736 [.comp 180797, .node
    26498241972351 [.comp 180797]], .comp 13807], .node 9767502305083 [.comp 180797, .node
    10017714345079 [.comp 180797]], .comp 204331, .comp 13807]]], .node 590354898304 [.comp
    6133, .comp 204331, .comp 18719, .comp 148139], .comp 18719, .comp 148139, .prune, .node
    675818514716 [.node 678335206245 [], .comp 204331, .node 775280353511 [.comp 6133, .node
    790274520745 [], .comp 204331]]], .node 341415149641 [.node 355164790571 [.comp 148139],
    .comp 148139, .node 379186325683 [.node 402686753867 []]], .node 437368248190 [.node
    966343124695 [.comp 204331, .node 1099511627775 [.comp 6133, .comp 204331, .comp 18719,
    .comp 148139], .comp 18719, .comp 148139], .node 476777492305 [.comp 148139], .comp
    148139], .node 2905789159733 [.comp 13367, .prune, .prune, .comp 204331, .comp 13807, .node
    5714948195387 [.comp 13367, .node 6480474212047 [], .comp 6133, .comp 204331, .comp 13807,
    .comp 18719, .comp 148139], .comp 18719, .comp 148139], .prune, .node 250482320798 [.node
    251771558303 []]], .node 87235455167 [.node 107580818739 [.node 100738039748 []], .node
    108324593521 [.node 137438953471 []], .node 81455243264 []], .node 78209745209 [], .comp
    9241, .node 307960765994 [.prune, .node 1804235068965 [.prune, .comp 21647, .comp 18719,
    .comp 148139, .prune, .node 1696620900715 [], .node 13258482414525 [.comp 13367, .node
    17172768157867 [], .node 115717191511917 [.comp 13367, .prune, .node 138490833333523 [],
    .node 124642194494043 [.node 140737488355327 []]]]], .node 557267123719 [.comp 18719, .comp
    148139, .node 735248337969 [.node 745881384347 []]], .comp 21647, .comp 9241, .comp
    1855229, .node 1026505081322 [.prune, .comp 21647, .comp 18719, .comp 148139], .prune,
    .prune, .node 341772214115 []], .node 76540351491 [.node 94747076463 []], .node 94248997661
    [.node 137438953471 [.node 172109574029 []], .node 120152327387 []], .node 140052930371
    [.node 274877906943 [.node 453710402581 [.node 496470620531 [.comp 6133]], .node
    274877906943 []], .node 201166979466 []]], .node 38900805095 [.node 48253931059 [.node
    55315920358 [], .node 54077482279 [.node 63106360873 []]], .node 43867124599 [], .node
    43007936699 [.node 49161240201 []], .node 48084527111 [.node 61499335667 [.node 68719476735
    []], .node 55908348163 []], .node 56656994078 [.node 69300466509 [.node 84779921726 []],
    .node 68719476735 []]], .node 31450163835 [.node 33745406899 []], .node 37525570413 [.node
    72476986980 [.node 101036594854 [.node 127226499441 [.node 121886868419 []], .comp 21647,
    .node 130451418028 [.node 155748955919 [], .comp 21647], .node 93172752415 []], .node
    89124133796 [.node 81455243264 []], .comp 21647, .node 88163234657 [.node 111252149385 [],
    .comp 21647], .node 112513973731 [.node 164055645195 [.node 228576002805 [], .comp 21647],
    .node 137438953471 [], .comp 21647], .node 191337334593 [.node 463565248195 [.node
    1128326727675 [.comp 204331], .comp 21647], .node 276825409823 [], .comp 21647]], .node
    47453395837 [.node 55056943907 [], .comp 21647, .node 53710247714 [.node 63661314893 [],
    .comp 21647]], .node 42707966255 [], .comp 21647, .node 41804545093 [.node 48339107647 [],
    .comp 21647], .node 47184778003 [.node 61867370105 [.node 68719476735 [], .comp 21647],
    .node 55680480119 [], .comp 21647], .node 56487993239 [.node 70826241809 [.node 88873030599
    [], .comp 21647], .node 68719476735 [], .comp 21647]], .node 27093289065 [], .node
    30479872867 [.node 34359738367 []], .node 32499140108 [.node 36561466663 [.node 41463598520
    []]]]

theorem ok46 : chk 65537 [] 64 c46 a46.1 a46.2.1 a46.2.2.1 a46.2.2.2 = true := by
  decide +kernel

noncomputable def a47 : ℕ × ℕ × ℕ × List ℕ :=
  (8622464704942279609089581234748583559657307434371689337585664,
    8580111409128919127086020630078058842936119884307613867627709,
    2079833983, [607, 16381, 1048573, 116917561, 2079833983])

noncomputable def c47 : Cert :=
  .node 26721986329 [.node 68719476735 [.hole, .node 92808970659 [.node 115416183494 [.node
    109057350537 []], .node 117053453453 [.node 138410464822 []], .node 84708796335 []], .node
    82660190841 [.node 81455243264 []], .comp 9241, .node 401619727705 [.prune, .prune, .node
    904107591788 [.node 1063035421021 [.comp 18719], .comp 18719, .comp 1855229, .node
    1441369144489 [.node 1620599651971 [], .node 1953551911275 [.node 2199023255551 [.comp
    13367]]]], .comp 21647, .comp 9241, .node 423305476497 [], .comp 148139, .node
    2830021934826 [.comp 13367, .prune, .comp 21647, .node 5149467571126 [.comp 13367, .node
    5832338464977 [], .node 5271854912621 [.node 6081866815725 []], .comp 18719], .comp 18719,
    .comp 148139], .prune, .prune, .node 479722783709 [.node 528999021677 []]], .node
    81249588321 [.node 101358129329 []], .node 101492517893 [.node 143412163093 [.node
    193079606293 []], .node 130986750209 []], .node 158761168430 [.node 320271409568 [.node
    594882843483 [.node 670613428041 [.comp 6133, .node 754255077216 [.comp 6133]], .node
    659786136049 []], .node 332751253251 [.node 341744560366 []], .node 326257367891 []], .node
    237318562027 []]], .node 40081510579 [.node 49911926206 [.node 57505735898 [], .node
    56168489005 [.node 65972396760 []]], .node 45374386941 [], .node 44455759985 [.node
    51062146946 []], .node 49901540869 [.node 64218116590 [.node 70055945567 []], .node
    58379954640 []], .node 59493059425 [.node 73138615259 [.node 90034632703 []], .node
    68719476735 []]], .node 32305012477 [.node 34359738367 []], .node 38749015195 [.node
    76685742181 [.node 108589476248 [.node 137438953471 [.node 134280820595 []], .comp 21647,
    .node 137438953471 [.node 172725065694 [], .comp 21647], .node 101098298043 []], .node
    94949657156 [.node 86894238825 []], .comp 21647, .node 94470212705 [.node 120479287609 [],
    .comp 21647], .node 122993127645 [.node 184942558589 [.node 267103197244 [], .comp 21647],
    .node 148588726768 [], .comp 21647], .node 228051035877 [.node 632173902642 [.node
    4180597120397 [.comp 13367, .comp 204331, .comp 13807, .node 9537874908077 [.comp 13367,
    .node 11542771953685 [.node 12959967265675 [.comp 180797, .comp 6701], .comp 6701], .node
    10580856635953 [.comp 180797, .comp 6701], .comp 204331, .comp 13807, .node 10618661908723
    [.node 13011981298409 [.node 14841500290543 [.comp 180797, .comp 6701], .comp 6701], .node
    11927627088215 [.comp 180797, .comp 6701], .comp 6701]]], .comp 204331, .comp 21647, .node
    714312994933 [.comp 204331]], .node 350246037404 [.node 361251022561 []], .comp 21647]],
    .node 49222147092 [.node 57452232928 [], .comp 21647, .node 55987368793 [.node 66885706903
    [], .comp 21647]], .node 44299835551 [], .comp 21647, .node 43328577981 [.node 50388506634
    [], .comp 21647], .node 49135492122 [.node 64908258805 [.node 71398878882 [], .comp 21647],
    .node 58417264541 [], .comp 21647], .node 59678991329 [.node 75314405094 [.node 95285664829
    [], .comp 21647], .node 68719476735 [], .comp 21647]], .hole, .comp 7247, .node 27806397176
    [], .node 31282115367 [.node 34757852313 [.node 38669486537 []]], .node 33530623949 [.node
    37721881731 [.node 42962427937 []]]]

theorem ok47 : chk 65537 [a44, a45] 64 c47 a47.1 a47.2.1 a47.2.2.1 a47.2.2.2 = true := by
  decide +kernel

noncomputable def a48 : ℕ × ℕ × ℕ × List ℕ :=
  (8902923070671726385428514985160581252203300952996658028740608,
    8859192171658289680038728391811870735602390105375123442398781,
    2147483647, [607, 16381, 1048573, 16248703, 116917561, 2147483647])

noncomputable def c48 : Cert :=
  .node 29038157247 [.node 42790774719 [.node 52640498241 [.node 60344438249 [], .node
    58993423839 [.node 68719476735 []]], .node 48253696054 [], .node 47308594834 [.node
    54077187128 []], .node 52892810403 [.node 67089934503 [.node 72680581929 []], .node
    61498953941 []], .node 62951951655 [.node 76230161254 [.node 92486712503 []], .node
    69246953236 []]], .node 34359738367 [.node 34359738367 []], .comp 9241, .node 41694962431
    [.node 79724300773 [.node 110221065447 [.node 137438953471 [.node 134074466667 []], .comp
    21647, .node 137438953471 [.node 168726576798 [], .comp 21647], .node 103524566537 []],
    .node 97225803034 [.node 89970660093 []], .comp 21647, .node 96978988578 [.node
    121365163488 [], .comp 21647], .node 123764443495 [.node 178968016737 [.node 247620861089
    [], .comp 21647], .node 147053413752 [], .comp 21647], .node 212594027712 [.node
    509906027251 [.node 1230817784218 [.comp 204331, .node 1513117112321 [.comp 204331]], .comp
    21647, .node 549755813887 []], .node 304502335681 [.node 307819376045 []], .comp 21647]],
    .node 52198570419 [.node 60562416183 [], .comp 21647, .node 59081061103 [.node 68719476735
    [], .comp 21647]], .node 47453145839 [], .comp 21647, .comp 9241, .node 46449350826 [.node
    53709927443 [], .comp 21647], .node 52427348019 [.node 68053826652 [.node 74240334198 [],
    .comp 21647], .node 61866945167 [], .comp 21647], .node 63548693487 [.node 78695411694
    [.node 97759754907 [], .comp 21647], .node 70609438025 [], .comp 21647]], .node 30479881437
    [], .node 33866449006 [.node 37253037879 [.node 41326196713 []]], .node 34359738367 [.node
    40623741916 [.node 46070523635 []]]]

theorem ok48 : chk 65537 [] 64 c48 a48.1 a48.2.1 a48.2.2.1 a48.2.2.2 = true := by
  decide +kernel

noncomputable def a49 : ℕ × ℕ × ℕ × List ℕ :=
  (4145699174128856041777148968515699268494769197678592,
    4125335622362117370948825874721609914276877199236389,
    116916223, [607, 16381, 262147, 1048573, 16248703, 116916223])

noncomputable def c49 : Cert :=
  .node 17326332936 [.hole, .hole, .node 23874500333 [.node 27326758314 [.node 28293495605 []],
    .node 24292782652 [], .node 26722012285 [.node 31122779196 []], .node 27582532541 [.node
    32857823995 [], .node 31902900723 [.node 35093141077 [.node 38684906880 []]]], .node
    27583986283 [.node 32859887003 []]], .node 19269701450 [], .node 29695410985 [.hole, .node
    44098312067 [.node 54461468116 [.node 62749584724 [], .node 57520619627 [.node 67845606214
    []], .node 61290031848 [.node 68719476735 [], .node 65991986582 [.node 71728452400 []]]],
    .node 49922911824 [], .node 45384579631 [.node 52291350960 []], .node 48911977777 [.node
    56182401765 [], .node 51075055501 [.node 59992555247 []]], .node 54905104015 [.node
    68719476735 [.node 75915631380 [], .node 70076081006 [.node 82965846892 []]], .node
    64236303477 [], .node 58396828821 [.node 68719476735 []]], .node 66116438241 [.node
    80470035307 [.node 98243589199 []], .node 72727868530 [], .node 85687553539 [.node
    125571239115 [.node 149394646229 []], .node 107683098708 []]], .node 66124791771 [.node
    80481284792 [.node 98258959818 [], .node 90070917864 [.node 111550580435 []]], .node
    72737057358 [], .node 68719476735 [.node 80481186733 []]]], .node 34359738367 [.node
    34763856442 [.node 38676918259 [], .node 34809301166 [.node 39224463836 []]]], .hole, .comp
    7247, .node 31287519100 [], .node 34359738367 [.node 38240142495 [.node 42544486811 [],
    .node 38676889228 [.node 43582595297 []]]], .node 34359738367 [.node 41918443513 [.node
    47742830299 []], .node 41177739392 [.node 52781225559 [.node 62360326476 []], .node
    47502991662 []]], .node 34359738367 [.node 41921801208 [.node 47747185941 [], .node
    42972581243 [.node 49907690423 []]]]], .hole, .comp 7247, .node 46843199523 [.node
    1244083374805 [.prune, .prune, .prune, .comp 9241, .node 1566308023449 [.comp 18719],
    .prune, .comp 18719, .comp 148139], .node 98551711988 [.node 137438953471 [.node
    172785881092 [], .node 159495247839 [.node 214217870079 []]], .node 123628422933 [], .node
    113326378401 [.node 137438953471 []]], .node 59661090496 [.node 68719476735 [], .node
    64403412540 [.node 70661611935 []]], .node 54237224363 [], .node 5126069251986 [.prune,
    .comp 13367, .prune, .prune, .node 5802341049730 [.comp 306253], .prune, .node
    5244623316018 [.node 6045652901459 [.comp 306253], .node 5373916038455 [.node 6342651754995
    [.comp 306253], .comp 14361211], .comp 306253], .prune, .node 33071417690937 [.comp 13367,
    .node 50664974141744 [.comp 306253, .comp 559201, .node 54206733167844 []], .node
    46857512803876 [.node 96543140419397 [.node 110299946343103 [], .comp 306253, .comp 81371,
    .comp 559201, .node 122993495475111 [.node 140737488355327 []]], .comp 306253, .comp
    559201, .node 49784444165458 []], .comp 306253, .comp 18719, .node 33365175929053 [], .node
    76533371830698 [.comp 13367, .node 603084609893099 [.node 1016229447832745 [.comp 9014141,
    .comp 31489, .comp 2167447, .comp 7331, .comp 12041], .comp 9014141, .comp 31489, .comp
    2167447, .comp 7331], .node 87053145023373 [], .node 679090359225563 [.prune, .node
    1202284528990463 [.comp 9014141, .comp 31489, .comp 7331, .comp 12041], .comp 31226411,
    .comp 31489, .comp 7331]]], .node 5222108915841 [.node 6015755493337 [.comp 306253], .comp
    306253], .prune, .comp 306253, .comp 7247, .comp 18719, .comp 148139, .node 5222235748613
    [.comp 13367, .node 6015923807859 [], .node 5374067142319 [.node 6342862248041 [], .node
    5550007329533 [.node 6770550187259 []]], .node 5347490154437 [.node 6305872350243 []]]],
    .node 1131070099812 [.prune, .prune, .prune, .prune, .prune, .comp 18719, .comp 148139],
    .node 48813648889 [.node 57962905513 []], .comp 7247], .node 18790626515 [.node 21283278767
    []], .prune, .node 18790641211 [.node 21390116963 [], .node 20936821977 [.node 24215818223
    []]], .prune, .node 18791390853 [.node 21391088367 []]]

theorem ok49 : chk 65537 [a42, a41, a39, a38, a40] 64 c49 a49.1 a49.2.1 a49.2.2.1 a49.2.2.2 = true := by
  decide +kernel

noncomputable def a50 : ℕ × ℕ × ℕ × List ℕ :=
  (4145746617890767001280800898168506683876412433104896,
    4125382833082076401040332761058678616146123372726723,
    116917561, [607, 16381, 1048573, 16248703, 116917561])

noncomputable def c50 : Cert :=
  .node 17179869183 [.hole, .node 68719476735 [.prune, .hole, .node 87230079122 [.node
    107573324035 [.node 100730153885 []], .node 108316304095 [.node 137438953471 []], .node
    81455243264 []], .node 78205424039 [], .node 307887080311 [.prune, .node 1801938198065
    [.prune, .comp 21647, .node 2320519236443 [.comp 13367, .comp 18719, .node 2279511930973
    [.comp 13367]], .comp 18719, .comp 1855229, .prune, .node 1694138981747 [], .node
    13123265201216 [.comp 13367, .node 16966920043131 [.node 17592186044415 []], .node
    106169590012931 [.comp 13367, .prune, .node 125033928971083 [], .node 224967955645952
    [.node 281474976710655 [.comp 31489], .comp 31489], .prune], .node 13882069598411 [],
    .prune, .node 15424480504809 [.node 18597467974694 []]]], .node 557047813196 [.node
    613565661510 [.comp 18719], .comp 18719, .comp 148139, .node 734828466580 [.node
    745401304289 [], .node 848201507937 [.node 877615005817 []]]], .comp 21647, .node
    312050274317 [], .comp 148139, .node 1025686857437 [.prune, .comp 21647, .node
    1131209923621 [.comp 18719], .comp 18719, .comp 148139], .prune, .prune, .node 341671381947
    [.node 352373758632 []]], .prune, .prune, .comp 7247, .prune, .node 76535798977 [.node
    94740734757 []], .node 94242094978 [.node 137438953471 [.node 172090392789 []], .node
    120142129009 []], .node 140035995353 [.node 274877906943 [.node 453565016825 [.node
    496296544739 [.comp 6133, .node 539775101393 [.comp 6133]], .node 485098322059 []], .node
    274877906943 []], .node 201135535179 []]], .node 21701786011 [.node 24839487539 [.node
    25460620491 []], .node 21860905323 [], .node 24289850603 [.node 28289518369 []], .node
    24822236693 [.node 29569143020 []]], .node 20290197609 [.node 30566981305 [.node
    34359738367 [.comp 21647, .node 35964352489 [.node 40168681781 [], .comp 21647]], .comp
    21647, .node 32367968935 [.comp 21647], .node 34359738367 [.node 39560681149 [.node
    44185416992 [], .comp 21647], .comp 21647], .node 34878207894 [.node 43680063812 [.node
    50041421240 [], .comp 21647], .node 39311981176 [], .comp 21647]], .node 23354956801 [.node
    23791153849 []], .node 22815599116 [.node 26764988450 []], .node 23164871905 [.node
    27860612491 []]], .hole, .hole, .comp 7247, .node 42149216667 [.node 1124759189737 [.prune,
    .prune, .prune, .comp 9241, .prune, .node 1470015649929 [.comp 6133, .node 2006548647007
    [.comp 6133, .comp 18719], .comp 18719, .comp 148139], .node 1414062112542 [.comp 18719],
    .comp 18719, .comp 148139], .node 89553198764 [.node 133233072152 [.node 159390978219 []],
    .node 113268943387 []], .node 54222961930 [.node 64382889153 []], .node 48800548229 [],
    .node 95300779828 [.prune, .node 137721292807 [.node 189462631940 [], .comp 21647], .node
    125177797885 [], .comp 21647], .node 4500554998087 [.prune, .comp 13367, .prune, .prune,
    .node 5077908778681 [], .prune, .node 4532618927551 [.node 5202866870553 [], .node
    4552510437750 [.node 5342520585281 []]], .prune, .node 72131072712670 [.comp 13367, .node
    459856912185490 [.node 650993296093329 [.comp 31226411, .comp 31489, .comp 2167447, .comp
    5416303, .node 714567276300651 [.comp 9014141, .comp 6551], .comp 17911, .comp 1107269],
    .comp 31226411, .comp 31489, .comp 2167447, .prune, .prune, .comp 559201, .node
    494707057108785 [.comp 9014141], .comp 17911, .node 855278704540695 [.node 1806096255489911
    [.comp 9014141, .comp 31489, .comp 64933369], .comp 9014141, .comp 31489, .comp 2167447]],
    .node 81402129000211 [], .comp 6133, .node 140737488355327 [.node 168015026146277 [.comp
    31489, .comp 17911], .node 589437964133399 [.node 1038374317888849 [.comp 9014141, .comp
    31489, .comp 5416303, .node 1125899906842623 [.comp 31226411, .comp 6551], .comp 17911,
    .comp 1107269], .comp 9014141, .comp 31489, .comp 559201, .comp 5416303, .node
    651458464390116 [.comp 9014141, .comp 6551], .comp 17911, .comp 1107269], .comp 559201,
    .comp 17911, .node 152641731017517 [.node 198653622126499 [.comp 31489], .comp 31489]],
    .node 498716411795567 [.prune, .node 737557539757441 [.comp 9014141, .comp 31489, .comp
    5416303, .node 827970955773853 [.comp 9014141, .comp 6551], .comp 17911, .comp 1107269],
    .comp 9014141, .comp 31489, .prune, .prune, .prune, .comp 559201, .node 551989930304347
    [.comp 9014141], .comp 17911, .node 1091495951546109 [.node 3246095261872027 [.comp
    9014141, .comp 31489], .comp 9014141, .comp 31489]], .node 132490740861155 [.node
    147211699332845 [.comp 31489, .comp 17911], .comp 559201], .prune, .node 413877411393656
    [.prune, .node 600926676404731 [.comp 9014141, .comp 31489, .comp 5416303, .node
    659612355478344 [.comp 31226411, .comp 6551], .comp 17911, .comp 1107269], .comp 9014141,
    .comp 31489, .prune, .comp 559201, .node 439747468356001 [.comp 9014141], .comp 17911],
    .comp 18719, .comp 559201, .comp 148139, .node 72359319817611 [.node 83031719840395 []]],
    .prune, .node 25617906124393 [.comp 13367, .node 37586442933606 [.comp 559201], .node
    35184372088831 [.node 67263651552755 [.comp 559201], .comp 559201], .comp 18719], .node
    4513698348812 [.node 5177952298306 []], .comp 7247, .comp 18719, .comp 1855229], .node
    1099511627775 [.prune, .prune, .prune, .prune, .prune, .node 1323143651123 [.comp 6133,
    .comp 18719, .comp 1855229], .comp 18719, .comp 148139], .comp 7247], .node 17179869183 [],
    .prune, .node 17179869183 []]

theorem ok50 : chk 65537 [a48, a43, a47, a46] 64 c50 a50.1 a50.2.1 a50.2.2.1 a50.2.2.2 = true := by
  decide +kernel

noncomputable def a51 : ℕ × ℕ × ℕ × List ℕ :=
  (35458715927473470591875674743957684337246208,
    35284544065044911440124317689612757284135643,
    16248703, [607, 223, 16381, 262147, 1048573, 16248703])

noncomputable def c51 : Cert :=
  .node 2134594634 [.node 2401414411 [.node 2742121734 [], .node 2448741955 [.node 2855794116 [],
    .node 2498821040 [.node 2997011845 []], .comp 7247], .node 2437442531 [.node 2840437657
    []], .comp 7247, .comp 6917, .node 2682555789 [.node 3114889422 [], .node 2783381426 [.node
    3321513524 [], .node 2906325941 [.node 3602902634 []], .comp 7247], .node 2768791874 [.node
    3300758241 []], .comp 7247, .comp 6917]], .node 2142653871 [], .prune, .hole, .comp 6917,
    .hole, .node 2226386587 [.node 2613454965 [], .node 2986797751 [.node 3615341111 [], .node
    3185225990 [.node 4041605493 [], .node 3464235945 [.node 4294967295 [.comp 9241]]], .node
    3163425377 [.node 4006570857 []], .node 3500064708 [.node 4294967295 [.comp 9241], .node
    3878407662 [.node 4400400833 [.node 4965678516 [], .comp 9241], .node 4294967295 [.node
    4965690075 [.node 5697609539 [], .comp 9241]]], .node 3846133964 [.node 4384168689 [.node
    4945017919 [], .comp 9241]]]], .node 2252843837 [.node 2730202533 [], .node 2275170157
    [.node 2886875131 []]], .node 2240105369 [.node 2711516172 []], .node 2543941969 [.node
    3062566140 [], .node 2642568086 [.node 3324362511 [], .node 2770304138 [.node 3733587069
    []]], .node 2625058221 [.node 3296699125 []]]], .node 2147483647 [.node 2363092153 [],
    .node 2147483647 [.node 2417977289 [], .node 2147483647 [.node 2480466001 []], .comp 7247],
    .node 2147483647 [.node 2403308999 []], .comp 7247, .comp 6917], .node 2649170966 [.node
    3215914503 [], .node 3675318863 [.node 4294967295 [.comp 9241], .node 4127664461 [.node
    4648092685 [.node 5283392381 [], .comp 9241], .node 4294967295 [.node 5283405466 [.node
    6119869128 [], .comp 9241]], .comp 7247], .node 4091128681 [.node 4629985505 [.node
    5260009619 [], .comp 9241]], .comp 7247, .comp 6917], .node 2775813551 [.node 3538012933
    [], .node 2948346427 [.node 4064364725 []], .comp 7247], .node 2756499832 [.node 3506696289
    []], .comp 7247, .comp 6917, .node 3814370707 [.node 4450099159 [.node 5223211847 [], .comp
    9241], .node 5223198001 [.node 7224490827 [.node 8589934591 [], .comp 9241], .node
    6321409193 [], .node 6364959609 [.node 8589934591 [.node 10002127851 [], .comp 9241], .node
    8074337202 [], .node 8074376494 [.node 10169337553 [.node 12688383913 [], .comp 9241],
    .node 9092849009 []]], .node 6321433276 [.node 8589934591 [.node 9933728667 [], .comp
    9241], .node 8004421024 []]], .node 4294967295 [.node 5252909375 [.node 6364980170 [],
    .comp 9241], .node 4502496001 [.node 6365004587 [.node 8074409581 [], .comp 9241], .node
    5455700593 []]], .node 4294967295 [.node 5223228289 [.node 6321453557 [], .comp 9241]]]],
    .prune, .node 2649477507 [.node 3216366242 [.node 3364142733 []], .node 3675835133 [.node
    4294967295 [.comp 9241, .node 4485505775 [.node 5151328303 [], .comp 9241]], .node
    3924817553 [], .node 4128408688 [.node 4648826677 [.node 5284340750 [], .comp 9241, .node
    5173765274 [.node 5973246270 [], .comp 9241]], .node 4294967295 [], .node 4294967295 [.node
    5284353840 [.node 6121141600 [], .comp 9241, .node 5973262995 [.node 7064990410 [], .comp
    9241]], .node 4536270292 [.node 5309554588 []]]], .node 4091859789 [.node 4630713790 [.node
    5260949612 [], .comp 9241, .node 5151340742 [.node 5943375940 [], .comp 9241]], .node
    4294967295 []], .comp 6917], .node 2667642933 [], .node 2776206203 [.node 3538650847 [.node
    3838159603 []], .node 2827464226 [], .node 2948878023 [.node 4065374999 [.node 4294967295
    [.comp 9241]], .node 3070530823 []]], .node 2756887038 [.node 3507322958 [.node 3794050820
    []], .node 2803454372 []], .comp 6917], .prune, .prune]

theorem ok51 : chk 65537 [a49, a50] 64 c51 a51.1 a51.2.1 a51.2.2.1 a51.2.2.2 = true := by
  decide +kernel

noncomputable def a52 : ℕ × ℕ × ℕ × List ℕ :=
  (15634589154044542976,
    15557901323895709981,
    131071, [607, 223, 3967, 16381, 131071])

noncomputable def c52 : Cert :=
  .node 2317498 [.node 3870674 [.node 4375401 [.node 4402562 [], .node 5056148 [.node 5209063
    []], .node 4528390 [.node 4589322 []]], .node 4194303 [.node 4194303 []], .node 3923277
    []], .node 5918937 [.node 16777215 [.hole, .node 16777215 [], .node 19671161 [.node
    20104654 [.node 19886534 [], .node 17636593 []], .node 20678651 [.node 21389219 [.node
    19886534 []], .node 19886534 []], .node 17508468 []], .node 27226427 [.node 29737758 [.node
    33307664 [.node 31421204 [], .node 32882312 []], .node 27430706 [], .node 28395347 []],
    .node 29525043 [.node 27189782 [], .node 28137260 []], .node 37320660 [.node 37851773 [],
    .node 42779359 [.node 44301873 [], .node 49839557 [.node 53058527 [], .node 53060366 [.node
    57866011 []], .node 51467860 [.node 55717290 []], .node 52728212 [.comp 5821, .node
    57415227 [.comp 5821], .node 57417687 [.comp 5821, .node 65138733 [.comp 5821]]]], .node
    44303154 [.node 46427875 []], .node 43187405 [.node 45034429 []], .node 44071352 [.comp
    5821, .node 46137240 [.comp 5821], .node 46138828 [.comp 5821, .node 49215232 [.comp
    5821]]]], .node 42583209 [.node 44065395 [], .node 44066663 [.node 46131367 []], .node
    42962646 [.node 44755399 []], .node 43837323 [.comp 5821, .node 45844421 [.comp 5821],
    .node 45845989 [.comp 5821, .node 48827110 [.comp 5821]]]], .node 37852709 [.node 38558368
    []], .node 36674559 [.node 37251937 []], .node 37683363 [.comp 5821, .node 38357695 [.comp
    5821], .node 38358793 [.comp 5821, .node 39296608 [.comp 5821]]]], .node 24975391 [], .node
    25655579 []], .node 27198655 [.node 30911053 [.node 31322431 [], .node 33554431 [.node
    33554431 [.node 33554431 []], .node 33554431 [], .node 33554431 [.node 33554431 []]], .node
    28773967 [.node 28868905 []]], .node 29847255 [.node 27138199 []], .node 39076944 [.node
    40017895 [], .node 47225721 [.node 52209925 [.node 57408053 [], .node 57410513 [.node
    65127960 []]], .node 50144467 [], .node 57307890 [.node 65609108 [.node 67108863 [], .node
    67108863 [.node 74745201 []]], .node 63755601 [], .node 63758634 [.node 67108863 []], .node
    61159840 [.node 67108863 [.node 72320377 []], .node 67108863 []]], .node 50146344 [.node
    54650346 []], .node 48524653 [.node 55080495 [.node 61988933 []], .node 52422801 []]],
    .node 45734691 [.node 48236155 [], .node 48237891 [.node 52032935 []], .node 46735437
    [.node 50009703 []]], .node 40019091 [.node 41346815 []], .node 38850287 [.node 40058994
    []]], .node 24605603 []], .node 16777215 [.node 16777215 []]], .node 6288327 [], .node
    7237052 [.node 8073799 []], .node 6548216 [.node 7223929 []]], .node 2373272 [], .node
    2097151 []]

theorem ok52 : chk 65537 [a7] 64 c52 a52.1 a52.2.1 a52.2.2.1 a52.2.2.2 = true := by
  decide +kernel

noncomputable def a53 : ℕ × ℕ × ℕ × List ℕ :=
  (3424695672086660974895513376104446476052387315973095424,
    3407873762150331857251013100051999330069595094254343059,
    16248823, [223, 131071, 155383, 262111, 262147, 524287, 16248823])

noncomputable def c53 : Cert :=
  .node 730304699 [.prune, .comp 5197, .node 1550572339 [.node 1846911553 [.node 1762720343 []],
    .node 1846919637 [.node 2147483647 [.node 2268950249 [], .node 2147483647 [.node 2274799948
    []]], .node 1762729811 []], .comp 5197, .node 4294967295 [.node 5016546591 [.node
    5679958952 [.node 5753836283 []], .comp 9241], .node 5679947491 [.node 7200135566 [.node
    8494720661 [.node 8589934591 []], .comp 9241, .node 7511191401 []], .node 6545562566 [.node
    6760054222 []], .node 5753823215 []], .node 6950321416 [.node 8589934591 [.node 10039394471
    [.node 10863228340 []], .comp 9241, .node 9054168153 []], .node 10182531883 [.node
    13747039157 [.node 16882834636 [.node 17738333475 [.node 19150684332 []]], .comp 9241,
    .node 15340010821 []], .node 12240187013 [.node 13487238249 []], .node 11108152301 []],
    .node 8473961451 [.node 8589934591 []], .node 7282645929 []], .comp 5197], .node 4013138745
    [.node 4514781087 [.node 5111820957 [.node 5114361119 []], .comp 9241, .node 4634538299
    [.node 5357109261 [.node 5397318175 []], .comp 9241]], .node 5111810643 [.node 6545368109
    [.node 7722181473 [.node 8192479091 []], .comp 9241, .node 7139935395 [.node 8589934591
    [.node 8589934591 []], .comp 9241, .node 7514060792 []], .node 6759823767 []], .node
    5890817599 [.node 6008716204 []], .node 5357096517 [.node 6346591353 [.node 6578224860 []],
    .node 5397303391 []], .node 5114349503 []], .node 4055221012 [], .node 6177829990 [.node
    8473599329 [.node 9266783119 [.node 10013240615 []], .comp 9241, .node 8609084071 [.node
    10333188653 [.node 11287685697 []], .comp 9241, .node 9247974754 []], .node 8589934591 []],
    .node 9333599949 [.node 12688917914 [.node 15675992701 [.node 17179869183 []], .comp 9241,
    .node 14777125016 [.node 17244579825 [.node 18687470064 [], .node 19827382427 [.node
    21759065095 []]], .comp 9241, .node 16809905809 []], .node 14159192292 []], .node
    11298113543 [.node 12449126278 []], .node 10527357551 [.node 12924307105 [.node 14452922637
    []], .node 11619365137 []], .node 10181894813 []], .node 7532063099 [.node 8085720688 []],
    .node 6811520207 [.node 8589934591 [.node 8589934591 []], .node 7217884986 []], .node
    6372031299 []], .comp 5197], .node 1427859507 []], .node 1073741823 [.comp 5197, .comp
    8941], .node 994146247 [.comp 5197]]

theorem ok53 : chk 65537 [] 64 c53 a53.1 a53.2.1 a53.2.2.1 a53.2.2.2 = true := by
  decide +kernel

noncomputable def a54 : ℕ × ℕ × ℕ × List ℕ :=
  (2096328063057853054456878265176106175338015863352442876426190483454043162668487421270343811072,
    2086030959009720225427374522438911223811804015610928647040093926696537694044983273433889626797,
    34360131583, [155383, 262111, 524287, 1769281, 536866807, 2147483647, 4295032831, 34360131583])

noncomputable def c54 : Cert :=
  .node 858559453224 [.node 11496978635021 [.comp 13367, .node 13765345543371 [.node
    15497639405585 [.comp 180797, .comp 22039], .comp 22039], .node 12782084774960 [.comp
    180797, .comp 22039], .comp 204331, .comp 13807, .prune, .comp 20897, .comp 22039, .comp
    28627, .node 42429891032800 [.comp 13367, .node 70368744177663 [.comp 7129, .node
    140737488355327 [.node 160891952475179 [.comp 31489, .comp 2167447, .node 165078296832146
    [.comp 31489, .comp 2167447]], .comp 180797, .comp 7129, .node 150165865967408 [.node
    174165613100683 [.comp 31489, .comp 2167447, .node 180173466996046 [.comp 31489, .comp
    2167447, .node 167342635176418 []], .node 166840907614208 []], .comp 31489, .comp 2167447,
    .node 153287038905783 [.comp 31489, .comp 64933369]], .node 150166084448852 [.node
    174165887405708 [.comp 31489, .comp 2167447, .node 180173781520129 [.comp 31489, .comp
    2167447, .node 167342951719111 []], .node 166840907614208 []], .comp 31489, .comp 2167447,
    .node 162554879403361 [.node 189826703023011 [.comp 31489, .comp 2167447, .node
    198307548812403 [.comp 31489, .comp 2167447, .node 185747934052163 []], .node
    178019501273973 []], .comp 31489, .comp 2167447, .node 167304284056904 [.comp 31489, .comp
    2167447, .node 166840907614208 []]], .node 153287284076006 [.comp 31489, .comp 2167447]],
    .node 141437237257115 [.comp 31489, .comp 2167447], .comp 22039], .node 70368744177663 [],
    .comp 22039], .node 67460833297378 [.comp 180797, .comp 22039], .comp 204331, .comp 13807,
    .comp 22039, .comp 195887, .node 128677193766177 [.prune, .node 140737488355327 [], .node
    166795714529301 [.node 200496690400565 [.comp 31489], .comp 31489, .comp 7129, .node
    185073945428237 [.node 225172055155839 [.comp 31489], .comp 31489], .node 185074332605406
    [.node 225172584192980 [.comp 31489], .comp 31489, .node 207851713759698 [.node
    256774157629822 [.comp 31489], .comp 31489]]], .comp 7129, .prune, .node 139159605881542
    [.node 150897174615954 [.comp 31489]], .node 139160083481953 [.node 150897412200977 [.comp
    31489], .node 140737488355327 [.node 164461409049470 [.comp 31489]]], .comp 22039], .comp
    1392851], .comp 9811, .prune, .comp 3327089, .node 13283301870197 [.node 16461848752865
    [.node 17738606298087 [.comp 180797, .node 17750710236150 [], .comp 22039, .node
    17751083222441 [.node 17765443755627 []]], .comp 22039], .node 15195519316440 [.comp
    180797, .comp 22039], .comp 22039], .comp 1392851], .comp 204331, .node 1916287905452
    [.node 4559124964038 [.comp 13367, .node 4990198787862 [], .comp 2690557, .comp 13807,
    .comp 28627, .node 6966720128196 [.comp 13367, .node 8026194211864 [], .comp 204331, .comp
    13807, .comp 195887, .comp 1392851], .node 11872011341751 [.comp 13367, .node
    14762619349891 [], .comp 204331, .comp 13807, .comp 195887], .comp 195887, .comp 1871621],
    .comp 204331, .comp 20897, .comp 28627, .node 2199023255551 [.comp 13367, .comp 204331,
    .comp 195887], .node 2245983129409 [.comp 13367, .comp 204331, .comp 13807, .comp 195887],
    .comp 195887], .comp 20897, .comp 28627, .node 904777734578 [.comp 2690557, .comp 195887],
    .node 904777992808 [.comp 204331, .comp 195887], .comp 195887]

theorem ok54 : chk 65537 [] 64 c54 a54.1 a54.2.1 a54.2.2.1 a54.2.2.2 = true := by
  decide +kernel

noncomputable def a55 : ℕ × ℕ × ℕ × List ℕ :=
  (61010478319414257062027852599043940126315433127546281180917566169878238224982212608,
    60710796580354301299980982742760738740556412019108438204146382727097186100580459859,
    4295032831, [155383, 262111, 262147, 524287, 1769281, 536866807, 2147483647, 4295032831])

noncomputable def c55 : Cert :=
  .node 449275659799 [.node 11498672102455 [.comp 13367, .node 13767599814263 [.comp 22039, .comp
    306253], .prune, .comp 204331, .comp 13807, .prune, .comp 20897, .comp 22039, .prune, .comp
    306253, .node 18507182590234 [.comp 13367, .node 24312161871274 [.comp 22039, .node
    25111847188858 []], .comp 13807, .comp 22039, .node 18595303921407 [], .comp 1392851],
    .comp 28627, .node 42452965165240 [.comp 13367, .node 70368744177663 [.comp 7129, .node
    70368744177663 [], .comp 22039, .comp 306253], .comp 204331, .comp 13807, .comp 22039,
    .comp 306253, .prune, .comp 195887, .node 128907384012564 [.prune, .node 140737488355327
    [], .node 167182690269149 [.node 201012960178599 [.comp 31489], .comp 31489, .comp 7129,
    .node 185550891719031 [.node 225823959010111 [.comp 31489], .comp 31489, .comp 857581],
    .comp 857581], .comp 7129, .node 139453876434646 [.node 151189658697759 [.comp 31489],
    .comp 857581], .comp 22039, .comp 306253, .comp 857581], .comp 1392851], .comp 9811,
    .prune, .prune, .node 13286599510985 [.comp 13367, .node 16466523971129 [.comp 22039],
    .comp 13807, .comp 22039, .node 16276436259223 [.node 19386672522557 [.node 19567855369007
    [], .comp 22039], .comp 22039], .comp 1871621], .comp 195887, .node 13285750931693 [.node
    16465320868983 [.comp 22039, .comp 14361211], .comp 22039, .comp 306253], .comp 1871621,
    .prune], .node 930087605031 [.comp 204331, .node 2075886557330 [.node 4938531287063 [.comp
    13367, .node 5405424802996 [.node 5510591595546 [], .comp 306253], .node 4989615697274 [],
    .comp 204331, .comp 13807, .comp 306253, .comp 28627, .node 7546064219077 [.comp 13367,
    .node 8693429902839 [.node 8796093022207 [], .comp 306253], .node 8024685908169 [], .comp
    204331, .comp 13807, .comp 306253, .comp 195887, .comp 1871621], .node 12947406707895
    [.comp 13367, .node 15987378834389 [.node 17592186044415 [.comp 180797], .comp 306253],
    .node 14757548980367 [.comp 180797], .comp 204331, .comp 13807, .comp 306253, .comp 195887,
    .prune], .prune, .node 4989684085940 [.comp 13367, .node 5510675011095 [.node 5640375021621
    []], .node 5051444045554 [], .comp 13807, .comp 1871621], .comp 195887, .comp 1392851,
    .node 9903661905721 [.comp 13367, .node 11839838777607 [.node 11974978732641 [], .node
    13207294353549 [.comp 180797, .node 13507336432031 [], .comp 22039], .comp 22039], .node
    10929064682169 [.comp 180797, .node 10977044836437 [], .comp 22039], .comp 204331, .comp
    13807, .comp 22039, .node 33434823071261 [.comp 13367, .node 47507006892103 [.node
    57599956845200 [], .node 74639149545513 [.node 81269965572176 [], .comp 180797, .comp 7129,
    .node 102993057560446 [.node 116059551101186 [], .comp 7129, .node 107132204641839 [.node
    122698760910575 []]], .node 75018582410675 [.node 82332914400689 []], .comp 22039], .comp
    22039], .node 35358624615314 [], .node 43852343760315 [.comp 180797, .node 53168782283851
    [], .comp 22039], .comp 2690557, .comp 13807, .comp 22039]]], .comp 204331, .comp 20897,
    .comp 28627, .node 2238475953345 [.comp 13367, .comp 204331, .comp 13807, .comp 195887],
    .node 2450024571677 [.comp 13367, .comp 204331, .comp 13807, .comp 195887, .node
    3270369139291 [.comp 13367, .comp 204331, .comp 13807]], .node 3897702519285 [.comp 13367,
    .comp 204331, .comp 13807, .comp 195887, .comp 1871621], .comp 195887, .node 2315370181744
    [.comp 13367, .comp 2690557, .comp 13807, .node 2808234542181 [.comp 13367, .comp 204331,
    .comp 13807]]], .comp 20897, .node 927623412614 [], .comp 28627, .node 987007723522 [.comp
    2690557, .node 927623412614 [], .comp 195887], .node 987008005215 [.comp 204331, .node
    927623412614 [], .comp 195887, .node 1035432430372 [.comp 204331]], .node 1099511627775
    [.comp 204331, .comp 195887], .comp 195887, .node 964412952940 [.comp 204331, .node
    1035432092177 [.comp 204331]]], .node 602882954821 [.node 769614738063 [.comp 204331, .comp
    28627, .node 798664135132 [.comp 204331, .comp 195887], .node 798664336343 [.comp 204331,
    .comp 195887, .node 817085604809 [.comp 204331]], .node 920207794704 [.comp 204331, .comp
    195887], .comp 195887, .node 782481429553 [.comp 204331, .node 817085373149 [.comp
    204331]]], .comp 204331, .comp 20897, .comp 28627, .node 608234075132 [.comp 2690557],
    .node 608234191830 [.comp 204331, .node 599345180007 [.comp 2690557]], .node 676258643430
    [.comp 204331, .comp 3327089], .node 593979062169 [.comp 204331, .node 599345041515 [.comp
    204331]]], .comp 20897, .hole, .comp 28627, .node 433440526769 [.node 399950702279 []],
    .node 476783575549 [], .prune, .node 422995580090 []]

theorem ok55 : chk 65537 [a54] 64 c55 a55.1 a55.2.1 a55.2.2.1 a55.2.2.2 = true := by
  decide +kernel

noncomputable def a56 : ℕ × ℕ × ℕ × List ℕ :=
  (6614668381999311186279400820449102975286387389292868468975075328,
    6582177323116865798751369417441306518266048813236103196415567187,
    536866807, [155383, 262111, 262147, 524287, 1769281, 536866807])

noncomputable def c56 : Cert :=
  .node 31115409630 [.node 83201428295 [.hole, .node 116385212124 [.node 137438953471 [.node
    149072173383 [.node 152707129524 [.comp 28627, .node 140242615133 []], .comp 20897, .comp
    28627, .node 137621639583 []], .comp 20897, .comp 28627, .node 137423224634 []], .node
    127008864340 [.node 128119556495 [], .comp 20897], .comp 20897, .node 135510331270 [.node
    159943660035 [.node 178929454311 [.node 187412021685 [.comp 28627], .comp 20897, .comp
    28627], .comp 20897, .comp 28627], .node 137605521075 [.node 139982029807 [.comp 28627],
    .comp 20897, .comp 28627], .comp 20897]], .node 101990690266 [.node 109551690942 [.comp
    20897], .comp 20897], .comp 9241, .node 86986253916 [.comp 20897], .comp 20897, .node
    93491686619 [.node 116385024148 [.node 127008640481 [.node 128119307995 [], .comp 20897],
    .comp 20897], .node 99592721601 [.comp 20897], .comp 20897], .node 266446546971 [.node
    680362371387 [.node 2921065638368 [.comp 13367, .prune, .comp 20897, .node 3067940464784
    [.comp 13367], .comp 28627, .node 3671464453267 [.comp 13367, .node 3997588669972 [.comp
    13367]], .node 4398046511103 [.comp 13367, .node 4742257065308 [.comp 13367, .node
    5257622599319 [.node 5362408618164 []], .node 4779648982749 []]], .node 10406766207541
    [.comp 13367, .node 12507085141149 [.node 14043009692463 [.comp 180797, .comp 22039], .comp
    22039], .node 11544982401393 [.comp 180797, .comp 22039], .comp 22039], .node 2753006810305
    [.comp 13367]], .node 1209327989557 [.node 2138762065903 [.comp 28627, .node 2327448570784
    [.comp 13367], .node 2590522416431 [.comp 13367], .node 4398046511103 [.comp 13367]], .comp
    20897, .comp 28627, .node 1331372202739 [], .node 1357413946765 [], .node 1750346170127
    []], .comp 20897, .node 2696536448879 [.comp 13367, .prune, .prune, .comp 20897, .comp
    28627, .node 3389309781957 [.comp 13367], .node 4181029134568 [.comp 13367]], .comp 28627,
    .node 695390890997 [], .node 695391043536 [], .node 785755563871 []], .node 395119151694
    [.node 549755813887 [.node 623274865559 [.comp 28627, .node 630953751305 [], .node
    630953876885 [], .node 704462234439 []], .comp 20897, .comp 28627, .node 549755813887 [],
    .node 549755813887 [], .node 552017855207 []], .comp 20897, .comp 28627, .node 374081511384
    [], .node 411488914761 []], .node 303048931703 [.node 343904493057 [.comp 28627, .node
    317491889816 [], .node 352768161931 []], .comp 20897, .comp 28627, .node 275572138889 [],
    .node 306190810000 []], .comp 20897, .node 362195865717 [.node 680355947705 [.node
    1209307694585 [.node 2138698588435 [.comp 28627, .node 2327373399200 [.comp 13367], .node
    2590420825771 [.comp 13367]], .comp 20897, .comp 28627, .node 1331347604813 [], .node
    1357386052701 []], .comp 20897, .comp 28627, .node 695383570349 [], .node 695383722885 []],
    .node 505839691345 [.node 571343529745 [.comp 28627, .node 573603451116 [], .node
    573603565283 []], .comp 20897, .comp 28627, .node 497029526782 []], .comp 20897, .comp
    28627, .node 336676855806 []], .comp 28627, .node 264649157859 []]], .prune, .node
    46993595054 [.node 58544848638 [.node 68232945159 [.node 68719476735 [.comp 20897]], .node
    58597134766 [], .node 62547063815 [.node 68719476735 [.node 69295593415 [.comp 20897],
    .comp 20897], .node 63044153063 []]], .node 53665994983 [], .node 48787400290 [.node
    56860823527 []], .node 73126036387 [.node 98910474661 [.node 121756636241 [.node
    132455630889 [.node 134045584897 [], .comp 20897], .comp 20897], .node 105694781077 [.comp
    20897], .comp 20897, .node 112391033304 [.node 137438953471 [.node 143061072837 [.node
    145903763364 [.comp 28627], .comp 20897, .comp 28627], .comp 20897, .comp 28627], .node
    122267081965 [.node 122875500444 [], .comp 20897], .comp 20897]], .node 88317281564 [.node
    92729054839 [.comp 20897], .comp 20897], .node 75088242412 [.comp 20897], .comp 20897,
    .node 80957673471 [.node 98910338894 [.node 105694611954 [.comp 20897], .comp 20897], .node
    84299337997 [.comp 20897], .comp 20897]]], .node 34359738367 [], .node 39637420853 [.node
    49286805941 [.node 56677506816 [], .node 51525153565 [.node 60614501564 [.node 60922592859
    []]]], .node 44806098067 [], .node 40325588557 [.node 46372532103 []]]]

theorem ok56 : chk 65537 [a55] 64 c56 a56.1 a56.2.1 a56.2.2.1 a56.2.2.2 = true := by
  decide +kernel

noncomputable def a57 : ℕ × ℕ × ℕ × List ℕ :=
  (28406641452924912863382869106111183637694964851928395622258499362461057024,
    28267108842182868410512062236197182752933444059851996876382462321974721351,
    4295032831, [155383, 262147, 524221, 1769281, 536866807, 4295032831])

noncomputable def c57 : Cert :=
  .node 77786069961 [.node 110603523421 [.node 137438953471 [.node 143618776237 [.node
    146803200595 []]], .node 121105297563 [.node 121645977143 []], .node 129560244597 [.node
    154585241864 [.node 173906022099 [.node 182184062369 []]], .node 137438953471 [.node
    137438953471 []]]], .node 96485937089 [.node 103350974260 []], .node 80855889156 [], .node
    87714701803 [.node 110603338224 [.node 121105075527 [.node 121645730719 []]], .node
    93016143649 []], .node 265727538653 [.node 786494406537 [.node 10526824869321 [.comp 13367,
    .node 12667358135789 [.node 14245382665376 [.comp 180797], .comp 306253], .node
    11692926207169 [.comp 180797], .comp 204331, .comp 13807, .prune, .prune, .comp 88379,
    .comp 306253, .node 17592186044415 [.comp 13367, .node 22055120060945 [.node 27880523998071
    [.comp 180797]], .node 20217128933127 [.comp 180797], .comp 13807], .node 10718690094080
    [.node 13149824614491 [.node 15021098423739 [.comp 180797]], .node 12053982983431 [.comp
    180797]]], .comp 204331, .node 1754016681137 [.node 4398046511103 [.comp 13367, .comp
    204331, .comp 13807, .node 11755125868303 [.comp 13367, .node 14597174740413 [.comp
    306253], .comp 204331, .comp 13807, .comp 306253], .node 4397534799584 []], .comp 204331,
    .node 2241766108613 [.comp 13367, .comp 204331, .comp 13807]], .node 904092876935 [.comp
    204331], .node 9651939464601 [.comp 13367, .node 11696109133429 [], .prune, .comp 204331,
    .comp 13807, .prune, .prune, .comp 88379]], .node 411691449185 [.node 552382409174 [.node
    705056048151 [.comp 2690557, .node 798120808484 [.comp 204331]], .comp 204331, .node
    607918905339 [.comp 2690557]], .node 433264384311 []], .node 306314154777 [.node
    352931897051 [.node 364436880362 []], .node 310261607307 []], .node 374268841571 [.node
    786485042089 [.comp 204331, .node 1753970106229 [.node 4398046511103 [.comp 13367, .comp
    204331, .comp 13807, .node 11753034293557 [.comp 13367, .node 14594218381288 [.node
    16935755849773 [.comp 180797]], .node 13378005292923 [.comp 180797], .comp 2690557, .comp
    13807]], .comp 204331, .node 2241690030110 [.comp 13367, .comp 204331, .comp 13807]], .node
    904080502759 [.comp 204331]], .node 549755813887 [.node 640971446454 [.comp 204331, .node
    725578982955 [.comp 204331]], .node 552662027459 [.comp 204331]], .node 389942634997 []]]]

theorem ok57 : chk 65537 [] 64 c57 a57.1 a57.2.1 a57.2.2.1 a57.2.2.2 = true := by
  decide +kernel

noncomputable def a58 : ℕ × ℕ × ℕ × List ℕ :=
  (183573620561323377246560351158886497558202417152,
    182671915289867076735795267127624307404373915953,
    1769281, [131071, 155383, 262147, 524221, 1769281])

noncomputable def c58 : Cert :=
  .node 1069351789 [.prune, .prune, .prune, .node 8589934591 [.node 11882031683 [.node
    15168368189 [.node 17179869183 []], .comp 9241, .node 13451604068 []], .node 16426204173
    [.node 25336258720 [.node 34597020625 [.node 40913016143 [.node 45038124285 [], .node
    41573733137 [.node 46235496230 []]], .node 37765808275 [], .node 34618718063 [.node
    38109196745 []], .node 48260698947 [.node 59213065287 [.node 68261823296 [.node 68719476735
    []], .node 59318558736 [], .node 63011097473 [.node 68719476735 [.node 69242391107 []],
    .node 63512567971 []]], .node 54658103554 [], .node 50103388271 [.node 57760037999 []]]],
    .node 29258928382 [], .comp 9241, .node 32742066894 [.node 35718571215 [.node 39106196013
    [], .node 35847411192 [.node 39603497395 []]]]], .node 19979022408 [.node 22340889955 [],
    .node 24316037343 [.node 27906771317 []]], .node 17581184613 [.node 19585449913 []]], .node
    10438151745 [.node 11630302518 []], .node 39059219156 [.node 433753655071 [.prune, .prune,
    .node 1065676786091 [.node 3592384556693 [.comp 13367, .prune, .node 7482052737965 [.comp
    13367, .node 8796093022207 [.node 8846275146182 [.comp 180797], .comp 306253], .node
    8046230191905 [], .comp 306253, .comp 195887, .node 70368744177663 [.comp 13367, .node
    259479671424883 [.node 308960426391256 [.comp 9014141, .comp 31489, .comp 2167447, .comp
    3623821], .comp 31489, .comp 2167447, .node 2791383192702843 [.prune, .comp 9014141, .comp
    31489, .node 3035549112497397 [], .comp 2167447, .comp 3623821, .node 3606683126339681
    [.node 4024996573702717 [], .comp 36587], .prune, .comp 36587], .comp 3623821, .prune,
    .node 283214910927449 [.node 378138025724755 [.comp 9014141, .comp 31489, .comp 2167447,
    .comp 3623821], .comp 9014141, .comp 31489, .comp 2167447, .comp 3623821]], .node
    98987383038039 [.node 115190999813185 [], .node 103672288543399 [.node 123964595127156
    []]], .node 235880958332952 [.node 283201075876702 [.comp 9014141, .comp 31489, .comp
    3623821], .comp 31489, .comp 180797, .node 2575702034742707 [.prune, .comp 9014141, .comp
    31489, .node 2800910821899507 [], .comp 38831803, .node 3327644496738591 [.node
    3713387069676657 [], .comp 36587], .prune, .comp 36587], .comp 3623821, .node
    281474976710655 [.node 346607577327994 [.comp 9014141, .comp 31489, .comp 3623821], .comp
    31489, .comp 3623821]], .node 70368744177663 []]], .comp 195887, .node 5697904167890 [.comp
    13367, .node 6545954611476 [.node 6921509843613 []], .node 5891345771020 []]], .node
    1168677094478 [.node 1099511627775 [], .comp 195887, .node 1269361499034 []], .node
    973598670711 [], .comp 195887, .node 1099511627775 []], .comp 9241, .node 615412561560
    [.node 837723139908 [.node 988347760739 [.comp 195887, .node 1048520793646 []], .comp
    195887, .node 865156459764 []], .node 692998762708 [.comp 195887, .node 697908958901 []],
    .node 606956726756 []], .node 463532435510 [.node 428203534667 []], .node 968823128678
    [.prune, .node 3266100186919 [.comp 13367, .prune, .node 6803150452005 [.comp 13367, .node
    8048049957502 [], .comp 195887], .comp 195887], .node 1099511627775 [.comp 195887], .comp
    195887], .prune, .node 400284001553 []], .prune, .hole, .node 49673158946 [.node
    58067617413 [.node 58077837324 []], .node 52261024125 [.node 62888894987 [.node 63562208641
    []]]], .node 44705744437 [], .node 39738549071 [.node 46454123877 []], .node 68069295364
    [.node 84985787684 [.node 106676740065 [.node 116413235534 [.node 116459601376 []]], .node
    89625225887 [], .node 96979115636 [.node 124204648066 [.node 137438953471 [.node
    137438953471 []]], .node 104813980029 []]], .node 75632296379 [.node 78281241627 []], .node
    68719476735 [], .node 68719476735 [.node 84985667407 [.node 89625077257 []], .node
    69583493871 []]]], .node 9111251417 []]]

theorem ok58 : chk 65537 [a57] 64 c58 a58.1 a58.2.1 a58.2.2.1 a58.2.2.2 = true := by
  decide +kernel

noncomputable def a59 : ℕ × ℕ × ℕ × List ℕ :=
  (103755998513138876248421874612914446401536,
    103246412124398033289113073122711602851313,
    524221, [223, 3967, 131071, 155383, 262147, 524221])

noncomputable def c59 : Cert :=
  .node 33554431 [.prune, .node 56339328 [.node 62391836 [], .node 81161536 [.node 98112769 []]],
    .node 213977675 [.node 655546702 [.node 1407400178 [.node 1683171794 [.node 1558010131 []],
    .node 1683179348 [.node 2093363125 [.node 2054980028 []], .node 1558018761 []], .node
    4270459860 [.node 4804267342 [.node 5486107332 [.node 5539762761 []], .comp 9241], .node
    5486095452 [.node 7103885390 [.node 8511701160 [.node 8589934591 []], .comp 9241, .node
    7430168363 []], .node 6393480715 [.node 6604574729 []], .node 5539749133 []], .node
    6809463969 [.node 8589934591 [.node 10214242284 [.node 11145900547 []], .comp 9241, .node
    9133742870 []], .node 10392847981 [.node 14535067991 [.node 17179869183 [.node 19426688528
    [.node 21277441011 []]], .comp 9241, .node 16497376437 []], .node 12738763824 [.node
    14221287064 []], .node 11455719657 []], .node 8492493201 [.node 8589934591 []], .node
    7154295241 []]], .node 3736554760 [.node 4294967295 [.comp 9241, .node 4358380555 [.node
    5097307402 [.node 5098261527 []], .comp 9241]], .node 4876383815 [.node 6393274576 [.node
    7660211943 [.node 8175779917 []], .comp 9241, .node 7014793552 [.node 8589934591 [.node
    8589934591 []], .comp 9241, .node 7414903400 []], .node 6604327257 []], .node 5682896393
    [.node 5778769401 []], .node 5097294216 [.node 6137925237 [.node 6355607568 []], .node
    5098246137 []]], .node 5958032775 [.node 8492084033 [.node 9362665399 [.node 10216611080
    []], .comp 9241, .node 8638178367 [.node 10564348071 [.node 11664444192 []], .comp 9241,
    .node 9362816769 []], .node 8589934591 []], .node 9447606766 [.node 13323022538 [.node
    16919879032 [.node 17931016481 [.node 19639141629 []]], .comp 9241, .node 15896015753
    [.node 18933673897 [.node 20848367184 [], .node 22405186793 [.node 25137023209 []]], .comp
    9241, .node 17179869183 []], .node 15121577642 []], .node 11676593528 [.node 13035423752
    []], .node 10812822055 [.node 13606882817 [.node 15488305783 []], .node 12097357652 []],
    .node 10413759824 []], .node 7430545507 [.node 8046616175 []], .node 6610826530 [.node
    8589934591 [.node 8589934591 []], .node 7030373215 []], .node 6131946346 []]], .node
    1254606899 []], .node 1009210537 [], .node 883053768 []], .prune, .node 267232841 [.node
    272246224 [], .node 268435455 []], .node 241615115 [], .node 208087366 []], .hole, .node
    36734453 []]

theorem ok59 : chk 65537 [a58] 64 c59 a59.1 a59.2.1 a59.2.2.1 a59.2.2.2 = true := by
  decide +kernel

noncomputable def a60 : ℕ × ℕ × ℕ × List ℕ :=
  (755007772505609605289036742656,
    751303932442622057509982437399,
    262111, [223, 3967, 131071, 155383, 262111])

noncomputable def c60 : Cert :=
  .node 2616538 [.node 4194303 [.node 5393759 [.node 5623505 [], .node 6467134 [.node 7009789
    []], .node 5830442 [.node 6235875 []]], .node 4194303 [], .node 4667819 [.node 4744341 []],
    .node 4194303 [.node 4194303 []]], .node 7949237 [.node 34439609 [.prune, .node 38872755
    [], .node 63328195 [.node 67108863 [], .node 70746055 [.node 80132275 []], .node 92627091
    [.node 111940494 [], .node 134217727 [.node 162883885 []]]], .node 239954271 [.hole, .node
    677063259 [.comp 5197, .node 1328729655 [.node 1540547596 [.node 1416942883 []], .node
    1540553221 [.node 1832714388 [.node 1746122058 []], .node 1416949000 []], .comp 5197, .node
    3037993452 [.node 3604584439 [], .node 4005082424 [.node 4405590666 [.node 4858656332 [],
    .comp 9241]], .node 4294967295 [.node 4923314446 [.node 5560730395 [.node 5618248919 []],
    .comp 9241], .node 5560719410 [.node 7026518883 [.node 8254101897 [.node 8589934591 []],
    .comp 9241, .node 7304092246 []], .node 6387729943 [.node 6573665963 []], .node 5618236459
    []]], .comp 5197], .node 2700394013 [.node 3204012255 [], .node 3604503529 [.node
    4294967295 [.comp 9241, .node 4294967295 [.comp 9241]]], .node 3938556657 [.node 4430876239
    [.node 5004521159 [], .comp 9241, .node 4535356682 [.node 5225030616 [.node 5244666660 []],
    .comp 9241]], .node 5004511273 [.node 6387544750 [.node 7503453441 [.node 7920322445 []],
    .comp 9241, .node 6932332036 [.node 8339737573 [.node 8589934591 []], .comp 9241, .node
    7260436551 []], .node 6573448041 []], .node 5748777229 [.node 5843049764 []], .node
    5225018493 [.node 6162056058 [.node 6352861499 []], .node 5244652700 []]], .node 3968437097
    []], .comp 5197], .node 1192195219 []], .node 998210394 [.comp 5197], .node 887293311
    [.comp 5197]], .prune, .node 268435455 [.node 305030638 [], .node 271137895 []], .node
    268435455 [], .node 240741757 []], .node 1073741823 [.prune, .prune, .prune, .comp 5197,
    .prune, .node 8589934591 [.node 11438369125 [.node 14196781395 [.node 16062948274 []],
    .comp 9241, .node 12739231055 []], .node 15092226844 [.node 21651698531 [.node 29692873571
    [.node 34245788888 [], .node 35257280440 [.node 41223175743 [.node 45086847065 [], .node
    41866432833 [.node 46196213366 []]], .node 38278613137 [], .node 35334162187 [.node
    38645882730 []]]], .node 24192462505 [], .comp 9241, .node 26314180198 [.node 30164311453
    []]], .node 17893191941 [.node 19593776559 [], .node 20962713109 [.node 23335488698 []]],
    .node 17179869183 []], .node 10203204656 [.node 11225732568 []], .hole, .comp 5197, .node
    9017097285 []], .comp 8941], .node 41955796 [.node 49728207 []]], .hole, .node 8388607
    [.node 7978742 []], .node 9096867 [.node 10523360 []], .node 8388607 [.node 9671387 []],
    .node 7077128 []], .node 4066233 [.node 7950401 [.node 12334075 [.node 15111464 [.node
    15258880 []], .node 17314418 [.node 17478163 [], .node 23335014 [.node 24885391 []]], .node
    16777215 [.node 16903147 [], .node 22845695 [.node 25450335 []]], .node 11827103 []], .node
    8388607 [.node 7980619 []], .node 9098391 [.node 10525400 []], .node 8388607 [.node 9673357
    []], .node 7077128 []], .node 4194303 [.node 4194303 []], .node 4169868 []], .node 2748577
    [], .node 2369568 []]

theorem ok60 : chk 65537 [a53, a56, a59] 64 c60 a60.1 a60.2.1 a60.2.2.1 a60.2.2.2 = true := by
  decide +kernel

noncomputable def a61 : ℕ × ℕ × ℕ × List ℕ :=
  (126358335991286016858356418945837975963486648608663987902789273898989912064,
    125737667724839351432790408344030545118339527617832294882297953388362403951,
    1073733343, [223, 8191, 155383, 16777183, 259979263, 1073733343])

noncomputable def c61 : Cert :=
  .node 9164981043 [.node 12816343964 [.node 16175437899 [.node 17179869183 [.node 18643436007
    [.node 20497004448 []]], .node 17179869183 [], .comp 19379], .comp 9241, .node 14472200073
    [.node 15536389637 []], .comp 33601, .node 13479789823 [], .comp 19379], .node 17179869183
    [.node 26617420535 [.node 35761163203 [.node 41863591937 [.node 45854053022 [], .node
    42711315507 [.node 47227037505 [], .comp 33773], .comp 33773], .node 38873283750 [], .node
    35984989518 [.node 39425772177 [], .comp 33773], .comp 33773, .node 48997122674 [.node
    59267207710 [.node 67595175332 [], .node 63055420540 [.node 68719476735 [], .comp 33773],
    .comp 33773], .node 55033732271 [], .node 51004961661 [.node 58204878205 [], .comp 33773],
    .comp 33773, .node 62769236736 [.node 72705988832 [.node 84267352125 [], .node 78859415509
    [.node 92036033477 [], .comp 33773], .comp 33773], .node 68719476735 [], .node 67679221889
    [.node 72885147375 [], .comp 33773], .comp 33773]], .node 42579816489 [.node 50686882268
    [.node 56656617720 [], .node 52812228427 [.node 59893434937 [], .comp 33773], .comp 33773],
    .node 47066315006 [], .node 43595384243 [.node 48749661370 [], .comp 33773], .comp 33773],
    .comp 19379], .node 30563453056 [], .comp 9241, .node 34029866332 [.node 36865642100 [.node
    40181879355 [], .node 37199914354 [.node 40888863159 [], .comp 33773], .comp 33773], .node
    34099968435 [], .node 37091831178 [.node 44154911619 [.node 48998352999 [], .node
    45391357091 [.node 51006405993 [], .comp 33773], .comp 33773], .node 40758318479 [], .node
    37482422199 [.node 41608674107 [], .comp 33773], .comp 33773]], .comp 33601, .node
    30564006238 [.node 34359738367 [.node 34359738367 [.comp 33773], .comp 33773]], .comp
    19379], .node 21154706221 [.node 23573652048 [], .node 25583707441 [.node 29208327069 [],
    .node 29208832285 [.node 34030209257 [.node 34100344079 []]]], .node 23573981138 [.node
    26617630337 []], .comp 19379], .node 18788578680 [.node 20862758975 [], .node 20863040160
    [.node 23452087125 []]], .comp 33601, .node 17587355936 [.node 19392056969 []], .node
    38192076950 [.node 216400647679 [.prune, .node 473069843369 [.node 1028989684901 [.comp
    28201, .node 1099511627775 [], .comp 55381], .comp 28201, .node 986843254924 [.prune, .comp
    28201, .node 1057841803820 [], .comp 33773], .comp 33773], .node 300615145045 [.comp
    28201], .comp 9241, .comp 28201, .node 278873675227 [.node 482064941455 [.comp 28201],
    .comp 28201, .comp 33773], .comp 33773, .comp 33601, .prune], .node 68761697473 [.node
    91694471391 [.node 111762655010 [.comp 28201], .comp 28201, .node 103587441834 [.node
    128340953111 [.comp 28201], .comp 28201, .comp 33773], .comp 33773], .node 82518854888
    [.comp 28201], .comp 28201, .node 75889522873 [.node 92027310977 [.comp 28201], .comp
    28201, .comp 33773], .comp 33773, .node 108098650158 [.node 150128596924 [.node
    198837557181 [.comp 28201], .comp 28201, .node 184882078771 [.node 258168215280 [.comp
    28201], .comp 28201, .comp 33773], .comp 33773], .node 137438953471 [.comp 28201], .comp
    28201, .node 126825032915 [.node 151022892953 [.comp 28201], .comp 28201, .comp 33773],
    .comp 33773]], .node 47264862879 [.node 54020053798 [.comp 28201], .comp 28201, .node
    49338724997 [.node 57611117226 [.comp 28201], .comp 28201, .comp 33773], .comp 33773],
    .node 42967975175 [.comp 28201], .comp 28201, .node 38829265206 [.node 44404755206 [.comp
    28201], .comp 28201, .comp 33773], .comp 33773, .comp 33601, .node 49110960787 [.node
    63031055845 [.node 68760976860 [.comp 28201], .comp 28201, .node 68719476735 [.node
    75238716634 [.comp 28201], .comp 28201, .comp 33773], .comp 33773], .node 57300814051
    [.comp 28201], .comp 28201, .node 51852260969 [.node 62297913880 [.comp 28201], .comp
    28201, .comp 33773], .comp 33773]], .comp 19379], .node 11285567917 [.node 12549985495
    [.node 13156730037 []], .node 11651366494 [], .comp 19379], .node 10059154154 [.node
    10268336451 []], .comp 33601, .node 9233781119 [], .node 14058609663 [.node 21479779849
    [.node 31505934319 [.node 34370066450 [.node 37495538497 [.comp 28201], .node 34472973847
    [.node 37932656125 [.comp 28201], .comp 33773], .comp 33773], .node 34371721179 [.node
    41247440942 [.node 45832280339 [.comp 28201], .comp 28201, .node 42165518984 [.node
    47460082354 [.comp 28201], .comp 28201, .comp 33773], .comp 33773], .node 37810096483
    [.comp 28201], .node 34485130713 [.node 38332224735 [.comp 28201], .comp 33773], .comp
    33773]], .node 24549073595 [], .comp 9241, .comp 33601, .node 24549501861 [.node
    28642341439 []]], .node 17182980346 [.node 19092552180 [], .node 19092811223 [.node
    21479943802 []]], .comp 33601, .node 15274482119 []], .comp 19379]

theorem ok61 : chk 65537 [] 64 c61 a61.1 a61.2.1 a61.2.2.1 a61.2.2.2 = true := by
  decide +kernel

noncomputable def a62 : ℕ × ℕ × ℕ × List ℕ :=
  (105832853711105933529441289713813814943542128422741692936477474816,
    105313006036097171970437964440054356229952851810848241262627192817,
    233803903, [126943, 155383, 16777183, 33554167, 233803903])

noncomputable def c62 : Cert :=
  .node 7054873727 [.node 9020141275 [.node 11086289684 [.node 12304038718 []], .comp 9241, .node
    9865956845 [], .node 10117072824 [.node 12614467021 [.node 14215311609 []], .comp 9241,
    .node 11233089439 []]], .node 11418046629 [.node 17107950595 [.node 20520887872 [.node
    22789285191 [], .node 24662490179 [.node 28013682937 []]], .comp 9241, .node 18242654679
    [.node 20191798455 []], .node 18933471665 [.node 25830441973 [.node 29530367315 [], .node
    32754043801 [.node 35483504441 [.node 38545417119 [], .comp 33773]]], .node 21041561183 [],
    .comp 9241, .node 22784680606 [.node 25908337517 []]]], .node 14485253311 [.node
    16636623604 []], .node 12859993012 [], .node 13234434111 [.node 17179869183 [.node
    18357883320 [.node 20333061177 []]], .node 15211357903 []]], .node 8589934591 [.node
    8749375135 []], .node 10276368489 [.node 15552943188 [.node 18811160754 [.node 20890605889
    [], .node 22607783680 [.node 25679855786 []]], .comp 9241, .node 17179869183 [], .node
    17212566432 [.node 23678454736 [.node 27070221692 [], .node 30025423863 [.node 34359738367
    [.comp 33773]]], .node 19129086549 [], .comp 9241, .node 20713808651 [.node 23553632301
    []]]], .node 21351587813 [.node 41568660637 [.node 73727826372 [.node 97263590929 [.node
    117542414032 [.comp 80909, .node 122144252660 []], .comp 33773, .comp 80909, .node
    99187486137 []], .node 87713776885 [.comp 80909, .node 88538068987 []], .comp 33773, .node
    167048072133 [.node 280352458872 [.node 439992415153 [.comp 80909], .comp 33773, .comp
    80909], .node 226938913277 [.comp 80909], .comp 33773, .comp 80909], .comp 80909, .node
    72773858509 []], .node 50951293801 [.node 58134999685 [.node 55228089269 []], .comp 33773,
    .node 47580479325 []], .node 46705264587 [.node 42822340912 []], .comp 9241, .comp 33773,
    .node 66097315724 [.node 79015045557 [.node 94670530215 [.comp 80909], .comp 33773, .comp
    80909], .node 72105970200 [.comp 80909], .comp 33773], .node 69194378753 [.node
    240795282725 [.node 533454671222 [.node 1115851825618 [.comp 204331, .node 1217152359243
    [.comp 204331, .comp 195887], .comp 195887], .node 538574655959 [], .comp 33773], .node
    334006734019 [], .comp 33773, .prune], .node 92400757761 [.node 112732147672 [], .comp
    33773], .node 83090420764 [], .comp 9241, .comp 33773, .node 161652356836 [.node
    281810189943 [.node 463782484463 [], .comp 33773], .node 224316720919 [], .comp 33773]],
    .node 39449568338 []], .node 31255709673 [.node 34359738367 [.comp 33773], .node
    38891468703 [.node 47293437271 [.node 53420693683 [], .comp 33773], .node 43352241626 [],
    .comp 33773]], .node 24381771489 [], .node 27016213608 [.node 32057311065 []], .node
    28723470169 [.node 42171828597 [.node 51783455031 [.node 59220859138 [], .comp 33773],
    .node 47468076147 [], .comp 33773, .node 67635499853 [.node 81034533047 [.node 97353815942
    [], .comp 33773], .node 73783980190 [], .comp 33773]], .node 34359738367 [.comp 33773],
    .node 35835867708 [.node 44009392525 [.node 49808981995 [], .comp 33773], .node 40008467577
    [], .comp 33773]]], .node 13168599087 [.node 15124449931 []], .node 11574154208 [], .node
    11911160679 [.node 15645037259 [.node 17179869183 []], .node 13690446668 []]], .node
    7539397379 [], .prune, .node 7980654032 [.node 9051040981 [.node 9907060837 []], .node
    8589934591 []]]

theorem ok62 : chk 65537 [] 64 c62 a62.1 a62.2.1 a62.2.2.1 a62.2.2.2 = true := by
  decide +kernel

noncomputable def a63 : ℕ × ℕ × ℕ × List ℕ :=
  (470722381029818594923157317945304378715636398697272393503244025856,
    468410208041795963360057913984038912094029726854152476637971087857,
    1073733343, [223, 8191, 155383, 524287, 16248703, 1073733343])

noncomputable def c63 : Cert :=
  .node 4717550171 [.node 6151891085 [.node 7316254162 [.node 7738924341 [], .comp 19379], .comp
    9241, .node 6316308983 [], .comp 33601, .comp 19379], .node 7316233033 [.node 8911666713
    [.node 10567937939 [.node 11484760776 [.node 11816757448 []], .node 10774815583 [], .comp
    19379], .comp 9241, .node 9563993509 [.node 9673805050 []], .comp 33601, .node 8942204647
    [], .comp 19379], .node 8589934591 [.node 8684912671 [.node 8694620137 []], .node
    8589934591 [], .comp 19379], .node 8589934591 [.node 10848480875 [.node 13134867359 [.node
    14581658458 [.node 15481809298 []], .node 13740913985 [], .comp 19379], .comp 9241, .node
    11905417317 [.node 12338523083 []], .comp 33601, .node 11114278134 [], .comp 19379], .node
    9815447063 [.node 10672723022 [.node 10913414623 []], .node 9944536635 [], .comp 19379],
    .node 8752168325 [.node 8770679659 []], .comp 33601, .node 8589934591 [], .comp 19379],
    .node 7738897745 [], .comp 33601, .node 8861732797 [.node 12282038047 [.node 15400345733
    [.node 16596871089 []], .comp 9241, .comp 33601, .node 12833855529 []], .node 10869200802
    [.node 11165622028 []], .node 11260707460 [.node 16788432965 [.node 20100261999 [.node
    22271699597 [], .node 22271993340 [.node 24969490829 []]], .comp 9241, .comp 33601, .node
    17179869183 []], .node 14255534647 [.node 15262460092 []], .comp 33601, .node 11663834089
    []], .comp 33601, .node 8893107363 []], .comp 19379], .node 5468334352 [.node 5526754858
    [], .comp 19379], .node 5496802289 [.node 7361595993 [.node 8589934591 [.node 8737203994
    [.node 8752304407 []], .node 8589934591 [], .comp 19379], .comp 9241, .node 7796065214 [],
    .comp 33601, .comp 19379], .node 6543621867 [.node 6821533445 [], .comp 19379], .node
    5560015371 [], .comp 33601, .comp 19379], .comp 33601, .node 5623109644 [.node 7904887185
    [.node 8836352981 [.node 8861872307 []], .comp 9241, .comp 33601], .node 6916752006 [],
    .node 6968925604 [.node 8921663430 [.node 10951226906 [.node 11260932729 []], .comp 9241,
    .comp 33601, .node 8960221523 []], .node 8589934591 [.node 8589934591 []], .comp 33601],
    .comp 33601], .comp 19379]

theorem ok63 : chk 65537 [] 64 c63 a63.1 a63.2.1 a63.2.2.1 a63.2.2.2 = true := by
  decide +kernel

noncomputable def a64 : ℕ × ℕ × ℕ × List ℕ :=
  (13065376621091680822786950984577421490939460845568,
    13001200316694369544631730377468840236323656802697,
    16248703, [223, 8191, 155383, 524287, 4194271, 16248703])

noncomputable def c64 : Cert :=
  .node 536870911 [.node 4148022715 [.node 4666525555 [.node 5307221314 [.node 5335466243 [],
    .comp 19379], .comp 9241, .comp 33601, .comp 19379], .node 5307210196 [.node 6835384158
    [.node 8129100034 [.node 8589934591 [.node 8589934591 []], .comp 19379], .comp 9241, .node
    7105787110 [], .comp 33601, .comp 19379], .node 6151830803 [.node 6316237493 [], .comp
    19379], .node 6183856759 [.node 8179478960 [.node 8932270246 [.node 9531413632 [.node
    9627443989 []], .node 8962117231 [], .comp 19379], .comp 9241, .node 8589934591 [.node
    8589934591 []], .comp 33601, .comp 19379], .node 7361509672 [.node 7795956303 [], .comp
    19379], .node 6354248859 [], .comp 33601, .comp 19379], .node 5335453602 [], .comp 33601,
    .node 6426355357 [.node 8589934591 [.node 9639574299 [.node 9747966389 []], .comp 9241,
    .comp 33601, .node 8589934591 []], .node 7904775212 [], .node 7964400907 [.node 9813735363
    [.node 11946664739 [.node 12386875593 []], .comp 9241, .comp 33601, .node 9955694815 []],
    .node 8890360978 [.node 8921662449 []], .comp 33601], .comp 33601], .comp 19379], .hole,
    .node 4294967295 [.node 5331039979 [.node 6183871853 [.node 6354266789 [], .comp 19379],
    .comp 9241, .node 5362564147 [], .comp 33601, .comp 19379], .comp 33601], .prune, .node
    4294967295 [.node 5413829329 [.node 6426373696 [], .comp 9241, .comp 33601], .node
    4761503244 [.node 6465726357 [.node 7964429075 [], .comp 9241, .comp 33601], .node
    5657494318 [], .comp 33601], .comp 33601], .node 20912596240 [.node 44123651638 [.node
    88159257661 [.node 125430115527 [.node 147066658525 [.comp 20897], .comp 20897], .node
    108870476820 [.comp 20897], .comp 20897, .node 293435227600 [.node 1099511627775 [.prune,
    .comp 204331, .node 1191911104545 [.comp 204331], .comp 20897], .node 523206220739 [.node
    527651708492 [], .comp 20897], .comp 20897]], .node 55687057365 [.node 65309227437 []],
    .node 50624483795 [], .comp 9241, .node 69936629615 [.node 96590189819 [.node 120807319275
    [.comp 20897], .comp 20897], .node 85646358447 [.comp 20897], .comp 20897]], .node
    518722408070 [.prune, .prune, .prune, .node 1475490734887 [.node 1715818175110 [.comp
    3327089], .comp 20897, .comp 195887], .node 523568991235 [], .prune, .comp 20897, .prune],
    .node 31852298252 [.node 35037478516 [.node 38617278137 []], .node 40841036137 [.node
    50985318168 [.node 58935272689 []], .node 46350193841 []]], .node 24183415979 [], .node
    467111439689 [.prune, .prune, .prune, .prune, .node 1343298130663 [.node 1562462710359
    [.comp 195887], .comp 20897, .comp 195887], .prune, .comp 20897, .prune], .node 41084135280
    [.node 739816881525 [.prune, .prune, .node 16401025312773 [.comp 13367, .node
    19548810449165 [.node 23992095857101 [.comp 180797, .node 27592452833461 [.comp 180797,
    .comp 22039], .comp 22039], .node 21874462821061 [.comp 22039], .comp 22039], .node
    17919692272654 [.comp 180797, .node 20051527514849 [.comp 180797, .comp 22039], .comp
    22039], .node 18028397247266 [.node 24170964976392 [.node 31349595849205 [.comp 180797,
    .node 35184372088831 [.comp 180797, .comp 22039], .comp 22039], .node 27829298674111 [.comp
    22039], .comp 22039], .node 22156640478652 [.comp 180797, .node 25510087827220 [.comp
    180797, .comp 22039], .comp 22039], .node 20187733685125 [.comp 22039], .comp 22039],
    .prune, .node 17592186044415 [.comp 22039], .comp 20897, .comp 22039, .comp 195887, .comp
    1392851], .comp 9241, .node 787509317571 [.comp 195887], .comp 20897, .prune, .comp
    195887], .node 85323481692 [.node 124861454358 [.node 148474184953 [.comp 20897], .comp
    20897], .node 107160713058 [.comp 20897], .comp 20897, .node 334293663071 [.node
    2754363123038 [.comp 13367, .prune, .comp 204331, .comp 13807, .node 3729505582519 [.comp
    13367, .comp 204331, .comp 13807], .comp 20897], .node 640229575047 [.comp 204331, .node
    662562546019 [.comp 2690557], .comp 20897], .comp 20897]], .node 52642862629 [.node
    62167275945 []], .node 47378465607 [], .node 68719476735 [.node 94064491701 [.node
    119879810451 [.comp 20897], .comp 20897], .node 82739021321 [.comp 20897], .comp 20897]],
    .node 27095254556 [.node 32852145209 []]]], .prune, .node 717079887 [], .node 536870911 []]

theorem ok64 : chk 65537 [a63] 64 c64 a64.1 a64.2.1 a64.2.2.1 a64.2.2.2 = true := by
  decide +kernel

noncomputable def a65 : ℕ × ℕ × ℕ × List ℕ :=
  (616818376878907131582476189696,
    613791567263238397035001902079,
    262111, [223, 19423, 126943, 131071, 262111])

noncomputable def c65 : Cert :=
  .node 3581707 [.node 6456202 [.node 9075546 [.node 10494839 [.node 9275844 []], .node 8662658
    []], .node 6995116 []], .node 17230809 [.prune, .prune, .node 23183405 [.node 24688655 [],
    .node 24360077 [.node 26128263 [], .node 26570771 [.node 29745435 []]]], .node 17380886 [],
    .node 17199537 [.node 17390183 [.node 17403215 []]]], .node 5649724 [.node 17236279 [.node
    202772671 [.prune, .node 249981166 [.node 268435455 [.node 268435455 []]], .node 560644258
    [.node 1073741823 [.node 1173252186 [.node 1358846809 [], .node 1326029286 [.node
    1568092180 []], .node 1183073143 [.node 1404075871 []]], .node 1132910683 [.node 1326024598
    []], .node 2147483647 [.node 2303207723 [], .node 2591103389 [.node 2992257589 [], .node
    2673246306 [.node 3165865841 [], .node 2770134071 [.node 3395928021 []]], .node 2659785702
    [.node 3147004663 []]], .node 2659797103 [.node 3147020624 [], .node 3540388307 [.node
    4294967295 [.comp 9241], .node 3881071493 [.node 4344633286 [.node 4833572505 [], .comp
    9241], .node 4294967295 [.node 4833582362 [.node 5446528663 [], .comp 9241]]], .node
    3852763899 [.node 4330386441 [.node 4815945089 [], .comp 9241]]], .node 2770148205 [.node
    3395949262 [], .node 2910815535 [.node 3760301571 []]], .node 2753644489 [.node 3371179947
    []], .node 3600126586 [.node 4294967295 [.comp 9241], .node 4524157765 [.node 5693172492
    [.node 6563131895 [], .comp 9241], .node 5123844879 [], .node 5146042562 [.node 6595931458
    [.node 7792659105 [], .comp 9241], .node 5936324402 [], .node 5936340921 [.node 7792684725
    [.node 8589934591 [], .comp 9241], .node 7013396836 []]], .node 5123857186 [.node
    6563150067 [.node 7746944494 [], .comp 9241], .node 5906821288 []]], .node 4019900855
    [.node 4541462916 [.node 5146053015 [], .comp 9241], .node 4294967295 [.node 5146065429
    [.node 5936354831 [], .comp 9241]]], .node 3985239888 [.node 4524175439 [.node 5123867549
    [], .comp 9241]]]], .node 2147483647 [.node 2339096071 [], .node 2147483647 [.node
    2374407309 []]], .node 2147483647 [.node 2327317987 []], .node 2536884895 [.node 2976398101
    [], .node 3348439012 [.node 4050116482 [], .node 3624810391 [.node 4294967295 [.comp 9241],
    .node 4019871093 [.node 4515519759 [.node 5046026335 [], .comp 9241]]], .node 3600105698
    [.node 4294967295 [.comp 9241]]], .node 2619107493 [.node 3171719303 [], .node 2718618187
    [.node 3445617853 []]], .node 2604349629 [.node 3150102558 []]]], .node 1073741823 []],
    .node 800581899 [.node 831203545 []], .node 554410112 []], .node 226537837 [], .prune],
    .node 17303924 [], .node 23193309 [.node 24533659 [], .node 24701492 [.node 26812176 []],
    .node 24372575 [.node 26145039 [], .node 26361657 [.node 29431799 []], .node 26588121
    [.node 29771533 [], .node 30109613 [.node 33554431 [.node 33554431 []]]]]], .node 17387247
    [.node 17493265 []], .node 17206805 [.node 17295383 [], .node 17397613 [.node 17412145 [],
    .node 17527247 [.node 17578467 []]]]], .node 5996533 []]]

theorem ok65 : chk 65537 [] 64 c65 a65.1 a65.2.1 a65.2.2.1 a65.2.2.2 = true := by
  decide +kernel

noncomputable def a66 : ℕ × ℕ × ℕ × List ℕ :=
  (365659361925253730213845532672,
    363864069405953095621662961687,
    155383, [223, 8191, 126943, 131071, 155383])

noncomputable def c66 : Cert :=
  .node 7931705 [.node 58192337 [.prune, .node 67108863 [.node 67108863 []], .node 196963439
    [.node 271732793 [.node 273499187 [], .node 317912963 [.node 328366254 []], .node 268435455
    [.node 268435455 []]], .node 536870911 [.node 2760585937 [.node 3289102826 [], .node
    3700229870 [.node 4294967295 [.comp 9241, .node 4294967295 [.comp 9241, .comp 33601], .comp
    33601], .node 4037653759 [.node 4542360479 [.node 5147205495 [], .comp 9241, .node
    4595205729 [.node 5304625359 [], .comp 9241, .comp 33601], .comp 33601]]], .node 3289107799
    [.node 4067915370 [], .node 4294967295 [.node 5084875841 [.node 5767713642 [.node
    5854088908 [], .comp 19379], .comp 9241, .node 5213726378 [.node 6026575281 [.node
    6168160177 [], .comp 19379], .comp 9241, .node 5229406647 [], .comp 33601, .comp 19379],
    .comp 33601, .comp 19379], .node 4294967295 [.comp 33601], .comp 33601, .node 4575312693
    [.node 5937914245 [.node 7015592966 [], .comp 9241, .node 6273132472 [.node 7674208010 [],
    .comp 9241, .comp 33601], .comp 33601], .node 5278133624 [], .node 4641569443 [.node
    5488975622 [], .comp 33601], .comp 33601]], .node 3532966267 [.node 4294967295 [.comp 9241,
    .node 4294967295 [.comp 9241, .comp 33601], .comp 33601]]], .node 6625062182 [.node
    8589934591 [.node 9937637129 [.node 10817346453 [.node 11078640617 []], .node 10081543658
    [], .comp 19379], .comp 9241, .node 8868851155 [.node 8901073491 []], .comp 33601, .node
    8589934591 [], .comp 19379], .node 10081379517 [.node 13981290489 [.node 17179869183 [.node
    18521609751 [.node 20196494355 [], .node 20196717327 [.node 22204679181 []]], .node
    17523283230 [.node 19015207273 []], .comp 19379], .comp 9241, .node 15787630651 [.node
    17089742300 []], .comp 33601, .node 14827553283 [], .comp 19379], .node 12311392437 [.node
    13690724839 [.node 14472197725 []], .node 12816342123 [], .comp 19379], .node 11078442403
    [.node 11409122363 []], .comp 33601, .node 10259643295 [], .node 15620414298 [.node
    23627210591 [.node 34359738367 [.node 37233088738 [.node 40618798147 [.comp 28201], .comp
    28201, .node 37605609761 [.node 41379540743 [.comp 28201], .comp 28201, .comp 33773], .comp
    33773], .node 34359738367 [.comp 33773], .comp 33773, .node 37495159760 [.node 44683071548
    [.node 49649592266 [.comp 28201], .comp 28201, .node 45996846769 [.node 51772226662 [.comp
    28201], .comp 28201, .comp 33773], .comp 33773], .node 41245849242 [.comp 28201], .comp
    28201, .node 37932233267 [.node 42163704435 [.comp 28201], .comp 28201, .comp 33773], .comp
    33773]], .node 27003266146 [], .comp 9241, .comp 33601, .node 27003737215 [.node
    31505602535 []]], .node 18900928178 [.node 21001375034 [], .node 21001659969 [.node
    23627390931 []]], .comp 33601, .node 17179869183 []], .comp 19379], .node 8207580000 [.node
    8589934591 [.node 8589934591 []], .comp 19379], .hole, .node 6922923364 [], .comp 33601,
    .node 8589934591 [.node 11454603829 [.node 14538766646 [.node 15620847769 []], .comp 9241,
    .comp 33601, .node 11895577981 []], .node 10106844280 [.node 10309269325 []], .comp 33601,
    .node 8589934591 []], .comp 19379], .prune, .node 2860642327 [.node 3532959709 []], .hole],
    .node 552524346 [], .node 659757693 [.node 784126647 []], .node 536870911 [.node 567239992
    []]], .hole, .node 218316491 []], .node 67108863 [.node 87143841 [.node 91026164 []], .node
    67108863 []], .prune], .prune, .node 8388607 [], .prune, .node 13337200 [.node 20230952
    [.node 30864978 [.node 33554431 [.node 33554431 []]], .node 21092515 []], .node 16777215
    [.node 16777215 []]]]

theorem ok66 : chk 65537 [a61, a62, a64] 64 c66 a66.1 a66.2.1 a66.2.2.1 a66.2.2.2 = true := by
  decide +kernel

noncomputable def a67 : ℕ × ℕ × ℕ × List ℕ :=
  (18537801228675448832,
    18447049472805468223,
    131071, [223, 3967, 8191, 19423, 131071])

noncomputable def c67 : Cert :=
  .node 1048575 [.node 1255846 [.node 1292340 [], .node 1292367 [.node 1344465 []]], .node
    1476952 [.node 2016633 [.node 2097151 [.node 2097151 [], .node 2038039 []], .node 2097151
    [.node 2097151 [], .node 2257909 [.node 2279792 [], .node 2289872 [.node 2320379 []], .node
    2097151 [.node 2097151 []]], .node 2097151 [.node 2097151 []], .node 2038119 []], .node
    1795939 []], .node 1568533 []], .node 1704806 [.node 2204342 [.node 2537779 [.node 2631560
    [], .node 2319145 []], .node 2537825 [.node 2616423 [], .node 2990133 [.node 3183887 [],
    .node 3206415 [.node 3516531 []], .node 2843245 [.node 3061157 []]], .node 2631617 [.node
    2748429 []], .node 2319196 [.node 2369435 []]], .node 2231533 [], .node 2097151 []], .node
    2990037 [.node 4591143 [.node 6066907 [.node 6425511 [], .node 7273985 [.node 8009086 []],
    .node 6661909 [.node 7273207 []]], .node 4646097 [], .node 6067142 [.node 7229193 [.node
    7948084 [.node 7077128 []], .node 7077128 []], .node 8388607 [.node 10142864 [.node
    11717025 [.node 11167608 []], .node 9383088 []], .node 8941335 [.node 8388607 []], .node
    10231927 [.node 14037239 [.node 16777215 [.node 16777215 []]], .node 11836040 []], .node
    9487996 [.node 13229204 [.node 16477434 [.node 16777215 []]], .node 11050327 []], .node
    8090038 []], .node 6425807 [], .node 7274322 [.node 8388607 [.node 9010995 []], .node
    8009546 []], .node 6662227 [.node 8312969 [.node 8388607 []], .node 7273640 []]], .node
    5250494 [.node 5421142 []], .node 4768446 [.node 4863560 []]], .node 3638585 [.node 4065605
    [], .node 4097342 [.node 4194303 [.node 4194303 []]], .node 3653337 [.node 4169098 []]],
    .node 3206289 [], .node 2843129 []], .hole, .node 1903405 [.node 1769282 []]], .node
    1292395 [.node 1792668 [.node 1994901 [.node 1769282 []], .node 1769282 []], .node 2097151
    [.node 2968203 [.node 3522093 [.node 3877931 [], .node 3517416 []], .node 3149862 [], .node
    2837528 []], .node 2638507 [.node 4194303 [.node 4891511 [.node 4995312 [], .node 5647057
    [.node 5902621 []], .node 5137025 [.node 5307449 []]], .node 4194303 [], .node 4346589
    [.node 4366411 []], .node 4194303 [.node 4194303 []]], .node 2756259 [], .node 2432285 []],
    .node 2097151 [], .node 2038201 []], .node 1568627 [.node 2097151 [.node 2279964 [.node
    2320583 [], .node 2097151 []], .node 2097151 [], .node 2038303 []]]], .node 1048575 []]

theorem ok67 : chk 65537 [a60] 64 c67 a67.1 a67.2.1 a67.2.2.1 a67.2.2.2 = true := by
  decide +kernel

noncomputable def a68 : ℕ × ℕ × ℕ × List ℕ :=
  (17953969109901246464,
    17866071070079152159,
    126943, [223, 8191, 19423, 126943])

noncomputable def c68 : Cert :=
  .node 960590 [.node 2067872 [.node 2750762 [.node 3290222 [], .node 3290299 [.node 3581491 [],
    .node 4093011 [.node 4194303 [.node 4194303 []]]]], .node 4092831 [.node 7261692 [.node
    10206956 [.node 11802638 [.node 10817437 []], .node 9134641 []], .node 7992326 [], .node
    10207619 [.node 13991529 [.node 16777215 [.node 16777215 [], .node 16777215 [.node 16777215
    []], .node 16777215 [.node 16777215 [], .node 16777215 [.node 16777215 []]]], .node
    13262391 []], .node 19377315 [.node 35181675 [.node 65883493 [.node 67108863 [], .node
    74543881 [.node 85039656 []], .node 85299729 [.node 123214494 [.node 139186767 []], .node
    101412609 [], .node 126953402 [.node 192278475 [.node 268435455 []], .node 143976692 []]]],
    .node 39992302 [], .node 40384463 [.node 47271132 [], .node 47811346 [.node 57776420 []]]],
    .node 26068034 [.node 28198100 [], .node 27823046 [.node 30459627 [], .node 30975090 [.node
    33554431 [.node 33554431 []]]]], .node 19855193 [], .node 19668505 [.node 20056007 [],
    .node 20278202 [.node 20871072 []]]], .node 11803525 [.node 10818395 []], .node 9135325
    []]], .node 4661569 [.node 5413774 [.node 5648387 []], .node 4736964 []]], .hole, .hole,
    .node 2097151 [.node 2097151 []]], .node 1120689 [.node 1133683 [], .node 1133708 [.node
    1152421 []]], .node 1322623 [.node 1843812 [.node 2067849 [], .node 2067919 [.node 2097151
    [.node 2097151 []]]], .node 1382896 []], .node 1506784 [.node 2097151 [.node 2311517 [],
    .node 2311561 [.node 2351687 [], .node 2743572 [.node 2892232 []]]], .node 2743479 [.node
    4356711 [.node 5884909 [], .node 5885157 [.node 7137097 [], .node 8388607 [.node 10481151
    []]]], .node 3374131 [.node 3755369 []]], .node 2351795 [.node 4194303 [.node 5150288 []],
    .node 7933471 [.node 58275625 [.prune, .node 67108863 [], .node 67108863 [.node 87330752
    []]], .node 51035809 [.prune, .node 65797568 []]], .node 3755993 [.node 7934796 [.node
    13344485 []]]], .node 1651147 []], .node 1133733 [.node 1613433 [.node 1772579 []], .node
    2067992 [.node 2750947 [.node 3290488 []], .node 2407179 [.node 4093551 [.node 4662347
    []]]], .node 1382981 [.node 2068082 [.node 2097151 []]]]]

theorem ok68 : chk 65537 [a66, a65] 64 c68 a68.1 a68.2.1 a68.2.2.1 a68.2.2.2 = true := by
  decide +kernel

noncomputable def a69 : ℕ × ℕ × ℕ × List ℕ :=
  (7281311744,
    7246094431,
    8191, [607, 223, 3967, 8191])

noncomputable def c69 : Cert :=
  .node 198643 [.node 262143 [.node 262143 []], .node 1048575 [.hole, .node 1295169 [.node
    1348005 []], .node 1572663 [.node 2097151 [.node 2287431 [.node 2329427 [], .node 2097151
    []], .node 2097151 [], .node 2046264 []]], .node 2097151 [.prune, .node 3603093 [.node
    4194303 []], .node 5702435 [.node 17672354 [.node 268435455 [.hole, .node 268435455 [],
    .node 475578680 [.node 536870911 [.node 508495304 []], .node 555259007 [.node 640796622
    [.node 641416193 []], .node 536870911 []], .node 536870911 [.node 560694847 []], .node
    438615949 [], .node 610300857 [.node 733251293 []]], .node 291450278 [.node 296579063 []],
    .node 268435455 [.node 268435455 []], .node 828843263 [.node 1073245183 [], .node
    1372478723 [.node 1679078716 [], .node 2147483647 [.node 2203315049 [], .node 2518068710
    [.node 2950530606 [.node 3019163593 []], .node 2581715549 [.node 3117048602 [.node
    3238236573 []], .node 2587855995 []]], .node 2147483647 [.node 2212904841 []]]], .node
    1176399045 [.node 1439193433 [], .node 1888526665 [.node 2203276181 [.node 2581667681
    [.node 2587799883 []], .node 2212859099 [.node 2671697721 [.node 2698459201 []]]]]]], .node
    1236431814 [.node 1479870334 [], .comp 5821, .node 1872547865 [.node 2147483647 [.node
    2444563399 [], .node 2147483647 [.node 2493849633 []], .comp 7247]], .prune], .node
    285586085 [.node 290352494 []]], .node 17808094 [.node 17326208 []], .node 17896356 [.node
    18097565 [.node 17326208 []], .node 17326208 []], .node 17326208 []]]], .prune], .node
    223941 [.node 266503 [.node 311783 [], .node 267249 [.node 321953 []]]], .node 589106
    [.hole, .node 724851 [], .node 845656 [.node 1048575 [.node 1048575 [], .node 1048575
    [.node 1048575 []]]], .node 861193 [.node 1048575 [.node 1048575 [], .node 1048575 [.node
    1048575 []]], .node 1164061 [.node 1581105 [.node 1704791 [], .node 1704839 [.node 1903383
    [.node 1769282 []]]], .node 1185856 []], .node 1048575 [.node 1383539 [.node 1461343 []],
    .node 1704888 [.node 2204461 [.node 2537937 [.node 2631755 [], .node 2319321 []], .node
    2231673 [], .node 2097151 []], .node 2097151 [.node 2990421 [.node 3639059 [.node 4097943
    [], .node 3653884 []], .node 3206794 [], .node 2843592 []], .node 2097151 [], .node 1932857
    []]], .node 1185918 [.node 1704949 [.node 1903543 [.node 1769282 []]]]]], .node 724871
    [.node 941918 [], .node 1048575 [.node 1255885 [.node 1292387 []], .node 1098919 [.node
    1477046 [.node 1568613 []]]], .node 784961 [.node 1048575 [.node 1048575 []]]], .hole]]

theorem ok69 : chk 65537 [a52, a51, a67, a68] 64 c69 a69.1 a69.2.1 a69.2.2.1 a69.2.2.2 = true := by
  decide +kernel

noncomputable def a70 : ℕ × ℕ × ℕ × List ℕ :=
  (1,
    1,
    151, [7, 31, 607])

noncomputable def c70 : Cert :=
  .node 2041 [.comp 7, .node 2047 [.comp 23, .comp 5], .comp 13, .node 2063 [.comp 23, .comp 7,
    .node 2879 [.comp 23, .comp 5, .comp 7]], .node 20188 [.comp 7, .comp 23, .node 33875
    [.node 45683 [.node 64707 [.node 65124 []], .node 37634 []], .node 43318 []], .comp 5,
    .prune, .prune, .comp 5, .node 20594 [], .comp 13, .prune, .node 56501 [.hole, .node 177180
    [.prune, .node 242831 [], .node 245805 [.node 294966 [.node 363049 []]], .node 609762
    [.node 1123831 [.node 1596277 [.node 1748493 [], .node 1764502 [.node 2041427 []]], .node
    2039891 [.node 2707534 [.node 3228567 [], .node 3248978 [.node 4029264 []]], .node 2097151
    []], .node 2309583 [.node 4194303 [.node 4979455 [.node 5139820 []], .node 4194303 [],
    .node 5035213 [.node 7663917 [.node 8388607 [.node 8388607 []]], .node 5209288 []]], .node
    7535253 [.node 43500048 [.prune, .node 51912501 [], .node 100504039 [.node 123652358 [.node
    124678553 [], .node 116917562 []], .node 139745334 [.node 188921130 [.node 207146064 [],
    .node 177553255 []], .node 143755294 [], .node 134217727 []]], .prune], .node 8388607 [],
    .node 12595122 [.node 13867405 [], .node 16034433 [.node 16777215 []]]], .node 2849725 []],
    .node 1148351 []], .node 794589 [], .node 953502 [.node 1112419 [.node 1123823 [], .node
    1130416 [.node 1148342 []]]], .node 1003599 [.node 1204319 [.node 1241189 [], .node 1250857
    [.node 1314241 []]], .node 1489417 [.node 2097151 [.node 2276610 [], .node 2288195 [.node
    2710719 []]], .node 1642785 []]], .node 2854071 [.prune, .node 5788002 [.node 8836549
    [.node 8662658 []]], .node 22918863 [.prune, .node 24500907 [.node 27330794 []]],
    .prune]]], .comp 5, .node 70400 []]], .comp 5, .node 2484 [.comp 7, .comp 23, .comp 5,
    .node 4095 [.comp 23, .comp 5, .node 4095 []]], .comp 5]

theorem ok70 : chk 65537 [a69] 64 c70 a70.1 a70.2.1 a70.2.2.1 a70.2.2.2 = true := by
  decide +kernel

theorem root_sem (Q six : Finset ℕ) (hc : Ctx 65537 65537 Q six) :
    Sem Q six 65537 (1, 1, 151, [7, 31, 607]) := by
  have g0 : Sem Q six 65537 a0 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c0 a0 ok0
  have g1 : Sem Q six 65537 a1 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c1 a1 ok1
  have g2 : Sem Q six 65537 a2 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c2 a2 ok2
  have g3 : Sem Q six 65537 a3 :=
    chkT_sound 65537 65537 Q six hc [a2]
      (List.forall_mem_cons.mpr ⟨g2, (fun _ h => absurd h (by simp))⟩) c3 a3 ok3
  have g4 : Sem Q six 65537 a4 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c4 a4 ok4
  have g5 : Sem Q six 65537 a5 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c5 a5 ok5
  have g6 : Sem Q six 65537 a6 :=
    chkT_sound 65537 65537 Q six hc [a3, a4, a5]
      (List.forall_mem_cons.mpr ⟨g3, (List.forall_mem_cons.mpr ⟨g4, (List.forall_mem_cons.mpr ⟨g5, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c6 a6 ok6
  have g7 : Sem Q six 65537 a7 :=
    chkT_sound 65537 65537 Q six hc [a1, a0, a6]
      (List.forall_mem_cons.mpr ⟨g1, (List.forall_mem_cons.mpr ⟨g0, (List.forall_mem_cons.mpr ⟨g6, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c7 a7 ok7
  have g8 : Sem Q six 65537 a8 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c8 a8 ok8
  have g9 : Sem Q six 65537 a9 :=
    chkT_sound 65537 65537 Q six hc [a8]
      (List.forall_mem_cons.mpr ⟨g8, (fun _ h => absurd h (by simp))⟩) c9 a9 ok9
  have g10 : Sem Q six 65537 a10 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c10 a10 ok10
  have g11 : Sem Q six 65537 a11 :=
    chkT_sound 65537 65537 Q six hc [a10]
      (List.forall_mem_cons.mpr ⟨g10, (fun _ h => absurd h (by simp))⟩) c11 a11 ok11
  have g12 : Sem Q six 65537 a12 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c12 a12 ok12
  have g13 : Sem Q six 65537 a13 :=
    chkT_sound 65537 65537 Q six hc [a12]
      (List.forall_mem_cons.mpr ⟨g12, (fun _ h => absurd h (by simp))⟩) c13 a13 ok13
  have g14 : Sem Q six 65537 a14 :=
    chkT_sound 65537 65537 Q six hc [a13]
      (List.forall_mem_cons.mpr ⟨g13, (fun _ h => absurd h (by simp))⟩) c14 a14 ok14
  have g15 : Sem Q six 65537 a15 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c15 a15 ok15
  have g16 : Sem Q six 65537 a16 :=
    chkT_sound 65537 65537 Q six hc [a11]
      (List.forall_mem_cons.mpr ⟨g11, (fun _ h => absurd h (by simp))⟩) c16 a16 ok16
  have g17 : Sem Q six 65537 a17 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c17 a17 ok17
  have g18 : Sem Q six 65537 a18 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c18 a18 ok18
  have g19 : Sem Q six 65537 a19 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c19 a19 ok19
  have g20 : Sem Q six 65537 a20 :=
    chkT_sound 65537 65537 Q six hc [a18]
      (List.forall_mem_cons.mpr ⟨g18, (fun _ h => absurd h (by simp))⟩) c20 a20 ok20
  have g21 : Sem Q six 65537 a21 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c21 a21 ok21
  have g22 : Sem Q six 65537 a22 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c22 a22 ok22
  have g23 : Sem Q six 65537 a23 :=
    chkT_sound 65537 65537 Q six hc [a22, a21]
      (List.forall_mem_cons.mpr ⟨g22, (List.forall_mem_cons.mpr ⟨g21, (fun _ h => absurd h (by simp))⟩)⟩) c23 a23 ok23
  have g24 : Sem Q six 65537 a24 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c24 a24 ok24
  have g25 : Sem Q six 65537 a25 :=
    chkT_sound 65537 65537 Q six hc [a19, a20]
      (List.forall_mem_cons.mpr ⟨g19, (List.forall_mem_cons.mpr ⟨g20, (fun _ h => absurd h (by simp))⟩)⟩) c25 a25 ok25
  have g26 : Sem Q six 65537 a26 :=
    chkT_sound 65537 65537 Q six hc [a24]
      (List.forall_mem_cons.mpr ⟨g24, (fun _ h => absurd h (by simp))⟩) c26 a26 ok26
  have g27 : Sem Q six 65537 a27 :=
    chkT_sound 65537 65537 Q six hc [a23]
      (List.forall_mem_cons.mpr ⟨g23, (fun _ h => absurd h (by simp))⟩) c27 a27 ok27
  have g28 : Sem Q six 65537 a28 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c28 a28 ok28
  have g29 : Sem Q six 65537 a29 :=
    chkT_sound 65537 65537 Q six hc [a28]
      (List.forall_mem_cons.mpr ⟨g28, (fun _ h => absurd h (by simp))⟩) c29 a29 ok29
  have g30 : Sem Q six 65537 a30 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c30 a30 ok30
  have g31 : Sem Q six 65537 a31 :=
    chkT_sound 65537 65537 Q six hc [a25, a27, a26]
      (List.forall_mem_cons.mpr ⟨g25, (List.forall_mem_cons.mpr ⟨g27, (List.forall_mem_cons.mpr ⟨g26, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c31 a31 ok31
  have g32 : Sem Q six 65537 a32 :=
    chkT_sound 65537 65537 Q six hc [a30]
      (List.forall_mem_cons.mpr ⟨g30, (fun _ h => absurd h (by simp))⟩) c32 a32 ok32
  have g33 : Sem Q six 65537 a33 :=
    chkT_sound 65537 65537 Q six hc [a31, a29, a32]
      (List.forall_mem_cons.mpr ⟨g31, (List.forall_mem_cons.mpr ⟨g29, (List.forall_mem_cons.mpr ⟨g32, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c33 a33 ok33
  have g34 : Sem Q six 65537 a34 :=
    chkT_sound 65537 65537 Q six hc [a15, a16, a14, a17]
      (List.forall_mem_cons.mpr ⟨g15, (List.forall_mem_cons.mpr ⟨g16, (List.forall_mem_cons.mpr ⟨g14, (List.forall_mem_cons.mpr ⟨g17, (fun _ h => absurd h (by simp))⟩)⟩)⟩)⟩) c34 a34 ok34
  have g35 : Sem Q six 65537 a35 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c35 a35 ok35
  have g36 : Sem Q six 65537 a36 :=
    chkT_sound 65537 65537 Q six hc [a35, a34, a33]
      (List.forall_mem_cons.mpr ⟨g35, (List.forall_mem_cons.mpr ⟨g34, (List.forall_mem_cons.mpr ⟨g33, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c36 a36 ok36
  have g37 : Sem Q six 65537 a37 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c37 a37 ok37
  have g38 : Sem Q six 65537 a38 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c38 a38 ok38
  have g39 : Sem Q six 65537 a39 :=
    chkT_sound 65537 65537 Q six hc [a9, a36, a37]
      (List.forall_mem_cons.mpr ⟨g9, (List.forall_mem_cons.mpr ⟨g36, (List.forall_mem_cons.mpr ⟨g37, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c39 a39 ok39
  have g40 : Sem Q six 65537 a40 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c40 a40 ok40
  have g41 : Sem Q six 65537 a41 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c41 a41 ok41
  have g42 : Sem Q six 65537 a42 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c42 a42 ok42
  have g43 : Sem Q six 65537 a43 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c43 a43 ok43
  have g44 : Sem Q six 65537 a44 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c44 a44 ok44
  have g45 : Sem Q six 65537 a45 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c45 a45 ok45
  have g46 : Sem Q six 65537 a46 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c46 a46 ok46
  have g47 : Sem Q six 65537 a47 :=
    chkT_sound 65537 65537 Q six hc [a44, a45]
      (List.forall_mem_cons.mpr ⟨g44, (List.forall_mem_cons.mpr ⟨g45, (fun _ h => absurd h (by simp))⟩)⟩) c47 a47 ok47
  have g48 : Sem Q six 65537 a48 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c48 a48 ok48
  have g49 : Sem Q six 65537 a49 :=
    chkT_sound 65537 65537 Q six hc [a42, a41, a39, a38, a40]
      (List.forall_mem_cons.mpr ⟨g42, (List.forall_mem_cons.mpr ⟨g41, (List.forall_mem_cons.mpr ⟨g39, (List.forall_mem_cons.mpr ⟨g38, (List.forall_mem_cons.mpr ⟨g40, (fun _ h => absurd h (by simp))⟩)⟩)⟩)⟩)⟩) c49 a49 ok49
  have g50 : Sem Q six 65537 a50 :=
    chkT_sound 65537 65537 Q six hc [a48, a43, a47, a46]
      (List.forall_mem_cons.mpr ⟨g48, (List.forall_mem_cons.mpr ⟨g43, (List.forall_mem_cons.mpr ⟨g47, (List.forall_mem_cons.mpr ⟨g46, (fun _ h => absurd h (by simp))⟩)⟩)⟩)⟩) c50 a50 ok50
  have g51 : Sem Q six 65537 a51 :=
    chkT_sound 65537 65537 Q six hc [a49, a50]
      (List.forall_mem_cons.mpr ⟨g49, (List.forall_mem_cons.mpr ⟨g50, (fun _ h => absurd h (by simp))⟩)⟩) c51 a51 ok51
  have g52 : Sem Q six 65537 a52 :=
    chkT_sound 65537 65537 Q six hc [a7]
      (List.forall_mem_cons.mpr ⟨g7, (fun _ h => absurd h (by simp))⟩) c52 a52 ok52
  have g53 : Sem Q six 65537 a53 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c53 a53 ok53
  have g54 : Sem Q six 65537 a54 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c54 a54 ok54
  have g55 : Sem Q six 65537 a55 :=
    chkT_sound 65537 65537 Q six hc [a54]
      (List.forall_mem_cons.mpr ⟨g54, (fun _ h => absurd h (by simp))⟩) c55 a55 ok55
  have g56 : Sem Q six 65537 a56 :=
    chkT_sound 65537 65537 Q six hc [a55]
      (List.forall_mem_cons.mpr ⟨g55, (fun _ h => absurd h (by simp))⟩) c56 a56 ok56
  have g57 : Sem Q six 65537 a57 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c57 a57 ok57
  have g58 : Sem Q six 65537 a58 :=
    chkT_sound 65537 65537 Q six hc [a57]
      (List.forall_mem_cons.mpr ⟨g57, (fun _ h => absurd h (by simp))⟩) c58 a58 ok58
  have g59 : Sem Q six 65537 a59 :=
    chkT_sound 65537 65537 Q six hc [a58]
      (List.forall_mem_cons.mpr ⟨g58, (fun _ h => absurd h (by simp))⟩) c59 a59 ok59
  have g60 : Sem Q six 65537 a60 :=
    chkT_sound 65537 65537 Q six hc [a53, a56, a59]
      (List.forall_mem_cons.mpr ⟨g53, (List.forall_mem_cons.mpr ⟨g56, (List.forall_mem_cons.mpr ⟨g59, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c60 a60 ok60
  have g61 : Sem Q six 65537 a61 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c61 a61 ok61
  have g62 : Sem Q six 65537 a62 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c62 a62 ok62
  have g63 : Sem Q six 65537 a63 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c63 a63 ok63
  have g64 : Sem Q six 65537 a64 :=
    chkT_sound 65537 65537 Q six hc [a63]
      (List.forall_mem_cons.mpr ⟨g63, (fun _ h => absurd h (by simp))⟩) c64 a64 ok64
  have g65 : Sem Q six 65537 a65 :=
    chkT_sound 65537 65537 Q six hc []
      (fun _ h => absurd h (by simp)) c65 a65 ok65
  have g66 : Sem Q six 65537 a66 :=
    chkT_sound 65537 65537 Q six hc [a61, a62, a64]
      (List.forall_mem_cons.mpr ⟨g61, (List.forall_mem_cons.mpr ⟨g62, (List.forall_mem_cons.mpr ⟨g64, (fun _ h => absurd h (by simp))⟩)⟩)⟩) c66 a66 ok66
  have g67 : Sem Q six 65537 a67 :=
    chkT_sound 65537 65537 Q six hc [a60]
      (List.forall_mem_cons.mpr ⟨g60, (fun _ h => absurd h (by simp))⟩) c67 a67 ok67
  have g68 : Sem Q six 65537 a68 :=
    chkT_sound 65537 65537 Q six hc [a66, a65]
      (List.forall_mem_cons.mpr ⟨g66, (List.forall_mem_cons.mpr ⟨g65, (fun _ h => absurd h (by simp))⟩)⟩) c68 a68 ok68
  have g69 : Sem Q six 65537 a69 :=
    chkT_sound 65537 65537 Q six hc [a52, a51, a67, a68]
      (List.forall_mem_cons.mpr ⟨g52, (List.forall_mem_cons.mpr ⟨g51, (List.forall_mem_cons.mpr ⟨g67, (List.forall_mem_cons.mpr ⟨g68, (fun _ h => absurd h (by simp))⟩)⟩)⟩)⟩) c69 a69 ok69
  exact chkT_sound 65537 65537 Q six hc [a69]
    (List.forall_mem_cons.mpr ⟨g69, (fun _ h => absurd h (by simp))⟩) c70 a70 ok70

theorem final' : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H1 := final root_sem

end OMA.A5Erdos1052R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R2.H1 :=
  OMA.A5Erdos1052R2H1.final'
