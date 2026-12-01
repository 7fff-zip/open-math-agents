import OMAReductions.R_mo_181683_R2
import Mathlib

/-!
Finite search of mo-181683.R2.H1 (defects h ≤ 2048).

For h ≥ 4 write h⁴ - 81 = (h² - 9)(h² + 9). A divisor r = 3d + h of this number
splits as r = e·f with e ∣ h² - 9 and f ∣ h² + 9 (Nat.dvd_mul). Both factors are
at most (h+2)², so trial division up to h + 2 lists all their divisors (each
divisor or its cofactor is at most h + 2). For every pair (e, f) of listed
divisors with e·f ≡ h (mod 3) and e·f > h, the candidate d = (e·f - h)/3 is
tested against the remaining conditions; the kernel checks all h in 4..2051 in
chunks of 8, run one after another inside two theorems to bound
memory. The defects h = 1, 2, 3 are settled by direct case analysis on d.
-/

namespace OMA.MO181683R2H1

/-- Divisors found by trial division with `t ≤ T`, each together with its cofactor. -/
def dl (n : ℕ) (T : ℕ) : List ℕ :=
  Nat.rec [] (fun t acc => cond (Nat.beq (n % (t + 1)) 0) ((t + 1) :: (n / (t + 1)) :: acc) acc) T

/-- The conditions on `d` other than the first divisibility. -/
def good (H D : ℕ) : Bool :=
  Nat.blt 1 D && Nat.blt (2 * D) (11 * H ^ 2) && Nat.beq ((H ^ 4 - 16) % (2 * D + H)) 0 &&
    Nat.beq ((D ^ 4 - 1) % (4 * (3 * D + H) ^ 2 * (2 * D + H))) 0

/-- Test of the candidates `e * f` for a fixed `e` and `f` running through a list. -/
def inner (H e : ℕ) : List ℕ → Bool
  | [] => true
  | f :: l => cond (Nat.blt H (e * f) && Nat.beq ((e * f - H) % 3) 0)
      (!(good H ((e * f - H) / 3)) && inner H e l) (inner H e l)

/-- Test of all pairs from two lists. -/
def outer (H : ℕ) (LB : List ℕ) : List ℕ → Bool
  | [] => true
  | e :: l => inner H e LB && outer H LB l

/-- No candidate built from the two divisor lists passes `good`. -/
def chk (H : ℕ) : Bool := outer H (dl (H ^ 2 + 9) (H + 2)) (dl (H ^ 2 - 9) (H + 2))

/-- `chk` holds on `lo, lo+1, ..., lo+k-1`. -/
def allChk (lo : ℕ) (k : ℕ) : Bool :=
  Nat.rec true (fun j acc => chk (lo + j) && acc) k

theorem allChk_sound {lo k : ℕ} (h : allChk lo k = true) :
    ∀ H, lo ≤ H → H < lo + k → chk H = true := by
  induction k with
  | zero => intro H h1 h2; omega
  | succ k ih =>
    intro H h1 h2
    have h' : (chk (lo + k) && allChk lo k) = true := h
    simp only [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge H (lo + k) with h3 | h3
    · exact ih h'.2 H h1 h3
    · have : H = lo + k := by omega
      subst this
      exact h'.1

theorem dl_succ (n t : ℕ) : dl n (t + 1) =
    cond (Nat.beq (n % (t + 1)) 0) ((t + 1) :: (n / (t + 1)) :: dl n t) (dl n t) := rfl

theorem dl_mono (n T : ℕ) {c : ℕ} (hc : c ∈ dl n T) : c ∈ dl n (T + 1) := by
  rw [dl_succ]
  cases Nat.beq (n % (T + 1)) 0
  · exact hc
  · simp [hc]

theorem dl_le (n : ℕ) : ∀ T t : ℕ, 1 ≤ t → t ≤ T → t ∣ n → t ∈ dl n T ∧ n / t ∈ dl n T := by
  intro T
  induction T with
  | zero => intro t h1 h2; omega
  | succ T ih =>
    intro t h1 h2 h3
    rcases Nat.lt_or_ge t (T + 1) with h4 | h4
    · obtain ⟨a, b⟩ := ih t h1 (by omega) h3
      exact ⟨dl_mono n T a, dl_mono n T b⟩
    · have ht : t = T + 1 := by omega
      subst ht
      have hm : Nat.beq (n % (T + 1)) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd h3
      rw [dl_succ, hm]
      simp

theorem mem_dl {n T c : ℕ} (hc : c ∣ n) (hn : 0 < n) (hT : n ≤ T * T) : c ∈ dl n T := by
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc hn
  rcases Nat.lt_or_ge T c with h1 | h1
  · obtain ⟨q, hq⟩ := hc
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; omega
      · exact h
    have hqT : q ≤ T := by
      by_contra hlt
      rw [not_le] at hlt
      have : T * T < c * q := Nat.mul_lt_mul'' h1 hlt
      omega
    have hqd : q ∣ n := ⟨c, by rw [hq, Nat.mul_comm]⟩
    have := (dl_le n T q hq0 hqT hqd).2
    have hnq : n / q = c := by
      rw [hq, Nat.mul_div_cancel _ hq0]
    rwa [hnq] at this
  · exact (dl_le n T c hc0 h1 hc).1

theorem inner_sound {H e f : ℕ} : ∀ {l : List ℕ}, inner H e l = true → f ∈ l →
    (Nat.blt H (e * f) && Nat.beq ((e * f - H) % 3) 0) = true →
    good H ((e * f - H) / 3) = false := by
  intro l
  induction l with
  | nil => intro _ hf; simp at hf
  | cons g l ih =>
    intro hl hf hc
    rcases List.mem_cons.mp hf with rfl | hf'
    · simp only [inner, hc, cond_true, Bool.and_eq_true, Bool.not_eq_true'] at hl
      exact hl.1
    · apply ih _ hf' hc
      unfold inner at hl
      cases hb : (Nat.blt H (e * g) && Nat.beq ((e * g - H) % 3) 0)
      · simpa [hb] using hl
      · simp only [hb, cond_true, Bool.and_eq_true] at hl
        exact hl.2

theorem outer_sound {H e f : ℕ} {LB : List ℕ} : ∀ {l : List ℕ}, outer H LB l = true → e ∈ l →
    f ∈ LB → (Nat.blt H (e * f) && Nat.beq ((e * f - H) % 3) 0) = true →
    good H ((e * f - H) / 3) = false := by
  intro l
  induction l with
  | nil => intro _ he; simp at he
  | cons g l ih =>
    intro hl he hf hc
    simp only [outer, Bool.and_eq_true] at hl
    rcases List.mem_cons.mp he with rfl | he'
    · exact inner_sound hl.1 hf hc
    · exact ih hl.2 he' hf hc

theorem chk_sound {H D : ℕ} (h4 : 4 ≤ H) (hc : chk H = true) (hd : 3 * D + H ∣ H ^ 4 - 81) :
    good H D = false := by
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · subst h0; simp [good]
  have hfac : H ^ 4 - 81 = (H ^ 2 - 9) * (H ^ 2 + 9) := by
    have h9 : 9 ≤ H ^ 2 := by nlinarith
    zify [h9, show 81 ≤ H ^ 4 by nlinarith]
    ring
  rw [hfac] at hd
  obtain ⟨e, f, he, hf, hef⟩ := Nat.dvd_mul.mp hd
  have hA : 0 < H ^ 2 - 9 := by
    have : 16 ≤ H ^ 2 := by nlinarith
    omega
  have hAT : H ^ 2 - 9 ≤ (H + 2) * (H + 2) := by
    have : H ^ 2 ≤ (H + 2) * (H + 2) := by nlinarith
    omega
  have hBT : H ^ 2 + 9 ≤ (H + 2) * (H + 2) := by nlinarith
  have hem := mem_dl he hA hAT
  have hfm := mem_dl hf (by positivity) hBT
  have hb : (Nat.blt H (e * f) && Nat.beq ((e * f - H) % 3) 0) = true := by
    rw [hef]
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    omega
  have := outer_sound hc hem hfm hb
  rwa [hef, show (3 * D + H - H) / 3 = D by omega] at this

theorem allChk_append {lo k : ℕ} (h1 : allChk lo k = true) :
    ∀ {m : ℕ}, allChk (lo + k) m = true → allChk lo (k + m) = true := by
  intro m
  induction m with
  | zero => intro _; exact h1
  | succ m ih =>
    intro h2
    have h' : (chk (lo + k + m) && allChk (lo + k) m) = true := h2
    simp only [Bool.and_eq_true] at h'
    show (chk (lo + (k + m)) && allChk lo (k + m)) = true
    rw [← Nat.add_assoc, h'.1, ih h'.2]
    rfl

set_option maxHeartbeats 0 in
theorem chkA : allChk 4 1448 = true :=
  (allChk_append (lo := 4) (k := 720) (m := 728)
    (allChk_append (lo := 4) (k := 360) (m := 360)
      (allChk_append (lo := 4) (k := 176) (m := 184)
        (allChk_append (lo := 4) (k := 88) (m := 88)
          (allChk_append (lo := 4) (k := 40) (m := 48)
            (allChk_append (lo := 4) (k := 16) (m := 24)
              (allChk_append (lo := 4) (k := 8) (m := 8)
                (by decide +kernel : allChk 4 8 = true)
                (by decide +kernel : allChk 12 8 = true))
              (allChk_append (lo := 20) (k := 8) (m := 16)
                (by decide +kernel : allChk 20 8 = true)
                (allChk_append (lo := 28) (k := 8) (m := 8)
                  (by decide +kernel : allChk 28 8 = true)
                  (by decide +kernel : allChk 36 8 = true))))
            (allChk_append (lo := 44) (k := 24) (m := 24)
              (allChk_append (lo := 44) (k := 8) (m := 16)
                (by decide +kernel : allChk 44 8 = true)
                (allChk_append (lo := 52) (k := 8) (m := 8)
                  (by decide +kernel : allChk 52 8 = true)
                  (by decide +kernel : allChk 60 8 = true)))
              (allChk_append (lo := 68) (k := 8) (m := 16)
                (by decide +kernel : allChk 68 8 = true)
                (allChk_append (lo := 76) (k := 8) (m := 8)
                  (by decide +kernel : allChk 76 8 = true)
                  (by decide +kernel : allChk 84 8 = true)))))
          (allChk_append (lo := 92) (k := 40) (m := 48)
            (allChk_append (lo := 92) (k := 16) (m := 24)
              (allChk_append (lo := 92) (k := 8) (m := 8)
                (by decide +kernel : allChk 92 8 = true)
                (by decide +kernel : allChk 100 8 = true))
              (allChk_append (lo := 108) (k := 8) (m := 16)
                (by decide +kernel : allChk 108 8 = true)
                (allChk_append (lo := 116) (k := 8) (m := 8)
                  (by decide +kernel : allChk 116 8 = true)
                  (by decide +kernel : allChk 124 8 = true))))
            (allChk_append (lo := 132) (k := 24) (m := 24)
              (allChk_append (lo := 132) (k := 8) (m := 16)
                (by decide +kernel : allChk 132 8 = true)
                (allChk_append (lo := 140) (k := 8) (m := 8)
                  (by decide +kernel : allChk 140 8 = true)
                  (by decide +kernel : allChk 148 8 = true)))
              (allChk_append (lo := 156) (k := 8) (m := 16)
                (by decide +kernel : allChk 156 8 = true)
                (allChk_append (lo := 164) (k := 8) (m := 8)
                  (by decide +kernel : allChk 164 8 = true)
                  (by decide +kernel : allChk 172 8 = true))))))
        (allChk_append (lo := 180) (k := 88) (m := 96)
          (allChk_append (lo := 180) (k := 40) (m := 48)
            (allChk_append (lo := 180) (k := 16) (m := 24)
              (allChk_append (lo := 180) (k := 8) (m := 8)
                (by decide +kernel : allChk 180 8 = true)
                (by decide +kernel : allChk 188 8 = true))
              (allChk_append (lo := 196) (k := 8) (m := 16)
                (by decide +kernel : allChk 196 8 = true)
                (allChk_append (lo := 204) (k := 8) (m := 8)
                  (by decide +kernel : allChk 204 8 = true)
                  (by decide +kernel : allChk 212 8 = true))))
            (allChk_append (lo := 220) (k := 24) (m := 24)
              (allChk_append (lo := 220) (k := 8) (m := 16)
                (by decide +kernel : allChk 220 8 = true)
                (allChk_append (lo := 228) (k := 8) (m := 8)
                  (by decide +kernel : allChk 228 8 = true)
                  (by decide +kernel : allChk 236 8 = true)))
              (allChk_append (lo := 244) (k := 8) (m := 16)
                (by decide +kernel : allChk 244 8 = true)
                (allChk_append (lo := 252) (k := 8) (m := 8)
                  (by decide +kernel : allChk 252 8 = true)
                  (by decide +kernel : allChk 260 8 = true)))))
          (allChk_append (lo := 268) (k := 48) (m := 48)
            (allChk_append (lo := 268) (k := 24) (m := 24)
              (allChk_append (lo := 268) (k := 8) (m := 16)
                (by decide +kernel : allChk 268 8 = true)
                (allChk_append (lo := 276) (k := 8) (m := 8)
                  (by decide +kernel : allChk 276 8 = true)
                  (by decide +kernel : allChk 284 8 = true)))
              (allChk_append (lo := 292) (k := 8) (m := 16)
                (by decide +kernel : allChk 292 8 = true)
                (allChk_append (lo := 300) (k := 8) (m := 8)
                  (by decide +kernel : allChk 300 8 = true)
                  (by decide +kernel : allChk 308 8 = true))))
            (allChk_append (lo := 316) (k := 24) (m := 24)
              (allChk_append (lo := 316) (k := 8) (m := 16)
                (by decide +kernel : allChk 316 8 = true)
                (allChk_append (lo := 324) (k := 8) (m := 8)
                  (by decide +kernel : allChk 324 8 = true)
                  (by decide +kernel : allChk 332 8 = true)))
              (allChk_append (lo := 340) (k := 8) (m := 16)
                (by decide +kernel : allChk 340 8 = true)
                (allChk_append (lo := 348) (k := 8) (m := 8)
                  (by decide +kernel : allChk 348 8 = true)
                  (by decide +kernel : allChk 356 8 = true)))))))
      (allChk_append (lo := 364) (k := 176) (m := 184)
        (allChk_append (lo := 364) (k := 88) (m := 88)
          (allChk_append (lo := 364) (k := 40) (m := 48)
            (allChk_append (lo := 364) (k := 16) (m := 24)
              (allChk_append (lo := 364) (k := 8) (m := 8)
                (by decide +kernel : allChk 364 8 = true)
                (by decide +kernel : allChk 372 8 = true))
              (allChk_append (lo := 380) (k := 8) (m := 16)
                (by decide +kernel : allChk 380 8 = true)
                (allChk_append (lo := 388) (k := 8) (m := 8)
                  (by decide +kernel : allChk 388 8 = true)
                  (by decide +kernel : allChk 396 8 = true))))
            (allChk_append (lo := 404) (k := 24) (m := 24)
              (allChk_append (lo := 404) (k := 8) (m := 16)
                (by decide +kernel : allChk 404 8 = true)
                (allChk_append (lo := 412) (k := 8) (m := 8)
                  (by decide +kernel : allChk 412 8 = true)
                  (by decide +kernel : allChk 420 8 = true)))
              (allChk_append (lo := 428) (k := 8) (m := 16)
                (by decide +kernel : allChk 428 8 = true)
                (allChk_append (lo := 436) (k := 8) (m := 8)
                  (by decide +kernel : allChk 436 8 = true)
                  (by decide +kernel : allChk 444 8 = true)))))
          (allChk_append (lo := 452) (k := 40) (m := 48)
            (allChk_append (lo := 452) (k := 16) (m := 24)
              (allChk_append (lo := 452) (k := 8) (m := 8)
                (by decide +kernel : allChk 452 8 = true)
                (by decide +kernel : allChk 460 8 = true))
              (allChk_append (lo := 468) (k := 8) (m := 16)
                (by decide +kernel : allChk 468 8 = true)
                (allChk_append (lo := 476) (k := 8) (m := 8)
                  (by decide +kernel : allChk 476 8 = true)
                  (by decide +kernel : allChk 484 8 = true))))
            (allChk_append (lo := 492) (k := 24) (m := 24)
              (allChk_append (lo := 492) (k := 8) (m := 16)
                (by decide +kernel : allChk 492 8 = true)
                (allChk_append (lo := 500) (k := 8) (m := 8)
                  (by decide +kernel : allChk 500 8 = true)
                  (by decide +kernel : allChk 508 8 = true)))
              (allChk_append (lo := 516) (k := 8) (m := 16)
                (by decide +kernel : allChk 516 8 = true)
                (allChk_append (lo := 524) (k := 8) (m := 8)
                  (by decide +kernel : allChk 524 8 = true)
                  (by decide +kernel : allChk 532 8 = true))))))
        (allChk_append (lo := 540) (k := 88) (m := 96)
          (allChk_append (lo := 540) (k := 40) (m := 48)
            (allChk_append (lo := 540) (k := 16) (m := 24)
              (allChk_append (lo := 540) (k := 8) (m := 8)
                (by decide +kernel : allChk 540 8 = true)
                (by decide +kernel : allChk 548 8 = true))
              (allChk_append (lo := 556) (k := 8) (m := 16)
                (by decide +kernel : allChk 556 8 = true)
                (allChk_append (lo := 564) (k := 8) (m := 8)
                  (by decide +kernel : allChk 564 8 = true)
                  (by decide +kernel : allChk 572 8 = true))))
            (allChk_append (lo := 580) (k := 24) (m := 24)
              (allChk_append (lo := 580) (k := 8) (m := 16)
                (by decide +kernel : allChk 580 8 = true)
                (allChk_append (lo := 588) (k := 8) (m := 8)
                  (by decide +kernel : allChk 588 8 = true)
                  (by decide +kernel : allChk 596 8 = true)))
              (allChk_append (lo := 604) (k := 8) (m := 16)
                (by decide +kernel : allChk 604 8 = true)
                (allChk_append (lo := 612) (k := 8) (m := 8)
                  (by decide +kernel : allChk 612 8 = true)
                  (by decide +kernel : allChk 620 8 = true)))))
          (allChk_append (lo := 628) (k := 48) (m := 48)
            (allChk_append (lo := 628) (k := 24) (m := 24)
              (allChk_append (lo := 628) (k := 8) (m := 16)
                (by decide +kernel : allChk 628 8 = true)
                (allChk_append (lo := 636) (k := 8) (m := 8)
                  (by decide +kernel : allChk 636 8 = true)
                  (by decide +kernel : allChk 644 8 = true)))
              (allChk_append (lo := 652) (k := 8) (m := 16)
                (by decide +kernel : allChk 652 8 = true)
                (allChk_append (lo := 660) (k := 8) (m := 8)
                  (by decide +kernel : allChk 660 8 = true)
                  (by decide +kernel : allChk 668 8 = true))))
            (allChk_append (lo := 676) (k := 24) (m := 24)
              (allChk_append (lo := 676) (k := 8) (m := 16)
                (by decide +kernel : allChk 676 8 = true)
                (allChk_append (lo := 684) (k := 8) (m := 8)
                  (by decide +kernel : allChk 684 8 = true)
                  (by decide +kernel : allChk 692 8 = true)))
              (allChk_append (lo := 700) (k := 8) (m := 16)
                (by decide +kernel : allChk 700 8 = true)
                (allChk_append (lo := 708) (k := 8) (m := 8)
                  (by decide +kernel : allChk 708 8 = true)
                  (by decide +kernel : allChk 716 8 = true))))))))
    (allChk_append (lo := 724) (k := 360) (m := 368)
      (allChk_append (lo := 724) (k := 176) (m := 184)
        (allChk_append (lo := 724) (k := 88) (m := 88)
          (allChk_append (lo := 724) (k := 40) (m := 48)
            (allChk_append (lo := 724) (k := 16) (m := 24)
              (allChk_append (lo := 724) (k := 8) (m := 8)
                (by decide +kernel : allChk 724 8 = true)
                (by decide +kernel : allChk 732 8 = true))
              (allChk_append (lo := 740) (k := 8) (m := 16)
                (by decide +kernel : allChk 740 8 = true)
                (allChk_append (lo := 748) (k := 8) (m := 8)
                  (by decide +kernel : allChk 748 8 = true)
                  (by decide +kernel : allChk 756 8 = true))))
            (allChk_append (lo := 764) (k := 24) (m := 24)
              (allChk_append (lo := 764) (k := 8) (m := 16)
                (by decide +kernel : allChk 764 8 = true)
                (allChk_append (lo := 772) (k := 8) (m := 8)
                  (by decide +kernel : allChk 772 8 = true)
                  (by decide +kernel : allChk 780 8 = true)))
              (allChk_append (lo := 788) (k := 8) (m := 16)
                (by decide +kernel : allChk 788 8 = true)
                (allChk_append (lo := 796) (k := 8) (m := 8)
                  (by decide +kernel : allChk 796 8 = true)
                  (by decide +kernel : allChk 804 8 = true)))))
          (allChk_append (lo := 812) (k := 40) (m := 48)
            (allChk_append (lo := 812) (k := 16) (m := 24)
              (allChk_append (lo := 812) (k := 8) (m := 8)
                (by decide +kernel : allChk 812 8 = true)
                (by decide +kernel : allChk 820 8 = true))
              (allChk_append (lo := 828) (k := 8) (m := 16)
                (by decide +kernel : allChk 828 8 = true)
                (allChk_append (lo := 836) (k := 8) (m := 8)
                  (by decide +kernel : allChk 836 8 = true)
                  (by decide +kernel : allChk 844 8 = true))))
            (allChk_append (lo := 852) (k := 24) (m := 24)
              (allChk_append (lo := 852) (k := 8) (m := 16)
                (by decide +kernel : allChk 852 8 = true)
                (allChk_append (lo := 860) (k := 8) (m := 8)
                  (by decide +kernel : allChk 860 8 = true)
                  (by decide +kernel : allChk 868 8 = true)))
              (allChk_append (lo := 876) (k := 8) (m := 16)
                (by decide +kernel : allChk 876 8 = true)
                (allChk_append (lo := 884) (k := 8) (m := 8)
                  (by decide +kernel : allChk 884 8 = true)
                  (by decide +kernel : allChk 892 8 = true))))))
        (allChk_append (lo := 900) (k := 88) (m := 96)
          (allChk_append (lo := 900) (k := 40) (m := 48)
            (allChk_append (lo := 900) (k := 16) (m := 24)
              (allChk_append (lo := 900) (k := 8) (m := 8)
                (by decide +kernel : allChk 900 8 = true)
                (by decide +kernel : allChk 908 8 = true))
              (allChk_append (lo := 916) (k := 8) (m := 16)
                (by decide +kernel : allChk 916 8 = true)
                (allChk_append (lo := 924) (k := 8) (m := 8)
                  (by decide +kernel : allChk 924 8 = true)
                  (by decide +kernel : allChk 932 8 = true))))
            (allChk_append (lo := 940) (k := 24) (m := 24)
              (allChk_append (lo := 940) (k := 8) (m := 16)
                (by decide +kernel : allChk 940 8 = true)
                (allChk_append (lo := 948) (k := 8) (m := 8)
                  (by decide +kernel : allChk 948 8 = true)
                  (by decide +kernel : allChk 956 8 = true)))
              (allChk_append (lo := 964) (k := 8) (m := 16)
                (by decide +kernel : allChk 964 8 = true)
                (allChk_append (lo := 972) (k := 8) (m := 8)
                  (by decide +kernel : allChk 972 8 = true)
                  (by decide +kernel : allChk 980 8 = true)))))
          (allChk_append (lo := 988) (k := 48) (m := 48)
            (allChk_append (lo := 988) (k := 24) (m := 24)
              (allChk_append (lo := 988) (k := 8) (m := 16)
                (by decide +kernel : allChk 988 8 = true)
                (allChk_append (lo := 996) (k := 8) (m := 8)
                  (by decide +kernel : allChk 996 8 = true)
                  (by decide +kernel : allChk 1004 8 = true)))
              (allChk_append (lo := 1012) (k := 8) (m := 16)
                (by decide +kernel : allChk 1012 8 = true)
                (allChk_append (lo := 1020) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1020 8 = true)
                  (by decide +kernel : allChk 1028 8 = true))))
            (allChk_append (lo := 1036) (k := 24) (m := 24)
              (allChk_append (lo := 1036) (k := 8) (m := 16)
                (by decide +kernel : allChk 1036 8 = true)
                (allChk_append (lo := 1044) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1044 8 = true)
                  (by decide +kernel : allChk 1052 8 = true)))
              (allChk_append (lo := 1060) (k := 8) (m := 16)
                (by decide +kernel : allChk 1060 8 = true)
                (allChk_append (lo := 1068) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1068 8 = true)
                  (by decide +kernel : allChk 1076 8 = true)))))))
      (allChk_append (lo := 1084) (k := 184) (m := 184)
        (allChk_append (lo := 1084) (k := 88) (m := 96)
          (allChk_append (lo := 1084) (k := 40) (m := 48)
            (allChk_append (lo := 1084) (k := 16) (m := 24)
              (allChk_append (lo := 1084) (k := 8) (m := 8)
                (by decide +kernel : allChk 1084 8 = true)
                (by decide +kernel : allChk 1092 8 = true))
              (allChk_append (lo := 1100) (k := 8) (m := 16)
                (by decide +kernel : allChk 1100 8 = true)
                (allChk_append (lo := 1108) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1108 8 = true)
                  (by decide +kernel : allChk 1116 8 = true))))
            (allChk_append (lo := 1124) (k := 24) (m := 24)
              (allChk_append (lo := 1124) (k := 8) (m := 16)
                (by decide +kernel : allChk 1124 8 = true)
                (allChk_append (lo := 1132) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1132 8 = true)
                  (by decide +kernel : allChk 1140 8 = true)))
              (allChk_append (lo := 1148) (k := 8) (m := 16)
                (by decide +kernel : allChk 1148 8 = true)
                (allChk_append (lo := 1156) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1156 8 = true)
                  (by decide +kernel : allChk 1164 8 = true)))))
          (allChk_append (lo := 1172) (k := 48) (m := 48)
            (allChk_append (lo := 1172) (k := 24) (m := 24)
              (allChk_append (lo := 1172) (k := 8) (m := 16)
                (by decide +kernel : allChk 1172 8 = true)
                (allChk_append (lo := 1180) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1180 8 = true)
                  (by decide +kernel : allChk 1188 8 = true)))
              (allChk_append (lo := 1196) (k := 8) (m := 16)
                (by decide +kernel : allChk 1196 8 = true)
                (allChk_append (lo := 1204) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1204 8 = true)
                  (by decide +kernel : allChk 1212 8 = true))))
            (allChk_append (lo := 1220) (k := 24) (m := 24)
              (allChk_append (lo := 1220) (k := 8) (m := 16)
                (by decide +kernel : allChk 1220 8 = true)
                (allChk_append (lo := 1228) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1228 8 = true)
                  (by decide +kernel : allChk 1236 8 = true)))
              (allChk_append (lo := 1244) (k := 8) (m := 16)
                (by decide +kernel : allChk 1244 8 = true)
                (allChk_append (lo := 1252) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1252 8 = true)
                  (by decide +kernel : allChk 1260 8 = true))))))
        (allChk_append (lo := 1268) (k := 88) (m := 96)
          (allChk_append (lo := 1268) (k := 40) (m := 48)
            (allChk_append (lo := 1268) (k := 16) (m := 24)
              (allChk_append (lo := 1268) (k := 8) (m := 8)
                (by decide +kernel : allChk 1268 8 = true)
                (by decide +kernel : allChk 1276 8 = true))
              (allChk_append (lo := 1284) (k := 8) (m := 16)
                (by decide +kernel : allChk 1284 8 = true)
                (allChk_append (lo := 1292) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1292 8 = true)
                  (by decide +kernel : allChk 1300 8 = true))))
            (allChk_append (lo := 1308) (k := 24) (m := 24)
              (allChk_append (lo := 1308) (k := 8) (m := 16)
                (by decide +kernel : allChk 1308 8 = true)
                (allChk_append (lo := 1316) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1316 8 = true)
                  (by decide +kernel : allChk 1324 8 = true)))
              (allChk_append (lo := 1332) (k := 8) (m := 16)
                (by decide +kernel : allChk 1332 8 = true)
                (allChk_append (lo := 1340) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1340 8 = true)
                  (by decide +kernel : allChk 1348 8 = true)))))
          (allChk_append (lo := 1356) (k := 48) (m := 48)
            (allChk_append (lo := 1356) (k := 24) (m := 24)
              (allChk_append (lo := 1356) (k := 8) (m := 16)
                (by decide +kernel : allChk 1356 8 = true)
                (allChk_append (lo := 1364) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1364 8 = true)
                  (by decide +kernel : allChk 1372 8 = true)))
              (allChk_append (lo := 1380) (k := 8) (m := 16)
                (by decide +kernel : allChk 1380 8 = true)
                (allChk_append (lo := 1388) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1388 8 = true)
                  (by decide +kernel : allChk 1396 8 = true))))
            (allChk_append (lo := 1404) (k := 24) (m := 24)
              (allChk_append (lo := 1404) (k := 8) (m := 16)
                (by decide +kernel : allChk 1404 8 = true)
                (allChk_append (lo := 1412) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1412 8 = true)
                  (by decide +kernel : allChk 1420 8 = true)))
              (allChk_append (lo := 1428) (k := 8) (m := 16)
                (by decide +kernel : allChk 1428 8 = true)
                (allChk_append (lo := 1436) (k := 8) (m := 8)
                  (by decide +kernel : allChk 1436 8 = true)
                  (by decide +kernel : allChk 1444 8 = true)))))))))

set_option maxHeartbeats 0 in
theorem chkB : allChk 1452 600 = true :=
  (allChk_append (lo := 1452) (k := 296) (m := 304)
    (allChk_append (lo := 1452) (k := 144) (m := 152)
      (allChk_append (lo := 1452) (k := 72) (m := 72)
        (allChk_append (lo := 1452) (k := 32) (m := 40)
          (allChk_append (lo := 1452) (k := 16) (m := 16)
            (allChk_append (lo := 1452) (k := 8) (m := 8)
              (by decide +kernel : allChk 1452 8 = true)
              (by decide +kernel : allChk 1460 8 = true))
            (allChk_append (lo := 1468) (k := 8) (m := 8)
              (by decide +kernel : allChk 1468 8 = true)
              (by decide +kernel : allChk 1476 8 = true)))
          (allChk_append (lo := 1484) (k := 16) (m := 24)
            (allChk_append (lo := 1484) (k := 8) (m := 8)
              (by decide +kernel : allChk 1484 8 = true)
              (by decide +kernel : allChk 1492 8 = true))
            (allChk_append (lo := 1500) (k := 8) (m := 16)
              (by decide +kernel : allChk 1500 8 = true)
              (allChk_append (lo := 1508) (k := 8) (m := 8)
                (by decide +kernel : allChk 1508 8 = true)
                (by decide +kernel : allChk 1516 8 = true)))))
        (allChk_append (lo := 1524) (k := 32) (m := 40)
          (allChk_append (lo := 1524) (k := 16) (m := 16)
            (allChk_append (lo := 1524) (k := 8) (m := 8)
              (by decide +kernel : allChk 1524 8 = true)
              (by decide +kernel : allChk 1532 8 = true))
            (allChk_append (lo := 1540) (k := 8) (m := 8)
              (by decide +kernel : allChk 1540 8 = true)
              (by decide +kernel : allChk 1548 8 = true)))
          (allChk_append (lo := 1556) (k := 16) (m := 24)
            (allChk_append (lo := 1556) (k := 8) (m := 8)
              (by decide +kernel : allChk 1556 8 = true)
              (by decide +kernel : allChk 1564 8 = true))
            (allChk_append (lo := 1572) (k := 8) (m := 16)
              (by decide +kernel : allChk 1572 8 = true)
              (allChk_append (lo := 1580) (k := 8) (m := 8)
                (by decide +kernel : allChk 1580 8 = true)
                (by decide +kernel : allChk 1588 8 = true))))))
      (allChk_append (lo := 1596) (k := 72) (m := 80)
        (allChk_append (lo := 1596) (k := 32) (m := 40)
          (allChk_append (lo := 1596) (k := 16) (m := 16)
            (allChk_append (lo := 1596) (k := 8) (m := 8)
              (by decide +kernel : allChk 1596 8 = true)
              (by decide +kernel : allChk 1604 8 = true))
            (allChk_append (lo := 1612) (k := 8) (m := 8)
              (by decide +kernel : allChk 1612 8 = true)
              (by decide +kernel : allChk 1620 8 = true)))
          (allChk_append (lo := 1628) (k := 16) (m := 24)
            (allChk_append (lo := 1628) (k := 8) (m := 8)
              (by decide +kernel : allChk 1628 8 = true)
              (by decide +kernel : allChk 1636 8 = true))
            (allChk_append (lo := 1644) (k := 8) (m := 16)
              (by decide +kernel : allChk 1644 8 = true)
              (allChk_append (lo := 1652) (k := 8) (m := 8)
                (by decide +kernel : allChk 1652 8 = true)
                (by decide +kernel : allChk 1660 8 = true)))))
        (allChk_append (lo := 1668) (k := 40) (m := 40)
          (allChk_append (lo := 1668) (k := 16) (m := 24)
            (allChk_append (lo := 1668) (k := 8) (m := 8)
              (by decide +kernel : allChk 1668 8 = true)
              (by decide +kernel : allChk 1676 8 = true))
            (allChk_append (lo := 1684) (k := 8) (m := 16)
              (by decide +kernel : allChk 1684 8 = true)
              (allChk_append (lo := 1692) (k := 8) (m := 8)
                (by decide +kernel : allChk 1692 8 = true)
                (by decide +kernel : allChk 1700 8 = true))))
          (allChk_append (lo := 1708) (k := 16) (m := 24)
            (allChk_append (lo := 1708) (k := 8) (m := 8)
              (by decide +kernel : allChk 1708 8 = true)
              (by decide +kernel : allChk 1716 8 = true))
            (allChk_append (lo := 1724) (k := 8) (m := 16)
              (by decide +kernel : allChk 1724 8 = true)
              (allChk_append (lo := 1732) (k := 8) (m := 8)
                (by decide +kernel : allChk 1732 8 = true)
                (by decide +kernel : allChk 1740 8 = true)))))))
    (allChk_append (lo := 1748) (k := 152) (m := 152)
      (allChk_append (lo := 1748) (k := 72) (m := 80)
        (allChk_append (lo := 1748) (k := 32) (m := 40)
          (allChk_append (lo := 1748) (k := 16) (m := 16)
            (allChk_append (lo := 1748) (k := 8) (m := 8)
              (by decide +kernel : allChk 1748 8 = true)
              (by decide +kernel : allChk 1756 8 = true))
            (allChk_append (lo := 1764) (k := 8) (m := 8)
              (by decide +kernel : allChk 1764 8 = true)
              (by decide +kernel : allChk 1772 8 = true)))
          (allChk_append (lo := 1780) (k := 16) (m := 24)
            (allChk_append (lo := 1780) (k := 8) (m := 8)
              (by decide +kernel : allChk 1780 8 = true)
              (by decide +kernel : allChk 1788 8 = true))
            (allChk_append (lo := 1796) (k := 8) (m := 16)
              (by decide +kernel : allChk 1796 8 = true)
              (allChk_append (lo := 1804) (k := 8) (m := 8)
                (by decide +kernel : allChk 1804 8 = true)
                (by decide +kernel : allChk 1812 8 = true)))))
        (allChk_append (lo := 1820) (k := 40) (m := 40)
          (allChk_append (lo := 1820) (k := 16) (m := 24)
            (allChk_append (lo := 1820) (k := 8) (m := 8)
              (by decide +kernel : allChk 1820 8 = true)
              (by decide +kernel : allChk 1828 8 = true))
            (allChk_append (lo := 1836) (k := 8) (m := 16)
              (by decide +kernel : allChk 1836 8 = true)
              (allChk_append (lo := 1844) (k := 8) (m := 8)
                (by decide +kernel : allChk 1844 8 = true)
                (by decide +kernel : allChk 1852 8 = true))))
          (allChk_append (lo := 1860) (k := 16) (m := 24)
            (allChk_append (lo := 1860) (k := 8) (m := 8)
              (by decide +kernel : allChk 1860 8 = true)
              (by decide +kernel : allChk 1868 8 = true))
            (allChk_append (lo := 1876) (k := 8) (m := 16)
              (by decide +kernel : allChk 1876 8 = true)
              (allChk_append (lo := 1884) (k := 8) (m := 8)
                (by decide +kernel : allChk 1884 8 = true)
                (by decide +kernel : allChk 1892 8 = true))))))
      (allChk_append (lo := 1900) (k := 72) (m := 80)
        (allChk_append (lo := 1900) (k := 32) (m := 40)
          (allChk_append (lo := 1900) (k := 16) (m := 16)
            (allChk_append (lo := 1900) (k := 8) (m := 8)
              (by decide +kernel : allChk 1900 8 = true)
              (by decide +kernel : allChk 1908 8 = true))
            (allChk_append (lo := 1916) (k := 8) (m := 8)
              (by decide +kernel : allChk 1916 8 = true)
              (by decide +kernel : allChk 1924 8 = true)))
          (allChk_append (lo := 1932) (k := 16) (m := 24)
            (allChk_append (lo := 1932) (k := 8) (m := 8)
              (by decide +kernel : allChk 1932 8 = true)
              (by decide +kernel : allChk 1940 8 = true))
            (allChk_append (lo := 1948) (k := 8) (m := 16)
              (by decide +kernel : allChk 1948 8 = true)
              (allChk_append (lo := 1956) (k := 8) (m := 8)
                (by decide +kernel : allChk 1956 8 = true)
                (by decide +kernel : allChk 1964 8 = true)))))
        (allChk_append (lo := 1972) (k := 40) (m := 40)
          (allChk_append (lo := 1972) (k := 16) (m := 24)
            (allChk_append (lo := 1972) (k := 8) (m := 8)
              (by decide +kernel : allChk 1972 8 = true)
              (by decide +kernel : allChk 1980 8 = true))
            (allChk_append (lo := 1988) (k := 8) (m := 16)
              (by decide +kernel : allChk 1988 8 = true)
              (allChk_append (lo := 1996) (k := 8) (m := 8)
                (by decide +kernel : allChk 1996 8 = true)
                (by decide +kernel : allChk 2004 8 = true))))
          (allChk_append (lo := 2012) (k := 16) (m := 24)
            (allChk_append (lo := 2012) (k := 8) (m := 8)
              (by decide +kernel : allChk 2012 8 = true)
              (by decide +kernel : allChk 2020 8 = true))
            (allChk_append (lo := 2028) (k := 8) (m := 16)
              (by decide +kernel : allChk 2028 8 = true)
              (allChk_append (lo := 2036) (k := 8) (m := 8)
                (by decide +kernel : allChk 2036 8 = true)
                (by decide +kernel : allChk 2044 8 = true))))))))

theorem chk_range : allChk 4 2048 = true :=
  allChk_append (lo := 4) (k := 1448) (m := 600) chkA chkB

theorem chk_all (H : ℕ) (h1 : 4 ≤ H) (h2 : H < 2052) : chk H = true :=
  allChk_sound chk_range H h1 h2

theorem nat_case {H D : ℕ} (h4 : 4 ≤ H) (hH : H ≤ 2048) (hD : 2 ≤ D) (hb : 2 * D < 11 * H ^ 2)
    (h1 : 3 * D + H ∣ H ^ 4 - 81) (h2 : 2 * D + H ∣ H ^ 4 - 16)
    (h3 : 4 * (3 * D + H) ^ 2 * (2 * D + H) ∣ D ^ 4 - 1) : False := by
  have hg := chk_sound h4 (chk_all H h4 (by omega)) h1
  have : good H D = true := by
    simp only [good, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    exact ⟨⟨⟨by omega, hb⟩, Nat.mod_eq_zero_of_dvd h2⟩, Nat.mod_eq_zero_of_dvd h3⟩
  rw [hg] at this
  exact Bool.false_ne_true this

end OMA.MO181683R2H1

open OMA.MO181683R2H1 in
theorem OMA.solution : OMA.R_mo_181683_R2.H1 := by
  intro h d hh1 hh2 hd hb h1 h2 h3
  rcases Int.lt_or_le h 4 with hs | hl
  · have hd' : d < 50 := by nlinarith
    interval_cases h <;> interval_cases d <;> revert h1 h2 h3 hb <;> norm_num
  · lift h to ℕ using (by omega)
    lift d to ℕ using (by omega)
    have hn4 : 4 ≤ h := by exact_mod_cast hl
    have hnH : h ≤ 2048 := by exact_mod_cast hh2
    have hnd : 2 ≤ d := by exact_mod_cast hd
    have hp81 : 81 ≤ h ^ 4 := by
      have : 4 ^ 4 ≤ h ^ 4 := Nat.pow_le_pow_left hn4 4
      omega
    have hp1 : 1 ≤ d ^ 4 := Nat.one_le_pow _ _ (by omega)
    have e1 : ((h : ℤ) ^ 4 - 81) = ((h ^ 4 - 81 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hp81]; push_cast; ring
    have e2 : ((h : ℤ) ^ 4 - 16) = ((h ^ 4 - 16 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have e3 : ((d : ℤ) ^ 4 - 1) = ((d ^ 4 - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hp1]; push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    exact nat_case hn4 hnH hnd (by exact_mod_cast hb)
      (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
