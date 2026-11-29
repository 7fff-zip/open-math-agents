import OMAReductions.R_OeisA182126_conjecture3_R1_H1_R1
import Mathlib

-- Credit: @LordMike (original), lighter kernel computation

namespace OMA.A182126c3L

/-- Odd trial division of `n` by `d, d+2, ...` (fuel `f`), stopping once `d * d > n`. -/
noncomputable def td (n d f : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih d => Nat.blt n (d * d) || (n % d != 0 && ih (d + 2))) f d

theorem td_zero (n d : ℕ) : td n d 0 = true := rfl
theorem td_succ (n d f : ℕ) :
    td n d (f + 1) = (Nat.blt n (d * d) || (n % d != 0 && td n (d + 2) f)) := rfl

theorem td_sound (n : ℕ) : ∀ f d : ℕ, td n d f = true → n < (d + 2 * f) * (d + 2 * f) →
    ∀ m, d ≤ m → m % 2 = d % 2 → m * m ≤ n → n % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro d _ hn m hm _ hmm
    simp only [Nat.mul_zero, Nat.add_zero] at hn
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d h hn m hm hpar hmm
    simp only [td_succ, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · exact h1
      · exact ih (d + 2) h2 (by rw [show d + 2 + 2 * f = d + 2 * (f + 1) by omega]; exact hn)
          m (by omega) (by omega) hmm

theorem td_complete (n : ℕ) (hp : n.Prime) : ∀ f d : ℕ, 2 ≤ d → td n d f = true := by
  intro f
  induction f with
  | zero => intro d _; exact td_zero n d
  | succ f ih =>
    intro d hd
    simp only [td_succ, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, bne_iff_ne, ne_eq]
    by_cases h : n < d * d
    · exact Or.inl h
    · right
      refine ⟨fun h0 => ?_, ih (d + 2) (by omega)⟩
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h1
      · omega
      · subst h1
        have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
        omega

noncomputable def isP (n : ℕ) : Bool :=
  Nat.ble 2 n && (n == 2 || (n % 2 != 0 && td n 3 50))

theorem isP_iff (n : ℕ) (hn : n ≤ 10000) : isP n = true ↔ n.Prime := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h | ⟨hodd, h⟩⟩
    · subst h; exact Nat.prime_two
    by_contra hp
    have hm := Nat.minFac_sq_le_self (by omega) hp
    have hpr : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hd := Nat.minFac_dvd n
    rcases hpr.eq_two_or_odd with h2' | hodd'
    · rw [h2'] at hd
      exact hodd (Nat.mod_eq_zero_of_dvd hd)
    · have h3 : 3 ≤ Nat.minFac n := by have := hpr.two_le; omega
      exact td_sound n 50 3 h (by omega) (Nat.minFac n) h3 (by omega) (by nlinarith)
        (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, td_complete n hp 50 3 (by norm_num)⟩

/-- Consecutive primes: `a < b`, both prime, nothing prime strictly between. -/
def Cons (a b : ℕ) : Prop := a.Prime ∧ b.Prime ∧ a < b ∧ ∀ y, a < y → y < b → ¬ y.Prime

/-- Forward scan from `x` with the last two primes `a < b` seen so far. -/
noncomputable def walk (f x a b : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun _ ih x a b => bif isP x then
        ((Nat.ble a 283 || Nat.blt ((x - a) * (x - b)) x) && ih (x + 1) b x)
      else ih (x + 1) a b) f x a b

theorem walk_succ (f x a b : ℕ) : walk (f + 1) x a b = (bif isP x then
    ((Nat.ble a 283 || Nat.blt ((x - a) * (x - b)) x) && walk f (x + 1) b x)
    else walk f (x + 1) a b) := rfl

theorem walk_sound : ∀ f x a b : ℕ, walk f x a b = true → x + f ≤ 10001 → Cons a b → b < x →
    (∀ y, b < y → y < x → ¬ y.Prime) →
    ∀ p q r, Cons p q → Cons q r → 283 < p → x ≤ r → r < x + f → (r - p) * (r - q) < r := by
  intro f
  induction f with
  | zero => intro x a b _ _ _ _ _ p q r _ _ _ h1 h2; omega
  | succ f ih =>
    intro x a b hw hx hab hbx hgap p q r hpq hqr hp hxr hrf
    rw [walk_succ] at hw
    -- b ≤ q: otherwise b would be a prime strictly between q and r
    have hbq : b ≤ q := by
      by_contra h
      exact hqr.2.2.2 b (by omega) (by omega) hab.2.1
    rcases Bool.eq_false_or_eq_true (isP x) with hx' | hx'
    · rw [hx', cond_true, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hw
      have hxp : x.Prime := (isP_iff x (by omega)).1 hx'
      rcases Nat.eq_or_lt_of_le hxr with rfl | hlt
      · -- r = x, so q = b and p = a
        have hqb : q = b := by
          by_contra h
          exact hgap q (by omega) hqr.2.2.1 hqr.1
        subst hqb
        have hpa : p = a := by
          rcases Nat.lt_trichotomy p a with h | h | h
          · exact absurd hab.1 (hpq.2.2.2 a h hab.2.2.1)
          · exact h
          · exact absurd hpq.1 (hab.2.2.2 p h hpq.2.2.1)
        subst hpa
        rcases hw.1 with h | h
        · omega
        · exact h
      · exact ih (x + 1) b x hw.2 (by omega) ⟨hab.2.1, hxp, hbx, hgap⟩ (by omega)
          (fun y h1 h2 => by omega) p q r hpq hqr hp (by omega) (by omega)
    · rw [hx', cond_false] at hw
      have hxn : ¬ x.Prime := fun h => by
        rw [(isP_iff x (by omega)).2 h] at hx'; exact absurd hx' (by decide)
      have hxr' : x < r := by
        rcases Nat.eq_or_lt_of_le hxr with rfl | h
        · exact absurd hqr.2.1 hxn
        · exact h
      exact ih (x + 1) a b hw (by omega) hab (by omega)
        (fun y h1 h2 => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | rfl
          · exact hgap y h1 h
          · exact hxn)
        p q r hpq hqr hp (by omega) (by omega)

theorem walk_ok : walk 9717 284 281 283 = true := by decide +kernel

theorem cons_281_283 : Cons 281 283 := by
  refine ⟨(isP_iff 281 (by norm_num)).1 (by decide +kernel),
    (isP_iff 283 (by norm_num)).1 (by decide +kernel), by norm_num, fun y h1 h2 => ?_⟩
  have : y = 282 := by omega
  subst this
  exact fun h => absurd ((isP_iff 282 (by norm_num)).2 h) (by decide +kernel)

theorem count_isP : ∀ n, n ≤ 10001 →
    Nat.count Nat.Prime n = Nat.count (fun m => isP m = true) n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [Nat.count_succ, Nat.count_succ, ih (by omega)]
    by_cases h : n.Prime
    · rw [if_pos h, if_pos ((isP_iff n (by omega)).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((isP_iff n (by omega)).1 h'))]

theorem count_284 : Nat.count Nat.Prime 284 = 61 := by
  rw [count_isP 284 (by norm_num)]
  decide +kernel

theorem cons_nth (k : ℕ) : Cons (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)) := by
  refine ⟨Nat.prime_nth_prime k, Nat.prime_nth_prime (k + 1),
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega), fun y h1 h2 hy => ?_⟩
  have := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) (k := k) h2 hy
  omega

theorem H1_proof : OMA.R_OeisA182126_conjecture3_R1_H1_R1.H1 := by
  intro k hk hr
  have hge : 284 ≤ Nat.nth Nat.Prime k :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1 (by rw [count_284]; omega)
  have h01 := cons_nth k
  have h12 : Cons (Nat.nth Nat.Prime (k + 1)) (Nat.nth Nat.Prime (k + 2)) := cons_nth (k + 1)
  have a1 := h01.2.2.1
  have a2 := h12.2.2.1
  exact walk_sound 9717 284 281 283 walk_ok (by norm_num) cons_281_283 (by norm_num)
    (fun y h1 h2 => by omega) (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1))
    (Nat.nth Nat.Prime (k + 2)) h01 h12 (by omega) (by omega) (by omega)

end OMA.A182126c3L

theorem OMA.solution : OMA.R_OeisA182126_conjecture3_R1_H1_R1.H1 := OMA.A182126c3L.H1_proof
