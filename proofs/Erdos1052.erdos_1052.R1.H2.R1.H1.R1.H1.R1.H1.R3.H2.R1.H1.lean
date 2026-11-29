import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1
import Mathlib.NumberTheory.Fermat

/-!
Credit: @hiroshinakasone
Uses the path-bound, linear-tail, and CHD divisor-witness frontier architecture
developed on Erdos 1052 by @aroth01, @yuka30240, @ryansolves, and @MatriX-.
-/

namespace Erdos1052StepH1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right _ _, h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r, hr, hd, hm⟩ := ih ha
      exact ⟨r, hr, hd.mul_left _, hm⟩

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

def isRootCand (p : ℕ) : Bool :=
  Nat.blt 257 p && (p % 3 == 2 && p % 256 == 1)

theorem root_of_128 {m : ℕ} (hm : 0 < m) (h128 : 128 ∣ m) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∣ 2 ^ m + 1 ∧ r % 3 = 2 ∧ isRootCand r = true := by
  obtain ⟨b, rfl⟩ := h128
  have ht : 2 ^ (128 * b) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod (2 ^ 128) b 3]
    norm_num
  obtain ⟨r, hr, hd, hr3⟩ := mod_three_factor _ (by omega : (2 ^ (128 * b) + 1) % 3 = 2)
  have hr2 : r ≠ 2 := by
    rintro rfl
    have he : 2 ∣ 2 ^ (128 * b) := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hd)
  have hpow : r ∣ (2 ^ b) ^ (2 ^ 7) + 1 := by
    rw [← pow_mul, Nat.mul_comm b]
    exact hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hpow
  norm_num at hk
  have hr257 : r ≠ 257 := by
    rintro rfl
    have hm257 : 2 ^ (128 * b) % 257 = 1 := by
      have e16 : 128 * b = 16 * (8 * b) := by ring
      rw [e16, pow_mul, Nat.pow_mod (2 ^ 16) (8 * b) 257]
      norm_num
    have hd0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hr2le := hr.two_le
  have hgt : 257 < r := by omega
  have hmod256 : r % 256 = 1 := by omega
  refine ⟨r, hr, hr2, by omega, hd, hr3, ?_⟩
  simp [isRootCand, Nat.blt_eq, hgt, hr3, hmod256]

-- Fast O(1) binary logarithm up to 2^64
def log2Step (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  cond (Nat.blt n (Nat.pow 2 b)) (f n) (Nat.add b (f (Nat.div n (Nat.pow 2 b))))

def log2_1 (n : ℕ) : ℕ := cond (Nat.blt n 2) 0 1
def log2_2 (n : ℕ) : ℕ := log2Step 2 log2_1 n
def log2_4 (n : ℕ) : ℕ := log2Step 4 log2_2 n
def log2_8 (n : ℕ) : ℕ := log2Step 8 log2_4 n
def log2_16 (n : ℕ) : ℕ := log2Step 16 log2_8 n
def log2Fast (n : ℕ) : ℕ := log2Step 32 log2_16 n

theorem log2_1_eq {n : ℕ} (hn : n < 2 ^ 2) : log2_1 n = n.log2 := by
  interval_cases n <;> decide

theorem log2Step_eq {b : ℕ} {f : ℕ → ℕ} (hf : ∀ m < 2 ^ b, f m = m.log2)
    {n : ℕ} (hn : n < 2 ^ (b + b)) : log2Step b f n = n.log2 := by
  unfold log2Step
  cases hlt : Nat.blt n (Nat.pow 2 b)
  · simp only [cond_false]
    have hge : 2 ^ b ≤ n := by
      by_contra h
      have ht : Nat.blt n (Nat.pow 2 b) = true := Nat.blt_eq.mpr (by simpa [Nat.pow_eq] using not_le.mp h)
      rw [ht] at hlt
      cases hlt
    have hqlt : n / 2 ^ b < 2 ^ b := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact hn
    have hqpos : 0 < n / 2 ^ b := Nat.div_pos hge (by positivity)
    change b + f (n / 2 ^ b) = n.log2
    rw [hf _ hqlt]
    symm
    rw [Nat.log2_eq_iff (by omega)]
    have h1 : 2 ^ (n / 2 ^ b).log2 ≤ n / 2 ^ b := Nat.log2_self_le (by omega)
    have h2 : n / 2 ^ b < 2 ^ ((n / 2 ^ b).log2 + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    refine ⟨?_, ?_⟩
    · rw [pow_add]
      exact (Nat.mul_le_mul_left (2 ^ b) h1).trans (Nat.mul_div_le n (2 ^ b))
    · have h3 : n < 2 ^ b * (n / 2 ^ b + 1) := by
        have := Nat.div_add_mod n (2 ^ b)
        have := Nat.mod_lt n (show 0 < 2 ^ b by positivity)
        linarith
      have h4 : 2 ^ b * (n / 2 ^ b + 1) ≤ 2 ^ b * 2 ^ ((n / 2 ^ b).log2 + 1) :=
        Nat.mul_le_mul_left _ h2
      have h5 : 2 ^ (b + (n / 2 ^ b).log2 + 1) = 2 ^ b * 2 ^ ((n / 2 ^ b).log2 + 1) := by
        rw [show b + (n / 2 ^ b).log2 + 1 = b + ((n / 2 ^ b).log2 + 1) by omega, pow_add]
      omega
  · simp only [cond_true]
    exact hf n (by simpa [Nat.pow_eq] using Nat.blt_eq.mp hlt)

theorem log2Fast_eq {n : ℕ} (hn : n < 2 ^ 64) : log2Fast n = n.log2 := by
  have h2 : ∀ m < 2 ^ 4, log2_2 m = m.log2 := fun m hm => log2Step_eq (fun _ => log2_1_eq) hm
  have h4 : ∀ m < 2 ^ 8, log2_4 m = m.log2 := fun m hm => log2Step_eq h2 hm
  have h8 : ∀ m < 2 ^ 16, log2_8 m = m.log2 := fun m hm => log2Step_eq h4 hm
  have h16 : ∀ m < 2 ^ 32, log2_16 m = m.log2 := fun m hm => log2Step_eq h8 hm
  exact log2Step_eq h16 hn

-- Section 1: Prefix checks and state
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def opens (cl : ℕ) (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && c != cl && X.all (fun x => (x + 1) % c != 0))

def opensCons (cl y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && y != cl && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 6 == 0 then 0
  else if (3 ^ 2 * S) % 3 ^ 6 == 0 then 1
  else if (3 ^ 3 * S) % 3 ^ 6 == 0 then 2
  else if (3 ^ 4 * S) % 3 ^ 6 == 0 then 3
  else if (3 ^ 5 * S) % 3 ^ 6 == 0 then 4
  else 5

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

def lowOk (cl : ℕ) (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens cl X) (succProd X) X.prod N

structure Ctx (P : Finset ℕ) (m cl : ℕ) (ur : Bool) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  hcl : ∀ p ∈ P, ¬ cl ∣ p + 1
  led : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  hroot : ur = true → ∀ T : Finset ℕ, T ⊆ P → 243 ∣ ∏ p ∈ T, (p + 1) → ∃ r ∈ T, isRootCand r = true
  hm : 64 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {cl : ℕ} {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61) (hcl : c ≠ cl)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens cl X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h61, hcl⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (cl y : ℕ) (X : List ℕ) : opens cl (y :: X) = opensCons cl y X (opens cl X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (c != 61 && c != cl) && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && ((c != 61 && c != cl) && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 6 ∣ 3 ^ a * s) : 3 ^ 6 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

def reserveOk (ur : Bool) (X : List ℕ) (S : ℕ) : Bool :=
  ur && (S % 243 == 0 && !(X.any isRootCand))

theorem reserve_kill {m cl : ℕ} {ur : Bool} {P : Finset ℕ} (C : Ctx P m cl ur) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk ur X (succProd X) = true) : False := by
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨hur, hs243, hno⟩ := hc
  have hsub : X.toFinset ⊆ P := fun x hx => h.1 x (List.mem_toFinset.mp hx)
  have hdvd : 243 ∣ ∏ p ∈ X.toFinset, (p + 1) := by
    rw [succProd_eq h.2.1]
    exact Nat.dvd_of_mod_eq_zero hs243
  obtain ⟨r, hr, hrc⟩ := C.hroot hur X.toFinset hsub hdvd
  have han : X.any isRootCand = true := List.any_eq_true.mpr ⟨r, List.mem_toFinset.mp hr, hrc⟩
  rw [han] at hno
  cases hno

theorem up_kill {m cl : ℕ} {ur : Bool} {P : Finset ℕ} (C : Ctx P m cl ur) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m cl : ℕ} {ur : Bool} {P : Finset ℕ} (C : Ctx P m cl ur) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m cl : ℕ} {ur : Bool} {P : Finset ℕ} (C : Ctx P m cl ur) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk cl X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens cl X).length + ledgerLeft X + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens cl X).length + ledgerLeft X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le; omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens cl X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1)) (fun e => C.hcl q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens cl X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens cl X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 6 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega : 6 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens cl X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

private theorem linearTail (a k : ℕ) (hk : 2 * k ≤ a) :
    (a + 4) ^ k * (a - 2 * k) ≤ (a + 2) ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have hs : (a + 4) * (a - 2 * (k + 1)) ≤ (a + 2) * (a - 2 * k) := by
      obtain ⟨b, hb⟩ : ∃ b, a = b + 2 * (k + 1) := ⟨a - 2 * (k + 1), by omega⟩
      rw [hb]
      have h1 : b + 2 * (k + 1) - 2 * (k + 1) = b := by omega
      have h2 : b + 2 * (k + 1) - 2 * k = b + 2 := by omega
      rw [h1, h2]
      nlinarith
    calc
      _ = (a + 4) ^ k * ((a + 4) * (a - 2 * (k + 1))) := by rw [pow_succ]; ac_rfl
      _ ≤ (a + 4) ^ k * ((a + 2) * (a - 2 * k)) := Nat.mul_le_mul_left _ hs
      _ = ((a + 4) ^ k * (a - 2 * k)) * (a + 2) := by ac_rfl
      _ ≤ ((a + 2) ^ k * a) * (a + 2) := Nat.mul_le_mul_right _ h
      _ = _ := by rw [pow_succ]; ac_rfl

def targetMass (pi : ℕ) := 8965117619822842085376 * pi
def prefixMass (s : ℕ) := 4501005553985130594548 * s

def upperT (count remaining pm tm : ℕ) : ℕ :=
  let v := (2 * (count + remaining) + 4) * tm / (tm - pm)
  cond (Nat.blt v 5) 5 v

def upper (count remaining s pi : ℕ) : ℕ :=
  upperT count remaining (prefixMass s) (targetMass pi)

theorem upper_eq (count remaining s pi : ℕ) :
    upper count remaining s pi =
      max 5 ((2 * (count + remaining) + 4) * targetMass pi / (targetMass pi - prefixMass s)) := by
  unfold upper upperT
  dsimp only
  cases h : Nat.blt ((2 * (count + remaining) + 4) * targetMass pi / (targetMass pi - prefixMass s)) 5
  · simp only [cond_false]
    have hge : 5 ≤ (2 * (count + remaining) + 4) * targetMass pi / (targetMass pi - prefixMass s) := by
      by_contra hlt
      have ht := Nat.blt_eq.mpr (not_le.mp hlt)
      rw [ht] at h; cases h
    omega
  · simp only [cond_true]
    have hlt := Nat.blt_eq.mp h
    omega

theorem upper_closes {s pi : ℕ} (O : List ℕ) (h : prefixMass s < targetMass pi) :
    lowOkA O s pi (upper O.length (ledgerLeftA s) s pi) = true := by
  rw [upper_eq]
  let e := O.length + ledgerLeftA s
  let t := targetMass pi
  let z := prefixMass s
  let d := t - z
  let k := 2 * e + 4
  let N := max 5 (k * t / d)
  have hd : 0 < d := by dsimp [d, t, z]; omega
  have ht : t = d + z := by dsimp [d, t, z]; omega
  have hN : k * t < (N + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_of_le (le_max_right 5 _))
  have hkN : k ≤ N := by
    apply le_trans _ (le_max_right 5 _)
    apply (Nat.le_div_iff_mul_le hd).mpr
    exact Nat.mul_le_mul_left _ (by omega)
  have hN5 : 5 ≤ N := le_max_left _ _
  have heN : 2 * e ≤ N - 3 := by dsimp [k] at hkN; omega
  have hpow := linearTail (N - 3) e heN
  have hp4 : N - 3 + 4 = N + 1 := by omega
  have hp2 : N - 3 + 2 = N - 1 := by omega
  have hps : N - 3 - 2 * e = N + 1 - k := by dsimp [k]; omega
  rw [hp4, hp2, hps] at hpow
  have hlt : z * (N + 1) < t * (N + 1 - k) := by
    have hsplit : N + 1 = (N + 1 - k) + k := by omega
    have hd' : k * t + z * (N + 1) < t * (N + 1) := by
      calc
        _ < (N + 1) * d + z * (N + 1) := Nat.add_lt_add_right hN _
        _ = _ := by rw [ht]; ring
    have hex : t * (N + 1) = t * (N + 1 - k) + k * t := by
      calc
        _ = t * ((N + 1 - k) + k) := congrArg (t * ·) hsplit
        _ = _ := by ring
    omega
  change lowOkA O s pi N = true
  simp only [lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  refine ⟨hN5, ?_⟩
  change (2 ^ 64 + 1) * 244 * s * (N + 1) ^ (e + 1) < 2 * 2 ^ 64 * 243 * pi * (N - 1) ^ e * (N - 3)
  calc
    _ = (N + 1) ^ e * (z * (N + 1)) := by dsimp [z, prefixMass]; rw [pow_succ]; ring
    _ < (N + 1) ^ e * (t * (N + 1 - k)) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    _ = t * ((N + 1) ^ e * (N + 1 - k)) := by ac_rfl
    _ ≤ t * ((N - 1) ^ e * (N - 3)) := Nat.mul_le_mul_left t hpow
    _ = _ := by dsimp [t, targetMass]; ring

theorem factorShape {m cl p U : ℕ} {ur : Bool} {P : Finset ℕ} {X Y : List ℕ} (C : Ctx P m cl ur)
    (h : St P X Y p) (hp : p ∈ P) (hpX : p ∉ X) (hpU : p < U) :
    ∃ i j d : ℕ, 1 ≤ i ∧ j < 6 ∧ d ∈ subProdsLe (U / (2 * 3 ^ j)) (opens cl X) ∧
      0 < 3 ^ j * d ∧ p + 1 = 2 ^ i * (3 ^ j * d) ∧ (3 ^ j * succProd X) % 729 ≠ 0 := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens cl X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by have := hpp.two_le; omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) (fun e => C.hcl p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens cl X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 6 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 6 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hmem : d ∈ subProdsLe (U / (2 * 3 ^ j)) (opens cl X) :=
    mem_subProdsLe _ _ (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1)
      d hdD (by
        have h2 : 2 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
          Nat.mul_le_mul_right _ (show 2 ^ 1 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) hi1)
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        calc d * (2 * 3 ^ j) = 2 * (3 ^ j * d) := by ring
             _ ≤ _ := h2
             _ ≤ U := by omega)
  have hled : ¬ 3 ^ 6 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  exact ⟨i, j, d, hi1, hjL, hmem, hw0, hpw, fun hzero => hled (Nat.dvd_of_mod_eq_zero hzero)⟩

theorem spent {m cl p j d i : ℕ} {ur : Bool} {P : Finset ℕ} {X Y : List ℕ} (C : Ctx P m cl ur)
    (hs : St P X Y p) (hp : p ∈ P) (hpx : p ∉ X)
    (hshape : p + 1 = 2 ^ i * (3 ^ j * d)) (hi : 1 ≤ i)
    (hur : ur = true) (full : (3 ^ j * succProd X) % 243 = 0)
    (old : X.any isRootCand = false) :
    i = 1 ∧ isRootCand p = true := by
  have h1 : 243 ∣ 3 ^ j * succProd X := Nat.dvd_of_mod_eq_zero full
  have hd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hshape]; ring⟩
  have h2 := h1.trans (Nat.mul_dvd_mul_right hd (succProd X))
  have hnext := incl hs hp hpx
  cases hrc : isRootCand p
  · exfalso
    apply reserve_kill C hnext
    simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_cons, hrc, old, Bool.or_self]
    refine ⟨hur, ?_, trivial⟩
    simpa only [succProd, List.map_cons, List.prod_cons] using Nat.mod_eq_zero_of_dvd h2
  · refine ⟨?_, rfl⟩
    have hm256 : p % 256 = 1 := by
      simp only [isRootCand, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hrc
      exact hrc.2.2
    by_contra hh
    have h4 : 4 ∣ p + 1 := by
      rw [hshape]
      exact ((pow_dvd_pow 2 (show 2 ≤ i by omega)) : 4 ∣ 2 ^ i).mul_right _
    omega

-- Packed CHD perfect hash sieve tables and divisor witnesses
private def sieveSaltGroup0 (k : Nat) : Nat :=
  (cond (Nat.blt k 8) (cond (Nat.blt k 4) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 0x81302000906032103000402090100 0x7000e1a0b0306020e0101060212) (cond (Nat.blt k 3) 0x40302000004030c0302290528150c0d 0x3070001002201000909030108000001)) (cond (Nat.blt k 6) (cond (Nat.blt k 5) 0xe0c002400052402000d070505100302 0x301070102081e113e16040003100603) (cond (Nat.blt k 7) 0x309000008000500100206010418030e 0x711010e032300060113061a0b0a020b))) (cond (Nat.blt k 12) (cond (Nat.blt k 10) (cond (Nat.blt k 9) 0x10702040006010d1205080a1304 0x60309080a0a070f0000092d0c220607) (cond (Nat.blt k 11) 0x2500100e080c01241201000609020012 0x4050e0b03131700011a170006070400)) (cond (Nat.blt k 14) (cond (Nat.blt k 13) 0x302090b0a1d000004040b02041409 0x2000018000c000e00150d06040b030b) (cond (Nat.blt k 15) 0xc00020908050604001e00040404060c 0xe000208000002070600121a02000003))))

private def sieveSaltGroup1 (k : Nat) : Nat :=
  (cond (Nat.blt k 24) (cond (Nat.blt k 20) (cond (Nat.blt k 18) (cond (Nat.blt k 17) 0x70b040f13040701040300103e0e1108 0x3a161703010007040400171823010000) (cond (Nat.blt k 19) 0x71f0e0c00051b020804000110161800 0x105030805020e060611030a0200080c)) (cond (Nat.blt k 22) (cond (Nat.blt k 21) 0x391206000f020a020300060a0c000900 0x17070602110c1f0f09090a0002130204) (cond (Nat.blt k 23) 0x10a0510020003020514000e0508 0x5140107030606002400121a00110400))) (cond (Nat.blt k 28) (cond (Nat.blt k 26) (cond (Nat.blt k 25) 0xc0c000d050801010c06000201020003 0x4f00202109120f060c000b0200080f05) (cond (Nat.blt k 27) 0x40007022d0202000f08180d110c0b00 0x40e070216000013150601050301010d)) (cond (Nat.blt k 30) (cond (Nat.blt k 29) 0x4c021014000218040307062016060b01 0x3030934000b100300010b002913110a) (cond (Nat.blt k 31) 0x4030306071f1d020c000000070604 0x301000500000e0c0400181300000087))))

private def sieveSaltGroup2 (k : Nat) : Nat :=
  (cond (Nat.blt k 40) (cond (Nat.blt k 36) (cond (Nat.blt k 34) (cond (Nat.blt k 33) 0x213002406000b18021f050b040b5204 0xd00062a26154803000910030901120b) (cond (Nat.blt k 35) 0x100609000400004000000e1a04111209 0x2602110103060002040012000f0b02)) (cond (Nat.blt k 38) (cond (Nat.blt k 37) 0x60b0300220a2919001d050000030500 0x41f0712000006350104050308080002) (cond (Nat.blt k 39) 0xe0217001e050208081a1d0e0403150a 0x2200182d0e0200032a000e0203090210))) (cond (Nat.blt k 44) (cond (Nat.blt k 42) (cond (Nat.blt k 41) 0x304280c0f01060a062b0009090009 0x5050e07000702090b02100203050300) (cond (Nat.blt k 43) 0x11020e00140100040d2e001d040000 0x3000000c021a111c04020e0514130003)) (cond (Nat.blt k 46) (cond (Nat.blt k 45) 0x20b02050c000400312d0e0b24060907 0x1120406190213081d00001e022f0312) (cond (Nat.blt k 47) 0x30024120a00040e1202071617060428 0x7090803050000030916211c02000805))))

private def sieveSaltGroup3 (k : Nat) : Nat :=
  (cond (Nat.blt k 56) (cond (Nat.blt k 52) (cond (Nat.blt k 50) (cond (Nat.blt k 49) 0x70303210b04030314010411170c0927 0x700180c1807160413020400040d0713) (cond (Nat.blt k 51) 0x2603000f1300121a061d000305000600 0x230b0907020300010613450900330104)) (cond (Nat.blt k 54) (cond (Nat.blt k 53) 0x2a0f0e040c0b050503030d1801090300 0xf091e0b091a03250820150a034a0000) (cond (Nat.blt k 55) 0x501032a0a03040502111615140400 0x21105083607050000050000001b080c))) (cond (Nat.blt k 60) (cond (Nat.blt k 58) (cond (Nat.blt k 57) 0x24472f0e03170c000e033c05000300 0x4048202160c2e000102891d030a0709) (cond (Nat.blt k 59) 0x1180b02000506050c14000102002c05 0x206070407070e0e05460100090005)) (cond (Nat.blt k 62) (cond (Nat.blt k 61) 0x10a1a03081211000a0600130306043b 0x71521130b220c073a05090700011f0b) (cond (Nat.blt k 63) 0x1b7c02033f0a31040c42020502300104 0x2f09021e000d3c240700130a05060409))))

private def sieveSaltGroup4 (k : Nat) : Nat :=
  (cond (Nat.blt k 72) (cond (Nat.blt k 68) (cond (Nat.blt k 66) (cond (Nat.blt k 65) 0xc2f33020d0c064300041003030c050c 0x201121a190203450505150012000104) (cond (Nat.blt k 67) 0x61b000012000400012c00384c1d20 0x30400230c1f7702000c2900140a4540)) (cond (Nat.blt k 70) (cond (Nat.blt k 69) 0x9102a0003620e2f060526080002070e 0x6084605002f3100042500005c04020b) (cond (Nat.blt k 71) 0x13030f0002020d100132087f2e058209 0x131a1b04000002316d1523060018))) (cond (Nat.blt k 76) (cond (Nat.blt k 74) (cond (Nat.blt k 73) 0x14080700031c0e1f1c310f206227040a 0x2216091108250d0f0803c40c7d24) (cond (Nat.blt k 75) 0x320d0b0a021b0c01550127230805010c 0xb6050200011c39360509431213630d0f)) (cond (Nat.blt k 78) (cond (Nat.blt k 77) 0xb264902060400200f4a1410060b3005 0x213e00023047000c7539894702843309) (cond (Nat.blt k 79) 0x71406005619ae16030b0c0004060902 0x24140e4a02000808086a2740162806))))

private def sieveSalt (i : Nat) : Nat :=
  let k := i / 16
  ((cond (Nat.blt k 80) (cond (Nat.blt k 32) (cond (Nat.blt k 16) (sieveSaltGroup0 k) (sieveSaltGroup1 k)) (cond (Nat.blt k 48) (sieveSaltGroup2 k) (cond (Nat.blt k 64) (sieveSaltGroup3 k) (sieveSaltGroup4 k)))) 0) / (2 ^ (8 * (i % 16)))) % 256

private def rowKeyGroup0 (k : Nat) : Nat :=
  (cond (Nat.blt k 8) (cond (Nat.blt k 4) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 0x1200012dae8cbc000002d9c0f80000003c1e70000000000160002ddd8590400024a0694480000445ed0700000000d20200000661b2bc0000000000180000011d67f000d3144ded20000000000040000000347780000cc5a6b5 0x2e38e20000cfdfe6040000000000b800022232ffb0000000000000000407cef3c0000009a2ff800000002311000006d7a42e000000cedadc00000204fff800000000013000000000022000044cffa4400d28238f4880000202a7f7) (cond (Nat.blt k 3) 0x22673fffe01133b18165c0000000001080000000002900000000005600000000009c00002f9e771800000000007000001ea8c2e002dde8e21fc00000c54912800001ab8647000001d5ef6e00000000d2040000113474080000000000d 0x36411dfee000000000000000013bbc4e800002fdffdf0000000000660000000000e40000020aefa800018db32e90000007fffbe001d5efff31c0000000000000000009bf7100000000005e0011adefc97c0000003b14e80000001069f)) (cond (Nat.blt k 6) (cond (Nat.blt k 5) 0x555d862000000000094000000000268000000000450000009e159e00000693ef5c000016d1f0080000000004300000000008e000000407dfc002afe9d3ff8002299f53df00001e94da020000000000fc0000f10744e802afea2a02b 0x46cfea000000008d7400007ff802e800000130e910000012fffda00000000475c00000b141c4800000003475000005dffee600000000014c000000ec5028000008008410000001458aa00000000000000022673fff80006ef99f3b) (cond (Nat.blt k 7) 0x11ba43e0000cbdd7e240000000002480019c807f810000000000ca0000005c90e40000044485b80000000000000000006d1ba0000286296dc00000067cd780009f62a1f3000001fff7ce00000000000000000006936800000000000 0xb829fe0000000000000000687fa2f8001a84a51bb000004adeef600000171e2c4000165473ff8000000000770000000000ce0001bbf2043c0000101fffd8000000000000000000000e20000000001bc000000888ca8000518a6f7f))) (cond (Nat.blt k 12) (cond (Nat.blt k 10) (cond (Nat.blt k 9) 0x11e000000000234000391d18948000fff7e00100000000010600066307fffc0000000004480000002652b00000003d5460000000001fc0000028000b8005b9ff43050000004f8e7a000002df7ffc0000001318b800000000000 0x1d8a26c000001bafce8000000f6637000006efff22000063339e2c0001dc56b3f80000000350b00000000012e000001647c7c000000780228000000000810000002c4fae00127aee25fc0000011bb8180000364104b) (cond (Nat.blt k 11) 0x261bf109f200000dd67544000000000000000000000a300000000475a0000017b03b400001d5ef7b800007711fff00016ee9213200000cfff94c000005fffce800002ffc801000407fdebde00000000000000000000050800000000000 0x3507b7e0000000002ec00109e6033f8000018aa45b0000001d897600001a46292c0000006f6f88002fdfc81010000000000000000006a618c00049d47bfc8000114cfdff0000008a654e00101f3da61c000097bb09180001bd96df5)) (cond (Nat.blt k 14) (cond (Nat.blt k 13) 0x46cfe9e000661b2680c00002964f4b80000375e297000000008d9e00000001613c000000011df800000007b1f000001345fee0005ff7e8294000000957ff8016eff420c700000000017e000005b47c040000016547d8235b2192161 0x256962e0000000000000000000006e80127fffffdb0000000001b60017fe9ef7fc0004a668bff800000016fff0001a287683e00019fffca5c000000000000000000000d103fffdfefffe0000370e54a4000000d206880000bbf72ff) (cond (Nat.blt k 15) 0xbe7f9dc5020000034a0ca400000a61a8080000000125b001bbf17971e00000005c14c000873ba42f800000f4a6ad0000000001c6000254430b8c000bf47fffe800000012a2d00003be0e6ce00101f58f50c0000000006f80000057fd3f 0x1fa0000014734b40000000007b80000026d9b500000000000000000331801c00016a8a0e780003abded9f000001b7850a0000007aa6c4000001af561800000012a4f00002577f9fe00000000d2d4000009a0a07800000000000))))

private def rowKeyGroup1 (k : Nat) : Nat :=
  (cond (Nat.blt k 24) (cond (Nat.blt k 20) (cond (Nat.blt k 18) (cond (Nat.blt k 17) 0xf68887be00000004a71c000006ae71080000000bff500000000020e0005befd207c0000000eb65800000f73469007ffbc000860000009f64fc00000026525800000000000000ed3dd3846000000000000000062a872a8000000069f1 0x252f632c0005fa3ffff80000000011b00000064dcae00000016b66400002afbfc180000000359b000000b7fa1200000000043c0000000000000003ffbf081000000022ee60000000004040000caa76c6800001d5e6df) (cond (Nat.blt k 19) 0x9a7fc7fe000000004a9400322fe606280000067fff300000000025600000197cdf40000377ff598000249fe071016efffffd2200003108fdfc0002f9dc471800000dd7c1100000093f8ba0000093bdd94000001d8a40800000000119 0xb77a32cc0000000009b80018859ffff00000633586a0000000000000000000b5d18000000001350000091f7702000002bfff7c000000c8bfa800006de12f3000000008de20000033c9b74000033e5fd780000033149b)) (cond (Nat.blt k 22) (cond (Nat.blt k 21) 0x2860000089a3fa40000000000000000cf93595000000000000000000004a8c00003ffc02e80000095214d00000004ca460000486dfffc00000dd7d72800000002437000005cf9182000005dfff44000000000818000000012af 0x801dbe000000cf9b5400055ffd4ea8000348c4f7b0000067c89fe00000000000000000012a3d800005951afd00000000000000000000000000000202a6a80000065f3a7003ffdfbfffe00004f904ffc0003f7ff7d0800000000000) (cond (Nat.blt k 23) 0x2de000000004ba4000033403fa80000855837d00005506f86e0000004b7da40000097ffe385b065510a3f000018d755da0000076044c40000000000000000021a399008a67deb302177ffdfffedc000045dfffe80000002545f 0x20afffffe0000000005f4000476203bf80026d3cbb99001ffe6f80c6000016eec8840000000000000001fffeff700000004a8a6000000011dd4000088bd33e800198c7ff810000001a3fe6000000377e440000009c58b8000000b8eef))) (cond (Nat.blt k 28) (cond (Nat.blt k 26) (cond (Nat.blt k 25) 0x48fe00000aaa2aac0008eea42bf80000000000000000009f61a00002aa80004001ffe7a0048000000058f50000000002ea00000004aa640000000000000000000017f00350af60b1200005b9ffffc0000037976d800000206e9f 0x3224c60005fffedffc0080fbf700080000000131b0000000000000005c14021fc000000136ce800000072f81000000000000000000000000000958c21bc80000633362500000000030e000000011df4000000348088000000dd957) (cond (Nat.blt k 27) 0x1e00c520000055fff540000009901a8000000000000000000de962000001bad6d40000011935580124ff0c21f000005ddbffe0000f0044f5400000090d808000001299a300000000032e00000000000000017cf3f44800019c80781 0x24b49a52000000004b7c000004d1c6280000008665300000fff4002000002a837c40000000125a800003bd4b250000082b9dee0000000006d400000b7ffdd8000000001ad00019fb2db0600019fbfb20c000044465ff800034c360ff)) (cond (Nat.blt k 30) (cond (Nat.blt k 29) 0x11bae00000ef839cc000217bfbd08000007ff80300000000038a0055ffefdf5400000377e3180000000134900001a9e12be00000004aad405dfff7fffb800092d3322f00003710ed7e0000031bb0fc00000a1c3ac80000000592d 0x5fbb82d0200003b14096c0094e3ffe918000051897c10000ee2b5bfe000000cbe08400000067fcb80000000000000002fbe7016000000004d3c000000555008000723b265700000000000002fddc150024000000000dd8000006eb573) (cond (Nat.blt k 31) 0x5c7527554fdefffdfc0000000571d80000002dfe9000000b8e6660000206e9ffc0000008888c80002afe9d370000000003c200000407f7dc000001ab864800000003667000407fff7fe000024e971fc0019f24a9ce8000009f6295 0x1e570e0000017e0fdc000013d85b48000000000000000000000000031baed279c0000002afea800002547ba7000001d6c50a000000057fd4004fad98ae180010e1fffff000003359a0200000000d9b40000033e5fd800004a9369b))))

private def rowKeyGroup2 (k : Nat) : Nat :=
  (cond (Nat.blt k 40) (cond (Nat.blt k 36) (cond (Nat.blt k 34) (cond (Nat.blt k 33) 0x1917ffff6e00000005c1bc0000000000000006374311700000025bdee00000000081400000680c0480000016c1a1000001fbff0200000000000000001068fff8000000036770002ca8e7fce000016fff4240444418330080000000594f 0xb8eb9ac20000373629f4000010e178e80000002778700019fff296e000000899a440000894ac8f8000016c219f000035732486000125acf1fc0000000d3168000032046a300000000000000000013ff6c0000000010580000001b775) (cond (Nat.blt k 35) 0x89288600000000000000002cd4f5c8000011538cd0000000000000000000000000003abdedbf8000123f7fff00000000044607fffae00084000048fdb12800000009f2100000000043a000000004d140000000241280001347ffdf 0x45e00000171ddcc0016fff479880000000023b0000002266be0001003b7bf4000000407ff800006eb9619000000004a720157ef53b204000055ffd3a80000002acb3000000000466000000000000006de2d610b800000000000)) (cond (Nat.blt k 38) (cond (Nat.blt k 37) 0x9f1b71f0200010e10fdcc0174903a24e8000097f8dff00006a13affe0000000000000000004faa68000001b3ac100000000000000001554007c00017cb38b380000095224900022659d6d200017cff3b8c0000007b3908000006cd519 0x1ab9c41e000000004f3400000000000000000b8ed91000000000000000093f6c36c0000037b7ac8000000000000000007d2b9a000000000000000001baf15800000001373002afffffffe00091f927b6400009a77fff800000000000) (cond (Nat.blt k 39) 0x36468e00cbe999c42c000000000000000171d31210000000004d20000cb5fefdc00002254215800000caa76d0000000004c600000000951c0000157e540800004d3ff990000000004be00000000956c000025ffec6800042f7ffff 0x1a97ed3fe00000162fd340000315241280000001da37000044d1ffd20000000769b40000337ff988000000d9dbf0000057fd3a60011346888042afe9270ac0800013eba6f100049669930a000000000000000000012b687fffe7fffff))) (cond (Nat.blt k 44) (cond (Nat.blt k 42) (cond (Nat.blt k 41) 0x454e3200000000dc4400017cfffff800017b039ff0000b8ebc5be000034f37294000000ec49f80000019c807000000336ffe0007ff9f000c00091f73961801a849a2c290000000004ea0000000ce4045ffbffff40080000fffb7fd 0x1bbe67d400000025184800b7dfa0d4900000004a71a002dffffffa40000007efc08000003650170000ffffcffe0003b4e5ffcc002537d2baa800001ffe00b000018dbf3920000127ae1bc000011dd485800000000000) (cond (Nat.blt k 43) 0x90da0000007800240001251c0c38000000000000000c4239dee000000000000000171db168800004a917ff00000000000000000f66ed04000017cff4180000000000000000000000000000d26cf7c00000cad3d08001a4041c41 0x49fff2200000006e0240004ac610de8000006986ef0000000b7f76000001d5ef7c0001129995c8000000000000000007715ae00000028c67c01ffe7be03180000000000000125a4c0352000ddf8bcb9c0000477cfff800000cf9255)) (cond (Nat.blt k 46) (cond (Nat.blt k 45) 0x44cc598be000000b2a36c0005fffce4e80000000000000000409ffee00000000000000009a7fe97800000000000007ffbc000fe01bbe310617c0000496bfff80000c6ee6b100000aab5abe00000095209c0000000000000012b4ac303 0xd26cbea0003da312cd40000222326e8000000025bd000000ee2fb6000000b2a39c0002ffe6eff800000000000000001f930360004f616d00400043157ad88000370e450100000044464e00000493fc3c000000000000000000337ff) (cond (Nat.blt k 47) 0x22547600000bbba21c07ffbf7fffb80000001b8850000b773662e00001653b9f4000873f7bff81909510345f0000000daf6e0000a1c3aa840000000017080000771223b000000000000000e56417aec0000000016e80000000375b 0xbff5effe00000000000000000000000000003b8823b000197d1fefe0000500407240000000017c800129923633000029651bb200000021afc40000008dde08000000002db000000ddf4fe000000000bbc0000403d2ef800000000000))))

private def rowKeyGroup3 (k : Nat) : Nat :=
  (cond (Nat.blt k 56) (cond (Nat.blt k 52) (cond (Nat.blt k 50) (cond (Nat.blt k 49) 0x16535e00000b7fa2ec000375afd9d80000000377f0003f7fdf22200000028c574000dd744558800000034c430000439da302000003ffff7c0002dffe8f4800000008ef10002edc4fd220000033187fc000000129f98000000002f7 0x12dcb20000092e5b240000024ff2b80001653bfbf017cff7ffffe000017ef3a84000004775218000114cfa9f00000d93d276000001299f4c004533f7fbf800001aec8f7000000cade8e1ffeefe0228c00000aa08ec80000001b875) (cond (Nat.blt k 51) 0x269ffcc780000148b073000000d4bf6a00000591ef140000d27aa6c800000000323000001ffe016000096d746bc00033e697308000000774eb0000000000001d88e7c560a400000001311800006fcc2d1 0x873bc6018dad3ff7fc0000000019b800000007d830000006c12a600000000def400024b59eff8001dc47c4770127fffffdae0000226690fc00001a5e0b48002296c4db500000001647a000000000cc4000000e91ed800000403cfd)) (cond (Nat.blt k 54) (cond (Nat.blt k 53) 0x7b194600002252dd3c000899f7f4280001e936d6f00009a7fb0560000322e61f40024e91846c8000000026350000000000000000375ada7c00000006a4d800000037e8b000000cf9b320000003d8f7c0000003507b800008dd59f5 0x93e1992000000000000000000b8e848000009bf7d30000310b3ffe000000016b7c0008ec4077e8002ddffffff002ddefffffe000000000d4c000003ffefd8002dce8d3470000003ffefe0006889da1cc00222329fff80005d2136df) (cond (Nat.blt k 55) 0x1122808bfe00000cf92574000000024a48000000003670000011331aa00000011ba440004003383c8000044a66670000000000000000174fe834000000024b48000888cbff90000006fcf260000002afdfc00012fff62a800000256963 0x5c741ea0000b136545c0000000000000009b97ff970000023a29d2000023ba90bc000001a074880003b1409db0000000006ee00000014005c000000000000000000014ab0000000006e6000001251f6400004ef15388000062a0817))) (cond (Nat.blt k 60) (cond (Nat.blt k 58) (cond (Nat.blt k 57) 0x95226e000023acfdfc00c6ebb49b380000009a799000000000000000000046d140000004a8088000000109e700000beffe820000002c8e44000101b6f20800000000381000125a36d2e000000000df4000045d53ea800001057fff 0x269fdfe00001777ffb40000093ffed800000012aff5bbfffff483e000124fda97c0000633588c80000000000000000134884a0000000c552400003b12265800000022233000000004d1e000002fd07fc00000000000000002549515) (cond (Nat.blt k 59) 0x10100ae0000000000000000098c19080000055596700066fcc18fe00000021a504000025452ff80000006e1d5000000016536000004f92bd400337fe63ff800114c31bdf0000001736aa0000000310b40000006ebb880000004a915 0x37106d600000000000000005fbcde18000101f27a700000000000000000003dc5400010bf4da080000096709f0000062a1d9600000085fedc00000213cc080000a18a4dd0000000237860004d3df6584000000000000000000256af)) (cond (Nat.blt k 62) (cond (Nat.blt k 61) 0x11dfe00000000dfa400003c0043c8000000026cb000017fffc7e00143149b9d400001a83c2e800000009f67000004a907b600000001f89400000000000000000a40ba3000033fd8fe60000005f7d0400c6cd4df038001a857caf5 0xd1dfe0123f769741c00032f2ecff800000123f250b610c887d320000001e5ee40000000134f800006efc60b0054aece7bae00000198c1fc0000203ea6a800000013ead00331766a91a00005f3fee240000000000000000004973f) (cond (Nat.blt k 63) 0x9ec02fa00000171ddf40000003154880000001736b00001bbe330600045dfdbf8400000003669800000cd66810ac031e3cb520000004771ac000000f4773800080f896750000006caf2e0004d3b3220400000006ae980000009a7fd 0x130e90fe000000000f740000123ffdb800000012d2100000000076a000127aee25c01fbf0003ff80000001738d000006e21ffe0016fff41824000067cddfa8000cd66807f0000027789fa000012751a44000002dddd98000001fff55))))

private def rowKeyGroup4 (k : Nat) : Nat :=
  (cond (Nat.blt k 72) (cond (Nat.blt k 68) (cond (Nat.blt k 66) (cond (Nat.blt k 65) 0x812000000951ebc0000375fe8b8000000681cb0001d5e1507a00000000000000000015fef800006ded22900000000080e00000000000000045ddca72802afbfc0281000000000000023be7ffbdfc00645fcc0bf80000000157f 0x2f9dc4720000d0c50d54000001251f68001a50651ff00000407cffe00000bff4f7c00040dd3fc08000bfff9cff0005f3fcee2e000002299f5400000065aff80000000a18900000fdf800200000000555400b1388787d800091ffb46f) (cond (Nat.blt k 67) 0x1b2bc0000633580880000377ccfb000004a9087e0000004772bc0000171d5ee80092cf99f23000000a18d5a000152c993bc00004b8703f800ddf19430300004375f11200035741e8f400000062154805bbd1965ff 0x1268f5be00003d5183c40000000000000000004a8130002298e906600017eed0c0c000000213cf800000129a15000002367ffe00000007fde40000486cfff80000000041b0000000000000002d99ecaf40000000369b8000008951d7)) (cond (Nat.blt k 70) (cond (Nat.blt k 69) 0x1885bffe00006eb9780c000062a819f80177fffffd10002ddd7fd4600000009a0e4000013d87b8800001372fff000049d47bfe00004a8a5ffc0000000000000000780227b000123f24f6e0000000010fc0b77ffffe90800645cc3e75 0x12751ee0000002f9ffc000c5523fea8000024b4da500000003dcee000009f619fc00004d3fffe80000000044f000002546ffa00000000000000036e9e6cb80003abdedbd0001274b3442000009b1817c000899d6c51802e48440241) (cond (Nat.blt k 71) 0x94d20000031bc68c00000636ce480001a6289eb00000000088a0000000000000000006d7cf80000001954f00000000000000000004ad740000000000000000645fcdd000000c6ccfe0000001baf8400017dff3b080005ff8e821 0x1b35462000017fe82040044cfffffe80000000046d00000009de1a000080a3ae040002df7f761800048fff6df00000000089a000152cba6d40000003c1ef80000012061d00029160d50200002253319c0000000d42b80002bffffff))) (cond (Nat.blt k 76) (cond (Nat.blt k 74) (cond (Nat.blt k 73) 0x69189e3ea00000001b5fc0019ff2d8ff80000037029d0005ffcf6ffe00000d113b44019bf28644080000024fde9002e39d0e23e000000698a2c0000001bbed8000000222e3000000004f0a0000bff7a004001da6cb58080002d8341ff 0x5bbbb2d220000375f4ecc0000d5ce20e8000001e94db0000066fbb960000001a9864000000000000000c41dadd700016c165ef2000000cc60040000cbe2a0b8000016fbffd000000027d8200002642dfdc00000000231800000005c15) (cond (Nat.blt k 75) 0x4e7a660000000000000001ffef00080000bf41fff00000000000000000012e8fc00000113474800000028c270001fbe82f02001299272a04000000000000000000268ff0000000008ba0000000000000002df7e903800015576c7f 0x97a00008077bfc40000197ce9e80003d26dadd00000762813e000000000000000017cffff80000349fc4500004054d4fe00000010bfdc0000000f663800001bbffdb0000000000000000000954ec00000aa0baa800000000439)) (cond (Nat.blt k 78) (cond (Nat.blt k 77) 0x8bbba2000007ff5f0400090dbffc0800003da0ca100000000dafa00001bbf1af40000005ec0e80000006fcf900000012e8a20000000058f400000000000000113374ac3000006333626000000000000001baff455880001268f5ff 0x3ffefa000127ed98dc00002fcfc22800000013e8500000055071e0000171e7c8c0000000026c8000000049f1000005db8442000000000000000000a3152800000062a670002bffe9f3a00000486de0400000000000000000000000) (cond (Nat.blt k 79) 0xfff7800200006d7a42dc00006efffff80000000000000000aaa00020002afdfaa04005dfb97fff8003f7d05fff0000ee70169200000dd6176c0004474b3a28000009f544900024fe43ffe000000000000000001554008000000d7ad3 0x1d5e3200000001b7f40000377ff7e800036411dff00000003dcd20000000000000000000027c800027b00b69001bbe67ce760000ba42adbc0000006bb2680026913f6970000000c812600009f59344c00001d5e150800000000000))))

private def rowKeyGroup5 (k : Nat) : Nat :=
  (cond (Nat.blt k 88) (cond (Nat.blt k 84) (cond (Nat.blt k 82) (cond (Nat.blt k 81) 0x23b101e00001dff21ec00000002574800005bbd21f0000aaa28016003318fff01c0000e91ea1b8000000000000000012580d20000005c757c000000ec4d280077122380300000036bd2600000bfffe74000127f34ea800000004ab9 0x8d6f6bf120000004dcbcc0000006d8f280000375b4d1000005162a3e0004a8bf6ab400000093c8480000019f24b0005ffbffefe00000000da240002ffe73f7800009a446970000cfd9740206366a6f81fc000000000000011df3ffdff) (cond (Nat.blt k 83) 0x8bbb94e600000001b87c2ffde7e100080000001fff7000000000000016ff3f5ff7c00019acd00f80000770e6b1044d1dc614ee0000005ffcdc00010e7fcd4800016efa1c5000000000000000000000000000012751ef80003b89e23b 0x257937e0000c84e98840000009a3fb8000008d9fd30003e11afb76000c550e7f5400000cbe74f8000002c4e79000000000000000008c6d364000001117a680000036be7f0000000bbfa200fff38004f40f68c4b043f80000349eac9)) (cond (Nat.blt k 86) (cond (Nat.blt k 85) 0x247fed1ba000000f00454000fdff80c080000001dc5f00002298eada000003abde640005ffcf6ff8005bbfd20910000bf43fffe000000ee27fc000001baef8800000000000000680a940820000000000000000eaf7b6f8001acd41b81 0x28b4c0000003ffb08000000000000000001dd392000000137f640000b29f5ed80000f49b76f00000011d1b2000002efe7c40000bfffd9f800003f7ff810000001d8a2a0000000801dc00005a03240800002ca8efd) (cond (Nat.blt k 87) 0x3390098dfe000000000000000000ed3f98001a3fe5fd1000131c51c0200000407fdfc00000000000000000000000000555bd54fe0000000774f40000093fb3a800005c73a5b01bbf7a8810200000001733c00123f7c94180000001baf9 0xa450aa260000004972dc000008630c18000080df7ff00000011ba9e00001e1a5fe400000f66ed080008347ffff0004ad2b0bfa000127ff66cc00000000000000aaa001fff000000000000000008bbb97400000000000000000058f59))) (cond (Nat.blt k 92) (cond (Nat.blt k 90) (cond (Nat.blt k 89) 0x19bea85c2e00001d2441fc000000fada58000032a78130007628764a600006bc6fe840000004a908800000000575018dad3ffffe00127ffd9d7c0001554f55580001750fe010007712238060000b6087734000001a4fbd800000000000 0x95660000000caa74000005f2bff80000370f7fb0000d26cff3200000024fe440000ee2aa8080005553d55500000f3e98220010e7fffffc000035e38ff8000017dff41000001027fea000000891c1c000022e7fbf800000b29dcf) (cond (Nat.blt k 91) 0x1af56036a200002df7e904000000000000000ddf8bcb9000125af6c9200004a9062fc000000002d1800000000000000000ef873200000cdffffc0000ddfbeff80006ce80bf70003b1409676000000000000000007629908000000027cd 0xd1d3e0000112a6404000017df3b080000409ffff00000000000000002ddffa440000017fffc800001000c3500009f257afe0004300b07fc0008efbee2080000000d76500000661b2660000001baffc0000000000000000001bafb)) (cond (Nat.blt k 94) (cond (Nat.blt k 93) 0x5bbfd2063200000046072400001556f5e800000035eb500000118cd8a000000000000000000203ea8000000005bf000093f6c32e0024b499d204000000014638000006d147f00407f5ebe4200000004bc740000000000000000000173f 0x1ecc7be000000058f74000157ef54080006de2d5a50000000097be0000000000000012fff633f800000000000000009ebb69200055fbefe0c00018859ffe800000010c63000000000000000001706944000aa78220080005fa1e6f7) (cond (Nat.blt k 95) 0x125cce00024f5d95a40000005f3c0800001372ff300000000ddc600000000000000277789d6c80000dd74457000000000bc60000000d78e40024fed5aff80000094cee3000888cbfd2200000cf9bb4c00000000000000011119691 0xaabb32c720000ec5200c4000001363028000006fd0df0000002ffdfe000000005d44000002801fa800000064f3d0008a67fffee000000f11b9c0000000377d8000006c0e290006bd11a03e00001ee76dfc0000001b82b80000171dc91))))

private def rowKeyGroup6 (k : Nat) : Nat :=
  (cond (Nat.blt k 104) (cond (Nat.blt k 100) (cond (Nat.blt k 98) (cond (Nat.blt k 97) 0x2002103e0000bbffe7c4000000002f98000065aff7f0000000000000000028e6964000005c74238000000006050000003b11ee0000000661b40000018a80c80000004300f000000000bf60000007b9a3c00000000000000000ca9e13 0xcdff98fff320000006a0f6c00760447a94844cd21d21ff00129943d20a0000000a3404000000000000000000000000000010bf4de0000006c1424000035300a8800000006ebf000018d9bffe000010018c0400003bfe40c8000003c1fff) (cond (Nat.blt k 99) 0x158162e26600000001736c00000000000000012b7bba9000affffffea000000035e9c00002fffe728000d42529950000069a1e2e00000100191c00abfffffea8000000000000000019f37fe00000017b03c0017eff39c4800000000000 0x405201e000000b8eeec0000000031b82ffde7e100100000000000000000095276c000000000000000000080770005c90880fe0000017fe9fc000034162a080127ffd9d7f001aba0f3ab600000000000000bbffeffff8000006408af)) (cond (Nat.blt k 102) (cond (Nat.blt k 101) 0xaab7aaa00286293737c0000067cdfd8000000017cb00001015353e0000001bf37c00004530c6f80000477ff710000000656ea000017c7f41c000111197ff80b60cf13e5f0aaa7ef7ffee000000000000000346d703f800000000000 0x22efffffe00016ef748840000000032d8000002e0a7d00b60b2417f20000004a907c0002873ad50822ee5e7ffff0000000c9b960000024f211c0000021cfff8060bbebe8810000000000000000053c83dc000000000000000000ffffd) (cond (Nat.blt k 103) 0x33f65342092cf305090c0000027c7aa8000000017e90000002c8f8e1fff3c8017ec000006e1eff800cc5d9aa470005ffff3ff60000000803d40000080084080044a83c40100001a02a52e000000005ddc0000f73f83080002547a6bd 0xdc43ffe00000024fb74000350ae57a80000ee279ff0016c2109ef2000012daa13c009b97ff96f800004a67b6500009de091ee00000000000003b87356a3a80001133b189000cdf9831fa000000000000000009f1ecf800000000000))) (cond (Nat.blt k 108) (cond (Nat.blt k 106) (cond (Nat.blt k 105) 0xb73fa42c7600000a002dfc0000000033980005ddfffff000201dfbfc2000010d16ea400000008eb380005dffd0ff000018de3a820000093fb56c0000dc43dff8000000017ff0000000000000000000019fc0002037f9f5800000693475 0x621266ea00000fffbe7400019f2e54080000000181300000111d2da0000050c52dc00000000346800033fff97f0cc60d7add060000067fcb640000044cdff80000000068f0000127aee26000be7711a0c0000000033e80000001648f) (cond (Nat.blt k 107) 0x1dc5effe0000080ffefc00000fe17da80000000000000000023ba7e000407f7def40049fb423608000006eb97b0001a4fbd24200000228f37c00000000000003abdedbf7f00000377d3fe00000004b8a40002e7c80708000134ffd93 0xdee20017eee0bffc00000050001800037b021c7000009281876000000031b34000ce403fff8000000000000002ffdbfe7e00fff790018c00000000000000049d47bfd000016ee6cc6002e7c807054000000778c08000002c89bb)) (cond (Nat.blt k 110) (cond (Nat.blt k 109) 0xd9a000000d05dfc000c6cd4df080000269fecb000000023b9600011dffffd4000007b474f80004d0503b700000000def200005bfff4240000019f2fe8000000259c30000005fbd0200005f3ce4440000000000000000006853f 0xd96003f7fe02e240000002d01e800000cf91f100000018a84a000000aabb6400000000000000031bc68bf0006efffff7e0004972da1fc00017490fc0800010c627ff000000000da60000000661240000171cc14800000000000) (cond (Nat.blt k 111) 0x6a5fb60000017774440001342c03b8000000000000000080ffefe0000b73fdda400093a4614880157f49402b000002edc222000057ffd2740000000000000000006caff0000269ff8c200000500416c00000000000000001d896e1 0xf074ba000033f7e60400001ffd7c0800001fbff01001a8491e2760000033ffe5c000000000000000125ccde9000002800a7e00000b9f7fd40000000037a8000bbffa1fd0000013431fe00000006efbc00017fff3f980001541be1f))))

private def rowKeyGroup7 (k : Nat) : Nat :=
  (cond (Nat.blt k 120) (cond (Nat.blt k 116) (cond (Nat.blt k 114) (cond (Nat.blt k 113) 0x1281f320000310aa7fc00000ee27bf8000000dc3c10000005b47fe000000000000000000ede5e8000000b2a3f000000016c2200000006eccc000000000000000067fcb97000000000000000269ffcc740000762897c8000123ff697 0x3315da5d06000090d9f9fc000000bf7ff80001fbeff05000024fecebe000076269664000000000000000000000000000019ff2e60000c8bfda5c0000001da36800006c820c300000000000000000000ee2400000095010800006378ea1) (cond (Nat.blt k 115) 0x127ff67600000000000000066ffcab080000377e2f300000024b46e000000000000002dcfe849d800000495c7700004d3dfffe0002299f537c000084f2de4800000000000000092d7b64a00000005d24400000000000000000001885 0x3c0113e00000000000000002297b808000134f45810000f69384b600dbae50ad8400000142fa4800000b29dfd000000009a4e00000c548f2c000269fdfff80095a5617f300000375f5ce0000000f63dc0003d28607080006bc3c1c7)) (cond (Nat.blt k 118) (cond (Nat.blt k 117) 0x17ff3da000000cfdffc0002548bfdb80001a0b1503000004d3b92e0005951ceffc0000b8e1b23800000005ec1000000000000000037109fbc0000000000000000000000000000224c07e000093a621fc00000007e278000001ffefd 0xbfffe80000002022700000016ba2e00017e7511ac00000062a518000000018d900007b1efffe00fff77b8424000000000000000000000000000007ff8060003b88fff7c000004972da800000928fb1) (cond (Nat.blt k 119) 0x134f7fe0009a400746c00003150eca80000001da73000003bfe43e00090d9ede4c00000203e7c80003b13c15100000016c21a00000001336400000001530801fffef7fff00000be7fa0600000000000000000b139b08000049fdab5 0x7b9fffe00280027329400bbf6d20468000496694b9000000000000000000024b5c0000016b6b18000000000000000000310be007ff9c0027c00005951cdf800002fdfe810002aa800ffe00000005951c00000496b3f800000049b67))) (cond (Nat.blt k 124) (cond (Nat.blt k 122) (cond (Nat.blt k 121) 0xc54062000000cf280c000025483da80000000000000000027c6ce000496b5b4a40000000000000033e69730700000000000000005fffcffc00001f867088004a66ad7a30000028629be00000004384400000000000000002afff7f 0x1b356000000951bec0002d9c0fc0800000003c1f00000000000000080a3fea0400000b0d9c38000000d149700000000000000000000000000000000000000000091c75000000cdb992000000affa54000000026ca800093c84241) (cond (Nat.blt k 123) 0x80fa9faa0000000c6d6c0004973ee30800000ee73cb0000003d98da00003bfe43d40000407d4d48000066fcc190001dc39ac3e0000015ff47c00001776444800000000000000009a1601e000012aff2f4000024b447780000004b385 0x132957e000000c5503c000001e8ee0800000033e6b00002d843ffe000017fffce4000000003d5800000000000000000eb6286000034c35dc400000000000000134ede463002267eec366000000001e9400034a08d88800007effe83)) (cond (Nat.blt k 126) (cond (Nat.blt k 125) 0x1ffefe000018ccd7ec0091ffb46cb800129c7fff30000005f3d060002266e986400018db32d380000001ffff00000407ffaa0000024367fc00000035d93800114c31fff0000003689d20001a376fc940001372ffec800000013151 0x269ff200006bd580dc00000970e0f80000009f1ed00000045dcbe000048699ae4000033e495c80000bbbffdf000033ffe52e008efbb881fc00000b68ffb80003a47b5990000024afea60001ab9a59fc000085efbd0800000010e1f) (cond (Nat.blt k 127) 0x2aaeda000000b77a440000049fd9d80000000936d00000089532e0000003abdfc0002688c20d800050c526bb000000000fca0004fb150f94000000000000000016ff46900000000000000152bb39eec00000011b3a8000fdf8001f 0x92d6fffffe000123f76e04017e86fffff800000bff4fd00000c8ba7fe0000046e90f40000aabb5d980000005fa1f00000cf9abfe00000009f20c0000001969180000080ffff00024b95473e0000000136fc017fffcffdf800021c2e96f))))

private def rowKeyGroup8 (k : Nat) : Nat :=
  (cond (Nat.blt k 136) (cond (Nat.blt k 132) (cond (Nat.blt k 130) (cond (Nat.blt k 129) 0xcdf95002000002652bfc0123fffffdb80000000195d00000015fef60000050c5294000888cbfc08000092e5b6900157ff4deea0000003b797c000000fc9ff80000269ecaf000002f9e73200000012ff1c000337ff95c800016effbb3 0x6792dbdfc00000000000000000005fa1000000069f0e09ebe5d44f2c000001bd8238000bff7a003000000000000000002dfffa40002268ffdd800003abcdbd00000ddff90e00000352d81c0004d3cc7cc8000269e2a0f) (cond (Nat.blt k 131) 0x27188000008631010000000000000231b4d8dda40000092e5b4800000000000001d8912c502000000126f6400093ffe43f800005b9fd230000001fff7600000000203c00000036f42800000000000 0x2002103a000004dcbcb4000003dc53f8007b443488300000005ce1e000007fffbdc00005fbd01f80001dffcd770000044a996e000001f4ae3c0000006bb238000771445f30000004ad5de000005a073e400000127e378000000bff5f)) (cond (Nat.blt k 134) (cond (Nat.blt k 133) 0x16268ab20000000000000006429f09380000013eba7000348c4f1f600005f3ff21c0000377ff9080000000083500000093ffb600000000f3040000b7da13080007a4da5f900000010bf7a0000013ec13c0000009527a80000006ca03 0x10be0080fa8fe0ac000016eff488000134ffff900000dd79052000019bffb2c00002eefe8880000000000000002ca5682600000f68887c00000b9f74a80000000000000000000db7a000001a1904c000004f92bd8000001d23f9) (cond (Nat.blt k 135) 0x407c9ea0000125acf1c000033937fb80005bba484d0000001d89a60000000000000000003150980008a618dff01fffefffffe0000927c55fc0000012def68000000019b10000000769be0000448be77c024367fbfff80005bed1ac1 0x33ca04000006fcf2180000077c1d30000928a937e00007629006400000263ceb800000005ffd000001ffdf3200017cf39804000013bc54480000034450300057ffd272a00555d861a4400000000000000000364109))) (cond (Nat.blt k 140) (cond (Nat.blt k 138) (cond (Nat.blt k 137) 0x5504486000001268f5c000092d6fff80000000087100000dd72f020000134efce40000f733d4080004972da3d000b77fa106200000004c85c0002268fe84802f9ffbffff00000001b34a00004532a7fc005b9fd2191800000000000 0xef839c76331835eb74140009f648ff9800005c777fd0019bf72b9420005fffedff400000322e6e80000012aff30000092cf69600005fa102dc000fff7efff800000001a15000000000000000005951e4400000000000000000000000) (cond (Nat.blt k 139) 0x12a453c03ffdefffff80000008d9a9000cc60fdefe00007710475c0000007b9db8000247ddc07000001317fe60000001a19940071cfb7a1280000000089f0000cfff96fe0000001f4aec0001b887bfe8000000080ff 0x12e8fa2000197c6c164000008eeb88800000037e870000b610cffe000093a214140000080fbf7800000005ffb000477df2986000066b1a2c40002f97f7138000006ebbef00005b9d1d4600031b41a52c000198aed6e80044d1ffbaf)) (cond (Nat.blt k 142) (cond (Nat.blt k 141) 0xbf43ffe00000000000001ffef3ffff800310aa7fd5000001d23dae0000003bfe440000012fff680000cd876c900000000000019bff3180004000055578ab800003b12d43001d8992b4860000000dc3dc000000256f8800000001a41 0x5ddffee00004a8f4d7c00000496b3c80000000000000000000000000002e39997400000202a7f80407d2fc0d7000000114caa00000125035c0000aab816280000cedadbf000008997b320000b13e56c400000150d988000006e21db) (cond (Nat.blt k 143) 0x231b4d8fe000092e5b47c000439ffeff80000c853e130000010cbeea000000050c14000123ffc9380000004dfbf000157effffe0000000a3a74000016efa43800000000000000022effba20000011d994c000000000000000005184df 0x9f1e1f220000fa45717c0008ef9ffef800cff63f7ff00000156597e0000afffa7d400003c0113e8000000008ef00000eaecfc6000003a47f1c0001344ffdb800022e7fbf700113331876600000000f45402f9e6e898180000003ffef))))

private def rowKeyGroup9 (k : Nat) : Nat :=
  (cond (Nat.blt k 152) (cond (Nat.blt k 148) (cond (Nat.blt k 146) (cond (Nat.blt k 145) 0x12a2e00005b05a7bc000016546bf8000000ba4090000000000000000019ff2640000004f03b8000000000000000000129fa0000337e3204000000000000000027b2057008c6d363a4600002800330c00007712e12800269e63f99 0x3ffeffc000757bf1508000a18a4d8700000007ffbe0004531d64640000000000000000000000000002dce80520000000cf91400101be7f20800001b2083100abf7fffefe00000020206c0001652b411800000004f0f) (cond (Nat.blt k 147) 0x370f6ffc0000000000000012da91b4700000025c3820005ffbd00140000ee27bff800bf768605f0024ea3dfefe00000000f69400277897afe800201dfffff000001627c7200006ebe97dc00002e675fb8000b7ffa0c3 0x23a0860001af56036c00004adbc8b8000089998c700000000000000003b8735840000012e1c08091fffffed900000024e972000000024ea4000004d1fff80089145f769000006cd806e0000091fb39400000112a2580009f1e1f21)) (cond (Nat.blt k 150) (cond (Nat.blt k 149) 0x9a1602000004a8df5c000000cd00a800000003dcf00000cedadaa00000000000000000012def80023bd54a4900000762784a0000004ca384000002548438000004fb15100000000128200004f616d1c000d4c02fe8800000009455 0x5beff48200006ae521c4000000000000021c21ffdff00000000000001554fdefdfc00054e7b46980000001e0f7000000012a9a000031533754000062a3dd4800000cf97cd000000337d96000006903f44000000000000000027aeda5) (cond (Nat.blt k 151) 0x4530c7c000010577d380065f47341700000ddf902200016eff42c40000093fb28800000136303000000012a4e00075784cc840000140016980000002f95f000ddfffff7e00000000000000000000000000000010e7f 0x5f7b86000000000000000493fc308800121b3fffd0000012a2ffe000b7ff240040003214f84b8000008eb3f700002800b7ee00000000f66400155400fff800000001af5000000000000000077c353c4000001a61b080000000096d))) (cond (Nat.blt k 156) (cond (Nat.blt k 154) (cond (Nat.blt k 153) 0x28c55e00007218bc14000eaf7d3f18000033c9d09000000000000000063357f1c0001ee67a8080048fbb138300000000000000000000000000001d8a03d80000009577f0000171ddd2200000075a87c0000067ecc080000198c1ff 0x34a060600000010d2840000036501680000b2a369b000cffffffe600017fff3f9400000004a9180000003c1ff0000123ea50600000748f51c000757bffcc800009f5e3e10000009a7f7e000000050c54000247ecc008000001af579) (cond (Nat.blt k 155) 0x3214f84a00000045dcb400000134efe800003453691000012e873de000000368a640000017ff37800000b7f9fb00002d5d18c20000000026940005dfcf87f80000003ea9b0031b40de55600000d0686040023ba7da52800000000000 0x198c72d38e00006630037c00017cf3fc38000003d26c7000006b32f96375d0e59801c00001ffe005800000127e390000005ffcfa00000004ca4c1ffef3e022080007fffffff00000000000000198c1ffffc0000427980f80000000ed3d)) (cond (Nat.blt k 158) (cond (Nat.blt k 157) 0x90d9fa00000000b2a4000000656f48000493f696f0012748b2fae0000001e7da4016c21443e780000066fcc70000001a980600000000268c000000004d980000047752d0000049fcbe6000000006cf4000002aa8008000363f8a43 0x899febede0000022a719c000002778af80000000000000001654790a00269f24b0640000439dd21800000001b3700000020138200000006fcec000223a59d1800000d231a500000a2c546e00000004cd8c000001fff408000001d5efd) (cond (Nat.blt k 159) 0x92d67a0000007ff80c0035092a6648000000870f7000095210fb600626dae136c0000407ff69800006cd55e300000000000000000005599400002e484408000b6703f01000002da292e000000000000003b4da1cf0800000000000 0x114cfe00000000000000000014010800090d9ffff0000000013f2000002f9fefc000000928fb800000001b79000000000000000202a7e9d40000026816c80000006986f0157efd3aa0e0000016a9aec000001a3bfb80000000b8ef))))

private def rowKeyGroup10 (k : Nat) : Nat :=
  (cond (Nat.blt k 168) (cond (Nat.blt k 164) (cond (Nat.blt k 162) (cond (Nat.blt k 161) 0x407f7dee0000b7ffa0c4000000090db85bbdd0b207f00000025fe32000000454e34016eff420c68000fdff7c8900000001b78a000000000000000cdff98cc8000000371070004d3dffffe000127f21f6c00003ffedff800016ef4711 0x1177f6fe20000033e6f9c00005cfbfe98002dcffa183000000012a06000000006e6c0000050c52980000022ea9f0000002aa802000ec45c596c0005553f7bf8000000f00a100000001b83e000062a8194c00000197d3f80002036f22b) (cond (Nat.blt k 163) 0x1bd7ff9600000006fd14000002547ba8000000475ff0000004d3bbe000002da3e04247eed2e83f800004dc85a700000050c59a00000080f9f4000044d1d1f800004ca5683000019b0ee3a00007627840c000495fd4af80000019f37d 0x36eec0000170500880007efbd85f00018d9adbde0000000c9c9400000068664800000001bb900001b038efa0000000327a400004a05af080002df67f03000000000000000000dd6b6c000004d13ff80000173edef)) (cond (Nat.blt k 166) (cond (Nat.blt k 165) 0x5fa0fffe000001a9e12c0000006fcf28001fbff01ff000002533d960000000b5bdc0002563086f8000010e178f01d88f34ee120000016efa440000000000000000005b08700000000000000000012a4fc00002ea1fc08000005fa1e7 0x1a3b2e2000000013c240000d49afed80000151c4690000000000000000a9ced6e40000006efdf80000000ede50000080a9faa00024b5fb694000006effc8800000001bbf00000bd81cfe00000000000000000348d2080000194a3d9) (cond (Nat.blt k 167) 0x3577c8e0000000000000005f3b88df80017ff3fffb0000140019ce00203fb9f40c0000d7a2340800004474b6700007fffbdbe000000080f9c00042f5e41080005f3cfd0f0000000547120000157f51fc000002ffff6800000000000 0x2ffe7400005fffcfe8000129c7fff000001372f2e0001133fd7dc00000aaa7fe8000044a893500247e49ed8e000000d1484400000d28238800003d2860b00002f9e80060000000d03c40000d2021ff80000033e6ff))) (cond (Nat.blt k 172) (cond (Nat.blt k 170) (cond (Nat.blt k 169) 0x12751a43e0000000000000007717daff8000000000000000010573be00005ffcf9fc000006934748000391d189500000007e1fa0000068e9ffc000000000000002538ed35b00000bef9c06004940b35de4000002d6ccf800000000000 0x66fcc6e00000a9d774c00000000000000024367fff0000019b6cb60000024e9884000000fffba80021cfdffff00000157f4ea0000f714fdfc00198c1feff8000004d3b9300000075a7ea00000001885c0000269ec15800019f24a9d) (cond (Nat.blt k 171) 0xed1b2000000000000000087087ff80000000000000000024ea3e000000000000000000000000000007d288b000067c92b96002537a843ac0000000000000000000000000000000153a00127ff6bacc00000000000000012a2f7ff 0x407c4e00000000fcd416fb4260fff800000000000000002e7e97600003ffe7f04000ed365ac08000023b2cd900000000000000033b6b6a54000006366ff8000201ed7f9000000000000000001ee130400000f693ff800000000000)) (cond (Nat.blt k 174) (cond (Nat.blt k 173) 0x1237ac6000be7a00174000032a784b802aa801ffff0000e56041f200002fffe724000000682c580000000000000000000a1960049fff21f6c0000048ffdb8000000000000000000cf96a000013eba6f40000d8281ca80044cd77665 0x45dcb7c00003b4fe25802e90ab5f1f00004d3ff1820000ec49828400000006de380000014aadb000000065f4e000003570c8c024fdaa68a58002aa8007ff00019f51092200005fbcea0c00000fdf7d08000005951cf) (cond (Nat.blt k 175) 0x89a3b8c29e00000090d9fc000003ffc058000000dd6bf000000000000000001a3fda4000000016ef8000000661ff00000000000000000899fffc000002197dd800395907b110000006408da00000002e72c00009a7b2258024b96d0fdf 0x1b8760000003a4884000269ebc83800000031caf0000636b4ffe000100190c64000015fff4a800019b7289b0000000b8e9a00000034c54400002dde8588000000000000001557665ea00000028e9c4000004fb04e80000bf7fa03))))

private def rowKeyGroup11 (k : Nat) : Nat :=
  (cond (Nat.blt k 184) (cond (Nat.blt k 180) (cond (Nat.blt k 178) (cond (Nat.blt k 177) 0x17fff39fc0000373629f800000198c010000b9f7fd2a0002afc97f0c0000000000000000008d9fd00000589d10a000000000000000000000000000000247ff0000000000000057ffef5ffc00008c6b83087ffb9dc2229 0xb138c3e05db89fa43f400001b451fb800017effb83000000028c5a0000000255a400000000000003da2f3ba63000024fdb32e00000003b4dc00021c24ad18000000000000002afca80fe00000000000000004d3fbfe8000004a29d9) (cond (Nat.blt k 179) 0x4bc16000024e8ba84017ff377fbf800002fd0dff00023bdd4a0600005bbff484000abf295808000000451e70000000000000000032fa7fc000006726ff800000b7ffa300000f73f8460000011d77140000b73fe9180000007b31f 0x92d1c00007ff8015800010e1f78f0000033f5906000407fbfffc000000dc42d80000002f9ff00000000163e0000006a784c000001dc3cd800048fc93f700000000000000000b29dfcc00000000000000000a18a75)) (cond (Nat.blt k 182) (cond (Nat.blt k 181) 0x80faf408200009de2a1ac000000005a080000005951d00000269ebe200001122808c000129bdb1c800024afea57000000012e320000000000000007a50c0e08000000363fb00000375f32200000004474400091f927b6800018cd617d 0x476fe00000004d3bc00000013eba80000008efff000003759d5200033e4d060400033f7e6038000042c364f000056058b56000000000000000002c4f9b800001a506e10000036ebba6000407f5fc04000349f7a4880000049fe59) (cond (Nat.blt k 183) 0x2642dfe000000002da40000000803d80337fe658030000bbf72fa2000000032fa40000555ab39800000203fbf0000000000000004474a49ac000000224518000004f8f1100000000000000000006f75400000370e45800000a314df 0x337fffeffffe0000024fe5f4000000163d2800000062155000011dea98600024e91852404a5b4853e5800066fdcc8100087087ff7a000000134f9c0000c8bfffa80001372fff3000019fffca60001a07875bc00017e87bff80049fdaff7f))) (cond (Nat.blt k 188) (cond (Nat.blt k 186) (cond (Nat.blt k 185) 0x634a90600006effc6c40005fa3f40b81fff3c8017f00000001bafa000000000000000013e35d080000006caf300006941b83e00000000b9cc0000899bfef800000d4efd900000012e28e0001baf20a3dffff9ffbfff8000005c777f 0x3ba7c000001917ff80000005951b000000000000012a38536004000cdfbe640800000000000000092d3448a0000000000000000004530c80000748dd6700044cd21d2200000000fff4000000163dc8000000085ff) (cond (Nat.blt k 187) 0x2546fe000000cf909400337fd640080000dc41b55000203fef5ee000092d7b694000000000000000000970e10000080f896a000000002e5c00005cd819280005ffcffff0000349f689200000000000000112958730800000ec539f 0x17ff39fc00000be7a0b800005ffb7fd00006d33b902000001b2bcb400000006ee280002e3af1590000d78e3ffe0003b8bf8854000015023a5800000000ba5000000640916000000000000031b59eadf0800000003fff)) (cond (Nat.blt k 190) (cond (Nat.blt k 189) 0x29c6fa9e0000016e748c007fffbffff800000b353e50000002549b6000050c526bc0000000000000000000403f0000000000000000002ca774004a30b11c380021c21ffdf000121b36f26000003ffc00c000000000000000024b96d1 0x129c76674e000003e944540016c169eb080001554007f000000000000000002862c7c003ffc02ffe800000152c8d00123f76974200048ffdb6dc000002ffe7b80000003416300000000000000002effe7c4000001b4d00808a618def7f) (cond (Nat.blt k 191) 0x1bbf600011bab3e74000000c6f2480008d6f7df50000012b4b1e00003da21c440034c5148f48004d3e76583000000000000008a618dfffc00000010c628000377ff595000000000000000247ed2dfc00001fbef61800002dfe7eb 0xee191de0017ff3e7ff4001a29bff4880000049d31100001a9804e6000000018d9c000000005fa8002268d11010000003f7d06000006efc87c00017fff391800000002e9300000152c8ba0000157f4e9c0125a4646eb800000000000))))

private def rowKeyGroup12 (k : Nat) : Nat :=
  (cond (Nat.blt k 200) (cond (Nat.blt k 196) (cond (Nat.blt k 194) (cond (Nat.blt k 193) 0x123f1d006000001a1fe8c0002aa9ea95804a30b11c3700000101f79a003b879bb824000036e71048000c42cfff70000011d7fbe000000000000000016ef98c800006eb0bb5000006567386000001ec7b7c00000006edf800020aeda81 0x49fb423a00006dce208c00000a2d2db8000014734b70002ddffa16200000136ce4c000000000000000134f5e4100001653b6fe0000000d0a5400000000000000000b141c50000000000000000001884dc0177f3c201080000134565d) (cond (Nat.blt k 195) 0xf693e0007628dd4a400000448be780000096d049000076264fa60000066fcae400012f3ffff8000031528bd000331766a920000084f301c00000fff01580049d09368f00018d9fffee000024fdad8400040041fc8800006bd5831 0x10bdfcdc6000007ffdff4000017cee238000188499bb00000000000000000000769c00002266e1480000009f6490000004b4742003dcd1fffa40000001e936800000000000000620ee94ee0000000101f40012a2c6ae9800001fff7ef)) (cond (Nat.blt k 198) (cond (Nat.blt k 197) 0x7b1efffaa00000000000000012daa32a800000001dc5000000c549da000157ff4df400007a936af800000000c430000098c5bfe0001d889f4e400022985940800000dd7d7f00000009570a000002df69040000400624980000d93d275 0x113376600008e8a73ec00036f6910880000002c7b7000004ac610e0005541b0b0c00000000000000003c004d70000008a3692000000000000000000000000000001458a900010e7f7486000003c34c3c000011339df80000c549025) (cond (Nat.blt k 199) 0x92d232376000001ea4dac0008a618dfe800000000000000000a964aa000000353da40005ffbf400800001bbf18b00000e91e9ae0000075b11cc000000000000000000086930005ffbfbffe000ee7014f240012990e32e8000152c0815 0x23bffbffe00000003318400005b9d0c18000019f26b30000000018da00000cdf942c00000000000000000033c970000127f6bfe000033183f7c000127f650f80000c549049000020affbea0002ffff9ffc0004d3dffff80000018cd63))) (cond (Nat.blt k 204) (cond (Nat.blt k 202) (cond (Nat.blt k 201) 0x125034c200000000000000000011df3800003fffdff000000000000000018d99ffc000000263ee8000127ffc87000002fd7bfe0000000000000000003710f800bff4f7bdf00000000000000002020567c0000010e7ef800044cddd99 0x9a7960020000000103f400005f3b88e8000e47462510000000000000000377ff5040000000000000000201f997000007a4d8fe0000000b67040000027d93e800004d0c681000031b1b2660000127ed9bc000008739a880001bbf1f41) (cond (Nat.blt k 203) 0x940fd200000000000000000979434800001133319000000000000000019fffffc004967b3b0080000377e35f00000dd7d7360000000334040000894cc3380000163cd7700000000000000017eff3a84000000cf9aa800000198c1f 0x6553b02000157e4ea8400000f63def800004bdfda1000000193d1e0000036bd25c0000000065a800ee2fb5fff00002e6c0c7e000002800ad400004f929a1800000375d5d000019f24ae600006793a11c000000080df800000269ecb)) (cond (Nat.blt k 206) (cond (Nat.blt k 205) 0x37109f20123fffffdb4000000000000000112a255500000011dc8200000407cef400031b42252800004b77a43000000000000000000136cb400093fb287b8000019f2fef000011b3fbfe00000000000000000a000ce8000235bdf93 0xdc0a72002aadeaa76c00000000000000000001d5f00000001317e0000002c7a4c000094cf8f080005bfb70030001ffe7000a00000790ea0c000000017e880125a3d098100000001bbea0000000fc9440000001647c800899a43e91) (cond (Nat.blt k 207) 0x1ab93f7b405553f7bfff80000000000000000218058200000003c16c00002a73da3800000affa75001251972c0200000c54909400000027c9680000004f8e30048fff24f6e0000065a266c00000000000000003b8bed7 0x748f520000001a84ec000002fddc1800000016afb00000020076e00000003c1e4000188479bc8001bbff1a0d0000000019ca000000171e8c00068a6cbac80009a798fff000000dc41ba000000003364000407f7def80000092d1b7))))

private def rowKeyGroup13 (k : Nat) : Nat :=
  (cond (Nat.blt k 216) (cond (Nat.blt k 212) (cond (Nat.blt k 210) (cond (Nat.blt k 209) 0xa31aa000008effffc000000d78e380000027c6d1000054af82a2000d27de921c0000005fa3f800001e564130000025b54860000b13e60d4005bbbdafaf800b77ba16410000009f5f9600000000000000093f6c32d800000046cff 0x17e879be000004a719fc000b7743e2b80000cd63459000000b29dfe0000000637ac0033f65f4008000015ff47b0009a77f229200000000343c00000254831800000000d0d000012a297fa0000591f1f6c00000012ff6800000979b43) (cond (Nat.blt k 211) 0xec4f04a000000000000000dd752f328000213907ff000337d50b86000002472ca400000008094800004ef049300000000000000000000000000486cfff3f800000098bff00000006ebe20005cfbee90c000000000000000027f1d0b 0x127f21f6a000000224b54000203d6e0c80000200321300000fffbe72000155401ffc000001f87c8800013489fb7000b73768a460000006ef9a40000002c271800031548f91000001a504720000780227bc0000445e99f80000c84d969)) (cond (Nat.blt k 214) (cond (Nat.blt k 213) 0x32f9d4000006e20db80000800c1b5000049fff67600006a4d7ffc0000016fff4800000000000000000126d9a001b8729f2040000000000000000019db610000129ba0aa002036d22c0c0000247ed9b800002266631 0x1e5e1600000002652c00000000000000000019ff3000000000000000000044ce400000000000000000022a770002ddefa4420000001b45c40000068343580002ca8e7fd0000080fbc7a000000007b4c00008bb96ff80000010100b) (cond (Nat.blt k 215) 0x11df77104001372fff2f80018cce47e100000000000000000000359c000092cb1e2800439fdcffb00091f927efe00003f7dfe0c0000000000000000000000000000024fe6a0000012dbe440000007579b8000000041bf 0xb2a39ff37e0000000a964c0000246f5768000015ff4df000000d98962000000195afc0000000000000062a383443000007ffdfee000000100ffc0000000c72e8000011347ff000000bbffa2000006792dfc0000004300e80003416b517))) (cond (Nat.blt k 220) (cond (Nat.blt k 218) (cond (Nat.blt k 217) 0x17cea1c200006e213f7400000000000002ffe7fff5f00000087087e000007ffdf5400004f638d58009a76644010000693e7566000005f2fffc0001369e7b080000002fd7f00000269ecaa00000200322c0000067ffec80000008b9ff 0x6efacc00129c7fff280000994affb00125acdb4a6000005dfcecc0018d9a9be080000004f90500000d2efa26000020aef2540000801dbff800000000d91000002fdfffe0000000679840004eedb25f8000009a1899) (cond (Nat.blt k 219) 0x645fed2b4000000d149680000005953f00000000000000050c526c34001750fe03f80000000871f00003b13c15200000b13e58c0000024e86280000000dfa3000004b79a4200000aaa007c00000c54a2f80001057771f 0x1dc511860009ec2da00400000ee9c8980000000769f00007624fbfe000015d2f814000092e7dcc80000000000000486a9acf12000000645d3c0226737b3188000068a1da1000003358e86000000d8220c000015576bd800001e94d2f)) (cond (Nat.blt k 222) (cond (Nat.blt k 221) 0xaa0df0e00000125adfc00009a7ff3180089507880100000bf3e05e00001a4043fc000007aef20800000021a4b0000015576020001bbffdafc002afde9d50800bffffffff000000000000000000033934000cfdfe60380001e0026b5 0x1e0ff7a0000002864d40000366c0368000349ec37f00000007713e00000001015400001bad7ed80093f679c5700000d41edfe00000017fff40000066ffcc800000019f3300000000000000000022673c000000000000048fc93f7ff) (cond (Nat.blt k 223) 0x400edefe000377ff8cf4000005fa3ff800000000000002267ee31260000001e93640003ffeffea800090d9ffe70000000000000000114cfa9c000013bc4bd8000000134ff000013eba6f20000022ee5cc0005c1972f0800001554fdf 0x899cefbffe000000007dfc008d69c7e7e800000000ddb0000005dfb96000013295e6400068a6d21e80000013e3b100000046ef02000004973efc000002bfffa8000002ffff7000001ab9a5a000006986bc400118d705fa8000023b101d))))

private def rowKeyGroup14 (k : Nat) : Nat :=
  (cond (Nat.blt k 232) (cond (Nat.blt k 228) (cond (Nat.blt k 226) (cond (Nat.blt k 225) 0x33fd8fe00cdf5f104d40000034808780017eff405f0000000000000000000795c40000000000000017fe3e8810000000062120000000037cc00000012f7b80000011338f00000d3144f6000101f2e80c0000034bc728000016fb481 0x55fff4ea00000bf4205c00000006f788002c4e777ff0000023bfee20000367405fc000002f9dc48000006528970000048ffffe0012751ffa440000213cc068000000000000000477fdb220000007b444400000004d0c800000000000) (cond (Nat.blt k 227) 0x5bfcfd7fe000000436d44001ed1877ed80001dc4f3fd0000000000000000002c7a740000096ffb48000000000000000096c8de60000012a44940011347cc62800000000000000003279baa0000002254cc00002298eb280000c0887a1 0x8053ffa00000000000000004d3cc4c80000269e2a1000004029ffe0000000b5b340000a1ccc1c800000000000000003ffcffe07623cd3b8440000094cf9a80000005507b000000ee2b5a000039ee220400017fff393800000098f3b)) (cond (Nat.blt k 230) (cond (Nat.blt k 229) 0x6211fc000096709ef80000cdf97cb000000349b3e000000cfab64000109e5bc88000256820dd0000407fdebe0000000eaf7c0229863ffcc80000801dbdf0000000594d6000abf7efa9c00000003b79800000000000 0x6bb23e0000005fa1fc0000496b3cf8000002aad6b0000000000000000c5522cec001ed27efff8000011337650000000000000000127f6a44000000174908000066dfcc9000337ccc15600b77fe907fc00c6d6bffed8000000bffff) (cond (Nat.blt k 231) 0x66dff3240000cdff95c800041a1e2770000005504d2000000000000000000092d680001257f52f00000005951e0000065f47fc00001917fff80000b8e25e3000005a073e200001baeace400000000000000027c827ff 0x17cffdfe00000370f7f4000006941c180000047469d000134ee0b020000009f20fc0000000fc4a80004ad2b0c10000ba42adba000000040dd40049fdab5fe800004d3fbff000000000000000000870f7c00000d0c515800000027163))) (cond (Nat.blt k 236) (cond (Nat.blt k 234) (cond (Nat.blt k 233) 0x17e87a000004c7147c000000b29db8000001112170000abf7effe00023699fdc400000000000000000001fff00000003641200000c66afe40000d5c323780000111194f000018a93b3e000aaa27ff6400004a92a6a800143149b95 0x11338ffc00004966b4b80000263684500000000000000000165364c00000800c5a80000008bb9700066807fd220001a843254c000bff9f00080001fbfefa100000ed3cffe0000080818fc000000b829f8000000b9abb) (cond (Nat.blt k 235) 0x92d67bffe0002dffe8ffc000000dd720800018a8e1d30000000000000000037109fc001bd90200c80000004faa70000000000000000005a07540000062154f80000095167f000000bbbffe003b88e14d5c001e936d63880003b8ad7ff 0x92d679ee00001883bbdc00000780022800f69380dbb00000ee2b5bf25adffeffff4000000000000000001bb7df00008d6f7df600000957f97c0008a67ffd4800033e4953f00000d05b31a0000000197d40000ec5025a8000000594fb)) (cond (Nat.blt k 238) (cond (Nat.blt k 237) 0x92d67c00080fa9a8f8000000020470000cf93597e0000000198c400000cd87748000928186f90006977d07820000000269f40000000000000000003433300001133b18a00012daa553400004d3ff6580000d4c02ff 0x1d23da32003212a2068c001ed27a38880000011bc3f01ed27b25b020055fbf4ea84000035eadd5800cdf91c821000a959b745200000093a5c400000359be88000f686eb8b000003fc46020000171c6b440000003b89e800000051d39) (cond (Nat.blt k 239) 0x1dc600007b443884000033e4d65800101f3ea810000080fefbe0000000d9dbc003b4e5ffcb80000024a37f000000024d22000000010d8400000000000000019fff28b000125cef2ce0000000eb6240da235cc750800000002015 0x4d1ff18a0011228bf48c000000093758000006a618f0000001bdd4e0101f76f020400000049a3d800000044981000000abffaa00002fdffa04000000d283a80000019f2ff0000017cee22000336fe57a4000000176e2800182e3c881))))

private def rowKeyGroup15 (k : Nat) : Nat :=
  (cond (Nat.blt k 248) (cond (Nat.blt k 244) (cond (Nat.blt k 242) (cond (Nat.blt k 241) 0x2fde7e02000000010de40006d7a1c0280000ba87f01000024367ffa00ee1cd5a8ec00005ffa7bf800000002045000b2a679f02017eee0b000c00000000000000000024fd9000000006362000be7fffff400101f5350f800000143167 0x16effbb2d2200000005fa1c000095ddc0b80006ebfd1590000000000000002299fff540000000000000000000be0100000000000000000094fc5400000fc3384800000049fdb0002e90ab5f2000006631e04017cf398c10800000000f07) (cond (Nat.blt k 243) 0xbbffa1fce0000000998240000951ee9b8003958107c700000000000000007626b6a400cc60fffff8000000137f30007b4621b02000000010e3400000a0052480000000899b000002ffdffe0000048fda5c00002f9ffc0800899fb8c4b 0xaa860000010374f40000486de0380000002ffe7000031b3e726000002180584000002ffe7c80006e21daff000000d26c3200008dde07fc000c6e8622d80000873ffdf00000033c96e00000ef839b400002bfe9bd8000037afff3)) (cond (Nat.blt k 246) (cond (Nat.blt k 245) 0xfc4fe0760000024fc71c0000068dae08000002239610000000000000000ddfffffc0000012743480000005ffb7000000aa0daa000005bebb0c0000337d64080006efc5e5d0000000f68ea0009f20f2bd400000439cd480002c4f9aff 0x5dfd0a200000dbc22940000009521480007717ffdb0000000c6d6a00000680a94c000003b4e258000eaf7b6fd000005f3b792000001626b940000125032880000d3144df00000000f07a0000407d4d4400000101480800000dd956f) (cond (Nat.blt k 247) 0x19024a000017eee0bc00000000000000000021bb10496b75d2902000003b126440000034332f800003b8a2390008bbfb7eba000068a2182c0000000000000001133166300000dd7d73a000407d4ff540000006edff800ffff60001 0xcfff97cc00066307fbf80125a4b707b00000009b182000000000000000003700e08000a964c9770000001bbebe000001a40fd400000005f3f800005ffbfff0000009a446e0000000cf304000001dbcbf80057ffef7f5))) (cond (Nat.blt k 252) (cond (Nat.blt k 250) (cond (Nat.blt k 249) 0x127ff6bb60000001a68fc00062a4823d800000091fb70000000000000000000cff64000000000000000cf25b79f00000031543a0000377e407c001bbe3106180006efc6bcf0000016546be000000000000000000000000000017caf7f 0x2365a60002dde8e21c00000000000000000000000002299fb8a26000000451e7c0000171d78b80000000000000000012a4aa000004ca5664000019bffcc80000000cf9b00000001365e00002c366ee4000000d9d0180000360a045) (cond (Nat.blt k 251) 0x19c9c000cd876c508000000000000000011338ee00000000000000000004d3f800000009b71000b2a39dffe00024b4d102c0000fff015f800000098e7f00000000000000000b777ccc00001e94d708000000bbf73 0x62a1d94e0000000084f4000000000000000010bd7a100005ffcdffe00000004db54000019e4b6f80000015fff500000032724e00003106b3940000067cbfa800012748c5700000000000000000010153c00000dc43ed80008998b317)) (cond (Nat.blt k 254) (cond (Nat.blt k 253) 0x22219649e0003c0113e7c0407df3f0408000217e2e03000000000000000264068834034510c0f8c80007578541f00000092d3fe0002ddd25f14000000007e280000001e80b0000005ec0ee000006cedd0400000000000000000aaa7ff 0x7800992400003cae1bf80022541e20100000001348a000cdb98a00400018dbffff800101f7efff000100efdfe200005504485c0000157f52a8000006ebc530000006c823a0000005c777400000012e31800011d7fbdf) (cond (Nat.blt k 255) 0x407fc0002dce8d34800080f6982b000004a909ea00001348978c0000000000000000000445f0000be79f9260000136ce2ec0000014314a80000000000000004f929a160000000d11440000002268f800003f7d05f 0xcfd980e000109c83ff40000127aee2800125afc8ef0000006ebeba000000cf9a64000068a1da08000111d2ac300045dff6fe20000000226740dd82c1d733800002bfff7b0005bbdeecc6000d283a7f6c000009b4f578000000cdf99))))

private def rowKeyGroup16 (k : Nat) : Nat :=
  (cond (Nat.blt k 264) (cond (Nat.blt k 260) (cond (Nat.blt k 258) (cond (Nat.blt k 257) 0x193cde0080fffefffc0002bfffa7f8000067cd77f000047434c520000d9aabc5c0000001431680000cdf25830000006efdfe000001fff7540000033900f80000b779ff300000012ff1a000024fc71fc0007ff80abf800cdf657fff 0x322ff684c00000010e7e8000004c62df00125acffffe000037e79c040000004ae50800000000000000009ec3d6e00001ed1896c00002689ffb800000000000000002c4d72600000000000000002a817bc80000000100f) (cond (Nat.blt k 259) 0x7aa6c3e0000010102b400c66b0d3698015fff49cff005b057599560000025483dc000001a7c3f80006211e6f1000001a97ffe000000000000000000000000000001fc2070000006dd59600000049fb1c0000011b9858005b043b99f 0x1da7f2e19ac742d0984000050e7829800005dfd07300002548bffe0005fffffff4000003214f88000000363a90094ccf10f620000001dc56c0000000080f800000046ead0000000000000000009524a40000025b4bf8000005f3a8b)) (cond (Nat.blt k 262) (cond (Nat.blt k 261) 0x1541e2e000000019f340000000000000011347ffff00005fa3d02e006efffff7dc00000000000000004a91247000000006632000000cff94c000013bc57b80093ffb363b003b89f8533600000125cb6c000000bff4f800002652bff 0x33ffe6016ef742c81c0000000000000000000d0c3000000035d9200000000000000000eaf79880002dfdd7e90000004fe4d60000004ae30c00000005faf8000004530c700000377e362000087087f440000000a45b80000004fb2b) (cond (Nat.blt k 263) 0x33e6efe000000db9c440000eaf36f380000157f4bf000000096d5e000a448ab3a4013422bfb1a8000006dd417000000594d7e0005c7773ffc0000407afc1800000363faf000013ec54260000000000000024e9887bf8000048fff25 0x67efffe000349ea956400000000000000001953c1300ddfbd4408200000000871c000004ca540800000370e8500000698a2920000336e57a4006330e8ac480000018a6cf0000000020d200000005fbfc000093f6c378000091f927f))) (cond (Nat.blt k 268) (cond (Nat.blt k 266) (cond (Nat.blt k 265) 0x5cfbffffea0000024fdabc0000098da23800002652bfb000003b8a23a000001192f9c05db89fa43f800043843a410000cc6003fe000001987ffc01fbfffffc0800066f9982b0006efc5e5ca000001177ffc000044cfdd980000000337f 0x194a25a0000000415fc0001ffdf31f80000000000000000ee1c8ee00006effefcc0000000000000002a83c55d0000101f7efa0000021b5324000000000000006effc680f00000033e5a6000203e7fefc0000ddfffff8000013eba73) (cond (Nat.blt k 267) 0x12dae8cbbc00000349ec38000fdffffff00000000000000048fff6dfc000000000000000057ffef500000000000000762897c66400000b8eae2800010bf4db100129c7ffefe000004f8c8ec0000022ee5e8000223a52a9 0x1b887fe00000448be740018859ffef8000027fedbb000033e5a7fe00001257f52c0001a0b1502800008e86d7b0000001bafae000b77fa1064000004a8f4d80000415fdf50000009aee3e0005fa3ee1140000003ffde80000025be3b)) (cond (Nat.blt k 270) (cond (Nat.blt k 269) 0x2e7dbe0001274b87fc00000ee708b80000000000000000000000000000000000000000025b418000025fffff000000000000000000045d540000166a7b780007ff802bf00000136ce320000000344140000100188180000025d143 0x228f400003c43b5780011347dd970002223245a2000033e69764000002d6f3f80000477fffd00000000000000000cf25bf40092d67efff80000012377b00001a3764820000000000000000cf91ac0803da4f04b61) (cond (Nat.blt k 271) 0x439c00000000000000000000000000011b9a29600013181f3a40000000c8ba80000046eacf0000ddffe362000056058bac000000019f38155400fff7f000000be3a0e0001a6289b84000023a1bba8002afca4083 0x807b5fb902000002d039f4000006e1dc880001777fd11000000000000000002dcdda4000093a2ea0800068092abf00000125007e00002bfe9bd4000005505d5800009a7af21000025d0dabe00004a07cc7c000000000000000025168e5))))

private def rowKeyGroup17 (k : Nat) : Nat :=
  (cond (Nat.blt k 276) (cond (Nat.blt k 274) (cond (Nat.blt k 273) 0x1a0a3860000000089a400000028e6980000067d4430000000000000000046ede64003da221eff8007ff7e101d00000012b4b20002299ffffc000014314b6800000002267000000ae9ffe000008da2604000d93d274f800018d9ffff 0x19bea85c2fe000002eedccc00000001a0f8000044464910000000000000000000d1da40000000000000000007ffff00000cf25b7a00002bfffa54000000978148000127ae09300007a4db2de00004531d65c006366a6f83800d7ab755ff) (cond (Nat.blt k 275) 0x17fee0000000000000013ec91fec80004c85bf8100001da6cffe00000006d24c000000008948000000068a70000066807fe00008a67bacc00049d47bff8009a44e313100023734529200000757bdb40003d26d8b780000023689f 0xc6cffe0000000000000000000089e8000001acd4300062a3849c2000018aa06d40002685807f8000001b208f0007a4da5f8e000000000000000fff7d00180000d3145690000055fd4fe000000be7efc007b4434882800002298eb3)) (cond (Nat.blt k 278) (cond (Nat.blt k 277) 0x229a000004a05afc0000486a9ad8000000b9f7500000051cd2e0000560454dc000000000000000000494470000019024a600101fddfc0400111d2926a8000000000000000003da4fe000aa9ff020c0000011db0480000001a377 0xe5641f20000268281dc000022effff80000049f6db00000928e0620001ffe7000c000b136071c8000012df1d70000000000000000001a40d40000009b66d80000000000000000f477026000024e9887c000080ffe6780067c92a7ff) (cond (Nat.blt k 279) 0x7b4625822000000407ca40002ffd3def80000004272100000037e7a2000000263ee400000b29dff800000dc427d000000000000000000000000000000000000000000aaa7f000005fbfffa00000003d0e400000162718800000589cef (cond (Nat.blt k 280) 0x181120000001281a4000000000000000001b1d47000000177ffe0024af6026ac000b8e74b4a8005fa3ceaf70000abf7efaa0002aaed8fdc000013eba6f8000004d1fdf00016e7f43060000006cd9fc000000203df80000006b351 0x1177f))))

def rowKey (i : Nat) : Nat :=
  let k := i / 16
  ((cond (Nat.blt k 281) (cond (Nat.blt k 144) (cond (Nat.blt k 64) (cond (Nat.blt k 32) (cond (Nat.blt k 16) (rowKeyGroup0 k) (rowKeyGroup1 k)) (cond (Nat.blt k 48) (rowKeyGroup2 k) (rowKeyGroup3 k))) (cond (Nat.blt k 96) (cond (Nat.blt k 80) (rowKeyGroup4 k) (rowKeyGroup5 k)) (cond (Nat.blt k 112) (rowKeyGroup6 k) (cond (Nat.blt k 128) (rowKeyGroup7 k) (rowKeyGroup8 k))))) (cond (Nat.blt k 208) (cond (Nat.blt k 176) (cond (Nat.blt k 160) (rowKeyGroup9 k) (rowKeyGroup10 k)) (cond (Nat.blt k 192) (rowKeyGroup11 k) (rowKeyGroup12 k))) (cond (Nat.blt k 240) (cond (Nat.blt k 224) (rowKeyGroup13 k) (rowKeyGroup14 k)) (cond (Nat.blt k 256) (rowKeyGroup15 k) (cond (Nat.blt k 272) (rowKeyGroup16 k) (rowKeyGroup17 k)))))) 0) / (2 ^ (47 * (i % 16)))) % 140737488355328

private def rowBitsGroup0 (k : Nat) : Nat :=
  (cond (Nat.blt k 8) (cond (Nat.blt k 4) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 0xd00000000001e200000000001f80000000001fe0003fefffffe800000000000e00000000001f000000000001e0000000001ff800000000001e000efffefdc80000000000376000000000003bffff7ff5df5000000000007f80000000003e0 0x780000000003f6003efffffbeb800000000007e00000000000000000000000020000000000fd800000000000600000000000580000000001be00000000000d80000ffdfffd400000000006a80000000001fe00000000003e000000000000e) (cond (Nat.blt k 3) 0x1800000000007e00000000000c800000000000a0003dfffffdf800000000fff600000000000180000000000dc0000000000018000000000006000000000007800000000002e000000007fd7000000000003c00000000001f80003ff7fff76 0x3800000000000000000000001f8000000001ffe000000000001000000000000800000000001d800000000000e0000001fdffd800000000000e00000000000000000000000060000ffffeffb80000000000fc0000000000778000000000002)) (cond (Nat.blt k 6) (cond (Nat.blt k 5) 0x3f8001ffffffffc000000000000800000000004c000000000007800000000000e00000000000f800000007fdde0000000000028000000006c6e000000000003800000000000600000000000780000000000020000000000008000000000006 0xfffa800000000000600000000003f800000000037e0000000000038000000000ffc00000000000080000000077de00000000001f80000000000020000000000f780000000000dc00000000007f000000000000000000000000f000000000001e) (cond (Nat.blt k 7) 0xf000000000000e0001fffdfddf800000000000200000000000080000000000fe000000000001800000000000000000000000080000000000060000000007df800000000001c00000000000f8000000000000000000001ff78000000000000 0x380000000000000000000000ff8000000000002000000000000800000000000e00000000000f8000000000002000ffffdfddd80000000000020000000001ff800000000000000000000000780000031fff32000000006ffb8000000000002))) (cond (Nat.blt k 12) (cond (Nat.blt k 10) (cond (Nat.blt k 9) 0x3efbaa800000000001800000000000100000000007fe00000000007e800000000001e00000000003e80000000007be0000000000018003ffdfffffe000000003fff800000000000e000000000003800000001fffc000000007d778000000000000 0x3e000000000003800000000007c000000000007000000000000e00000000003f80000003ffff600000003fff780000000000fe0000000001f7800000ffeecc4000000000001800000000000200000000007f800000000003e) (cond (Nat.blt k 11) 0x1800000000003e0000000000000000000000002000000003fdd80000000000fe000000000001800000000005e0000000000008000000000ff6000000001f9f80000000003fe00000000000080000000000000000000000008000000000000 0x800000000001c000000000001800000000001e0000000003ff800000000000600000000000f800000000001e000000000000000000000003e000000001fff800000000077e00000000003f800000000000e000000000000800000000001e)) (cond (Nat.blt k 14) (cond (Nat.blt k 13) 0x1ff800000000000e0000000007fb8000000000006000000000007800000000001e000000ffffff00000003f7fd60000000000008000000000002000000000001800000000001c0000007fffff80000000007fc0000000000ff8000000000002 0x1e800000000000000000000000680000000000360000000001df800000000000200000000003f8000001fffffe00000000003f8000000000ffe00000000000000000000000ee00000000007d800000000001e00000000000080000000001fe) (cond (Nat.blt k 15) 0x800000001fdfe00000000000080000003f7ff400000000000080000000003fe00000000003f800000000001e0000000000008000000000006000000000000800000007ff7e0000000000018000000000002000000000001800000000003e 0xff800000000000400000000001f800000000003e00000000000000000000007de000000000000800000000000e000000000007800000000005e00000000000380000000003fe000000000001800000000000200000000007d8000000000000))))

private def rowBitsGroup1 (k : Nat) : Nat :=
  (cond (Nat.blt k 24) (cond (Nat.blt k 20) (cond (Nat.blt k 18) (cond (Nat.blt k 17) 0x1f80000007ffffc00000000003b8000000001f5e00000000000e8000000000006000000000000800000000003e000000000001800000000003c00000000001f80000000000000000000000018000000000000000000000fff8000000001f56 0xf1fe0000000000010000000000006000000000003800000000007e0000000000ff800000000003e00000000001f800000000007c000000000000000000000002e0000000000f5800000000fbae000000000000800000000007c) (cond (Nat.blt k 19) 0x1ff80000000003a6000000000000800000000017e000000001bbb800000000000e00000000000f800000000000600000000000f000000000000e00000000000080000000000020000000000ff800000000001e00000000ffff800000000001a 0x5fe00000000001f800000000001e00000000003f800000000000000000000001d8000000fffe4c00000000001d8000000003ffa0000000000ff800000000000e00000000006e80000000000060000000000018000000000006)) (cond (Nat.blt k 22) (cond (Nat.blt k 21) 0x80000000003fe000000000000000000000000e00000000000000000000ff7d6000000000003800000000001e000000000000800000000003e0000000001ff8000000077ff40000000000078000000007ffe0000000000008000000003f7e 0xd4000000000000e00000000003f800000000007e000000000000800000000000000000000003b800000000000e0000000000000000000000000000000003fd780000000003ce000000000005800000000000e00000000000f8000000000000) (cond (Nat.blt k 23) 0x7ff7ffff700000000003be000000000003800000000001e000000000003800000000000e0000000001ff800000000000200000000001f80000000000020000000000000000000000006000000000001800000000000600000000000780000007ff7fe 0x8000007ddf578000000000003000000000000600000000000080000000003fe000000000000000000001fffe000000000d7f80000000003be00000000000780000000000f60000000007ff80000000001de00000000000780000000000fa))) (cond (Nat.blt k 28) (cond (Nat.blt k 26) (cond (Nat.blt k 25) 0x1fffdfff800000000000e00000000000080000000000000000000001df800000000001e00000000000f800000000003e00000000000780000000000020000000000000000f8ffeeefa00000000000180000000001fe000000000001800000000007c 0x38000000000002000000000003800000000001c000000000000000000000000200000000007f80000000000020000000000000000000000000000000000003800000000000200000000000080000001fdff6000000001ebb80000000001ee) (cond (Nat.blt k 27) 0x3f800000001fffe00000000000f800000000000000000000000380000000000de000000000001800000000000600000000001f80000000000020000000007ff800000000f7fe0000000007fe8000000000000000000000000800000000000e 0x380000000fffdc00000000003f800000000001e000000000000800000000005600000000ff7f000000000000e000000000007800000000000a00000003e07f8000000000004000000000000800000000001e00000000007e8000000000006)) (cond (Nat.blt k 30) (cond (Nat.blt k 29) 0x1f800000000001e00000000000380000000000fa000000000000800000000000600000000001e800000000000e00000000003f800000000001e00000000000d8000000000002000000000070000000000000200000000000f8000000000002 0x1f0000000000001c00000000000780000000000fe000000000000800000000000600000000003f8000000000000000000000003800000000ffee000000003dff000000000000600000000000000000000000020000000000ef8000000000006) (cond (Nat.blt k 31) 0x1f800000000000600000000000080000000003fe00000000003f800000000007e0000000007ff80000000003fe0000000017758000000000ffe00000000003c80000000000020000000000018000000000002000000000001800000000000e 0x1c3800000000000e000000000005800000000000000000000000000000000000020000000fffdf80000000000f2000000000001800000000ffbe00000000003f8000000000006000000001fd6800000000077e0000000003fb800000000000e))))

private def rowBitsGroup2 (k : Nat) : Nat :=
  (cond (Nat.blt k 40) (cond (Nat.blt k 36) (cond (Nat.blt k 34) (cond (Nat.blt k 33) 0x7800000000003e000000000000000000000007a00000000007f00000000ddffc0000000000078000000f01dfe00000000037f000000000000000000000001f80000000001ae00000000006e000000000007e000000000000800000003fafe 0x1800000000000600000000007f800000000000400000000000f8000000001fbe0000000001ff80000000001fe00000000000180000000007fe000000000001800000000000200000000000000000000007fe0000005fdfdf8000000000002) (cond (Nat.blt k 35) 0x780000000000000000000000038000000000002000000000000000000000000000000000005f0000000003ffe0000000007ff000000000000e0000000000018000000003fba00001f7ff7dd80000001ff7fe000000000001800000000007e 0xdf77df00000000000fe000000000007800000007fdf60000000007ff80000000000060000000007ef80000000000fe0000003fdffd80000000000020000000003ff80000000000b0000000000000800000000000000000000007c0000000000000)) (cond (Nat.blt k 38) (cond (Nat.blt k 37) 0x18000000000006000000000001800000000001e00000000001f8000000000000000000000007800000000000600000000000000000000007fe0000000000038000000000036000000000000800000000003600000000001f800000000000c 0x7000000000000200000000000000000000000fe000000000000000000000000200000000000380000000000000000000000008000000000000000000000007800000001effe00000000007f80000000000360000000000008000000000000) (cond (Nat.blt k 39) 0x8000000000006000000000000000000001f3fe0000001fefba800000000000600000000000f800000000003e00000000feef800000000ff720000000007df800000000002a00000007fff700000000000020000000000df800000000007e 0x1f8000000000002000000000003000000000000c000000000003800000001f7fe00000000007f80000000000060000000001ef80000000003fe000000000000800000000001e00000000000080000000000000000000000018000000000006))) (cond (Nat.blt k 44) (cond (Nat.blt k 42) (cond (Nat.blt k 41) 0x7f0000000004bde00000000000180000000001c0000000000003800000000000200000000077f80000000007fe00000003ffff80000000000fe000000000001800000000000600000000000380000003f4fd60000000000008000000000002 0x1e00000000007f80000000007fe000000000fdf8000000000006000000003fff8000000000004000000005fff80000000000360000000000018000000001fbe000000000003800000000000200000000005f8000000000000) (cond (Nat.blt k 43) 0xf575f800000000001e00000000000f80000000000000000000000018000000000000000000000003800000000003e000000000000000000000000200000000000f8000000000000000000000000000000000000e00000000000f8000000000006 0x3dd800000000001e000000000003000000000001e0000000003ff80000000000160000000001fe0000000000000000000000177000000000003e00000000001f8000000000000000000000003800000000000200000000037780000000037be)) (cond (Nat.blt k 46) (cond (Nat.blt k 45) 0x8000000000ffe00000000000080000000000000000000000018000000000000000000000001800000000000000000000003f80000000000060000000001ff800000000000e000000000007800000000003e000000000000000000000003e 0x1800000000003e000000000007800000003fffe00000000777d80000000000be0000000001df8000000000000000000000000800000000007c000000000001800000000000600000000003f800000000000e0000000000000000000fffffe) (cond (Nat.blt k 47) 0x3d8000000003fc0000000000000800000000077e000000000001800000000000200000000000080000000000020000000001ff800000000000200000000001f8000000000006000000000000000000000007800003ffdffff8000000001fbe 0x780000000000000000000000000000000000016000000000000800000000000600000007ffff8000000000002000000000001800000000003e000000001f7f00000000000020000000000ff8000000dfdff60000000000038000000000000))))

private def rowBitsGroup3 (k : Nat) : Nat :=
  (cond (Nat.blt k 56) (cond (Nat.blt k 52) (cond (Nat.blt k 50) (cond (Nat.blt k 49) 0x1f800000000003e00000000000f80000000ffeba000000000000800000000000200000000000380000000000fe00000000000780000003ffffe00000000000380000000000020000000000df8000000001ffe0000000000078000000000002 0x3800000000000e00000000000780000000003fe000000000001800000000003a00000007c03a800000000005e0000000000070000000000006000000000007800000000000600000000000f8000000000006000000000000800000000001e) (cond (Nat.blt k 51) 0x10000000000002000000001f7f800000000003e00000000000f8000007feeffe000000000007800000000000e00000000000d80000000000060000000000000000000000002000000000001800000000001c 0x3f800000000003e0000007ffdff800000000000600000000000780000000000040000000007ff8000000000f0000000000000180000000003fe0000000000ff80000000000060000000000008000000005dfe00000000001d8000000000006)) (cond (Nat.blt k 54) (cond (Nat.blt k 53) 0xf7800000000000600000000000080000000007fc00000000000080000000001fe000000000007800000000001e000000000000000000000000e0000000077ff8000000000002000000000000800000000005e000000007fae800000000000e 0x780000000000000000000001fd800000000001e0000000007b5000000000003600000000000180000000001fe00000000001f800000003bffe00000000000780000000001fe00000000000a800000000001e00000000000180000000003de) (cond (Nat.blt k 55) 0x800000000001800000000000380000000000740000000000ff8000000000fde0000000000078000000000006000000000000000000000001e0000007ffffd800000000000200000000000780000000ff7fe0000000000018000000000076 0x1f800000000000600000000000000000000001ce00000000003f800000000000e000000000000800000000000e0000000002ee800000000ff7e0000000000000000000000078000000000003800000000000c0000000000008000000000002))) (cond (Nat.blt k 60) (cond (Nat.blt k 58) (cond (Nat.blt k 57) 0x7800000000000e0000000000038000000002ffe00000000000000000000000de00000000007f800000000001e0000000000078000000000002000000000001800000000000600000000000f800000000003a000000000001800000003fffe 0x7ff800000000000e0000000007ff80000000003f60000000000008000000000002000000000007800000000000000000000000f8000000005ffc000000000001800000007ebfe00000000000f800000000007e0000000000000000000000006) (cond (Nat.blt k 59) 0x3f800000000000000000000001f80000000000fe000000000001000000000007e0000000001f700000000000060000000007eb8000000001ffe00000000000f8000000003d7e00000000000780000001ddffe00000000000e00000000000ee 0x3800000000000000000000001f8000000000ffe0000000000000000000007f7e00000000000080000000007de0000000000070000000001ffe00000000007580000000001fe0000000000018000000000006000000000000000000000002e)) (cond (Nat.blt k 62) (cond (Nat.blt k 61) 0x3f800000000001a000000000003800000000007c00000000001f8000000000002000000000000800000000000e00000000000300000000007fe000000000000000000000000200000000001f800000000003e00000000001e0000000000002 0x1d00000000000060000000000038000000000f7e00000000000180000000000020000001abeff80000000000fe00000000000080000007fffde00000000000f0000000000002000000000001800000000000600000000000000000000001be) (cond (Nat.blt k 63) 0x1800000000001e000000000fff800000000007e00000000000080000000000060000000000030000000000ffc000000000000800000000000e000000000000800000000000200000000000300000000000020000000000038000000001ffc 0x180000003effee0000000001d7800000000003e00000001fff5800000000003e000000000000800000000000e0000000000018000000000006000000000000800000000001e00000000000180000000007de000000003fff8000000000006))))

private def rowBitsGroup4 (k : Nat) : Nat :=
  (cond (Nat.blt k 72) (cond (Nat.blt k 68) (cond (Nat.blt k 66) (cond (Nat.blt k 65) 0x7fffd800000000001e00000000001f800000000003e000000000003800000000000000000000003e80000000000020000000fffef80000000000000000000000078000000000002000000000000000000000007e000000000000800001ff7fffe 0x28000000000002000000000003000000000003e00000000002f80000000005de0000000000ff80000000003fe00000000000180000000003d60000000001df80000000000060000000005f780000001ff77e00000000000380000000003fc) (cond (Nat.blt k 67) 0xf800000000000f800000000007c00000000003f8000000000002000000000003800000000000200000000000080000000001f2000000000000800000000000e0000000000008000000000f000000000001ff8000000000002 0x38000000000006000000000000000000000000200000000001f80000000001de00000000000080000000000020000000000058000000000006000000000fef000000000001e0000000000000000000000006000000000007800000000007e)) (cond (Nat.blt k 70) (cond (Nat.blt k 69) 0x180000000003fe00000000000180000000000060000000000008000000001ffe00000000000180000000001fe0000000007df0000000000006000000000000000000000000e00000000000f000000000001e000000000017800000000001e 0x1ffff8000001fbfefe000000000007800000000003e0000000007fd800000000000e000000000001000000000007e0000000000018000000000000000000000001800000000000e000000000001800000000000e0000000000008000000000006) (cond (Nat.blt k 71) 0xf80000000001be00000000000f800000000000200000000007f800000000000000000000000080000000000fc0000000000000000000000002000000000000000000000000200000000001f80000000007fe0000000000018000000000006 0x18000000000002000000000003800000003beee00000000000080000000000fe000000001fff80000000000fe000007ffdffd8000000000002000000000000800000000000200000000000380000000000060000001fffff8000000000ffe))) (cond (Nat.blt k 76) (cond (Nat.blt k 74) (cond (Nat.blt k 73) 0x1800000000001e000000000007800000000003c00000000001f80000000003fe000000000001800000000000600000000000080000000001fe00000000000380000000003fe00000000007f000000000003a0000000000008000000000006 0xf800000000001e00000000000f80000000003fe00000000001f8000000000fea000000000000000000000000e00000000001f8000000003dfe00000000000f800000000fffe00000000007f800000000000600000000000380000000006ba) (cond (Nat.blt k 75) 0x800000000000000000000001f00000000007fe000000000000000000000003e00000000002f8000000001fde00000000001f800000000000e0000000000000000000000056000000001f7f800000000000000000000007f8000000000016 0x5bfff8000000000002000000000000800000000001e00000000000380000000000000000000003ff800000000003e0000000007ff8000000000ff600000000003d8000000000fbe000000000000000000000000600000000001e80000000000d4)) (cond (Nat.blt k 78) (cond (Nat.blt k 77) 0x3800000000003c000000000007800000000001e0000000000d7800000000006e000000000f5f8000000000006000000000fbe800000000007e000000000000000000000001e0000000000010000000000000000000000003800000000001e 0x1d8000000000006000000000003800000000001e000000000000800000000000200000000000080000000000fe0000000000e1800000000000000000000000780000000007fe00000000000180000000000760000000000000000000000000) (cond (Nat.blt k 79) 0x3df80000000000020000000000ef8000000000000000000000007000000000007e000000000003800000000001e000000000007800000000001c000000000000800000000000600000000000f8000000000000000000000dd70000000000002 0x5f980000000000060000000003fe800000000003600000003fffb80000000000000000000000ff8000000000002000000000000800000000000c0000000000078000000000002000000001fff00000000000060000000001f78000000000000))))

private def rowBitsGroup5 (k : Nat) : Nat :=
  (cond (Nat.blt k 88) (cond (Nat.blt k 84) (cond (Nat.blt k 82) (cond (Nat.blt k 81) 0xdf000000000000c0000000003ff8000000001ffe000000000000800000000007c00000000000180000000000000000000000ff8000000003ffe00000001ffff800000000000600000000001d80000000007fc000000000003800000000001e 0x3800000000fff6000000000007800000000000200000000000080000000000020000000003fd80000000007fe000000000003800000000000200000000000180000000000060000000000038000000000002000000000000000000000000e) (cond (Nat.blt k 83) 0x70000000003df60000000000008000000000b8e000000000000000000000000600000000000f80000000000dc000000000007800000000fffe0000000001ff800000000000600000000000000000000000000000000007ff8000000000002 0x80000000003fe0000000000078000000000fbe00000000000f80000000000060000000000010000000000006000000000000000000000017e0000000000ef800000000001e00000000003f800000000000200000000000780000000000fe)) (cond (Nat.blt k 86) (cond (Nat.blt k 85) 0x780000000000fe00000000000f800000001f7fe0000000000018000000000004000000000000800000000001e00000000000080000000003de00000000000f80000000000000000000000ff800000000000000000000007f0000000000006 0x1fe00000000000f800000000000000000000000f8000000000006000000000000800000000000600000000000080000000002ee0000000000078000000079ffe00000000000f80000000037d600000000000180000000000fe) (cond (Nat.blt k 87) 0x180000000000000000000007fd8000000000002000000000fc1800000000003e000000000000000000000000000000000000080000000000020000000003ff800000000007e00000000000080000000000fe00000000000180000000000fc 0x780000000000fa00000000001f8000000001ffe00000000000f800000000000e000000000001000000000007e000000000002800000000001e000000000000000000000003e00000000000000000000000020000000000000000000000006))) (cond (Nat.blt k 92) (cond (Nat.blt k 90) (cond (Nat.blt k 89) 0x8000000000006000000000000800000000000200000000000180000000000020000000007ed800000000effe00000000000f80000000000060000000000010000000000006000000000001800000000005a00000000000d8000000000000 0x780000000000fe000000000000800000000000e00000000001f000000001dffe000000000000800000000000200000000000f800000000007e00000000000f800000000000600000000000080000000003fe00000000001d800000000003e) (cond (Nat.blt k 91) 0x380000000000d6000000000000000000000000e0000000000008000000001ffe000000000000800000000000000000000007f800000037fffe00000000000f800000000000200000000000380000000000000000000000038000000000006 0x3f8000000000002000000000000800000000000600000000000000000000007fc00000000ffef800000000000e000000000007800000000000600000000001f800000000007400000000000080000000000020000000000000000000000776)) (cond (Nat.blt k 94) (cond (Nat.blt k 93) 0x8000000000006000000000000800000000000a00000000000380000000000000000001fffff8000fffffdffe00000000000680000000000fe00000000000b8000000003ff600000000003e00000000000060000000000000000003fffffe 0x1800000000000400000000001f800000000003e000000001ffd80000000000000000000000018000000000000000000000001800000000003e0000000003ff800000000003c000000000000000000000000e00000000000380000000001fe) (cond (Nat.blt k 95) 0xff80000000000fe0000000000008000000000006000000003fff0000000000000000000000001800000000001e000000000000800000003ddf60000000000010000000000002000000000000800000000007e0000000000000000000000002 0x1800000000000200000000007f80000000000020000000077ff80000000ffffe000000000000800000000000e0000000000018000000000006000000000ff7000000000001e000000000001800000000000e000000000003800000000007e))))

private def rowBitsGroup6 (k : Nat) : Nat :=
  (cond (Nat.blt k 104) (cond (Nat.blt k 100) (cond (Nat.blt k 98) (cond (Nat.blt k 97) 0x380000000000020000001feffe800000000003600000000000000000000000060000000003fd800000000003a0000003c007f800000003fffe0000000000030000000001ffc0000000001d700000000007fe0000000000000000000000076 0x800000000001e00000000000180000000000060000000000008000000000002000000000000000000000000000000000001f800000000000200000000000f800000000007c00000000000f800000000001e000000000003800000000000e) (cond (Nat.blt k 99) 0x8000000007ffa000000000000000000000000e00000000000780000000000020000000007fd0000000000002000000000003800000000000a000000000007800000000000000000000000180000000000740000000001f00000000000000 0xff80000000003fe00000005ffff0000000000004000000000000000000000001e000000000000000000000007e000000000000800000000001c000000000002800000000001e00000000000180000000000000000000000fd800000000000e)) (cond (Nat.blt k 102) (cond (Nat.blt k 101) 0x5f800000000000200000000000380000000017de000000000003800000000000e0000000001f7800000000001e0000000000018000000000006000000000001800000000001e000000000003800000000000000000000007f8000000000000 0x1800000000000e00000000ff7f00000000000020000000000008000000000ff6000000000000800000000000600000000000580000000001fe000000001f778000000000002000000000000000000000000200000000000000000037ff7fe) (cond (Nat.blt k 103) 0x3f80000000000020000000000008000001f7f77c000000001fff800000000000200000000007e800000000000c00000000000080000000000fe00000000007f800000000000400000000003f80000000fdffe00000000001f0000000000006 0x800000000000e00000000000080000000007c40000000000038000000000002000000000007800000000000600000000000780000000000000000000000008000000000002000000000001800000000000000000000001f8000000000000))) (cond (Nat.blt k 108) (cond (Nat.blt k 106) (cond (Nat.blt k 105) 0x18000000003ff60000000007ff000000000000e000000000000800000000003e0000000001f1800000000001c00000000000f8000000007dfc00000000000100001ff7faefa000000000000000001fff77fe000000000000800000000000c 0x38000000000004000000000000800000000003e00000000003d8000000000014000000000000800000000000e0000000000010000000001dfe0000000001f7800000000feee00000000005c8000000000006000000000001800000000000e) (cond (Nat.blt k 107) 0xfff800000000001e0000000000038000000000000000000000007800000000000e000000000003800000000001e000000000001800000000000e000000000000000000000000200000000000380000000007f600000000000f8000000000002 0x380000000000020000000000fd800000000003e00000000000f800000000777e000000000001800000000000000000000000f800000000007e00000000000000000000007fc00000000000d800000000000e000000000000800000000007e)) (cond (Nat.blt k 110) (cond (Nat.blt k 109) 0x800000000000e00000000000d000000000000600000000000b8000000000006000000001fff800000000000200000000000100000000001fe00000000000f8000000003dfc00000000006f800000000001e0000000000000000000000006 0x1bb8000000000006000000000003800000000001e00000000000f800000000077e000000000000000000000000600000000007d80000000007de000000000001800000000000200000000000180000000007fe0000000001ff8000000000000) (cond (Nat.blt k 111) 0x1fff00000000007f00000000003ff8000000000000000000000000800000000001e000000000001800000000000600000000007f00000000006fe000000000000000000000000e0000000000010000000000006000000000000000000000003e 0x800000000007600000000000080000000001fe0000000000018000000001f7e000000000000000000000000e00000000000080000000001fa00000000000180000000000f600000000000780000000007fe00000000000f8000000000002))))

private def rowBitsGroup7 (k : Nat) : Nat :=
  (cond (Nat.blt k 120) (cond (Nat.blt k 116) (cond (Nat.blt k 114) (cond (Nat.blt k 113) 0x3ff780000000007fe00000000000f80000000000020000000000fd800000000000000000000000100000000003fa0000007ff7fd8000000000002000000000000000000000000600000000000000000000000020000000003ff800000000000e 0x1800000000007e000000007ff7800000000001e0000000003ff8000000000006000000000000000000000000000000000000d800000000007e0000000000010000000000002000000000000000007801dffe00000000003f800000000001c) (cond (Nat.blt k 115) 0xf800000000000000000000000080000000000fe000000007ffd8000000000000000000000000800000000000600000000000f800000000000600000000000f0000000000000000000000001000000001fffc0000000000000000000003ffc 0x1a80000000000000000000003ff80000000000fe0000000000018000000000002000000000003800000000000a0000000000008000000001ffe000000000001800000000000200000000000280000000000de000000000001000000000001e)) (cond (Nat.blt k 118) (cond (Nat.blt k 117) 0xfff800000007fffe0000000000018000000000004000000000001800000000000e0000000000008000000000fee0000000000000000000000004000000000000000000000000000000000007f800000000000600000000000180000003ffffe 0x3d7f000000000000e000000000007800000000003e00000000003780000000001fc00000000000f80000000000060000000000000000000000000000000003ffe800000000000200000000001f0000000000006) (cond (Nat.blt k 119) 0x7f800000000001e000000000001800000003fffe00000000000680000000000060000000000038000000000002000000000df7800000000001a000000000000800000000003e00000000000f800000000000000000000000380000000007fe 0xf8000000000006000000000000800000000003e00000000000000000017fdf7c00000000001f80000000000000000000000038000000000004000000000001800000000007a00000000000180000000003fa0000000077ff800000000003c))) (cond (Nat.blt k 124) (cond (Nat.blt k 122) (cond (Nat.blt k 121) 0x1800000000003e000000000001800000000000000000000003f80000000000040000000000000000000000006000000000000000000000000e0000000000ff800000000000200000000003c000000001efbe0000000000000000000001ffe 0xff80000000000360000000000070000000001fd4000000000000000000000003e00000000000080000000001fc0000000000000000000000000000000000000000000000000e00000000007f800000000fffe00000000001f80000000001fe) (cond (Nat.blt k 123) 0x3f80000000ffffc00000000001f800000000000200000000000380000000000060000000000370000000003f7e000000000003800000000007a000000000007800000000000000000000003d800000000000600000000000180000003f1fde 0x1f80000000003fe00000000003f8000000000dfe00000000003f80000000000fe000000000000800000000000000000000001f000000000003e000000000000000000000000e00000000000180000000000fe00000000003f80000000001fe)) (cond (Nat.blt k 126) (cond (Nat.blt k 125) 0x777ff000000000001e000000000003800000000000400000000001d800000000007e000000000000800000f77fdde00000000000780000000f7ffe000000000007000000000001e00000000000180000000000020000000000018000000000002 0x3feff800000000003a0000000000078000000000fde00000000000f000000000000e00000000001f000000000000e00000000007d80000000000020000000007f9800000000003c00000000001a800000000000200000000001f800000007fbd6) (cond (Nat.blt k 127) 0x3ff0000000000fde0000000000f70000000000076000000000001800000003f3fc0000000000018000000000002000000003eff800000000001e000000000000000000000001e0000000000000000000000016000000000001800000000003e 0x8000000000006000000000001800000000003e000000000007800000000007e000000000fbf80000000037fc0000000000018000000003ffe000000000007800000001abfa000000000006000000000000200000000000f8000000000002))))

private def rowBitsGroup8 (k : Nat) : Nat :=
  (cond (Nat.blt k 136) (cond (Nat.blt k 132) (cond (Nat.blt k 130) (cond (Nat.blt k 129) 0xf800000000001a0000000000030000000001ffe0000000000ff800000000000600000000001f800000003f00e000000000001800000000000c00000000001f800000000000e00000000079f8000000001dfc0000000007ff80000000003fe 0x60000000000000000000035dfe000000000000800000000000200000000001f800000000003c0000000000000000000007ffe00000000001b80000000003f600000000000380000000000020000000000018000000000006) (cond (Nat.blt k 131) 0x780000000000020000000000000000000000002000000000037000000000000000000000001f8000000000002000000000fe380000000000fe00000000007f000000000001e0000000000018000000000000 0x180000000003fe00000000003f800000000007c00000000000080000001fffde000000000001800000000f000000000000000800000000000600000000007f800000000001e000000000001800000000000400000000000080000000077fe)) (cond (Nat.blt k 134) (cond (Nat.blt k 133) 0x800000000000000000000000180000000001de000000000001000000000001e00000000000f800000000005c000000000fff800000000003e0000000077dd80000000003f6000000000000800000000007c0000000000018000000000016 0x7dffff800000000000e00000000f3ff80000000000020000000000fb80000000001fe00000000000080000000000000000000000018000000000dde00000000003f8000000000000000000000000800000000007e0000000001df0000000000036) (cond (Nat.blt k 135) 0x7d80000000001fe00000000003f800000000003c00000000007f00000000000000000000003ff000000000000400000000003f80000000000060000000001ff800000000000600000000001f800000000000200000000003f8000000000006 0x3a00000000000f800000000000600000000000f80000000000040000000000ff80000000efff60000000003ef800000000003e00000000007f800000000000600000000000f8000000000006000000000000000000000001e))) (cond (Nat.blt k 140) (cond (Nat.blt k 138) (cond (Nat.blt k 137) 0xd80000000000de000000017e1f80000005fffde00000000001e80000000000020000000003ff00000000000060000000000078000000007efe000000000003800000000000e00000000000780000000003fe00000000000f8000000000000 0x8000000000002000000000000800000000003e00000000000f800000000000200000000000780000000000de000000000000800000000000600000000003f80000000000be00000000000000000000000fe0000000000000000000000000) (cond (Nat.blt k 139) 0x3e00000000001f800000000001e0000000000038000000000002000000001fdf800000000003e000000000000800000000000c000000000001800000000000e00000000003f800000000007e000000000001800007e7fffbe 0x80000000003de000000000001800000000005e000000000003800000000007800000000000f80000000fffdc0000000000008000000000002000000000001800000000000200000000000f80000000000060000000000008000000000006)) (cond (Nat.blt k 142) (cond (Nat.blt k 141) 0x7f8000000000000000000000007800000000000e00000000000780000000001de00000000001f8000000000006000000000000000000000000200000000780000000000000020000000000008000000003bfe0000000000ff800000000fffc 0x300000000000040000000007dd8000000000000000000000000000000000000e00000000000d8000000000006000000007f7d8000000007dfe0000000000018000000000006000000000001800000000007e0000000000ff800000007febe) (cond (Nat.blt k 143) 0x800000000000400000000000f800000000001400000000000080000000000020000000000ff800000000fdfe0000000007df800000000001c00000000003f8000000000000000000000000800000000000400000000000000000000001fe 0x7f000000000000e0000000007df8000000000002000000000000800000000000e0000000003f180000000ffffe0000000000010000000000006000000000007800000000000e0000000000038000000000002000000000001800000000007a))))

private def rowBitsGroup9 (k : Nat) : Nat :=
  (cond (Nat.blt k 152) (cond (Nat.blt k 148) (cond (Nat.blt k 146) (cond (Nat.blt k 145) 0x1fff000000000001e00000000000f000000000001e00000000000000000000003fe000000000007800000000000000000000000e80000000000020000000000000000000000006000000000001800000000007e00000000001f00000000001fe 0xfe000000000003800000000001c000001f7ffff000000000000e000000000000000000000000000000000000180000000002fe000000000000800000000000a000000000003800000000000e0000000000008000000000002) (cond (Nat.blt k 147) 0x3e000000000000000000000000e00000000005f00000000001f6000000000000800000000001e00000000007f0000001fff75e000000000003800000000001e00000000000080000000000fe000000000001800000000000e 0xff800000000007e00000000001f800000000001e000000000000000000000001e0000000003ff800000000000200000000005f0000000ffffde0000000000f7800000000003e000000000003000000000001e00000000001f800000000007e)) (cond (Nat.blt k 150) (cond (Nat.blt k 149) 0x3bb800000000000e000000000007800000001fff600000000000f800000000000000000000007d800000000000200000000000f8000000001ffe0000000000ff80000000007fe000000003fff800000000000600000000000f000000000000e 0x1ff8000000000006000000000000000000000000200000000000000000000000f0000000000003800000000001e000000000001000000000007e000000000003800000000003e0000003fdfff8000000007be2000000000000000000000000c) (cond (Nat.blt k 151) 0x1fe00000000001f800000000001e00000000000b8000000000ffe0000000003f780000000000dc0000000001ff800000000000600000000001f800000000077e000000000003800000000000000000000000000000000dffdc 0xf8000000000000000000000017800000000001e00000000003f800000000003e0000000000008000000007bfe00000000000380000000007d000000000005f800000000001600000000000000000000000020000000001bf80000000ffffe))) (cond (Nat.blt k 156) (cond (Nat.blt k 154) (cond (Nat.blt k 153) 0x800000000001e0000000000008000000000016000000000000000000000000e0000000000ff800000000000e0000000000000000000000000000000000007800000003fffe00000000000080000000000020000000001fd8000000007d7e 0x1800000000007c0000000000018000000000002000000000001800000000003e00000000f5ff800000000005e000000000001800000000000600000000000d800000000000600000000001f80000000007fe0000000000008000000000002) (cond (Nat.blt k 155) 0xd800000000003e00000000001f800000000005e000000000001800000000003e00000003ff7f8000000007bfa00000000000f8000000000004000000000000800000000000200000000000f00000000000060000000000008000000000000 0x80000000003fe00000000000080000000001fe00000000000780000000000020000000000008000000000176000000003fdf000000000003a000000000001800000007fffe000000000000000000000003e00000000000780000001ff7fe)) (cond (Nat.blt k 158) (cond (Nat.blt k 157) 0x3df800000007ffa600000000001d800000000003e000000000003800000000001e000000000001800000001fff60000000007bf8000000007dfc00000000003a800000000001e000000000001800000000000e0000000075ff8000000000002 0x3800000000000400000000000d800000000000000000000000180000000000020000000007f7800000000001c00000000000f8000000000006000000000001000000000000600000000000380000000000060000001f001f8000000000f9e) (cond (Nat.blt k 159) 0x7ff700000000003fa000000000000800000000001e00000000000080000000000020000000000018000000000ff6000000000000000000000000600000000005f800000000000e00000000000180000000000000000000000008000000000000 0xfff7f800000000000000000000001f800000000001c000000000000800000001fffe0000000000010000000000036000000000000000000000001e00000000001f80000000000ee000000000000800000000000600000000000f800000000ff6e))))

private def rowBitsGroup10 (k : Nat) : Nat :=
  (cond (Nat.blt k 168) (cond (Nat.blt k 164) (cond (Nat.blt k 162) (cond (Nat.blt k 161) 0x3f8000000007c3a0000000003ff800000000000600000000001f80000000000140000000000078000000000004000000000003800000000000000000000007f8000000001ffe00000000000380000000000040000000000010000000000776 0x30000000000002000000000007800000000000c0000000000038000000003ffe000000000001000000000007e0000000777f700000000000060000000003cf8000000000002000000000000800000000000600000000007f8000000000006) (cond (Nat.blt k 163) 0x800000000000e00000000001d800000000ffde00000000001f800000000007c000000000000800000000000200000000001f800000000017c000000000001800000000003e000000000003800000000000e0000000000038000000000016 0xfc00000000005f800000000001e000000000007800000000001600000000000180000000000fa000000000001800000000002e000000000000800000000007e00000000000000000000000fc00000000007d800000000001e)) (cond (Nat.blt k 166) (cond (Nat.blt k 165) 0x38000000003fde00000000001e800000000000600000000000f800000000000600000000000300000000001fc00000000000700000000000f60000000000000000007fffffc000000000000000000000003e00000000005f000000001ffde 0x800000000000e000000000003800000000000200000000000000000000000060000000ff77f80000000007fe00000000000380000000000020000000000158000000003fea000000000003800000000000000000000000f800000000000e) (cond (Nat.blt k 167) 0x78000000000000000000000003800000000005e00000000001f8000000000006000000000037800000000001e000000001fff80000000ffffe000000000003800000000000200000000007f80000000007fe0000000000ef8000000000000 0x77e0000000001fe800000000007e00000000000f000000000006e0000000000ff800000000000600000000000380000000000fe0000000003ff800000000007e00000000003e80000000001fe00000000003f80000000001fa))) (cond (Nat.blt k 172) (cond (Nat.blt k 170) (cond (Nat.blt k 169) 0x7800000000000000000000007f800000000000000000000007d800000000001e000000000001800000000000400000000003f800000000000e000000000000000000000000e00000000000e800000000001e0000000000018000000000000 0x1fff8000000000006000000000000000000000000e00000000000180000000001fe00000000000f800000000001e000000000dfd800000000000200000000003c0000000000036000000000000800000007dffc000000000003800000000003e) (cond (Nat.blt k 171) 0x80000000000000000000001778000000000000000000001d758000000000000000000000000000000000007c00000000000180000000000060000000000000000000000000000000000000800000000001e0000000000000000000001ffe 0x78000000000ffe000000000003800000000000000000000003f8000000000002000000000001000000000001e00000000000000000000000020000000000ff80000000007fe00000000000000000000000fe000000001fff8000000000000)) (cond (Nat.blt k 174) (cond (Nat.blt k 173) 0x800000000000e00000000000f800000000001e000000000005800000000007a0000000003ff800000000000000000000007d800000000003e0000000000ff8000000000000000000001efe800000000000c0000000000008000000000006 0x3e0000000000008000000000002000000000000800000000000600000000000180000000000020000001fffff800000000007e00000000000780000000001fe000000000000800000000000e0000000001ff800000000ebfe) (cond (Nat.blt k 175) 0x1d8000000007ffc0000000007ee800000000003e0000000000000000000001ffe00003fdfffff800000003fdfe0000000000000000000003ffe000000000001000000000003e0000000003ff8000000000002000000000000800000000001e 0x3f000000000037e0000000000008000000000006000000000f7f800000000000200000000003f800000000003e000000003fff800000000000e00000000003f8000000000000000000000003800000000007e0000000003ff800000000005e))))

private def rowBitsGroup11 (k : Nat) : Nat :=
  (cond (Nat.blt k 184) (cond (Nat.blt k 180) (cond (Nat.blt k 178) (cond (Nat.blt k 177) 0x7e0000000000010000000003ff4000000000000800000000003e00000000000000000000000fe00000000000f8000000000000000000000000000000001fffe00000000000000000000000020000000000078000000000002 0x38000000000002000000000007800000000f87e0000000000038000000000006000000000000000000000001e00000000000080000000007fc000000000007800000000000000000000000780000000000000000000000038000000000002) (cond (Nat.blt k 179) 0x80000000001fc000000000007800000000fffe00000000000180000000005fe00000000000780000000000de000000000000000000000000e00000000003d8000000001ffe000000000001800000000000200000000001f800000000005e 0x7fff60000000000008000000000006000000000000800000000000e0000000000018000000bfffbe00000000001f000000000007a00000000001e8000000001ffe0000000000000000000000002000000000000000000000003e)) (cond (Nat.blt k 182) (cond (Nat.blt k 181) 0x7800000000000e0000000001ff80000000077e600000000001f80000000005fe00000000000080000000003fc000000000006800000000000000000000000080000000007ee000000000003800000000000600000000003f000000000000e 0x80000000003de0000000000fd80000000ed8fe000000000007000000000000200000000000f8000000000078000000000000800000000000000000000000780000000000de000000000007800000000000200000000000d0000000000006) (cond (Nat.blt k 183) 0xfd800000007fbfe00000000000f00000000000060000000000018000000fffdfe000000000007800000003ffd6000000000000000000000000c0000000007ff800000000007e0000000000000000000000016000000000007800000000017e 0x1800000000000a000000000006800000007fddc00000000001f8000000000004000000000000800000000000e000000000000800000003fffe00000000001f80000000000d60000000000fd800000000003e0000000000038000000000002))) (cond (Nat.blt k 188) (cond (Nat.blt k 186) (cond (Nat.blt k 185) 0x8000000000006000000000000800000000000a00000000000780000000000000000000000018000000000016000000000001800000000000a0000000000ff80000000000020000000000f7800000000007e000000000000800000000007e 0x4000000000007800000000075e000000000000000000000000200000000003f800000000000000000000000180000000000000000000077f58000000000006000000000373800007ffff7fe00000000000080000003ffff6) (cond (Nat.blt k 187) 0xef800000000000e0000000000038000000000006000000000000800000000000600000000000000000000001dc00000000003f8000000000002000000000000800000000003a0000000000018000000000000000000000001800000000001e 0x2e0000000000038000000000f9e00000000003f8000000000006000000000000800000000001e00000000001f8000000000002000000000003800000000000a0000000000078000000000000000000000007800000000fb66)) (cond (Nat.blt k 190) (cond (Nat.blt k 189) 0x8000000003ffe00000000007f8000000000002000000000fff800000000000a0000000000000000000003ffe000000000000000000000006e000000000005800000000003c000000000007800000000003a0000000000000000000007f7e 0x800000000000600000000000180000000003fe0000000000000000000000002000000000003800000000000e00000000005d800000000001e000000007d7f000000000007a000000000000000000000001e00000000003f800000000000e) (cond (Nat.blt k 191) 0x3ff8000000000006000000000007800000000000600000000000180000000007fc00000000000080000000000020000000000000000000000006000000007dff800000000001e00000000000000000000000fe0000000007f780000000007fe 0x800000000000e000000000001800000000035c00000000000f800000001ddfc00000000007f000000000007c00000000f7f7800000000001e0000000007ff800000000000200000000000180000000007f60000000000008000000000000))))

private def rowBitsGroup12 (k : Nat) : Nat :=
  (cond (Nat.blt k 200) (cond (Nat.blt k 196) (cond (Nat.blt k 194) (cond (Nat.blt k 193) 0x8000000000fde000000000001800000000000200000000001f80000000001e0000000000002800000000001e00000000007780000000000000000000000018000000003f3e00000000000f800000000000e000000000077000000000001e 0x7800000000000200000000000180000000001e000000000001f800000000000e000000000000000000000000e000000000000800000000007c0000000000000000000000004000000000000000000003fffe0000000000038000000000002) (cond (Nat.blt k 195) 0x3fffff800000000003e0000000000170000000000006000000000001800000000007e000000000000800000000000200000000001d800000000001c000000000fdf800000000003c000000000000800000000001e0000000000008000000000006 0x1800000000000600000000006f800000000001c000000000000000000003ffd60000000000038000000007fe600000000001f800000000000200000000ffff0000000000000000000000000800000003f7f60000000000008000000000002)) (cond (Nat.blt k 198) (cond (Nat.blt k 197) 0x18000000000000000000000000800000f7ffddc000000000ff780000000000fe00000000000380000000001d4000000000003800000000003e00000000001f800000000007e000000000003800000001fffc000000000007800000000001e 0x70000000000006000000000000800000000000e000000000077800000000001e000000000000000000000003e0000000001f78000000000000000000000000000000000005e00000000000080000000000020000000017ff80000000000fe) (cond (Nat.blt k 199) 0x580000000000de0000000000038000000000000000000000001800000000000e000000000ffb80000000001fe0000000000038000000000006000000000000000000000003a00000000000f80000000000020000000000008000000000002 0x7800000055fd5e00000000007f80000000000ba000000037dfd0000000000ffe000000000000000000000017600000000001f800000000037e00000000003d800000000000e00000000000180000000007aa00000000001f800000003cffe))) (cond (Nat.blt k 204) (cond (Nat.blt k 202) (cond (Nat.blt k 201) 0x780000000000000000001fffff80000000f7ff6000000000000000000000000e00000000000100000003ffffe00000000000080000000000000000000002ff800000000000600000000000000000000000020000000005ff800000000000e 0x18000000000002000000000003000000000000200000000000000000000000060000000000000000000001e7e000000000001800000001ffde0000000000fe000000000000e00000000000080000000000020000000000008000000000002) (cond (Nat.blt k 203) 0x3800000000000000000000000080000000000740000000000000000000007ffe000000000007800000000001c0000000000008000000007bfe0000000000018000000000002000000000000000000000003e000000000007800000000fffe 0x3e00000000000060000000000008000000000002000000000000800000000007e00000000ffff800000000003e0000000000038000000000006000000000002800000000000600000000000280000000000020000001ffdff800000000006e)) (cond (Nat.blt k 206) (cond (Nat.blt k 205) 0x1800000000000400000000000000000000007fc000000000003800000000002e00000000000f8000000000002000000000000000000000001e00000000000f8000000000006000000000001800000000000000000000003d80000000003c6 0x1ff80000000000060000000000000000000ffff5e00000000001f800000000000600000000000380000000001fe00000000003780000000000020000000077d5000000000000e000000000f5f800000000003e0000000000f5800000000000e) (cond (Nat.blt k 207) 0xe0000000000dd000000000000000000000000180000000003fe00000000001f80000000001fa000000000000800000000003e00000000000f8000000003ffe00000000000380000000000020000000000000000000003ffe 0xd80000000077fe000000000bfb800000000000e0000000000008000000001ff000000000001f00000000000020000000000fd80000000000fe0000000000008000000000002000000000003800000000000c000000000003000000000fffe))))

private def rowBitsGroup13 (k : Nat) : Nat :=
  (cond (Nat.blt k 216) (cond (Nat.blt k 212) (cond (Nat.blt k 210) (cond (Nat.blt k 209) 0x18000000007e0400000000001f800000000001e00000000000180000000000060000000003ff800000000003e00000000001f8000000000006000000000078000000000037600000000000380000000000000000000000018000000000dfc 0x3ffd80000000003fe00000000000180000000000040000000000ef800000000000200000000000f000000000000600000000000080000000001fe0000000007ef80000000003fe00000000001f80000000000020000000000018000000000002) (cond (Nat.blt k 211) 0x7800000000000000000000000380000000000040000000000dd8000000000002000000000003800000000001e000000000000000000000000000000000000780000000000fe00000000000f000000000000e000000000000000000000001e 0x8000000000006000000000001800000000000200000000000080000000001fe000000000003800000000007e00000000001f800000000003e0000000000038000000000002000000003fff000000000000e0000000000070000000000002)) (cond (Nat.blt k 214) (cond (Nat.blt k 213) 0x5600000000000f80000000000060000000001d7800000000001e0000000006fe800000000000000000000003f80000000007fc0000000000000000000000006000000000001800000000000e00000000007f8000000003ffe 0xf8000000001afa00000000000000000000007f60000000000000000000003bee00000000000000000000000060000000003c0800000000000600000000000080000000003f2000000000000800000000000600000000000080000000000f6) (cond (Nat.blt k 215) 0x17e00000000000180000000003fe000000000000000000007fffa00000000000f800000000003e000000000000800000000001c000000000000000000000000000000000003f80000000000020000000000f78000000000002 0x380000000000fe000000000000800000000000a00000000000f800000000007e0000000000000000000000006000000000000800000000007e00000000000080000000003fe000000003fbf80000000000040000000000ff8000000000006))) (cond (Nat.blt k 220) (cond (Nat.blt k 218) (cond (Nat.blt k 217) 0x1800000000000200000000000000000000000060000000007ff80000000000020000000003ff8000000000006000000000007800000000003e000000000003800000000007e00000000000f800000000000e0000000000078000000001f7e 0x2000000000000800000000000200000000000080000000003fe00000000005d80000000ff3fe000000000000800000000000e000000000001800000000003e00000001ffff0000000000004000000000007800000001fffe) (cond (Nat.blt k 219) 0x7e00000000000f8000000000002000000000000000000000001e00000000000080000000000060000000000010000000000002000000000001800000000000a0000000000018000000003ffe0000000000010000000000006 0x3800000000003e00000000000180000007ffffc00000000000f80000000000020000000000008000000000000000000000003800000000001e0000000000018000000007fdc00000000001f800000000000600000000003f8000000000006)) (cond (Nat.blt k 222) (cond (Nat.blt k 221) 0xd8000000fffffe00000000000f800000000000200000000000080000000001fe0000000000ff800000000007e00000000007f800000000001e000000000001800000000007e00000000000000000000003fe000000000003800000000000e 0x800000000007e000000000001800000000001e0000000005df0000000000eee000000000007800000000000e0000000000018000000001bfe000000007dff800000000001e00000000000000000003fffbe0000000000000000000000006) (cond (Nat.blt k 223) 0x3000000000000e0000000000078000000000000000000000000800000000037600000000000180000000000fe00000000000000000000000de0000000001ef000000001babe000000000007000000000001e00000000000780000000f3f7e 0x800000000000200000000000080000000000fe0000000000078000000000002000000000000800000000000200000000001f800000000000e0000000001bf80000000017fc00000000005f800000000000e000000000003800000000007e))))

private def rowBitsGroup14 (k : Nat) : Nat :=
  (cond (Nat.blt k 232) (cond (Nat.blt k 228) (cond (Nat.blt k 226) (cond (Nat.blt k 225) 0x5ff8000000000006000000000000800000000000200000000000000000000003f600000000000000000000000020000001fffdf800000000007e000000001fff80000000003f60000000000fe800000000001e00000000003f80000000001fe 0x7f80000000000360000000000008000000000002000000000001800000000000600000000003d000000001fffc0000000007ff80000000007fe0000000000de80000000000000000000000008000000000fde0000000003bf8000000000000) (cond (Nat.blt k 227) 0x37800000000001e000000000007800000000000200000000000000000000000020000000000018000000000000000000000000800000000001c0000000003f000000000000000000000000038000000000076000000000007800000000000e 0x8000000000000000000000001800000000002e000000000001000000000005c000000000000800000000000000000007ffff800000000001e00000000000080000000001fe000000000fdf800000000000200000000000380000000000f6)) (cond (Nat.blt k 230) (cond (Nat.blt k 229) 0x3f7e00000000001f800000000000e00000000003780000000007fe00000000003f800000000000200000000000980000000003de00000000000f80000000003ce000000000001800000000001e0000000000d70000000000000 0x5800000000fffe00000000000d8000000000fde00000000000000000000001fe00000000000f800000000001e000000000000000000000f9fe0000001fffff8000000000006000000000007800000000000200000000000780000000ffffe) (cond (Nat.blt k 231) 0x3e00000000007f800000000001e000000000001800000000000000000005ffd780000000000060000000003ff800000000017200000000007f8000000000006000000000001800000000000e0000000000000000000000006 0x1f8000000001f9e000000007fff8000000000002000000000003800000000007e00000000000380000000000fa000000000001800000000f7de000000000001800000000000c000000000000000000000001e0000000000018000000000076))) (cond (Nat.blt k 236) (cond (Nat.blt k 234) (cond (Nat.blt k 233) 0x7fd800000000000200000000005f800000000003600000000000f8000000000006000000000000000003fffff5c000000000ffb8000000000ff60000000000008000000000ffe00000000000780000000000020000000003ff800000000001e 0x1e0000000001ff8000000000006000000000000000000000001e00000000003f80000000005dc000000000003800000000000200000000001f800000000f7fe0000000000078000000000002000000000001000000000001e) (cond (Nat.blt k 235) 0x78000000000006000000000001800000000000e000000000000000000000002e00000000000f800000000001c00000000000000000000001fe0000000001ff80000000003fe0000000001f580000000001e00000000000018000000000002 0x3800000000000200000000000f80000000000060000000000038000000000002000000000000000000000007e000000000001000000000000c0000000000038000000000002000000000000800000000fd740000000000078000000003ffe)) (cond (Nat.blt k 238) (cond (Nat.blt k 237) 0x7ddfc0000000000038000000000002000000000000800000001fdfc000000000000800000000000600000000000f80000001f9ff600000000000000000000001dc000000000001000000000000200000000000080000000000fe 0x3800000000005e000000000003800000000000e0000000000008000000000016000000000163800000000001e0000000000f0000001ffffdfe00000000003f800000000001e0000000000008000000000002000000000f7f800000000003c) (cond (Nat.blt k 239) 0x3fff70000000000002000000000fff000000000003e00000000007580000000000fe000000000001800000000000e000000000001800000000000e000000000000000000000000e00000000000180000000000fe0000000000018000000006fee 0x1800000000000200000000003f8000000000002000000000000800000000000200000000077d80000000003be0000000007ff800000000007e000000000fff80000000000680000000000038000000000006000000003fff8000000000002))))

private def rowBitsGroup15 (k : Nat) : Nat :=
  (cond (Nat.blt k 248) (cond (Nat.blt k 244) (cond (Nat.blt k 242) (cond (Nat.blt k 241) 0x80000000003fe000000000000800000000000c0000000001dd80000000000040000000000078000000000006000000000000800000000000200000000000000000000003f600000007ffff800000000001e000000000001800000000001c 0xf80000005ffdfe000000000003800000000000e000000000000000000000007c0000000000000000000001ffe000000000000000000000000600000000001f000000003fdfe00000000001780000000007fe00000000000f8000000007ffe) (cond (Nat.blt k 243) 0xf80000000000fe00000000003f0000000000006000000000000000000000003e0000000000008000000000006000000000000800000000007e00000000003f80000003fffde0000001fffff800000000ff7e0000000003ff8000000000006 0x3800000000007e00000000000380000000fefee0000000000008000000000df400000000007f800000000003e00000000003f80000000003fe00000000001f00000000007fe0000000001f78000000000016000000000001000000000000a)) (cond (Nat.blt k 246) (cond (Nat.blt k 245) 0x180000000001e00000000003df800000000000e000000000000000000000001e000000000000800000000fffe00000000000780000000003fe000000000001800000000001400000003fff780000000000020000000000010000000000006 0xf800000000000200000000003f800000000000200000077fdff80000000000f600000000000180000000000fe000000000001800000000001200000000003f800000000007e0000000001fd00000000007de0000000007fb80000000001fe) (cond (Nat.blt k 247) 0x1f80000000003fe0000000000000000000007ffe0000000000078000000000ffe00000000000f800000000000200000000000180000000000040000000000000000000000054000000000000800000000007e000000000000800000000001e 0x3e000000000001800000000000200000000001e8000000000000000000000000800000000001e00000000003f800000000000e00000000002f800000000ff7e00000000001f8000000000002000000000001800000000001e))) (cond (Nat.blt k 252) (cond (Nat.blt k 250) (cond (Nat.blt k 249) 0x78000000000002000000000000800000003fffe0000000000000000000007f7e000000000000000000000000200000001ffff8000000000002000000000037800000000000600000000001f8000000000000000000000000000000000000e 0x1f80000000001fe0000000000000000000000000000000000001800000000001e00000000003780000000000000000000000ff800000000000e0000000000ff00000000003ea00000000000780000000000fe0000000000d7800000000000e) (cond (Nat.blt k 251) 0x7dfc000000000000800000000000000000000000f800000000000000000007ffff8000000000006000000000001800000000000e00000000001f8000000000ffe000000000000000000000007e00000000000180000000e8efa 0x800000000005600000000000000000000007fe00000000000f800000000007e0000000000df0000000000ffe0000000000018000000000006000000000000800000000001e00000000000000000000000fe00000000000f800000000001e)) (cond (Nat.blt k 254) (cond (Nat.blt k 253) 0x1e800000000003800000000000080000000000fe0000000000000000000000006000000000003800000000003c00000007ffff80000000000020000000ffffb800000000007e00000000001f00000000000fe00000000000000000000003fc 0x600000000003e00000000000040000001fffff800000000007e000000000001800000000000600000000000f00000000000060000000007ff8000000000016000000000003800000000ec7a000000000001800000000003e) (cond (Nat.blt k 255) 0x6fffe00000000003d800000000001e000000000001800000000000e00000000000000000000001fe000000000007800000000001e0000000000028000000000000000000000000800000000001e000000003fff80000000000fe 0x3800000000000200000000001e800000000000200000000000d80000000003fe00000000003f800000000000e0000000000008000000057fec00000000000380000000017fc000000000007800000000000200000000003f800000001fff6))))

private def rowBitsGroup16 (k : Nat) : Nat :=
  (cond (Nat.blt k 264) (cond (Nat.blt k 260) (cond (Nat.blt k 258) (cond (Nat.blt k 257) 0xf8000000000006000000000003800000000000600000000000780000000000fe0000000000fd80000000001fe00000000ffff8000000000006000000000003800000000007e0000000003ff0000000000002000000000003800000000000e 0x6000000000fff80000000000fe000000000000800000000000600000000000080000000000000000000007fc000000000003e00000000001d800000000000000000000000180000000000000000000000078000001dfeff4) (cond (Nat.blt k 259) 0x800000000005e000000000007800000000000600000000003f800000000001a000000000003800000000000e0000000000078000000000000000000000000000000000000200000000000f80000000003fe0000000000018000000000002 0x3800000000000600000000000380000000001fe00000000003f800000000000e00000000000f800000000007600000000000180000000017f60000000007ef80000000007ee000000000000000000000000600000000003f800000000000e)) (cond (Nat.blt k 262) (cond (Nat.blt k 261) 0x7df80000000003fa000000000000000000000000200000000000380000000001e0000000000000000000000000e0000003e7fff0000000000f8e000000000001800000000007c0000000000038000000007f3c0000000007d7800000000000a 0xfd80000000000060000000000000000000007ffe00000000007580000000000000000000000008000000007c0e000000000001800000000007e00000000017f8000000037dde000000000003800000000003e000000000000800000000000e) (cond (Nat.blt k 263) 0x7800000000001e00000000007f80000000003fe000000000007800000000003e000000000000800000000001e00000000000f800000000001e000000000000800000000003e00000000000180000000000000000000000008000000003ff6 0xff8000000000002000000000000000000000000200000000000100000000000fc00000000000080000000000060000000000ff80000000000060000000000018000000001ffe0000001df7ff8000000fffffe0000000000018000000003776))) (cond (Nat.blt k 268) (cond (Nat.blt k 266) (cond (Nat.blt k 265) 0x800000000000600000000000f8000000000006000000000001000000000000200000000000100000000007fe00000000000f8000000000002000000000001800000000003a00000000000180000000007fe000000000003800001ffffffe 0x1800000003fffe0000000000ff800000000000000000000000180000000000020000000000000000000000006000000000000800000000003e000000000000000000000003e0000000001ff800000000000600000000002f8000000000006) (cond (Nat.blt k 267) 0x780000000001df80000000000fe000000000000000000000000e00000000000000000000000fe00000000000000000000000fe0000000003ff8000000000006000000000000800000000000e00000005fff78000000000006 0x3f8000000000006000000000001800000000000200000000001f80000000000d600000000000180000000001fe00000000003f8000000000074000000000037800000000001e000000000003800000000001e000001fdffff8000000000016)) (cond (Nat.blt k 270) (cond (Nat.blt k 269) 0x3b800000000fefe000000000001800000000000000000000000000000000000000000000000078000000000ffe00000000000000000000001de000000000001800000000001e000000000003800000000000e000000000003800000000000e 0xffd60000000000018000000000002000000000003800000000003e000000000003800000000000e0000000000000000000000002000000000003800000000001e00000000000380000000000000000000000038000000000006) (cond (Nat.blt k 271) 0x1ffe0000000000000000000000000000000000007800000000000e000000000efb800000000001e00000000000180000000000060000000006be000000000000200000000003f800000000000e000000000003800000000001e 0x1800000000000c000000000000800000000001e000000000000000000003fffe00000000001f8000000000004000000000007800000000000200000000000f000000000000400000000000180000000000060000000000000000000000002))))

private def rowBitsGroup17 (k : Nat) : Nat :=
  (cond (Nat.blt k 276) (cond (Nat.blt k 274) (cond (Nat.blt k 273) 0x800007c17f7de00000000007d800000000001e00000000000000000000001fe000000000001800000000000200000000001a800000000003600000000000380000001ffbfa00000000000380000000000060000000000008000000000006 0x380000000000020000000000ff800000000003e000000000000000000000000e0000000000000000007ffffdc000000000017800000000000200000000000f8000000000006000000000001800000000000e0000000000018000000000002) (cond (Nat.blt k 275) 0x3ffd800000000000000000000000180000000000020000000000f38000000000006000000000003800000007fffe00000000000780000000000060000000003ff800000000000600000000000080000000000de00000000001f8000000000006 0xf800000000000000000000000380000000000fe000000000000800000000003e0000000000038000000001dfc00000000000f800000000000000000000001f800000000007e0000000ff1ff80000000000060000000000008000000000054)) (cond (Nat.blt k 278) (cond (Nat.blt k 277) 0x1fdffdf800000000000600000000000780000000003fe00000000001d00000000000020000000000000000000000fde00000000000080000000007c0000000000003800000000000000000007f7ff800000000000600000000000f8000000000ffe 0x1f8000000000016000000000007000000000000600000000001d80000000003fc0000000000038000000000002000000000000000000000000600000000000f0000000000000000000000003800000000007e000000000000800000000000e) (cond (Nat.blt k 279) 0x1d00000000001ffe00000001fff780000000017fe000000000001800000000000200000000003f800000000000c0000000000000000000000000000000000000000000003ffde000000003fff80000000000020000000000f7800000000171e (cond (Nat.blt k 280) 0x1ff800000007fffe00000000000000000000000fe000000077fff8000000000006000000000001800000000000600000000007d800000000000200000000001f000000000000200000000001f80000000000fe000000001fff800000000007a 0x7fe))))

def rowBits (i : Nat) : Nat :=
  let k := i / 16
  ((cond (Nat.blt k 281) (cond (Nat.blt k 144) (cond (Nat.blt k 64) (cond (Nat.blt k 32) (cond (Nat.blt k 16) (rowBitsGroup0 k) (rowBitsGroup1 k)) (cond (Nat.blt k 48) (rowBitsGroup2 k) (rowBitsGroup3 k))) (cond (Nat.blt k 96) (cond (Nat.blt k 80) (rowBitsGroup4 k) (rowBitsGroup5 k)) (cond (Nat.blt k 112) (rowBitsGroup6 k) (cond (Nat.blt k 128) (rowBitsGroup7 k) (rowBitsGroup8 k))))) (cond (Nat.blt k 208) (cond (Nat.blt k 176) (cond (Nat.blt k 160) (rowBitsGroup9 k) (rowBitsGroup10 k)) (cond (Nat.blt k 192) (rowBitsGroup11 k) (rowBitsGroup12 k))) (cond (Nat.blt k 240) (cond (Nat.blt k 224) (rowBitsGroup13 k) (rowBitsGroup14 k)) (cond (Nat.blt k 256) (rowBitsGroup15 k) (cond (Nat.blt k 272) (rowBitsGroup16 k) (rowBitsGroup17 k)))))) 0) / (2 ^ (50 * (i % 16)))) % 1125899906842624

private def rowOffsetGroup0 (k : Nat) : Nat :=
  (cond (Nat.blt k 8) (cond (Nat.blt k 4) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 0x152029004f009600ea01c8036806900be016c01f8038006a00340028000 0x24c047807d80f5000003d007600ea01ce038006e00c1017802d005780ac) (cond (Nat.blt k 3) 0x35806980d181a1030005c80b8016b02d2059c0b1815f02a405380a4012a 0x420000010501fe03fa07f00fb81f403c0077400001db037806d80d781ae)) (cond (Nat.blt k 6) (cond (Nat.blt k 5) 0x4dc092c12502470486090011d822b0452088010e821b042e085810a8213 0x5860b0415d02b2055e0a94152029805240a44144828404fa000013c8275) (cond (Nat.blt k 7) 0x6440c7c18002ff05fc0bdc17a800005e80bc817382e405be00001690000 0x71600001c1038107000df41bc037706ac0d541a58000068e0cd41938326))) (cond (Nat.blt k 12) (cond (Nat.blt k 10) (cond (Nat.blt k 9) 0x818102820483ff07f00fd01f703e507c60efc1d803ad07540e6c1c70000 0x122c2440483090011f423b046208a01124220042d085610a8211041d) (cond (Nat.blt k 11) 0x9a6133800004cd098012e425b84b20962129c24d8492092200002480000 0xa3e147028d05160a1614242820500000013ec27684e409ba136826c84d5)) (cond (Nat.blt k 14) (cond (Nat.blt k 13) 0xb2816442c305840b0015f02b205520aa215402a7054b0a6614a82908520 0xbf400002fb85f30bd417a42f105ca0b8616e000005b20b56169c2d3059e) (cond (Nat.blt k 15) 0xcaa191832286330c6418a4311061e0c3a186c30d06090c0e181830205ff 0xd1c1a343438682000019e433c06750ce219b033486600cbc197432b0000))))

private def rowOffsetGroup1 (k : Nat) : Nat :=
  (cond (Nat.blt k 24) (cond (Nat.blt k 20) (cond (Nat.blt k 18) (cond (Nat.blt k 17) 0xdd81b5c36886c70d861b0436006bb0d721ad435780000d5a00003500697 0x1cd039987310e5c1ca038f871a0e281c3c000070b0e081be037b86f2) (cond (Nat.blt k 19) 0xf1a1e1c3c3077f0ee81dc43b6076a0ecc1d8c3b107610eb01d503a18740 0x1fa03f107de0fae00003e907c00f761ebc3d307a30f3a1e6c3cc8797)) (cond (Nat.blt k 22) (cond (Nat.blt k 21) 0x10a421240000846000020d8419882f105c20a440f881010181ff83fe87f1 0x11182224441087c10f6000043a887200000000432885e10b621604298000) (cond (Nat.blt k 23) 0x11ac233846588c71188230445b88b6116022bc00008ad115622a44528890 0x12c4253c4a6894b129425040000931124c247848d09141210240447e88f7))) (cond (Nat.blt k 28) (cond (Nat.blt k 26) (cond (Nat.blt k 25) 0x136026b44d600001346267c4cd099513222640000097412e425a84b40963 0x140e28185018a00000027fc4fb89f6000000004f989f213e2277c4ea09cd) (cond (Nat.blt k 27) 0x14b829305238000148828f851e0a3a146828cc5138a19141c00005068a0a 0x15702a9c5500a9c15362a5c5440a85150229fc5390a7114e029b05328a63)) (cond (Nat.blt k 30) (cond (Nat.blt k 29) 0x15da2ba45730ae015be2b7456c0ad5159c2b285630ac515842b0455e0abb 0x166c2ccc5978b28164e2c9458f000016362c345800afe00002bf457a8af3) (cond (Nat.blt k 31) 0x17182e285c48b8016f22dcc5b38b5e16a82d245a20b4316822d0059f0b3b 0x17d82fa45f3000000002f945e88bcc17942ef05da8bb317502e7c5ca8b92))))

private def rowOffsetGroup2 (k : Nat) : Nat :=
  (cond (Nat.blt k 40) (cond (Nat.blt k 36) (cond (Nat.blt k 34) (cond (Nat.blt k 33) 0x18ac31440000c4c188a30d46188c22183200006098c0d181030086008bf2 0x196c32d06560cab194c326c6488c89190e31f463d8c7a000031c062d8c5a) (cond (Nat.blt k 35) 0x1a3e000068e0d1b0000000068a8d0819fa33e867c0ced19a6330065f0cb8 0x1b1036046be8d6d1ac2357c6aa0d4d1a7034dc6960d291a5000006918000)) (cond (Nat.blt k 38) (cond (Nat.blt k 37) 0x1b9c37306e50dc61b8000006de0dba000036c06d68da91b5036906cf0d9c 0x1bfa37f00000df5000037d06f880001be000006f60ddd1baa37446e80000) (cond (Nat.blt k 39) 0x1cf039d80000e681cac39507278e4a1c7638bc7120e211c1e38387030e00 0x1d6c3ad47598eb11d5c3a7c74b8e951d183a0c7410e7e1cfa000073d8e79))) (cond (Nat.blt k 44) (cond (Nat.blt k 42) (cond (Nat.blt k 41) 0x1e2e3c347858f081e0a3c1077c8eef1db83b547698ed11d9c3af875e8ebc 0x3de47b88f671eb63d647a50f491e743cd879a0f291e4c3c9478f0000) (cond (Nat.blt k 43) 0x1f403e707cb80001f2a00007c90f8d00003e307c3800000003e107bf8f7d 0x1ff43fd87fa0ff01fca3f887ed00001fa63f387e400001f8a3f107dd8fb0)) (cond (Nat.blt k 46) (cond (Nat.blt k 45) 0x206e40b081580002052000081380002040407880a1011201a40200001003 0x21324250848107f20e441b0831800020c4417482d905920a4413c0001038) (cond (Nat.blt k 47) 0x21e443a887490e021bc437486e10db21a2434086510c800004310853109b 0x228e0000000114422864504896912c2254449488c9118221e43ec87c0000))))

private def rowOffsetGroup3 (k : Nat) : Nat :=
  (cond (Nat.blt k 56) (cond (Nat.blt k 52) (cond (Nat.blt k 50) (cond (Nat.blt k 49) 0x234e46888ce918d2318462c8c4118122fa45a08b2916422b845408a6114b 0x23d247988f111d923ae474c8e491c4238246fc8dd91b9236846c88d891ad) (cond (Nat.blt k 51) 0x917922e2442487090b91ff23f647e08fa11f2000047c48f791ec 0x251a4a20938926f24d649a892f125a24b0493c9231244248648dc9191230)) (cond (Nat.blt k 54) (cond (Nat.blt k 53) 0x25b44b6096b92ce259a4b1496092bd00004ae895592aa25524a9094b9294 0x26700000997932b26464c7c98e9315261e4bfc97d92f325e04bb097512e2) (cond (Nat.blt k 55) 0x272e4e549c9138e270a4dec9bb937500004dc49ad135926aa4d0c9a0933c 0x279e4f3400013c727804ef49de13b927624e8c000139f27384e689cc9398))) (cond (Nat.blt k 60) (cond (Nat.blt k 58) (cond (Nat.blt k 57) 0x283c506ca0c140c000050189ff13fa27ec4fd49f993f127d84fa09f313d5 0x28de51b0a30145828ae5158a290000289a5104a1f942f285450900001422) (cond (Nat.blt k 59) 0x29bc0000a6c14d129a05328a6114c0296c52a8a52949a292c5210a40947b 0x2a640000a96152100005450a89950a2a0e53eca7a94ed29d653a400014e5)) (cond (Nat.blt k 62) (cond (Nat.blt k 61) 0x2ad05594ab1155d2aae5558aaa95522aa0551800015452a7e54e8a9b1535 0x2b8056f8add95b12b5e56b8ace15952b2855fcabd957a2af055d8000156f) (cond (Nat.blt k 63) 0x2c0257f4af815ea2bd2579caf295db2bb4575caeb15d52ba65748ae795c4 0x2cc25938b2316412c6258b0b1596282c4c5890b11961f2c3a5850b029603))))

private def rowOffsetGroup4 (k : Nat) : Nat :=
  (cond (Nat.blt k 72) (cond (Nat.blt k 68) (cond (Nat.blt k 66) (cond (Nat.blt k 65) 0x2d6e5accb5696a82d4a0000b4f969e2d140000b431685000059fcb3f1663 0x2e5a5cb0b9517252e3e5c5cb8717052e065bf0b7996f12dce5b54b6916ca) (cond (Nat.blt k 67) 0x5d80bad97562e9e5d38ba5974a2e925d0cba1173f2e7c5ce8b98172f 0x2f2e5e5400017942f1c5e1cbc317852f045e00bba977100005dbcbb59765)) (cond (Nat.blt k 70) (cond (Nat.blt k 69) 0x2fbc5f54be997d12fa05f10be117ba2f605eb800017ab2f4e5e8cbcf179a 0x30466034c0498042ff25fd8bfa97ef2fda0000bf597e82fcc5f8cbf117e0) (cond (Nat.blt k 71) 0x30ce6180c2d985a30a40000c28984b000061280001849308660e4c1b9835 0x31bc6374c6d18cc31966310c5b18af312a6250c499892311e6234c3b986c))) (cond (Nat.blt k 76) (cond (Nat.blt k 74) (cond (Nat.blt k 73) 0x32446478c8d19163220641cc829903320463e8c7b98ee31ce638cc7118e0 0x330465f8cbc997032d46584000195e32b06530ca39938326064b8c959924) (cond (Nat.blt k 75) 0x33a20000ce619c2000066f4cdb99ac334c668c000199f33240000cc51987 0x3438686cd0d1a1634260000d041a0333ee67b4cf399dd0000676cceb19d2)) (cond (Nat.blt k 78) (cond (Nat.blt k 77) 0x34e069b0d341a6434ba6960d269a4b348068e80001a36346a0000d191a2e 0x35406a78d4d9a97352c6a54d4a1a8d35100000d421a7a34f069cc0000000) (cond (Nat.blt k 79) 0x35ae6b58d67000035966b14d611abe35746adcd5b1ab4355e0000d531aa5 0x365a6cacd909b1d36160000d811b0136006bf8d7d1af935d86ba8d708000))))

private def rowOffsetGroup5 (k : Nat) : Nat :=
  (cond (Nat.blt k 88) (cond (Nat.blt k 84) (cond (Nat.blt k 82) (cond (Nat.blt k 81) 0x372c6e50dc49b7d36f86ddcdba800036d86d7cda69b4b368c6cf4d9d1b36 0x37aa6f1cde19bc237826f00ddb1bac37526ea0dd31ba437426e800001b9d) (cond (Nat.blt k 83) 0x38467060e0b9c1000007038e049c0438006fc4df39be500000000dec9bd8 0x38da7190e301c5638a2713ce271c4c00007114e1e9c39386470c4e169c26)) (cond (Nat.blt k 86) (cond (Nat.blt k 85) 0x396272a8e529c963928724ce491c8e391a7214e40000038ee0000e381c6e 0x73e0e79800039dc73b0e759ce939d07384e6e9ccd399072f8e5e1cb5) (cond (Nat.blt k 87) 0x3a780000e989d303a50748c00000003a447484e8b1d103a1e7420e831d00 0x3ae675b4eb39d5b3aac754cea91d4c3a9475180001d41000075000001d3e))) (cond (Nat.blt k 92) (cond (Nat.blt k 90) (cond (Nat.blt k 89) 0x3b5476a0ed39da63b48768cecc9d8b3b0c7610ec19d813afe75ecebb8000 0x3be477acef51de73bc4774cee91dd13b987718ee09dbf3b7c76d4ed81dab) (cond (Nat.blt k 91) 0x3c6c78c40001e2e3c5a7884f1000003c307810eff9dfe3bf60000efc1df6 0x3ce679c8f389e6f00007998f2b1e533c9e7934f239e433c8479040001e39)) (cond (Nat.blt k 94) (cond (Nat.blt k 93) 0x3de87bc8f789eef3dd80000f6b1eb43d627aa8f531e9a3d2a7a4c0001e7a 0x3e687cccf969f283e360000f8c80003e2e7c48f839f0300007c00f7e9ef5) (cond (Nat.blt k 95) 0x3eda7d98fb29f633eaa0000fa99f4f3e9c7d00f9f9f3e3e7a7cdc0001f36 0x3f8e7f18fdf1fbd3f5c7e6cfcd1f973f2a7e4cfc41f843f047dfcfbe1f76))))

private def rowOffsetGroup6 (k : Nat) : Nat :=
  (cond (Nat.blt k 104) (cond (Nat.blt k 100) (cond (Nat.blt k 98) (cond (Nat.blt k 97) 0x406480c500ea0190000805d006a0093ffa7fb0ff51fdf3fb07f380001fc9 0x40be816d02ca05740ac81540000000409e8139024a044407e80ed01c2035) (cond (Nat.blt k 99) 0x4128821c0002084410081fd03aa07440e281bd035800040d281950300000 0x41a4832505ba0b6000082c800020ac415682a105320a24140000104c2095)) (cond (Nat.blt k 102) (cond (Nat.blt k 101) 0x42228441086a103420083f507a20f041dc83b107520e641c6000106d8000 0x42d285990aba15642aa852d0a52148428a84f5098a130000084bc0002118) (cond (Nat.blt k 103) 0x439487250e421b4434c86950cf219c433686510c6218b430885c90b6a16b 0x43e687c10f7a1e943cc87950f0a1df43b600010ed21d943ae00010e88000))) (cond (Nat.blt k 108) (cond (Nat.blt k 106) (cond (Nat.blt k 105) 0x44d08971128a24e449a8921120a23e447288b51162211000087dd0fb21f4 0x45568aa9154a2a4453c8a7114da298452e8a31141a27644e289bd136a26a) (cond (Nat.blt k 107) 0x45b68b5d16a000045a08b3516522c645888b0400022c0457a8ad1157a2ae 0x46568ca9191231d46308c311850000460a8bfc00022f645e48bbd17722e8)) (cond (Nat.blt k 110) (cond (Nat.blt k 109) 0x46e28db91b5a36946ca8d8d1aaa35446a68d2d1a3233b46688cc0000232e 0x47688ec91d7a3ab474c8e74000239b47288e2d1c4a388470c8df11b90000) (cond (Nat.blt k 111) 0x47e48fad1f0000047be8f6d1eca3d747a08f1c00023c447868f0400023bc 0x488290f121da4334862909800024234844906d20ca413481e901520023ff))))

private def rowOffsetGroup7 (k : Nat) : Nat :=
  (cond (Nat.blt k 120) (cond (Nat.blt k 116) (cond (Nat.blt k 114) (cond (Nat.blt k 113) 0x4916920523e247b48e60001239246a48a8914c000245100009141222a442 0x49d09389269a4cf498893080000000497c92e125ba4b60000928d24e2499) (cond (Nat.blt k 115) 0x4a56000129525234a280001289a5114a18942928300004a0a93d800024ea 0x4ace00012ae25554aa695492a7a54d4a98950129f253d4a7694d529a2530)) (cond (Nat.blt k 118) (cond (Nat.blt k 117) 0x4b6496812cf259d4b3696612cba58d0000963000000004b0896092c0256b 0x12faa5f24bdc97a52f1a5dc4bae975400000004b8e97192e0a5bf) (cond (Nat.blt k 119) 0x4c8e990d320a6304c5a98ad31426274c38986530c26134c1c0001305a601 0x4d329a5d34b2691000099f533b80004ce899cd338a66c4cd49989329a64f))) (cond (Nat.blt k 124) (cond (Nat.blt k 122) (cond (Nat.blt k 121) 0x4db49b5536980004d989b2c00026c900009b1935ea6bc4d709aa8000269e 0x4e429c7538d271100009c31385a7040000000000027014df29ba937226dc) (cond (Nat.blt k 123) 0x4f009db93b427674ec89d893aea7514e9c9d253a280004e7e9cf539da72a 0x4faa9f313e2a7bb4f689eb53d600004f4e9e88000279f4f3a9e593c7a787)) (cond (Nat.blt k 126) (cond (Nat.blt k 125) 0x5052a09541128215038a05940aa7fe4ff49fa13f2a7e14fbe9f793ee27db 0x5116a21d441a87950eaa1c9436a86a50c6a18942c285450a0a13d424a83a) (cond (Nat.blt k 127) 0x51cca37146aa8d0519ca30145f28bd515ea2ac00028a70000a291451289d 0x5284a50149f2939526aa4bd491a918522ca425482a8f951eea3d9478a8f0))))

private def rowOffsetGroup8 (k : Nat) : Nat :=
  (cond (Nat.blt k 136) (cond (Nat.blt k 132) (cond (Nat.blt k 130) (cond (Nat.blt k 129) 0x5348a6854cfa9935314a6214c1297952eea5d54b7a96c52c4a5614a62943 0xa79800029d853aea7594e829cc0000a6f94dca9b1535ca6b54d5a9a9) (cond (Nat.blt k 131) 0x150a2a130000a8495068000540ea8194fe29f553dca7a94f40000 0x54cea97952baa5254a2a8f951e2a38546ea8d5516aa29544ea899512aa18)) (cond (Nat.blt k 134) (cond (Nat.blt k 133) 0x556400015582aa95550aa9154faa9b551caa2553e2a7454e6a9b95362a69 0x55f8abe55752ae955c2ab6556c000055acab355630000558aaafd55baab3) (cond (Nat.blt k 135) 0x56baad555a72b4a5686000159cab385662acbd592ab23563aac7158aab13 0xaebd5d52ba85746ae895ccab8856fcade55b8ab6f56d4ada00002b64))) (cond (Nat.blt k 140) (cond (Nat.blt k 138) (cond (Nat.blt k 137) 0x582ab03d6012bee57d2afa15ef2bdc57b0af2d5e42bc55782aee15d98000 0x588eb119622ac405876b0e961b2c30585eb0b56132c200000b0640000000) (cond (Nat.blt k 139) 0xb26964a2c90591ab23163fac7a58f2b1dd63aac7258d6b195631ac48 0x59b4b3496682ccb5990b31165facae595ab2b16552ca95948b289650ac9f)) (cond (Nat.blt k 142) (cond (Nat.blt k 141) 0x5a3e000168dad185a28b435683ad050000b4116802cff59fcb3c9674acdb 0x5af6b5e96b800000000b5b56b4ad675ab2b5316a52d485a8cb50169bad27) (cond (Nat.blt k 143) 0x5b7ab6f16dbadb55b68b6cd6d52d9c5b22b6396c380005b0cb6140002d7d 0x5c02b7f96f9adf25be2b7b96f32dd35ba4b7416e62dc95b8cb7156e1adbe))))

private def rowOffsetGroup9 (k : Nat) : Nat :=
  (cond (Nat.blt k 152) (cond (Nat.blt k 148) (cond (Nat.blt k 146) (cond (Nat.blt k 145) 0x5c7ab8e571aae310000b8a171200005c40b87c0002e1d5c36b8557082e08 0xba0173eae7a5cc4b97c00000005cbab95572a2e525c9eb931725ae4a) (cond (Nat.blt k 147) 0xbb300002ec95d86baf175daeb75d60ba6d74c2e945d26ba317452e87 0x5e58bc997902f1c0000bc61786af0c5e0cbbc17742ee35dc2bb7576baed1)) (cond (Nat.blt k 150) (cond (Nat.blt k 149) 0x5f28be457c6af7e5ef200017b92f715ed8bd817abaf4d5e7cbcf179c2f35 0x5fb8bf680002fd90000bf557e92fce5f9abf1d7e22fbf5f52be7c0002f9d) (cond (Nat.blt k 151) 0xc0f181b3032605cc08d80cb0146014c0218012ff95fec00000002fe6 0x612e0001849308e610ec209840b07460e2c1ad83230610000c18182bb044))) (cond (Nat.blt k 156) (cond (Nat.blt k 154) (cond (Nat.blt k 153) 0x61bec36d86d30d70000c351865b0c80000000186230b36164c2c5854309c 0x623ec46988c3117622ac441880b0fc61f4c3e187a30f261d8c389870b0e0) (cond (Nat.blt k 155) 0x62cac5818ad315562a6c53989e31306256c4a9894b1286248c4898908000 0x6390c6fd8df31b66364c6c58d831aa633ac6658cbb1850000c6018be3169)) (cond (Nat.blt k 158) (cond (Nat.blt k 157) 0x645cc87d90d32156424c83990631fd63e4c7998f0b1dd63b6c7618e531c9 0x64e2c9c1936000064d4c9a592f325b64acc951929b251649cc931920b238) (cond (Nat.blt k 159) 0x653cca5994ab2916520ca3d946b2830000ca0593d327764ea000193a0000 0x65e0000197532e765cccb5996ab2d10000cb35963b2c16580caf995cb2ac))))

private def rowOffsetGroup10 (k : Nat) : Nat :=
  (cond (Nat.blt k 168) (cond (Nat.blt k 164) (cond (Nat.blt k 162) (cond (Nat.blt k 161) 0x6696cd0999bb335665eccb5994b328664a000198eb311661ccc359863304 0x6732ce619ca3392671ece099c0b37b66d6cda59b0335f66bccd719aa3352) (cond (Nat.blt k 163) 0x67bacf699eab3c76782cef19ddb3ba6768ceb99d633a76748ce859cf339b 0xd059a07b40b680ed011a0133fc67f4cfd99fab3ef0000cfa59f133de)) (cond (Nat.blt k 166) (cond (Nat.blt k 165) 0x68f6d1bda35346868c6d185a2fb45868aad13c00034360000d0c5a15b41c 0x6984d2fda5e34bb0000d2e5a53349c6932d261a4a3489690c0001a40b47e) (cond (Nat.blt k 167) 0x6a380001a8cb5146a1cd431a83350269e8d385a6f34dd69aad32da618000 0xd5e9ab8b56b6aced589aacb5576aa8d535aa1353c6a6cd4b9a93b520))) (cond (Nat.blt k 172) (cond (Nat.blt k 170) (cond (Nat.blt k 169) 0x6b600001ad400006b42d675acdb59a6b26d640000358d6b12d615ac18000 0x6bf2d7dc00035f46be4d7a9af2b5e16bacd755ae8b5cd6b98d6f1adcb5b4) (cond (Nat.blt k 171) 0x6c660001b1580006c420000000361c6c34d86000000006c2ed84c0003607 0x6cf0d9b5b3500006cc6d989b30b65d0000d971b29b6490000d909b1a0000)) (cond (Nat.blt k 174) (cond (Nat.blt k 173) 0x6d82daf9b5cb6b56d64dab5b5100006d36da59b4680006d02d9fdb3f367c 0xdc35b86370b6e14dc21b8337056ddedba5b72b6dd6db8db65b67b6c2) (cond (Nat.blt k 175) 0x6f18ddfdbbab7700000dd91ba337360000dca5b9437236e30dc5db8b3712 0x6fcedf7dbef37dc6fa0df3dbe437c36f68dec5bd500006f4ede85bcb3791))))

private def rowOffsetGroup11 (k : Nat) : Nat :=
  (cond (Nat.blt k 184) (cond (Nat.blt k 180) (cond (Nat.blt k 178) (cond (Nat.blt k 177) 0xe085c1038157028e03c00038087006000000037f30000dfc9bf737ed 0x70ace155c28b8467086e104000383d7078e0cdc17800070560001c143827) (cond (Nat.blt k 179) 0x7156e291c503891711ee219c41387c0000e1e5c39b86770cae191c2f3859 0xe3adc7538e871cee391c7138cd7190e30dc5f38b20000e2c400038ac)) (cond (Nat.blt k 182) (cond (Nat.blt k 181) 0x728ee511c9d392f7252e481c8fb91772280001c89b90a720ee415c7fb8fc 0x7316e60dcbdb96d72d4e5a5cb2396072be0001cadb95572a2e541ca6b94b) (cond (Nat.blt k 183) 0x73e0e77dcedb9d973aee705cdeb9ae0000e6b1cd0399a0000e65dcc9b98c 0x748ae90dd203a317456e8a9d14ba26744ae851d073a097402e7f1cfcb9f8))) (cond (Nat.blt k 188) (cond (Nat.blt k 186) (cond (Nat.blt k 185) 0x74f0e9d9d3aba7374de0001d36ba6a74d0e999d2eba5c74a8e939d26ba47 0xeb61d6a3acc0000eb2dd62000075840001d5abab37556ea39d46ba79) (cond (Nat.blt k 187) 0x75feebf1d7cbaf775ecebd00003aee75ceeb99d72bae175be0001d6ebad9 0xed01d9ebb34765aecadd953b267640ec7dd8e3b1a762c0001d893b07)) (cond (Nat.blt k 190) (cond (Nat.blt k 189) 0x772eee29dc13b8176e8edc80003b650000ed81daebb5976aaed440003b44 0x77acef51de93bc90000ef21de2bbc27778eee1dd5bba60000ee89dcdbb98) (cond (Nat.blt k 191) 0x783af06de0bbc157826f029e04bc080000f019dfbbbf30000efb1df0bbd7 0x78faf1e9e3c3c7278daf181e2cbc54788af105e1abc347864f0a5e140000))))

private def rowOffsetGroup12 (k : Nat) : Nat :=
  (cond (Nat.blt k 200) (cond (Nat.blt k 196) (cond (Nat.blt k 194) (cond (Nat.blt k 193) 0x7982f2dde5abcb4795cf2a9e543ca4793a0001e4dbc907916f221e413c7e 0x79e2f3c1e773cea79c8f3840003cde79baf3600003cd70000f319e61bcc2) (cond (Nat.blt k 195) 0x7a54f495e90bd1f7a3af45de8b3d157a20f435e80bcfd79f8f3e1e7bbcf5 0x7b28f649ec5bd880000f5e5ebb3d6a7ac8f58dea980007aa4f50dea13d41)) (cond (Nat.blt k 198) (cond (Nat.blt k 197) 0x7bee0001efb3ddf7ba6f731ee4bdc47b82f6f1edb3db07b5af679ecd3d96 0x7c66f8c5f183e2d7c4cf8880003e1d7c2800000003e0f7c1cf835f003df9) (cond (Nat.blt k 199) 0x7cd2f98df3000007cbcf96df27be477c88f9080003e3e7c72f8e1f1bbe36 0x7dbcfb39f633ec17d64fa9c0003ea17d36fa4df46be8a7d10fa05f3dbe6c))) (cond (Nat.blt k 204) (cond (Nat.blt k 202) (cond (Nat.blt k 201) 0x7e7c0001f943f170000fc51f89befe7dfa0001f79bef10000fbc1f72bee2 0x7ee2fdc1fb73f6d0000fdac0003f617ebefd41fa4bf467e8afd11fa1bf42) (cond (Nat.blt k 203) 0x7f6c0001fdabfb10000fe8dfcfbf9c7f36fe39fc63f8b0000fe19fc13f73 0x8000fff9ffebffc7ff6ffd5ff23fdf7fb8ff69fec3fd67fa8ff4dfdf3fb9)) (cond (Nat.blt k 206) (cond (Nat.blt k 205) 0x806b00d0000402b8051009200fc01e0001006a00ac01380220002005c005 0x81210238000407980e701c6037406680c1017e02a4051808d010601d4037) (cond (Nat.blt k 207) 0x1038606d800081b3034206540c3818502f605c40ab8151029c000409a 0x826d04a608f411b82350446086410b820703f207dc0fa81ef03d6079c0e4))))

private def rowOffsetGroup13 (k : Nat) : Nat :=
  (cond (Nat.blt k 216) (cond (Nat.blt k 212) (cond (Nat.blt k 210) (cond (Nat.blt k 209) 0x830105e60b9c16f82db05ae0b0415b82ab054e0a7c148828a00020a1c13a 0x838906ee0dcc1b8836106be0d5c1a9835106820cac18c830d06160c1c182) (cond (Nat.blt k 211) 0x83f600020fc41f783e107be0f641e8000000020f241dd83b3075800041d2 0x847508e211b4235846908b2114c223843b086210ac214840d080e10041ff)) (cond (Nat.blt k 214) (cond (Nat.blt k 213) 0x10a1213fc27d84eb09c6133800084c1095c000425584a70942124423b 0x85810adc00042ae00010a8c00042a185390a6a14cc29285230a3e1474288) (cond (Nat.blt k 215) 0x10c0217f42f500010b9216fc2da85b30b580000000859f0b3a16342c5 0x86930d0a1a0c33f86750cd0000433286630cae195432186270c4a184c307))) (cond (Nat.blt k 220) (cond (Nat.blt k 218) (cond (Nat.blt k 217) 0x87250e44000438f87070e0a1bbc37586e30db21b4c36386bd0d6e1abc34c 0x10fa21f3c3e687cb0f721eb43c587890f061dfc3ba87530ea21d24394) (cond (Nat.blt k 219) 0x1103a204c40800011012201c40188010ffe1fec3fb87f30fb21f5c3e9 0x88bb116222b4441887910ee21d0000886f10ce218c425883f107620b4414)) (cond (Nat.blt k 222) (cond (Nat.blt k 221) 0x8971128624e449b8935124a244c48388f711de23ac46f0001119a231c460 0x8a2f1446287c50b8a0513e627ac4f289e1139626b44d2000112f800044bc) (cond (Nat.blt k 223) 0x8acb158a2af00008abb155a2aa454d0001151e29fc5338a6114b22944518 0x8b4d16962d2459d8b3316622cbc5968b2116362c2457a8ae715c22b6c567))))

private def rowOffsetGroup14 (k : Nat) : Nat :=
  (cond (Nat.blt k 232) (cond (Nat.blt k 228) (cond (Nat.blt k 226) (cond (Nat.blt k 225) 0x8c0117fa2fec5fc000117d000045f38bbd17622e545c28b7516da2d7c5a7 0x8cb7195e32b46558ca71946326463d8c63189e31000008c3f18563058000) (cond (Nat.blt k 227) 0x8d111a12340467f000119fa33e00008cf719e233900008cdf19aa3334663 0x8da20002367c6cb8d951b1a36280008d631ab635646a48d311a5e34a468e)) (cond (Nat.blt k 230) (cond (Nat.blt k 229) 0x11c5a388470d8e0f1bf637b46f58de51baa372c6de8db91b623690000 0x8f231e0a3bf477400011db23b3c76300011d5a3a0473e8e751ce639ac722) (cond (Nat.blt k 231) 0x11f5a3e747ca8f9000023dbc7b58f551e963cec79b8f331e580004794 0x904d2072406480b9011200a3ffc7f98fef1faa3f447e600011f8a3f047db))) (cond (Nat.blt k 236) (cond (Nat.blt k 234) (cond (Nat.blt k 233) 0x911f223a443c88390fd21f0000486290ad2132425c840907920ee418482c 0x1236a46848ce0001232a461c8bc917322e245948a49141227e44f489a) (cond (Nat.blt k 235) 0x9237246648bc91400012442485c9080001240247b48ed91cb238646fc8de 0x92ab25524a7c94d9295252400049439285250249ec93c927724c2496491f)) (cond (Nat.blt k 238) (cond (Nat.blt k 237) 0x126524c8c990931f26064c0497e92f325a0000496292c325824afc958 0x93f127ce4f849ed93d927a64f1c9df93b727024dcc9b5936926ce4d3c9a3) (cond (Nat.blt k 239) 0x947d28f6518ca2c944d287e50eca1a943128540004a1294212826503c9fb 0x95472a8a54dca9a95332a625474a8694f529d2533ca6494c3297e5284a4f))))

private def rowOffsetGroup15 (k : Nat) : Nat :=
  (cond (Nat.blt k 248) (cond (Nat.blt k 244) (cond (Nat.blt k 242) (cond (Nat.blt k 241) 0x95cf2b7a56ecadb95a72b4a5674acc95972b280004ac2955d2aaa5544aa5 0x96992ce259acb3200012cb40004b2100012c7e58d4b0a960b2bee57b4ae8) (cond (Nat.blt k 243) 0x97772ed25d74bac00012e9e5d34ba497472e765cb4b8296d92d7a5a9cb51 0x983d306260acc0498072fee5f9cbee97cf2f7a5eccbcf978d2f0e5e14bc0)) (cond (Nat.blt k 246) (cond (Nat.blt k 245) 0x98db31a662fcc5c0001316262bcc48988930ee61ccc37984b3092611cc21 0x99a533466654cc9996732b6655cca49945328264ccc939917320a63bcc6f) (cond (Nat.blt k 247) 0x9a2b34300004cfe99f533be6754ce999cf33980004ce399c5337266dccd7 0x1354e6a8cd509a9600026a54d469a7f34f269b4d289a45348668fcd1b))) (cond (Nat.blt k 252) (cond (Nat.blt k 250) (cond (Nat.blt k 249) 0x9b3b36726cdcd8a000135f40004d7c9ad535a66b1cd619ab600000004d58 0x9bcb377400000009bb7375e6e880009b9137166decdb69b6536ae6d24da1) (cond (Nat.blt k 251) 0x138ca71880009c58000270c4e169c293846705ce00000137ea6fc4deb 0x9d0539f80004e749cdf39a67314e579cab394e7294e4e0001391e7214e3e)) (cond (Nat.blt k 254) (cond (Nat.blt k 253) 0x9db53b5e76b4ecf00013b367654ec69d653ac674ece979d253a2c0004e83 0x13cba794cf289e253c327854f089e093c0a77b4ef39de13b9a7724edf) (cond (Nat.blt k 255) 0x13db27b34f629ec13d740004f559ea33d367a580009e953d1a79bcf30 0x9fa53f467e64fcb9f8f3efa7dbcfb49f673e967d14f989f293e4e7c64f7d))))

private def rowOffsetGroup16 (k : Nat) : Nat :=
  (cond (Nat.blt k 264) (cond (Nat.blt k 260) (cond (Nat.blt k 258) (cond (Nat.blt k 257) 0xa049408a80fd01da033404a80550029fe33fbe7f64fe69fb93f6e7ec4fd5 0x141ba830d05aa0b3415e82b0000a09b41228218000a082000281ed029) (cond (Nat.blt k 259) 0xa143427284c5096a11f4232844d086a10400000005081a0f941ce838d070 0xa1df43b687550e2a1b74362869d0cea199430a85bd0ae000142b2852d0a2)) (cond (Nat.blt k 262) (cond (Nat.blt k 261) 0xa28544e80005139a26d44c8000512fa237444e888d10ca21343fa87a50f2 0xa32f46540005187a30200028c05178a2ed45c28b3d159a2ad45468a8514d) (cond (Nat.blt k 263) 0xa3c147728ea51cba38f470a8e0d1bda37146d28d9d1aea35800028d5d19f 0xa48148fc000523ea47b48de91b5234a45748a6913d21ba40f47c28f751e4))) (cond (Nat.blt k 268) (cond (Nat.blt k 266) (cond (Nat.blt k 265) 0xa52d4a52947d28da5194a2e9455280a4f749ea93c5274a4e549a2932d249 0xa5ab4b1295d8000a5734ae000052b6a56b4ac000052aba5434a7e94cd297) (cond (Nat.blt k 267) 0x14c7698a530d00014c28000530300014bf2978d2efa5dd4bae96cd2d7 0xa6e74dc69b7d36ea6d14d8e9b0d359a6a54d3a9a45344a6834cf69925321)) (cond (Nat.blt k 270) (cond (Nat.blt k 269) 0xa7654e929d10000000000029cf539300014e329c55386a7074e029bed37a 0x14f669ebd3d6a7a74f3a9e5d3c800014f1e9e253c0a77a00029dd53b8) (cond (Nat.blt k 271) 0x150680000000a82d504ea045404a80550029fc53f7a7e14fb69f553e6 0xa8a9514aa28d44d000150f2a1b5435a86350c2a16542ba853509c0005426))))

private def rowOffsetGroup17 (k : Nat) : Nat :=
  (cond (Nat.blt k 276) (cond (Nat.blt k 274) (cond (Nat.blt k 273) 0xa94f5246a455486000151faa3e547ba8ef51cea38545ea8b75166a2c5456 0xa9cf539aa6ed4d80001535400054bda97152dea5954b0a95d52aea54d4a8) (cond (Nat.blt k 275) 0xaa5a0002a95d52aaa475486a8f550caa11541aa7dd4f9a9f153caa7654ea 0xab020002abf5577aaed55c6ab75564aabe0002aacd553aa8354fea9f553b)) (cond (Nat.blt k 278) (cond (Nat.blt k 277) 0xaba55742ae655c3ab7f56f800055b4ab6756baad58000ab31565aac8d586 0xac2d584eb08560eac135806aff55fd000157eeafb8000abe957baaf6d5ea) (cond (Nat.blt k 279) 0xad0159d2b31d658acad5956b27564c00000000000563cac5b58b2b12561c (cond (Nat.blt k 280) 0xadc95b4800056cbad715adab5a56b2ad575aaab52d6a4ad3d5a5eb44d684 0x56ee))))

def rowOffset (i : Nat) : Nat :=
  let k := i / 16
  ((cond (Nat.blt k 281) (cond (Nat.blt k 144) (cond (Nat.blt k 64) (cond (Nat.blt k 32) (cond (Nat.blt k 16) (rowOffsetGroup0 k) (rowOffsetGroup1 k)) (cond (Nat.blt k 48) (rowOffsetGroup2 k) (rowOffsetGroup3 k))) (cond (Nat.blt k 96) (cond (Nat.blt k 80) (rowOffsetGroup4 k) (rowOffsetGroup5 k)) (cond (Nat.blt k 112) (rowOffsetGroup6 k) (cond (Nat.blt k 128) (rowOffsetGroup7 k) (rowOffsetGroup8 k))))) (cond (Nat.blt k 208) (cond (Nat.blt k 176) (cond (Nat.blt k 160) (rowOffsetGroup9 k) (rowOffsetGroup10 k)) (cond (Nat.blt k 192) (rowOffsetGroup11 k) (rowOffsetGroup12 k))) (cond (Nat.blt k 240) (cond (Nat.blt k 224) (rowOffsetGroup13 k) (rowOffsetGroup14 k)) (cond (Nat.blt k 256) (rowOffsetGroup15 k) (cond (Nat.blt k 272) (rowOffsetGroup16 k) (rowOffsetGroup17 k)))))) 0) / (2 ^ (15 * (i % 16)))) % 32768

private def divisorWitnessGroup0 (k : Nat) : Nat :=
  (cond (Nat.blt k 8) (cond (Nat.blt k 4) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 0x180000c00006000030000380000c0000a000030000680000c0000a000530000180005c0000600025 0x380000c0003e000030001780000c0000e000030000180000c0000e000030000180005c0000600007) (cond (Nat.blt k 3) 0x18006bc00006034370000180001c00006000df0000180007c00006000070000180000c001d200003 0x280001400006000030000280000c0000600005000018000d4000060007f000018024bc0000600007)) (cond (Nat.blt k 6) (cond (Nat.blt k 5) 0x280668c000260000b000028000340008e00005000d28003140002e00005000058000940000a0000d 0x1280000c0001a000030001a8000140002e000350000280002c000ca001af0000280f50c0005e004c7) (cond (Nat.blt k 7) 0x1800164000060002b0000180004c00006000030000380000c00016000030018980000c0000e00003 0x280000c0000e000030000280000c00026000030000280000c000060000b000018000140000600007))) (cond (Nat.blt k 12) (cond (Nat.blt k 10) (cond (Nat.blt k 9) 0x180001400006000030000280000c0000e000030000280000c005ce000030000280000c001ca00003 0x180001400006000050000180146c00006000050000180092c000060000700001800014000060002b) (cond (Nat.blt k 11) 0x2800dcc00006000050000380002c0000a0000b0000180001c00006000030000180001400006008a5 0x180000c00006000030000b80000c000ce00003002ed80000c05e0a000030000280000c0009200003)) (cond (Nat.blt k 14) (cond (Nat.blt k 13) 0x180002c0000600011000018004f400006000a70000180011c000060000b0000180000c0000600013 0x280000c00006000050000680000c000da000030000580000c003fa000030000880000c000060000d) (cond (Nat.blt k 15) 0x280000c00006000050000180003400006000030000280001400006000030000280000c0002600003 0x180000c00006000070000180000c0003e000030000280000c0000e000050000280000c0003e00003))))

private def divisorWitnessGroup1 (k : Nat) : Nat :=
  (cond (Nat.blt k 24) (cond (Nat.blt k 20) (cond (Nat.blt k 18) (cond (Nat.blt k 17) 0x8380000c000a6000030000380000c000ce000030000980000c0000e000030000180002c0000600007 0x180001c00006000070000180007400006000030000380000c00016000030072c80000c0000e00003) (cond (Nat.blt k 19) 0x180000c0000a00003000018000140002e000030000280000c0004a000030000380000c0001600003 0x280000c00006000050000180002c00006000050000180005c00006000050000180013c0000600005)) (cond (Nat.blt k 22) (cond (Nat.blt k 21) 0x380000c00016000030000280000c0004a000030000280000c00026000030000280000c001ca00003 0x180000c0000e000030005180000c00112000030000380000c00006000030000380000c0001600003) (cond (Nat.blt k 23) 0x280000c00006000050000180001c00006000030007280000c0000a000030000580000c000060000d 0x298000140000e0001f000058000140005200043000038000140003a000070000280001c0000e0000d))) (cond (Nat.blt k 28) (cond (Nat.blt k 26) (cond (Nat.blt k 25) 0x280000c0000e000030000280000c000a6000030000280000c00006000050000180001c0000600005 0x180001400006000030000280000c0000e000030000280000c00116000030000280000c0005200003) (cond (Nat.blt k 27) 0x68000ac0005200003000018000140000600025000018000140000a000110000280000c000060000b 0x180000c00016000030000380000c0006a000030a4f780000c00006000050000180000c0000a00003)) (cond (Nat.blt k 30) (cond (Nat.blt k 29) 0x580000c01c96000030000880000c0003e000030000180002c0000600011000018000d4000060001f 0x680000c000e2000030000280000c00016000031749380000c00026000030000880000c0092600003) (cond (Nat.blt k 31) 0x180004c00006000030000380000c00056000030000f80000c0000e000030007280000c0000600007 0x18000140000e000050000180001400006000030000281a0ec000060001700001813db40000600007))))

private def divisorWitnessGroup2 (k : Nat) : Nat :=
  (cond (Nat.blt k 40) (cond (Nat.blt k 36) (cond (Nat.blt k 34) (cond (Nat.blt k 33) 0xb80000c0003a000030000380000c000060002900001800014000060000b000018000140000600007 0x980000c0000a000030000280000c0003a000030003280001400022000030000980001c0000600005) (cond (Nat.blt k 35) 0x180000c0000a000030000380000c00006000050000f801b4c0000a0000500a4680007c0000a00049 0x280000c0000e000030000280000c00f6a000030000280000c0000e000030000280000c0000600005)) (cond (Nat.blt k 38) (cond (Nat.blt k 37) 0x180001c00006000050000180000c0000a0001300002800014000060006b0000180001c00006006d9 0x18000f400006000050000180001c0000600005000018000bc00006000050000180004c0000600005) (cond (Nat.blt k 39) 0x180003400006000050000180167c00006000050000180001c0000600005000018000740000600005 0x180001c00006000030000280000c00016000030000280000c0001a000050000180005c0000600005))) (cond (Nat.blt k 44) (cond (Nat.blt k 42) (cond (Nat.blt k 41) 0x180001400006000030000280000c000520074b0003580001402a2e011d70000180052c000060000b 0x5a80000c0002600003000018000d4000060006b0000580000c0000a000030002980000c000060000d) (cond (Nat.blt k 43) 0x2800014000060000b00001800014000060003b000018000140000600007000018006140000600003 0x17378000141393a0001d000038000140000a00003000018000140000600007000018000140001600003)) (cond (Nat.blt k 46) (cond (Nat.blt k 45) 0x1800544000060001d00001802a2c000060000d0000180043400006000030000180001c000060006d 0x180000c0000e000030001780000c00016000030000380000c00006000170000180001c0000600017) (cond (Nat.blt k 47) 0x180003400006000030000b80000c00016000030002c80000c00022000030000180005c0000600007 0x6080000c000060010d0000180001400006000070000180000c0000a00005000018002540000600083))))

private def divisorWitnessGroup3 (k : Nat) : Nat :=
  (cond (Nat.blt k 56) (cond (Nat.blt k 52) (cond (Nat.blt k 50) (cond (Nat.blt k 49) 0x180001400006000290000180001400006000030000280000c00006000050000180002c0000600005 0x380000c0000a000030000b80000c0000a000030008a80000c0000a000030000580000c0000a00003) (cond (Nat.blt k 51) 0x58000140002e0006700acb800014000ca000110000280001c00022000030000280000c0002600003 0x1e80004c0001a000050001d80002c00022000050001a8000140001a0002b00012800014000260000d)) (cond (Nat.blt k 54) (cond (Nat.blt k 53) 0x1d980000c0003e0000300009800034000060000b000018000340000a0000500062800db40002200005 0x280000c00006000050000180000c0000a000030000180001400006000030006380000c0001600003) (cond (Nat.blt k 55) 0x18000140000604c730000180001400006017cb0000180001400006000030000280000c0002600003 0x180001400006000030000680000c000260000300001800014000060098900001800014000060002f))) (cond (Nat.blt k 60) (cond (Nat.blt k 58) (cond (Nat.blt k 57) 0x18000ec0000a000030035c80001c0000600005000018004540000600005000018016640a54a00003 0x180005c00006000070000180000c001e20000300ae680000c00006000030000580000c0000600013) (cond (Nat.blt k 59) 0x280000c0002e000030000280000c0000600007000018001c400006000110000180001c000060000b 0x580001c00006000050000180002c0000600005000018000ac00006000050000180001c0000600005)) (cond (Nat.blt k 62) (cond (Nat.blt k 61) 0x3880000c0000a000030000880000c0000a000030000380000c0000a000030000880000c0000a00003 0x180001c00006000050000180004400006000050000180000c0000a000030000380000c0000a00003) (cond (Nat.blt k 63) 0x180000c00016000030000280000c00006000050000180020c0000600007000018000440000600005 0x2d380001400006000530000180001400006000030000182a1f400006000070000180002c0000600007))))

private def divisorWitnessGroup4 (k : Nat) : Nat :=
  (cond (Nat.blt k 72) (cond (Nat.blt k 68) (cond (Nat.blt k 66) (cond (Nat.blt k 65) 0x180000c00006000030000280001c00006000030000380000c0000a0000300f4480000c0000a00003 0x180001400006000030001780000c000e2000030000180287c000060009d0000180000c000fe00003) (cond (Nat.blt k 67) 0x58000140000a000070002180001400006000050000180811c00006000050000180092c000060006b 0x5800014000260007100051800014000a60007f00012800014000160033d000028000d40007a00005)) (cond (Nat.blt k 70) (cond (Nat.blt k 69) 0x380000c0066a000030000680000c0000e00005000038015dc00116000050000880001c0000a0000b 0x580000c0002e000030000380000c00022000030000680000c0000e00003000018000440000600007) (cond (Nat.blt k 71) 0xf80000c0001a000030005f80000c00092000030009e80000c0003e00003000018000340000e00003 0xe80000c0000a0001700001800014000060000b000018000140007a00003047b280000c0002e00003))) (cond (Nat.blt k 76) (cond (Nat.blt k 74) (cond (Nat.blt k 73) 0x280000c0002e0000300002800014000060000d0000180004c0000600005000018000740000a00dc9 0x28000340005200a930000280000c0003e00003001dc80000c0000e000030000b80000c0000600003) (cond (Nat.blt k 75) 0x1800014000060000b000018000140000600003000028011fc0000a11d650084880002c0000a00bdd 0xf80000c0000a000030000b80000c0000a000030000280000c000060001100001800f5c00006001cd)) (cond (Nat.blt k 78) (cond (Nat.blt k 77) 0x18000140000a000490000180001400006004930000180001400006000030000280000c0000600005 0x380000c000b2000030009e80000c0000e000030000380000c0000a00003000038000140000600007) (cond (Nat.blt k 79) 0xae80000c007fa000030000380000c00006000170000180001c00006000130001580000c0002e00003 0x680000c0000a00003000c880000c001de00003001af80000c0007a000030002480000c0008e00003))))

private def divisorWitnessGroup5 (k : Nat) : Nat :=
  (cond (Nat.blt k 88) (cond (Nat.blt k 84) (cond (Nat.blt k 82) (cond (Nat.blt k 81) 0x580000c0000a000030000f80000c02eee000030000280000c0027a00003000018000140000600017 0x980000c0000a000030000180001400006000c70000180005c0000a000030000b80000c0000a00003) (cond (Nat.blt k 83) 0x280000c0003a000030000280000c0000a000030003f80000c0000a000030000580000c0000a00005 0x180001400006000830000180001400006000110000180001400006000070000180000c0000e00003)) (cond (Nat.blt k 86) (cond (Nat.blt k 85) 0x1800014000060000700001800014000060001100001800014000060000b000018000140000600007 0xb80000c000060000d000018001c40000600761000018005bc0000600003000018000340000a0138b) (cond (Nat.blt k 87) 0x3880000c0000e00003000a880000c00076000030000380000c00026000030042880000c0039e00003 0x380000c0003e000030000580000c0000e000030000980000c0624e000030000380000c0001600003))) (cond (Nat.blt k 92) (cond (Nat.blt k 90) (cond (Nat.blt k 89) 0x1480000c0000a000030004480000c0000a0000700001800014001f600003000018000140000600007 0x180002c000060000d00001800014000060000b0000180001400006000070004a80000c0000a00003) (cond (Nat.blt k 91) 0x18000440000600003008a280001c00006011470000180000c000060000d000018000ec000060001d 0x18000bc000060001d0000180004c000060003b0000180001400006000030000280000c0000600005)) (cond (Nat.blt k 94) (cond (Nat.blt k 93) 0x1800a040000600005000018000740000a000030000380000c0000a00003000068000d4000060000b 0x180001c000060000500001800c0400006000050000180009400006000050000180001c0000600005) (cond (Nat.blt k 95) 0x280001c0003e000110000280004c11ff2000110000180001c000060009d000018000bc0000600005 0x280000c0002e000030000280001c0000a000030000180001c0000600003183d58000140003e00007))))

private def divisorWitnessGroup6 (k : Nat) : Nat :=
  (cond (Nat.blt k 104) (cond (Nat.blt k 100) (cond (Nat.blt k 98) (cond (Nat.blt k 97) 0x180000c0000a000030009c80000c0000a00003018bf80000c00006000050000280000c00e9600003 0x180001400006000030001e8000140000600005000018000a40000600005000018000ac0000600005) (cond (Nat.blt k 99) 0x22a80000c00016000030000380000c00022000250000180001c000060000d00001800404000060000b 0x180000c001a6000030000380000c00016000030000680000c0000e000030000180004c0000e00003)) (cond (Nat.blt k 102) (cond (Nat.blt k 101) 0x280000c00006000050000180004400006000050000180124c00006067790000180002c0000600007 0x18002fc00006000030000380000c0000a000030000180001400006000030000280000c0002200003) (cond (Nat.blt k 103) 0x1800094000060000d0000180049400006000030001a80000c00016000030000380000c001f600003 0x180001400006000030000280000c00026000030000680000c0000a000050052480014c0002600003))) (cond (Nat.blt k 108) (cond (Nat.blt k 106) (cond (Nat.blt k 105) 0x180001400006000030000380000c0000a00003000088006ec000060004f0000180010c0000600007 0x180002c00006000170000180000c000060000300005800014000060000d000018000140000600007) (cond (Nat.blt k 107) 0x180000c0001a004190000180002c00006000070000180011c000060001f0000180001c000060000b 0x180002c00006000050000180000c00b56000250000180001c0000600649000018000140000600007)) (cond (Nat.blt k 110) (cond (Nat.blt k 109) 0x2180000c0000e000030000180000c0000e000030000e80000c0000e000030000180000c0000e00005 0x180001c00006000c70000180004c00006000070000180000c00016000030000180001c0000600003) (cond (Nat.blt k 111) 0x180001c000060002b0000180001c000060001d0000180005c0000600007000018001840000600a7b 0x180000c00016000030000180000c0001a000030000580000c0000e000030000280000c00006000e3))))

private def divisorWitnessGroup7 (k : Nat) : Nat :=
  (cond (Nat.blt k 120) (cond (Nat.blt k 116) (cond (Nat.blt k 114) (cond (Nat.blt k 113) 0x180000c0000600007000018000ec00006002870000180000c000060000b00001800034000060001d 0x2800014000060013700001800014000ce00003001fa80000c000160000300001800034000060000b) (cond (Nat.blt k 115) 0x180001c00006000110000180001c00006002ef0000280000c20912000030000280000c0000e00003 0x180002c00006000070125a80000c0000e000030000580000c0058a000030000180000c0000a00005)) (cond (Nat.blt k 118) (cond (Nat.blt k 117) 0x280000c004ee000030000280000c00026000030000280000c0001a00003000028000140000600003 0x180003400006000050000180001c00006000050000f80000c00016000030000280000c0001a00003) (cond (Nat.blt k 119) 0x58000440090200005000018090f40002e000030000980000c00392000030000280001c0000600005 0x11680001400006000030000280000c00006000050000180000c0000a000030002980000c0000e00005))) (cond (Nat.blt k 124) (cond (Nat.blt k 122) (cond (Nat.blt k 121) 0x280000c0da1a00005001558000740000a000110000280000c00006000030000580000c0002e00003 0x280000c00006000030000e80000c00026000030000680000c0000e000030000280000c0005600003) (cond (Nat.blt k 123) 0x180000c0000e000030000880000c0005e000030000380000c0027200005000868000140000600003 0x180001400006000030000280000c0001a000030000380000c00266000030000980000c0000e00003)) (cond (Nat.blt k 126) (cond (Nat.blt k 125) 0x380002c0003a00005005c980013c0000e000050002180001c0005600005000038000140000e00005 0x180001c0003e000030000280000c00022000030000280000c0001a000030000180004c0020e00005) (cond (Nat.blt k 127) 0x1800094000060001100001800034000060000b0000680000c0000a000030000580000c000060002f 0x280000c00016000050000180001c00006000050000180000c0000a000030002980000c0000a00003))))

private def divisorWitnessGroup8 (k : Nat) : Nat :=
  (cond (Nat.blt k 136) (cond (Nat.blt k 132) (cond (Nat.blt k 130) (cond (Nat.blt k 129) 0x280000c0001a000030000280000c0009e000030000280000c00016000030000280000c0004a00003 0xb80000c0047600003000018000a4000060000d0000180004c000060020b000018003c40000600003) (cond (Nat.blt k 131) 0x1558000140000e000030000280000c0034a000970004480001400026000290001e8000140001600071 0x380000c00006000610000180001c00006000030000180001c00056000070000280000c001d200003)) (cond (Nat.blt k 134) (cond (Nat.blt k 133) 0x180001c0000600005000018003940000600061000018000140000e000030000580000c02a1600003 0x180001c00006000030000280000c0008e000030001580000c0001a00003007ad80000c0000600005) (cond (Nat.blt k 135) 0x580000c00166000030148880000c00006000030000580000c0004a001af0000180001c000060000d 0x180001c00006000a70000280000c0000a00003000018000140000600029000018000140005200003))) (cond (Nat.blt k 140) (cond (Nat.blt k 138) (cond (Nat.blt k 137) 0x380000c00006000030000180001400006006b900001800014000060000d00001800014000060000b 0x1e580000c0000e000030019480000c0000600007000018024d400006000650000180001c000060001d) (cond (Nat.blt k 139) 0x280000c0002200003002e880000c0000a000030001e80000c0000a000030000380000c0001600003 0x880000c0000a00003000d180000c0000a00003000058000ac000060000700001800074000060000d)) (cond (Nat.blt k 142) (cond (Nat.blt k 141) 0x880000c00006002b30000180000c0000e0000300006800014000060000d0005a80000c0000e00003 0x180001400006000290000180001400006000030000280000c00006000050000180000c0000a00003) (cond (Nat.blt k 143) 0x1480000c0000a000030000180001400006000d300001800014000060004700001800014000060003b 0x380000c00016000030000580000c0003e000030000180000c0000a00003006f280000c0000a00003))))

private def divisorWitnessGroup9 (k : Nat) : Nat :=
  (cond (Nat.blt k 152) (cond (Nat.blt k 148) (cond (Nat.blt k 146) (cond (Nat.blt k 145) 0x980000c0000e000030001a80000c00c8e000030000280010c0218200005000058000740001a00003 0x380000c000060001f0000180004c0002e000030000380000c000060000b0000380000c0007600003) (cond (Nat.blt k 147) 0x180000c00006001750000180012400006000470000180034c00006000070000180000c003ce00003 0x280000c011f2000030000280000c0000e000030000280000c00076000030000280000c0003a00013)) (cond (Nat.blt k 150) (cond (Nat.blt k 149) 0x580001400006000030000380001c0000a000030000380000c0000a000030025180000c0000a00003 0x280002c0001a000050003680004c0000a000170002480002c0000a0000d000028000940009200005) (cond (Nat.blt k 151) 0x180001400006000110000180001400006000130000180005c000060000b000018000140002e00095 0x180002c00006000030005680000c000060007f0000180002c000060000300001807294000060000b))) (cond (Nat.blt k 156) (cond (Nat.blt k 154) (cond (Nat.blt k 153) 0x180002c000060023b0000180000c0ea0e000030000580000c0003a000030003f80000c0010600003 0xf58000140000600007000018000140000a000290000b80001c0000a000030000980000c0000a00011) (cond (Nat.blt k 155) 0x380000c001a6000110000180001400006000030000280000c00026000030000280000c0000e00003 0x280000c00006000050000180004c00006000050000180052c0000600005000018000a40000600005)) (cond (Nat.blt k 158) (cond (Nat.blt k 157) 0x18000a400006000030000280000c007ae000030000280000c00052000030000280000c008d200003 0x883efcc00006000e30000180000c000060004f0000180000c00056000030000e80000c0000e00003) (cond (Nat.blt k 159) 0x3080000c000160000301cbc80000c000060017b00001800044000060000b0000180043c0000600003 0x280000c00112000030000280000c0001600003000028000140000e000030000e8000140001600003))))

private def divisorWitnessGroup10 (k : Nat) : Nat :=
  (cond (Nat.blt k 168) (cond (Nat.blt k 164) (cond (Nat.blt k 162) (cond (Nat.blt k 161) 0x180000c0000a000070000180079c0000a000030000380000c000060006b0000180000c0001600003 0x980000c0129e000030001280000c002720000700001800034000060001f0000180001c0000600011) (cond (Nat.blt k 163) 0x580000c00272000030008080000c0008e000030001481333400006005270000180000c0001a00003 0x180005c000060000b0000180002c00006000050000180001c00006000050000180000c006e600003)) (cond (Nat.blt k 166) (cond (Nat.blt k 165) 0x180001c000060000b00001800074000060000500001800014000060000b0000280000c0000600005 0x680000c01786000030000180001c00006000610000180002c0000600007000018002cc00006001e7) (cond (Nat.blt k 167) 0x180002c00006000070004180000c00016000030000980000c00006000030000280000c0006a00003 0x180000c0000a000030000980000c0000e000030000280000c00016000030000280000c0000a00007))) (cond (Nat.blt k 172) (cond (Nat.blt k 170) (cond (Nat.blt k 169) 0x180000c0000a000030000680000c0000a000030000880000c0000e000030000580000c0000a00003 0x18006ec00006000050000280000c00006000030000580003400006000050000180007c0000600005) (cond (Nat.blt k 171) 0xb80000c0000e000030000e80000c00006000070000180000c0000e000030000880000c004ae00003 0x1800014000060003d0000180001c000060000b0000580000c00c46000030000380000c0005e00003)) (cond (Nat.blt k 174) (cond (Nat.blt k 173) 0x1800044000a6000030000280000c0000a00003000018000140002e000030000280000c000060000d 0x280000c00022003550000180001400006000030000180001c00006008bd000018010640000600007) (cond (Nat.blt k 175) 0x180001c00006000030000280000c001060000700001800454001f6000110000280002c009fe00005 0x18000140000a000030000380000c00006000130000180001c0000600003000068007ac0000600005))))

private def divisorWitnessGroup11 (k : Nat) : Nat :=
  (cond (Nat.blt k 184) (cond (Nat.blt k 180) (cond (Nat.blt k 178) (cond (Nat.blt k 177) 0x180004400006000070000180002c00006000030000380000c00812000030000e80000c0000e00003 0x1800014019e2000030000280000c00052000030000380000c00022000030000580000c0000e00003) (cond (Nat.blt k 179) 0x580087400006000050000180002c00006000050000280000c000160001d0000180001400006003b9 0x3800014000220000300024ac24fc00006000050000180001c00006000110000180000c0008600003)) (cond (Nat.blt k 182) (cond (Nat.blt k 181) 0x280000c0000e000030000280000c00022000350000980014c0000a000110000380000c0003a00007 0x180001400006000030000f80000c000060000b0000180000c000060001f0000280000c0002200003) (cond (Nat.blt k 183) 0x180e56c00006000050000180002c000060000500001800014000060000b000018000140000600007 0xf8006440000a000590002980001c0000a000030002980000c0000a000030008680001c0000600005))) (cond (Nat.blt k 188) (cond (Nat.blt k 186) (cond (Nat.blt k 185) 0x280000c0000e000030000180001400006000030000380000c00602000030000880000c0000e00003 0x280000c00022000030000380000c00016000030000180001c00006000050000180013c0008e00003) (cond (Nat.blt k 187) 0x8cd80000c0001a000030000180000c00056004630000180001400006000030000280000c0001600003 0x280000c002fe000030001580000c0003a000030000380000c00016000030000380000c0004a00003)) (cond (Nat.blt k 190) (cond (Nat.blt k 189) 0x1800074000060000d0000180005c0000607c8b000018000140000600007000018000140000600003 0x180001c0000600005000018001c400006000050000180000c0000a000030000380000c0000a00011) (cond (Nat.blt k 191) 0x180001c00006000050000180001c0000600003000018004540000a000050000180004c0000600005 0x580001c02bee00005000038000440000a000f1000038000140001a00007000368000140000600005))))

private def divisorWitnessGroup12 (k : Nat) : Nat :=
  (cond (Nat.blt k 200) (cond (Nat.blt k 196) (cond (Nat.blt k 194) (cond (Nat.blt k 193) 0x18000ac00006000070000180000c024e6000030000380000c00022000030007480000c0000a00005 0x1800014000060000d0000180001400006000030003f80000c0000e000030077c8000740000600003) (cond (Nat.blt k 195) 0x18000bc000060000301e2d80000c00006000070000180005c00006000b30000180001c0000a00003 0x180001400006000970000180001400006000470000180001400006000030013280000c0001600011)) (cond (Nat.blt k 198) (cond (Nat.blt k 197) 0x180001c00006000030000180001400006000070000180001400006000050000180000c0000a00003 0x280000c0005e000030000280001c000060002f0000180004c000060015b000018000140000600059) (cond (Nat.blt k 199) 0x180000c0000a000030000980000c0000a0000300001800014000060000b000018000140000600003 0x280000c0012e000130000180001400006000050000180002c00006000050000180001c0000600005))) (cond (Nat.blt k 204) (cond (Nat.blt k 202) (cond (Nat.blt k 201) 0x380000c0005e000030000f80000c0000e000030000380000c0001a000030000280000c0002600003 0x180001400006000470000180000c0000a000030003f80000c0000a000030001e80000c0000a00003) (cond (Nat.blt k 203) 0x18000340000600377000018000140000600007000018000140000a000030003380000c0000a00003 0x18000ac00006000050000180014c00006000050000180001c00006000490000180005c0000600007)) (cond (Nat.blt k 206) (cond (Nat.blt k 205) 0x280000c001de000030000280000c00006000050000180003400006000050000180004c0000600005 0x180072400006000030000380000c00016000030000180001c00006000030000b80000c0001a00003) (cond (Nat.blt k 207) 0x38000140000e000030000380000c0007a000030000180001c000060000d0000180002c0000600007 0x180001400006000050000180001c000060386f00003800f1c0000a000070000680002c0000a00059))))

private def divisorWitnessGroup13 (k : Nat) : Nat :=
  (cond (Nat.blt k 216) (cond (Nat.blt k 212) (cond (Nat.blt k 210) (cond (Nat.blt k 209) 0x180001c0000600005000018000a40000600005000018000140000600007000018000140000600017 0x2800014000060000d0000280000c00006000110000180001c00006000050000180002c0000600005) (cond (Nat.blt k 211) 0x180002c00006000050000180000c0001600003000018017ec00006000050000180000c0119600003 0x880000c0003a000030000380000c00006000110000280045400006000050000180001c0000600005)) (cond (Nat.blt k 214) (cond (Nat.blt k 213) 0x180001c00006000070000180020c00006000130000180001c00006000030009e80000c0000e00003 0x280058400006000830000180001c00006000030000580000c0000e00003000018000940000600005) (cond (Nat.blt k 215) 0x180000c0000e000030028580000c0000a000030000380000c0000a000030000980000c0000a00003 0x180001c00006000030003280000c00016000030000380000c0005e000030000180001c000060000b))) (cond (Nat.blt k 220) (cond (Nat.blt k 218) (cond (Nat.blt k 217) 0x18007dc00006000030000f80000c0002200003000018006640000600005000018000740000600005 0x18000a40000e000030000e80000c000060033d0000180004400006000030000980000c0000600011) (cond (Nat.blt k 219) 0x180002c00006000130000180000c0001a0000300177800014000220000b0000180020c0000600011 0x180019c0000600007002d380000c000060001f0000180004400006004630000180002c0000600269)) (cond (Nat.blt k 222) (cond (Nat.blt k 221) 0xe080000c0b45200003000018f6c4c00006000050000180001c0000600013000018000140000600713 0x180001400006000030000580000c0000a000030000380000c0000a07ea70000180000c0001a00515) (cond (Nat.blt k 223) 0x38000140002600007006de80000c0000a0000300001800014000060000700001800014000060001d 0x18030bc0000600003000018008b40000600005000018000740000603e0900001800c040000600003))))

private def divisorWitnessGroup14 (k : Nat) : Nat :=
  (cond (Nat.blt k 232) (cond (Nat.blt k 228) (cond (Nat.blt k 226) (cond (Nat.blt k 225) 0x180000c32f36000030000180002c000060000d00001809bbc00006000050000180001c0000600005 0x280000c0002e000030000280000c0003a000030000280000c00016000030000280000c0000600005) (cond (Nat.blt k 227) 0x280000c00022000030000280000c00006000050000180001c00006000050000180000c0000600003 0x18000140000600007000018004540000e000050000680001c0039200005000038002540000a000b3)) (cond (Nat.blt k 230) (cond (Nat.blt k 229) 0x2800014000060202d0000180001400006000050000180001c00006000050000180000c0000a00003 0x180001c000060000b0000180000c0000e000030000180000c00006000050000280000c0002200003) (cond (Nat.blt k 231) 0x380000c0000a000030001280000c0000a000030185c80000c00016000030000380000c000c200003 0x180041c0000a000130000180000c0000a000050000180001c10b6e000030000280000c0022a00003))) (cond (Nat.blt k 236) (cond (Nat.blt k 234) (cond (Nat.blt k 233) 0x180001400006000950000e80000c0000a000030000380000c0000a00003001f28000140000600007 0x280000c00026000030000380000c0001a000030000580000c0003e000030000380000c0000a0000b) (cond (Nat.blt k 235) 0x580000c00006000170000180001400006000030000280000c000a6000030000280000c0032200003 0x180001c0000600011000018000140000600011000018000140000600005000018000340000600003)) (cond (Nat.blt k 238) (cond (Nat.blt k 237) 0x280000c000da000030000380000c0050e000030000180038c00006000590000180001c0000600003 0x180001c00006000050000280000c00016000030000280000c0020e000030000280000c0192200003) (cond (Nat.blt k 239) 0x7d80007c00006000050000180001c00006000050000180002c0000600005000018001940000600005 0x380000c00022000030000680000c0000e000030000b80000c0000a000030001d80000c0000a00003))))

private def divisorWitnessGroup15 (k : Nat) : Nat :=
  (cond (Nat.blt k 248) (cond (Nat.blt k 244) (cond (Nat.blt k 242) (cond (Nat.blt k 241) 0x28001c400016000070000180000c0000e000030004b80000c0000a00003000018019540000600003 0x18000ac000060002b000018002cc000060000b000018000440000a0001300032800014000220011b) (cond (Nat.blt k 243) 0x280000c00006000050000180020c00006000130000180728c00052000030000180001c00006022db 0x1800014000060001d0000180001400146000030000180068c000060001f0000280000c0000e00003)) (cond (Nat.blt k 246) (cond (Nat.blt k 245) 0x1800ddc00006000050000180011c000060000300001800014000060000b0000180001400006005e7 0x1b680000c0000e000030002480001c00006000050000180007400006000050000180001c0000600005) (cond (Nat.blt k 247) 0xb80000c0000a000030001280000c0000a000030000580014c00006009230000180001c0000600003 0x280000c0003a000030000680000c0000a00005000018002240000600005000018001240000600003))) (cond (Nat.blt k 252) (cond (Nat.blt k 250) (cond (Nat.blt k 249) 0xf80000c0001600007000038000140006a000070000680005c00006000050000280000c0000e00003 0x4180005c0000a006c50000280000c0dafe000030000280000c0000a00005000018002b40001a00003) (cond (Nat.blt k 251) 0x580000c01786000030000180000c000060000b0000180000c000060001d0000180005c000060000b 0x180000c00022000030002c800014004b20001100002800184037b200005000538000340002200005)) (cond (Nat.blt k 254) (cond (Nat.blt k 253) 0x1280000c0000600005000018000a400006000050000280000c05da6000030000880000c000060000b 0x180001400006000490000180001400006000030000280000c00006000050000180000c0000e00003) (cond (Nat.blt k 255) 0x18026a400006000070000180010c000060003b0000180001c000060000300001800014000060000d 0x180000c0000e000030000180007400016000030000280000c0000e00003000018000340000600005))))

private def divisorWitnessGroup16 (k : Nat) : Nat :=
  (cond (Nat.blt k 264) (cond (Nat.blt k 260) (cond (Nat.blt k 258) (cond (Nat.blt k 257) 0x580000c0000a000050000180003400006000050000580000c0006a000030000b80001c0000600013 0x180001400006000070000180002c000060003d0000180001c0000602a130000980000c01be600003) (cond (Nat.blt k 259) 0x280000c0003e0000301aee80000c0000a0001700001800014000060000700001800014000060000d 0x180027400006000050000180002c00006000050000180000c0001a000030000280000c000ce00003)) (cond (Nat.blt k 262) (cond (Nat.blt k 261) 0x4e80002c0000600005000018001840000600005000018000340000600005000018000bc0000600005 0x180020c00006000030000280000c1268600161000098000140002e0006b000038000140000a00003) (cond (Nat.blt k 263) 0x380000c007f6000030000180001400006000030000280000c002de000030000280000c0000600007 0x4580000c00232000030000180002c00006000030003280000c0006a000030000180002c0000600003))) (cond (Nat.blt k 268) (cond (Nat.blt k 266) (cond (Nat.blt k 265) 0x3280000c0000e000030002780000c0001a000030000380000c0008e000030005680000c0000e00003 0x1800014000060000b0000180000c0000e0003b0000180002c0000600007000058102c40003a00005) (cond (Nat.blt k 267) 0x1800014000060001100001800014000060000b000018000140000a000030003080000c0000a00003 0x680000c0000a000030000580000c0000a0000300001800014000060000d00001800014000060044f)) (cond (Nat.blt k 270) (cond (Nat.blt k 269) 0x3280000c0001a000030000380000c0001600005000018bd8d400006000050000880000c0000a00003 0x18000140045a000059f815800014000060001700001800014000060002b000018000140000600013) (cond (Nat.blt k 271) 0x280000c0000e000030000280000c0000a0000b00002800434000d600005000788000ac0027a00005 0x180001c00006000030000980002c00006000050000580000c0000a0000300001800014001d200003))))

private def divisorWitnessGroup17 (k : Nat) : Nat :=
  (cond (Nat.blt k 280) (cond (Nat.blt k 276) (cond (Nat.blt k 274) (cond (Nat.blt k 273) 0x2f980001c00006000030000980000c0000e000030002c80000c0000600007000018000740000600061 0x180001400006000070000180001400006000030000b80000c0000a000030001780000c0000a00003) (cond (Nat.blt k 275) 0x180004400006000030000180013c000060000500001800074000060000305e5580000c0000a00003 0x18000440000600005000018000940000600005000018000440000600005000018001c40000600005)) (cond (Nat.blt k 278) (cond (Nat.blt k 277) 0x180004c00006000050001280000c0000a000030000380000c00006002410003580000c0000a00005 0x1803fec00006000670000180002c000060000700001800094000060000d0000180001c000060000b) (cond (Nat.blt k 279) 0x180004400006000050000180004c0000600005000018408a400006000030002480000c0000606f83 0x280000c0149200005000018000bc000060000500001800044000060000500001820fb40000600005))) (cond (Nat.blt k 284) (cond (Nat.blt k 282) (cond (Nat.blt k 281) 0x380000c00006000290000180000c0000a00003000018016ac00006000050000180002c0000600003 0xf80000c0001a000030000b80000c0000e00003013f780000c002fe000030000380000c0000600003) (cond (Nat.blt k 283) 0x180004400006000a70000180001c00006000170000180000c001d2000030000280000c0000e00003 0x280000c0000a000030000580000c000da00005000018000740000600005000018000140001600137)) (cond (Nat.blt k 286) (cond (Nat.blt k 285) 0x1800044000060000d0000180000c000060000300001800014000060000b000018001840000600003 0x280000c0000e000030000280000c0002e000030000280000c00a4e000030000180002c000060000d) (cond (Nat.blt k 287) 0x280000c00022000030000380000c0000a000030000680000c0003e0000d00002800094002ea00003 0x180001400006000110000180000c0001a000030000580000c000060000d000018000140001a00003))))

private def divisorWitnessGroup18 (k : Nat) : Nat :=
  (cond (Nat.blt k 296) (cond (Nat.blt k 292) (cond (Nat.blt k 290) (cond (Nat.blt k 289) 0x18004f400006000030000680000c00006000590000180031c000060001100001800074000060000d 0x180001c00006000c70000380000c0002200003000178000340000600025000018000440000600013) (cond (Nat.blt k 291) 0x180210400006000110000180001400006000030000280000c00022000030000280000c00086001e7 0x180000c0000a000030000680000c0000a000030000b80000c0000a00003000018000140001a00003)) (cond (Nat.blt k 294) (cond (Nat.blt k 293) 0x280001c00006000110000180002c00006000070000180046c00006004930000180000c0000600005 0x180002c0000a000030202280000c000060001f0000280000c0000e000030000280000c0388a00003) (cond (Nat.blt k 295) 0x5980001400006007c30000180000c00006000070000180070400006024a10000180001c0000614791 0x1800a0c00006000050000180000c0000a000030000380000c0000a000030000e80000c0000a00003))) (cond (Nat.blt k 300) (cond (Nat.blt k 298) (cond (Nat.blt k 297) 0x1dc80000c000220000500001827d840000600005000018001c400006000050000180001c0000600005 0x980000c0008e000030000180000c0007a000030000180000c0003e000030005980000c0000e00003) (cond (Nat.blt k 299) 0x380000c0000a0000300063800014000060000300001800014000060000b00b1e80000c0066a00003 0x680000c0003e000470000180001400006000050000180000c0000a000030001580000c0000a00003)) (cond (Nat.blt k 302) (cond (Nat.blt k 301) 0x280000c0000e336a90000180001c00006093c7000018003a40000600003001d680000c0002600003 0x1780000c00006000670000180003400006000050000680000c2343a000030000280000c0002e00003) (cond (Nat.blt k 303) 0x180018400006000170000380000c0000a000030000f80000c000060004f000018000140002600003 0x180000c0008e000030000e80000c0000e000030001e80000c0001a000030000380000c0000600003))))

private def divisorWitnessGroup19 (k : Nat) : Nat :=
  (cond (Nat.blt k 312) (cond (Nat.blt k 308) (cond (Nat.blt k 306) (cond (Nat.blt k 305) 0x280000c0000a0000300001800014000060000700001800014000060006b000018000140000600029 0x280000c0000a000030000880000c0000a000030000680000c0000a000030000280000c0000e00003) (cond (Nat.blt k 307) 0x580000c0004a000030000280000c0002e000030025e8000740000600003000018000140000600003 0x580000c00006000a70000180046400006000070000180005c000060001f000018002b40000600003)) (cond (Nat.blt k 310) (cond (Nat.blt k 309) 0x180001400006000030000280000c00026000030000280000c0000e000030000280000c0000a00003 0x3080000c0000a000030000180001400006000030000980000c0000a00017000018000140000600007) (cond (Nat.blt k 311) 0x2380000c0000a000030001a80000c0000a000030209d80000c0000a000030008080000c0000a00003 0x180000c00056000030004b80000c0000a00003000dd80000c0000a0001d000018000140000600003))) (cond (Nat.blt k 316) (cond (Nat.blt k 314) (cond (Nat.blt k 313) 0x180000c00022000030000280000c00016000030000280000c0002200049000018000f40000600013 0x180001c00006000050003f80000c00006000170000b8000140000e000030003280000c000060002f) (cond (Nat.blt k 315) 0x180001400006000670000180001400006000030000280000c001c600003000028000440000600005 0x280000c0000e000070000280000c0000e000030000180003400006000030000b80000c0000600377)) (cond (Nat.blt k 318) (cond (Nat.blt k 317) 0x380004c00006000030000280000c0000a000030000380012400006000050000180001c0000600005 0x2c80000c0000a000030000380000c0000a000030001780000c0000a000030000980000c0010600003) (cond (Nat.blt k 319) 0x180001c00006000050000180001c0000600003000018000340000a000030001480000c0000a00003 0x18000ac0000600083000018001b400016000030000380000c0000600003000028000440001600005))))

private def divisorWitnessGroup20 (k : Nat) : Nat :=
  (cond (Nat.blt k 328) (cond (Nat.blt k 324) (cond (Nat.blt k 322) (cond (Nat.blt k 321) 0x580000c0000a000030000280000c00006000050000180001c000060000b0000180004c0000600029 0x18000d400016000030000280082400006000050000180000c0000a00003000e480000c0000a00003) (cond (Nat.blt k 323) 0x580012400006000070000180004c00006003f10000180001c00006000590000180004c0000600251 0x278000340000e005570000280001c00092000050057980001c0000a0000d0000380004c0000a00007)) (cond (Nat.blt k 326) (cond (Nat.blt k 325) 0x380000c0006a000030000180001400006001cf000018000140000600007000018000140000600003 0x280000c0008e000030000280000c00006000050000280001c00006000250000180001c0001600003) (cond (Nat.blt k 327) 0x380019c00006000050000180001c00006000130000180003400006000070000180010c0000600049 0x280000c00006000050000180000c0000a000030058880000c0000a00003000ad80000c0000a00003))) (cond (Nat.blt k 332) (cond (Nat.blt k 330) (cond (Nat.blt k 329) 0x180002c000060005300001800184000060001f000018005fc000060000b000018000140000600003 0x18576dc000060000b0000180004c0000a000030000880000c00006107950000180000c0003e00003) (cond (Nat.blt k 331) 0x180004400006000050000180007c0000a00003253a080000c0000a0000b000018014440000600003 0x1e800034000260000500030800bbc0000a0000b0001280001400006000050000180001c0000600005)) (cond (Nat.blt k 334) (cond (Nat.blt k 333) 0x1800014000060010100001800014000060040f0000180001400006000030000280000c0000a0000d 0x180001400006000a30000180018400006000350000280000c000b2000030000280000c0005e00003) (cond (Nat.blt k 335) 0x18000140000600003000028000140000600003000018000ac000060002b000018000140000600007 0x280000c0000e000030000280000c00016000030000180000c0005604541000018000140000600007))))

private def divisorWitnessGroup21 (k : Nat) : Nat :=
  (cond (Nat.blt k 344) (cond (Nat.blt k 340) (cond (Nat.blt k 338) (cond (Nat.blt k 337) 0x380000c000060000d0000180001c000060000d0000180000c00076000030000280000c0083600003 0x280000c0004a000030000280000c00006000050000180001c00006000050000380000c08d0200003) (cond (Nat.blt k 339) 0x380000c00022000030000380000c0000a000030001580000c0000a000030000880000c0000a00003 0x380000c0000a000030000380000c0000600119000018000140000a00011000358000140006a00003)) (cond (Nat.blt k 342) (cond (Nat.blt k 341) 0x1800014000060000b0000180001400006000130000180001400006000030003680000c0214a00003 0x18000d400006000030000280000c00016000030000280000c00006000050000180001c004ae00003) (cond (Nat.blt k 343) 0x1800014000060000b0000180001400006000070000880010c0000a0004f000028000440000600017 0x68009a400006000070000180000c00006000050000e8000140002600003000018000ac000060001f))) (cond (Nat.blt k 348) (cond (Nat.blt k 346) (cond (Nat.blt k 345) 0x180011c00006000050000180003400006000050000180007c00006000050000180000c0000a00003 0x580000c0008e000030002380000c0058a000030002180000c0001a000050000187364c0000600005) (cond (Nat.blt k 347) 0x280001400092000030000180000c000060000b0000180004c00006000030002c80000c0006a00003 0x18000140000a000030003880056c00006000050000180000c0000a000030010e80000c0000a00003)) (cond (Nat.blt k 350) (cond (Nat.blt k 349) 0x2980001c0001a00005000038024940002600005000058000740000e00005000018000140000600003 0x180001c00006000170000180000c0000600005000018000140000a00005000018000140012a00003) (cond (Nat.blt k 351) 0x1800014000060006b0000180001400006000030000e80002c0000600007000018001ac000060001d 0x3800044013ee000050000180002c0000600005000018000ac00006000050000180005c0000600005))))

private def divisorWitnessGroup22 (k : Nat) : Nat :=
  (cond (Nat.blt k 360) (cond (Nat.blt k 356) (cond (Nat.blt k 354) (cond (Nat.blt k 353) 0x280000c00026000030000280000c0002e000030000280000c001f6002ab0000180000c0002e00005 0xf80001400006000030000380000c00022000030000180001c000060000b0000280000c010a600003) (cond (Nat.blt k 355) 0x180010c00006000050000880000c000ca000030003380000c0000a000030000280000c0000a00003 0x1b980000c027be000030000380000c0003a000030000980000c0000e000030000180000c0000e00005)) (cond (Nat.blt k 358) (cond (Nat.blt k 357) 0x280000c000060000b0000180000c000060002b0000180018400052000030004a80000c0006a00003 0x380000c0000a0000300001800014000060000d000018000140000600007000018000140000600003) (cond (Nat.blt k 359) 0x280000c0003e000030000280000c00056000030000280000c0000e000030000280000c0000a00003 0x680000c00006000070000180001400006003590000180001400006000030000280000c0000e00003))) (cond (Nat.blt k 364) (cond (Nat.blt k 362) (cond (Nat.blt k 361) 0x180000c0000a000030000380000c0000602a9d0000180001400166000030000380000c0000a00003 0x180000c00006000050000180028c00006000050000180001c0000600005000018000340000600005) (cond (Nat.blt k 363) 0x280000c00056000030009c80000c0005e000030000680000c0000a000030000b80000c0000a00003 0x180001400006000070000180001400006000030000280000c0000e000030000280000c0006a00003)) (cond (Nat.blt k 366) (cond (Nat.blt k 365) 0x580000c0000e000030000980000c000060000700001800014000060000b0000180001400006000c5 0x55580000c00006000070000180000c0004a000030000380000c000860000d00001800014002fe00003) (cond (Nat.blt k 367) 0x180001c000060014b0000180000c0000e000030001480000c0012a000030001480000c0000e00003 0x180000c000060000d0000180001400006000030000280000c00056000030000280000c0000a00003))))

private def divisorWitnessGroup23 (k : Nat) : Nat :=
  (cond (Nat.blt k 376) (cond (Nat.blt k 372) (cond (Nat.blt k 370) (cond (Nat.blt k 369) 0x180001c00006000350000180007c00006000d3000018000a4000060000b00001802e240000600017 0x180000c00006000070000180000c0003e000030000380002c00006000070000186422c000060028d) (cond (Nat.blt k 371) 0x62f80000c00006000050000680000c0000a000030000880000c0000a00003000018000140000600047 0x68000440000e000030000880000c000060000b000018000140000600007000018000140000600011)) (cond (Nat.blt k 374) (cond (Nat.blt k 373) 0x180001c0005e005090000880002c00022000030000b80000c0010600003000178000740000e00003 0x13b80000c0000a000030000980000c002de000030000280000c00006003d700001800014000060000d) (cond (Nat.blt k 375) 0x680003400006000050000180000c0000a000030000380000c0000a00017000018000140000600067 0x3680000c0000e0000300a6a80000c01e8e000070000180003400006000030000380000c0001600003))) (cond (Nat.blt k 380) (cond (Nat.blt k 378) (cond (Nat.blt k 377) 0x180001400006000050000180000c0000a000030008c80038c0000a00003000018000340000e00003 0x180003400022000031c16080000c00022000030000980000c0001a00003000018000140000600029) (cond (Nat.blt k 379) 0x180001c0000a000030000380001c00006000290000180000c0000a000030001480000c0000600005 0x180001400006000070000180001400006000070000180003400006000030000380000c0001600003)) (cond (Nat.blt k 382) (cond (Nat.blt k 381) 0x18000f400006000050000180004c00006000050000180001c000060000500001800014000060b6b3 0x18000740000a000030009c80000c0000a000030007780000c0000a00003000028000140000600005) (cond (Nat.blt k 383) 0x180811c0021a000030000380253c00006000050000180003400026000030000380001c0000600005 0x180054400006000050000180000c0000a00d3d000018000140000a000490000180001c000060000b))))

private def divisorWitnessGroup24 (k : Nat) : Nat :=
  (cond (Nat.blt k 392) (cond (Nat.blt k 388) (cond (Nat.blt k 386) (cond (Nat.blt k 385) 0x1800ea400006000030000380000c0000a000070000180004c00006000290000180001c0000600005 0x180025400006000030000380000c00022000030000680000c0000e00003000018000440000600007) (cond (Nat.blt k 387) 0x1b0880000c0000a000030000b80000c0000a000030000380000c0000a00003000058000340000600007 0x2180000c0002e000030000380000c0006a000170000180004400006000030000380000c0000a00003)) (cond (Nat.blt k 390) (cond (Nat.blt k 389) 0x1800044000060000b0000180000c00006000030000280000c0006a000030000280000c0000e00003 0x380000c0001a000030000b80001c000060001f00001800014000060000700001800014000060000d) (cond (Nat.blt k 391) 0x180001c00006000050000180010c00006000050000180372400006000030000380000c0003a00003 0xe80000c0007a000030023480000c002f600003000058002540000600005000018000d40000600005))) (cond (Nat.blt k 396) (cond (Nat.blt k 394) (cond (Nat.blt k 393) 0x4480000c0000a000030000580000c003ce000030006f80000c00026000030014380000c0001600003 0x280001c0001600013000028000d40003e000070000280001c0003e000170000b80000c0000e00003) (cond (Nat.blt k 395) 0x38000140002600007000328000140000e000430000f800014011de00011000038000140000e000e3 0x180001400006000b3000018000140000600007000018000140000e000030000680000c00c2200003)) (cond (Nat.blt k 398) (cond (Nat.blt k 397) 0x180000c0002e0000300003801bdc00006015d70000183a45c000060002900001800014000060000b 0x180003400026000070000280007400006000970000180000c0102a000030011c80000c000060003b) (cond (Nat.blt k 399) 0x3380000c00006000050000180001c00006000050000180000c0001a0000300001800014000060000b 0x980000c00916000030000380000c00006000b50000180000c00626000030000980000c0003a00003))))

private def divisorWitnessGroup25 (k : Nat) : Nat :=
  (cond (Nat.blt k 408) (cond (Nat.blt k 404) (cond (Nat.blt k 402) (cond (Nat.blt k 401) 0x280000c000c2000030000280000c07dc2000030000280000c00016000610007780002c0000e00003 0x580000c00006000050000180002c0000e000030000f80000c0021a000030000280000c0012a00003) (cond (Nat.blt k 403) 0x18000140001a000030000280001c00006000030000180001c0000600003000018000340000a00003 0x180713c00006055510000180001c00006000170000180004c0000600007000018001ac0000600125)) (cond (Nat.blt k 406) (cond (Nat.blt k 405) 0x180005c000060001f0000380000c01c96000030001580001c000060001f0000180037c0000600007 0x1800014000060000700001800034000060000b0000880000c0003e00003000018000340000600011) (cond (Nat.blt k 407) 0x5180000c00a12000030001280000c00006000170000180003400006000070000180000c0000617821 0x3a4d80001400202000030000980000c024560001d000018000140000600d3f000018000140000600013))) (cond (Nat.blt k 412) (cond (Nat.blt k 410) (cond (Nat.blt k 409) 0x180001c00006000050000180439c00006000030000280001c000060000d0000182bdd401be60000b 0x3380000c0000e000030000280000c00006000050000180007c00006000050000180001c0000600005) (cond (Nat.blt k 411) 0x180001c000060001f000018cd814000060000b0000180301c0016a000030001d80000c0000600003 0x880000c0000a0000300001800014000060000d0000180000c0003e000030000380000c013ee00003)) (cond (Nat.blt k 414) (cond (Nat.blt k 413) 0x1a80000c0001a00003000018032ec00006001cd00001802cfc000060001d0000180005c0000a00003 0x18000bc000060011b0000180000c0000a000030003280001400166000030000180000c00c2e00003) (cond (Nat.blt k 415) 0x180000c0000a0000700001800db400006000030000380000c0000e000030000980000c0000600007 0x11d80000c0000a000030000380000c0000a000030001780001c0000600005000018000340000600005))))

private def divisorWitnessGroup26 (k : Nat) : Nat :=
  (cond (Nat.blt k 424) (cond (Nat.blt k 420) (cond (Nat.blt k 418) (cond (Nat.blt k 417) 0x280000c0006a000030000280000c0001a000030000680000c0000a000030000f80000c0000a00003 0x180007c000060000500023800014000060000d0000180001400056000030000280000c0000e00003) (cond (Nat.blt k 419) 0x18001c400006000030000280009400006000050000180001c00006000050000180022c0000600005 0x680000c0009e000030000380000c0013a000030000280000c00006000030000280000c0000600005)) (cond (Nat.blt k 422) (cond (Nat.blt k 421) 0x3380000c00016000070015080000c0000a00003000c880000c0000600013000018000140000600003 0x38000140003a0000b0000180000c0000e00003002d380000c00016000030000180000c0005200003) (cond (Nat.blt k 423) 0x1a80000c0152600003000018005d4000060009d0000180002c00006000070000380028c0000a00115 0x1800124000060000d000018003940015a000030000180007c000060000300003800c140000600025))) (cond (Nat.blt k 428) (cond (Nat.blt k 426) (cond (Nat.blt k 425) 0x180001400006000290000180001c0000600007000018000940000600005000018005ec000060000b 0x18000ec000b2000030015280000c0001a0000300008800cac000060000300001800014000060000b) (cond (Nat.blt k 427) 0x280004c00006000030000380000c00006000030000380000c0000e000e5002518000140001600013 0x180001400006000130000180002c0000600005000018000bc000060022d0000280000c0002e00003)) (cond (Nat.blt k 430) (cond (Nat.blt k 429) 0x166780000c00006000070000180000c002ba000030000380000c0002e0226700001834e940000600007 0x18000740000600003000ba80000c00086000030000580001400006000050000180000c0000a00003) (cond (Nat.blt k 431) 0x380000c0000a000030000180002c00006000070000180004400006000030000380000c04bb20000b 0x280000c0000600007000018000140000a00003001fa80000c0000a000030013b80000c0000a00003))))

private def divisorWitnessGroup27 (k : Nat) : Nat :=
  (cond (Nat.blt k 440) (cond (Nat.blt k 436) (cond (Nat.blt k 434) (cond (Nat.blt k 433) 0x280000c000060000500001800014000060000b000018000140000600011000018000140041200779 0x180000c0000a000030000280000c0015a000030000280000c00016000030000280000c0000e00003) (cond (Nat.blt k 435) 0xd880000c0000e000290000180000c65aaa00003000c880000c0001a000030037b80000c0000600005 0x388027dc0000a000030000880000c00006000c70000180010c00006000030001580000c0000e00003)) (cond (Nat.blt k 438) (cond (Nat.blt k 437) 0x380000c000c2000070000280000c0000a00003000018000140000a0000d000038000ec0000a00007 0x1ad80000c0002e000030000380000c00022000030001e80000c0000e000030003280000c0002200003) (cond (Nat.blt k 439) 0x680000c0009200003000178000f40000a0001f000e480002c0000a001370000f8000340000a00059 0x157d80000c0000a000130000180010c00006000050000180000c0003a000030000580000c000e200003))) (cond (Nat.blt k 444) (cond (Nat.blt k 442) (cond (Nat.blt k 441) 0x280000c0002e000030000280000c0000e000030053380000c0000a000030000380000c0000a00003 0xf580000c0000e004b10000180000c0000e000030000580000c0000a000030000280000c0013a00003) (cond (Nat.blt k 443) 0x1580001400016000430000280000c0005200003000018001240000603e2f0001a80000c0000e0003d 0x580000c0000a000030000380000c0000a00003000018000140005e000070004a8000140000e00013)) (cond (Nat.blt k 446) (cond (Nat.blt k 445) 0x180011c000060000b0000180001c0000600003001b980001c00006000050000180000c0000a00013 0x380000c00052000030049580000c0000e0001f0000e80000c0000e00011000018006bc0000600007) (cond (Nat.blt k 447) 0x280000c0004a000030000280000c00016000030000280000c0000e000030000680000c001f600003 0x380007c0000a000070000980028c0000a0000b0060880001c0000a0001f000038000740000a00003))))

private def divisorWitnessGroup28 (k : Nat) : Nat :=
  (cond (Nat.blt k 456) (cond (Nat.blt k 452) (cond (Nat.blt k 450) (cond (Nat.blt k 449) 0x180002c00022000030000980000c0000e0003d0000180000c00016000030000180001c0000600005 0x69f8000140002e00209000038000140000e0000d0000280000c00006000070000180000c0000e00003) (cond (Nat.blt k 451) 0x280000c000560001d00001800164000060001f000018000340000600005000018000340000a00007 0x180004c00006000050000180003400006000030001580000c00c8e000030005380000c0001600003)) (cond (Nat.blt k 454) (cond (Nat.blt k 453) 0x280000c00016000050000180000c0000a000030000380000c0000a00003001f280000c0000600007 0x380000c023f6000030035180001c000060002b0000180004c0000e000030003f80000c0003a00003) (cond (Nat.blt k 455) 0x180001c0000e000050000180004c00006000050000180001c000060000500001800014000060000d 0x3080000c0000e0000313dca80000c22cba000030000380000c0000a00003004c280000c0000a00003))) (cond (Nat.blt k 460) (cond (Nat.blt k 458) (cond (Nat.blt k 457) 0x1800034000b2000110000180001c0000600003000ae80000c0000e000030000e80000c0000a00003 0x180039400006000070000180003400006001370000180001c00006000070000180000c0000600005) (cond (Nat.blt k 459) 0x1806ab400006000050000180005c0000e000030000280000c0007a000030009980000c0000e00003 0x180001c000060003b00001800014000060004f0000180001400006000030003280000c002fe00005)) (cond (Nat.blt k 462) (cond (Nat.blt k 461) 0x380000c000da00b470000180001400006000070000380000c000060000d0000180001c0000600003 0x280000c0000e000030000580000c0000e000030000b80000c0000e000030000580000c0007a00003) (cond (Nat.blt k 463) 0x18000140000a000070005380000c000160000b0000180000c0000e000030000180097c0000600003 0x180013c00006000050000180003400006000050000180001c0000600005000018000140000600013))))

private def divisorWitnessGroup29 (k : Nat) : Nat :=
  (cond (Nat.blt k 472) (cond (Nat.blt k 468) (cond (Nat.blt k 466) (cond (Nat.blt k 465) 0x1280000c0000a000030003080000c0000a000030000180545c00f16000030004180000c0000e00003 0x1800014000060000700001800014000060000d00001800014055c600003021a780000c0002200003) (cond (Nat.blt k 467) 0x18000140000600007000018000140013a00003000038000bc02faa000050008080002c0000a021b3 0xe980020c0000600007000018377d400006000b30000180005c00006002510000180000c0002600003)) (cond (Nat.blt k 470) (cond (Nat.blt k 469) 0x180001400006001250000180000c00006006df0000180f3c400296000030000380000c0001600097 0x280000c000e2000030000280000c0006a000030003680000c0000e0000300c3380000c0000600013) (cond (Nat.blt k 471) 0x41980000c00006000030014a80000c00016000030001480000c0018a000030000280000c0002600003 0x280000c00006000530012880001c00006000030000680000c001de000030001280000c0001600003))) (cond (Nat.blt k 476) (cond (Nat.blt k 474) (cond (Nat.blt k 473) 0x180001c00006000250000180001c000060000d0000180179c00006000e50000180000c0000a0000b 0x28004f400076000050002780002c0000a000030000f80000c0000600007000018000ac000060001d) (cond (Nat.blt k 475) 0x1800034000060000b0000180001400006000050000180079c00006000050001280002c0001a0398b 0x180000c00026000030000280000c0000e000030000280000c0001a000030000280000c0000600005)) (cond (Nat.blt k 478) (cond (Nat.blt k 477) 0x1800074000060000b000018000a400006000170000180110c08bde000030000280000c0000e00025 0x180000c0000a000030000e80000c0000a000030000380000c0000a000030000f80011c0002600007) (cond (Nat.blt k 479) 0x380000c0000a000030005a800eb40001a000030000280000c0003a000030002380000c0000600005 0x280001400026000030024980001400006000070000180001c0000600011000018000140000a00003))))

private def divisorWitnessGroup30 (k : Nat) : Nat :=
  (cond (Nat.blt k 488) (cond (Nat.blt k 484) (cond (Nat.blt k 482) (cond (Nat.blt k 481) 0x180001c00006000050000180004c00006000050000180007c00006000050000280000c0007600003 0x380000c00016000030008380000c0000e000030000280000c000060000500001b123140000600005) (cond (Nat.blt k 483) 0x380000c00016000030000280000c00086000030000280000c001be000030000280000c0001a00005 0x280002c00026000050000b8000440000a000030000280000c00026000030000180000c0002200003)) (cond (Nat.blt k 486) (cond (Nat.blt k 485) 0x4a80000c0000a000030000380000c0000a000030000580000c0000e0000300001801d540012a0000d 0x180038c00006000050000180000c0000a000030000980000c00022002770000380000c0000e00003) (cond (Nat.blt k 487) 0x280000c0129e000030000880000c06296000030000e80000c00006000050000180173c0000600005 0x380000c0000a000030000680000c0000a000030000b80000c0000a000030000380041c0000600003))) (cond (Nat.blt k 492) (cond (Nat.blt k 490) (cond (Nat.blt k 489) 0xe80000c0000a000030000380000c0000a000030000680000c0000a000030002780000c0000a00003 0x1780000c0002e000030000180011c000060001f0000180003400006000070000180000c0000a00003) (cond (Nat.blt k 491) 0x180004c0000600005000018007dc00006000030000280000c0018e000030004a80000c0001600003 0x180003400006000070000180002c00006000670000180001c0000600011000db80000c0000600005)) (cond (Nat.blt k 494) (cond (Nat.blt k 493) 0x13280000c0000e000030000880000c0001a000030000380000c000da000030000580000c0000e00003 0x280000c0005e000030000280000c0000e000030000280000c0001a000030000380000c1077200003) (cond (Nat.blt k 495) 0x180012400006000130000280000c1c73e000030000280000c0000e000030000280000c0008e00003 0x380000c00016000030000880000c0000a000030001480000c0000a0001f0000380000c0000a00003))))

private def divisorWitnessGroup31 (k : Nat) : Nat :=
  (cond (Nat.blt k 504) (cond (Nat.blt k 500) (cond (Nat.blt k 498) (cond (Nat.blt k 497) 0x3b680000c00022000030000380000c0001a000030007180001c0000600005000018020540000600139 0x180001400006000030000280000c0000e000030000980003400006000070000183a0040000e00003) (cond (Nat.blt k 499) 0x580000c0000a000030000680000c000da00003000018000140000600a8500001800014000060000b 0x180000c000060000700001800014000060000b0000180000c00006000050000680000c0000a00003)) (cond (Nat.blt k 502) (cond (Nat.blt k 501) 0x180005c0005e000030014180000c000060000d0000180000c0004a000030000e80000c000060003d 0x1800014000060000d0000180001400006000070000180001400006000070000180001c000060000b) (cond (Nat.blt k 503) 0x180002c000060065b00001800014000060000700001800014000060000300032800014000060000b 0x280001400006000a70000280000c0017e000030000280000c000060002f0000180004c0000600007))) (cond (Nat.blt k 508) (cond (Nat.blt k 506) (cond (Nat.blt k 505) 0x18000a4000060000d0000180000c0014e00003000018000f400006000050000180004c0000e00003 0x18000ac000060000500001800014000060000d0000180000c0004a000030003880005c0000601471) (cond (Nat.blt k 507) 0x1800be40000600005000018089cc00006000050000180005c0000600005000018000940000600005 0x180002c00006000030000280000c00006000050000180001c00006000050000180400c0000600005)) (cond (Nat.blt k 510) (cond (Nat.blt k 509) 0x180001400006000a30000180000c001e2000030002780002c000060004900001800ddc000060002f 0x180000c00016000030000180000c0004a000030000180001400006009c70000180001400006003d7) (cond (Nat.blt k 511) 0x1800014000060004f0013480000c000060000500001800f7c0000600005000018019fc0000600005 0x280000c00a2e0000d00001800014000060462500001800014000060000b00001800014000060000d))))

private def divisorWitnessGroup32 (k : Nat) : Nat :=
  (cond (Nat.blt k 520) (cond (Nat.blt k 516) (cond (Nat.blt k 514) (cond (Nat.blt k 513) 0x180000c0001a000030000280000c00006000050000186421400006000030000280000c0000e00003 0x380000c00006000050000180000c0000a00003000098000140000600067000018000140000600007) (cond (Nat.blt k 515) 0x180010c000060001f0000180001c00006000030003580000c0000e000030000f80000c0001600003 0x28000d400006000050000180000c0000a000030003280000c00236000030001280000c0000600007)) (cond (Nat.blt k 518) (cond (Nat.blt k 517) 0x180000c000060000d0000180001400006000030000680000c0000e000030000280000c0010600003 0x380000c0003a000030000380000c0000a000030017a80002c002de00005000018001240000600005) (cond (Nat.blt k 519) 0x8080000c0000e00003000098000ec0000600003001c580000c0000600011000018000140000600007 0x148000140000e0000d00014800014000c20000b000038000140000e000070000f80000c0000a0000d))) (cond (Nat.blt k 524) (cond (Nat.blt k 522) (cond (Nat.blt k 521) 0x4180000c0000a000030001780000c0000a000030000180000c00016000030000380000c2304e00003 0x280000c00052000030000280000c00006000050000380000c0000a000050032080000c0000a00003) (cond (Nat.blt k 523) 0x180001400006000110000280000c0000a000030000180000c00006000050000180001c000060015d 0x180005c00006000290000180001c000060000b0000180000c0000e000030000280000c000060003b)) (cond (Nat.blt k 526) (cond (Nat.blt k 525) 0x280000c0001a000030000280000c0000e000030000180001c000060000d0000180002c0000600007 0x280000c0002e0000300002800014000060000d000018000140000600035000018000140322a00003) (cond (Nat.blt k 527) 0x180001400022000030009c80000c00006000050000180001c0000e000030000280000c09eda00003 0x3380000c0000e000030000380000c0005e000030000180001c00006000890000280000c0005200003))))

private def divisorWitnessGroup33 (k : Nat) : Nat :=
  (cond (Nat.blt k 536) (cond (Nat.blt k 532) (cond (Nat.blt k 530) (cond (Nat.blt k 529) 0x680000c0000a000030000180001c000060000b0000180000c0000e000030000680027400006005f3 0x180003400006000050000180001c00006000050000180000c008d2000030000380000c0027a00003) (cond (Nat.blt k 531) 0x180001400006000030000280000c0001a000030000280000c0000e000030000280000c0000600005 0x4af80000c0000a000030015280000c0001a000030000180013c00006000030001780000c006e200029)) (cond (Nat.blt k 534) (cond (Nat.blt k 533) 0x2480001401e0e000070000280002c00006000050000180000c0009e000030000b80000c0000a00003 0x280000c00006000050000180002c00006000050000180014c0002200007001438000140000e003df) (cond (Nat.blt k 535) 0x180004c00006000030000280000c0004a002e30000180001400076000030000280000c0051a00003 0x280000c00006000050000180001c00006000050000180004c0000600005000018000a40000600005))) (cond (Nat.blt k 540) (cond (Nat.blt k 538) (cond (Nat.blt k 537) 0x280000c0009200003000018000140000601e3d0000180001400006000070000280000c0006a00003 0x180000c0000a00003014d5800014000060000b0000180001400006000070000280000c0007600003) (cond (Nat.blt k 539) 0x180688c00006000050000180001c00006000050000180003400022000050000180001c0000600005 0x171280000c001d200003000018005ec00006000030000680000c0002e00003000018000340000600005)) (cond (Nat.blt k 542) (cond (Nat.blt k 541) 0x18000140000600029000018000140000a0003b0000180004c00006052eb0000180000c0001a00003 0x680000c0000a00003047cc80001400086000030000280000c0000a000030031780000c0000a00011) (cond (Nat.blt k 543) 0x380000c0000e000030000f80000c0000600607000018000a40000a000030000380000c0000a00003 0x280000c0000e000030000280000c0006a000030000280000c0270200003000018000140000600007))))

private def divisorWitnessGroup34 (k : Nat) : Nat :=
  (cond (Nat.blt k 552) (cond (Nat.blt k 548) (cond (Nat.blt k 546) (cond (Nat.blt k 545) 0xa580000c0000a000030155d80000c0000a000030000380000c0000a00003000018000140000600003 0x1800d1c00006000070000180000c00006000070000180000c00016000030000380000c0000600003) (cond (Nat.blt k 547) 0x180005c00006000030000b80000ec7dc6000030000380000c00016000030018e80001c000060001d 0x4580000c0000e000030000280000c0017e0000301d8d80000c0000e00003000018000340000600007)) (cond (Nat.blt k 550) (cond (Nat.blt k 549) 0x18000ac0000a00013000018000ec00006000070000180001400006000070000180000c0000a00003 0x280000c0000600005000018010b40000600377000018000440000600017000018000bc0000600007) (cond (Nat.blt k 551) 0x880001c000060003d000018004dc000060000b0000280000c0000e000030000280000c0005600003 0x980000c0000a000030000180001400006000030000280000c00006000030000280000c0000a00007))) (cond (Nat.blt k 556) (cond (Nat.blt k 554) (cond (Nat.blt k 553) 0x180146c000060001d0000180001c00006000050000180000c0000a000030000580000c0000a00003 0x180001400006000030000380001400006000070000180000c684aa00003000018000f400006000e5) (cond (Nat.blt k 555) 0x180001407ebe000030004b8000140000600005000018000bc00006000050000380000c0000a00003 0x380000c0003a000030000280000c0003e000030000280000c0000600005000018000140000600013)) (cond (Nat.blt k 558) (cond (Nat.blt k 557) 0x380000c00d460000b000018000f4000060000b0000180001400006000070004580000c0000e0000b 0x680000c0000a000030006380000c0000e000030000880016400006000e50000180001c0000600059) (cond (Nat.blt k 559) 0x180005c000fe000030000380000c0003a0000308a0580000c0000a000030000380000c0000a00003 0x280000c00016000030000b80000c000ca000030000880000c0000a00003000018000140000600011))))

private def divisorWitnessGroup35 (k : Nat) : Nat :=
  (cond (Nat.blt k 568) (cond (Nat.blt k 564) (cond (Nat.blt k 562) (cond (Nat.blt k 561) 0x180002c00006000050000180012400006000250000180002c00006000030000280000c0bcd200003 0x1280000c0000a000050000180001c00006000050000180001400006000030000280000c0000600005) (cond (Nat.blt k 563) 0x1800bd400006000050000180001c0000a000030000980000c0000a00003000018000140000a00003 0x180001c000060000b0000180025c00006000030000980000c0008e00003000018000440000600b03)) (cond (Nat.blt k 566) (cond (Nat.blt k 565) 0x180007400006000050000180000c0000e000030000680000c00016000030000380000c0000600b9b 0x280000c0000e000030000280000c00086000030000280000c00052000050000180013c0000600005) (cond (Nat.blt k 567) 0x18002740aa7a00003000018000140001600003000018004dc00006000130000180000c0009e00003 0x180011c0000600007163ef80000c14c1a000030000680000c00016000030038980000c0007600005))) (cond (Nat.blt k 572) (cond (Nat.blt k 570) (cond (Nat.blt k 569) 0x180000c0000a000030000e80000c00016000050000180001c000060003d0000180001c000060000b 0x1fa80000c0000a000030000e80000c0000e000030000280000c00006000050000180002c0000600005) (cond (Nat.blt k 571) 0x380002c000060001d0000180001400006001610000180001400006000050000180000c0000a00003 0x1800014000060000b0000280000c00006000050000180000c0000a00003000018008e40065600003)) (cond (Nat.blt k 574) (cond (Nat.blt k 573) 0xb80000c00006007c300001802b3c0000601163000018005ec00006000050000980000c0000e01247 0x280000c00086000030000880000c00022000030000280000c00092000030000580000c0001a00003) (cond (Nat.blt k 575) 0x18008ec00006000070000180046c00006000050000180001c0000600005000018000340000600005 0x380000c0017e000030000380000c0001a000030006f80000c0000e000030008080000c0000600025))))

private def divisorWitnessGroup36 (k : Nat) : Nat :=
  (cond (Nat.blt k 584) (cond (Nat.blt k 580) (cond (Nat.blt k 578) (cond (Nat.blt k 577) 0x280000c0002e000030000280000c0000e000030000280000c00016000030000280000c0000e00003 0x880000c0000a000030000180004400006008ad0000180ba5c00006000030000580000c0000e00003) (cond (Nat.blt k 579) 0x14380000c0000a0000300001800014000060000b000018000140000600007000018000140000a00003 0x280000c0000600005009b680000c0002e000030000280000c00022000030000280000c0000e00003)) (cond (Nat.blt k 582) (cond (Nat.blt k 581) 0x680000c0000a000030000880000c0000a000030000380000c0000a01837000018000140008e00003 0x180000c0003e000030000580000c00052000030002180000c000060001f0000180000c0193a00005) (cond (Nat.blt k 583) 0x180001c00006000050000180000c00006004d50000180007c000060000b0000180004c000060137b 0x1800014000060000b00001800014000060008b0000180001400006000030000280000c0000600005))) (cond (Nat.blt k 588) (cond (Nat.blt k 586) (cond (Nat.blt k 585) 0x180000c00056000030000b80000c00022000030000280000c179aa000030000280000c0000e00007 0x180011c000060001f000018000f40000602b3f00001807064000060136d00001814914000060003d) (cond (Nat.blt k 587) 0x180000c0000e000030000880000c000fe000030000380000c0001a00003000058000340000600007 0x1803e9c0000a000030002c80000c0000a0000300001800014000060000700001800034000060000d)) (cond (Nat.blt k 590) (cond (Nat.blt k 589) 0x580001c00006000050000180a95400006000050000180007c00006000050000180c3ec0022a00003 0x180001c00006000050000180002c00006000050000180000c0000a000030000380000c0000e00003) (cond (Nat.blt k 591) 0x280000c0001a000030000280000c000060000d000018000140000609073000018000140000600005 0x280000c00232000030000280000c0000e000030000280000c00016000030000280000c0010600003))))

private def divisorWitnessGroup37 (k : Nat) : Nat :=
  (cond (Nat.blt k 600) (cond (Nat.blt k 596) (cond (Nat.blt k 594) (cond (Nat.blt k 593) 0x1801454000060000d0000180b52400026000030000380000c00006000030000280000c0001600003 0x280000c004ee000030000280000c0067a000030000280000c00006000050000b8000140000600017) (cond (Nat.blt k 595) 0x880000c0000a00003000068000440013a0000b000038000140002e00007001bb80000c0051a00003 0x180001c00022000030000180001c00006000030018e80000c0000e000030000180004c00006000c5)) (cond (Nat.blt k 598) (cond (Nat.blt k 597) 0x280005c0000a000030000180001400006024a10000180001400006002dd00001800014000060000b 0x180007c00006018550000180001c00006000050000180004c00006000030001a8006140000e00003) (cond (Nat.blt k 599) 0x280000c0000e0000300002801f6c00006000030000180001c000060001d000018007040000600007 0x280000c0001a000030000280000c0000e000030000280000c0a73e000030000280000c0001a00003))) (cond (Nat.blt k 604) (cond (Nat.blt k 602) (cond (Nat.blt k 601) 0x180001c00006000030000180074c00006000050000180001c00006000050000180001c000060000d 0x180002c00006000030000280001400006019810000180000c0003a000030000380000c0001a00003) (cond (Nat.blt k 603) 0x180001c0000600005000018000ac00006000050000180007c00006000050000180001c0000600005 0x580000c0002e000030005180000c00796000030025880000c0001a000030001e80000c0000600005)) (cond (Nat.blt k 606) (cond (Nat.blt k 605) 0x3b08000140001a0177b0001a8000140008600edb0000280001c000060004f000018031040000600003 0xe80000c0012e000030000880000c000ce000030000380000c008aa000610000e80001402e460000b) (cond (Nat.blt k 607) 0x180001c00016000030000280000c0000e0000d0000180000c0030a000030000580000c0002600003 0x880005c0000a0000d000028000740002200013000028000bc0002e00025000018000140000600005))))

private def divisorWitnessGroup38 (k : Nat) : Nat :=
  (cond (Nat.blt k 616) (cond (Nat.blt k 612) (cond (Nat.blt k 610) (cond (Nat.blt k 609) 0x2800184000060000d0000180000c00052000030000280000c0001a000030000280000c0007a000d3 0x180002c00006000130001a80000c000060000d0000f80000c0000a00003000058000340026600007) (cond (Nat.blt k 611) 0x380000c00006000030000880000c0001a000030014080002c00006000030001280000c0002200003 0x180007c00006061b50000180001c000060006d0000180002c0000600007000018000ac00006001a5)) (cond (Nat.blt k 614) (cond (Nat.blt k 613) 0x180000c0000a000030000e80000c0000a000030003580000c4ed06000030000280000c0001600007 0x180000c0000a000030000380000c0000a000030000e80000c0000a000030027580002c0000600005) (cond (Nat.blt k 615) 0x180007c00006000030000180022c00006000650000180001c000060000b0000180000c0000600005 0x180001c00006000030000280000c00022000030000280001400006000070000180000c000ca00007))) (cond (Nat.blt k 620) (cond (Nat.blt k 618) (cond (Nat.blt k 617) 0x180001c00006001190000180005c00006000070000180000c00146000030000380000c00006000d3 0x18001c40000a000030003580000c0000a000030000280000c0000a000030000880000c0000a00003) (cond (Nat.blt k 619) 0x180000c00076000030003080000c00006000110000180001c00006002a5000018000340000600007 0x380000c0001a000b500001801fb4000060000507d8b80000c0004a00003000018000d4000060000d)) (cond (Nat.blt k 622) (cond (Nat.blt k 621) 0x180007c00006000110000180000c0193a000030000f80000c0000e000030003080000c0007a00003 0x180001c0000600005000018001b40001a00003000b080000c0003e00003000128000340000600029) (cond (Nat.blt k 623) 0x880000c0000a00003000ef80000c0000600007000018000ec000060000b000018000440000600005 0x380000c0000a000030000980000c0000a000030000880000c0000a000030000980000c0000a00003))))

private def divisorWitnessGroup39 (k : Nat) : Nat :=
  (cond (Nat.blt k 632) (cond (Nat.blt k 628) (cond (Nat.blt k 626) (cond (Nat.blt k 625) 0x180013c00006000070086480000c0001a000030004480000c0005e000030000580000c0014e00003 0x180000c0000a000030000280000c000060001d0000180002c000060008b0000180000c0000600a67) (cond (Nat.blt k 627) 0xb80000c00006000ef000018001940000a000030000580000c0000a000030000680000c0000a00005 0x280000c04e9a000030000b800b14000060000b0000180058400006000030005f80000c0001600003)) (cond (Nat.blt k 630) (cond (Nat.blt k 629) 0x180ef0c0002e000030000280000c00006000030000280000c0002e00017000018000140000600003 0x180001c0000600137000018032ec00006000170000180000c00086000030004a80000c0003a0002f) (cond (Nat.blt k 631) 0x680000c000060013d0000180012400006000c1000058014240000600005000018000140005600003 0x14a80000c0000e000030000680000c00052000030000380000c007a2000030000880000c0000e00003))) (cond (Nat.blt k 636) (cond (Nat.blt k 634) (cond (Nat.blt k 633) 0x1480000c00022000030000580000c0000e0000300041802e24000060000d00001816aa40000600053 0x18000440000e000050000180002c00006000050000180001c00116000030001d80000c0003a00003) (cond (Nat.blt k 635) 0x18000ac00006000050000180004c00006000070000180000c0000e000030000280000c000060006b 0x680000c0000a00003000038000140000600dc900001800014000060000d0000180005c00006000c5)) (cond (Nat.blt k 638) (cond (Nat.blt k 637) 0x180001c00006000050000380000c0000a000030008080000c0000a000050000180000c0000a00003 0x280001400006000070000180000c0000a000030000f80000c0000a000050000180601c0000600005) (cond (Nat.blt k 639) 0x180001c000060002f000018006dc00006000070000180001400006000030000280000c0002200003 0x180002c04052000030000380000c0000e000030000980000c00006000070000180007c000060000b))))

private def divisorWitnessGroup40 (k : Nat) : Nat :=
  (cond (Nat.blt k 648) (cond (Nat.blt k 644) (cond (Nat.blt k 642) (cond (Nat.blt k 641) 0x580000c000060003d0000180003400006022ed0000180002c00006000030002380000c000060000d 0xf800014000220033d00014800014000760000b000038000140000e0000d000018004dc0000600003) (cond (Nat.blt k 643) 0x1800014000060001d0000180001400006000030002c80000c0000e0000b000018037cc000060000b 0x18004e400006000030000180004c00006000050000180000c0000a00003000018000140000600007)) (cond (Nat.blt k 646) (cond (Nat.blt k 645) 0x280000c0000a000030059180000c0000a000030001280000c0002e0000301e5a80000c0006a00269 0x180001400006000590000180001400006000050000280000c0002e000030000380000c0000600003) (cond (Nat.blt k 647) 0x280000c0030a01db70000180001c000060000b0000180001400006000030000280001c0000600007 0x180001400006000030000280000c000520000700001800014000060002b0000180004c0000e00003))) (cond (Nat.blt k 652) (cond (Nat.blt k 650) (cond (Nat.blt k 649) 0x180005c00006007370000180000c065da000030000180000c0006a00003000058000140000600007 0x280000c0066a000030000380000c00542000030540280000c0000e00003000018000340000600007) (cond (Nat.blt k 651) 0x180000c00fd6000030000f80001400006000070000180000c00006000050000980000c0003a00003 0x180001400022000030067180000c0000a000030000180001400006000d300001800014000060003b)) (cond (Nat.blt k 654) (cond (Nat.blt k 653) 0x180001400016000030000380000c0027a000030000380000c00016000030003080000c0000e00003 0x1800014000060000b0053d80000c0000a000030000180001400006000030001a80000c0000600007) (cond (Nat.blt k 655) 0x280000c028ea000030000280000c0000e000030000280000c0000a000030275a80000c0000a00003 0x980000c00016000030000680000c0000600003000028000140001a000030000280000c0264e021c1))))

private def divisorWitnessGroup41 (k : Nat) : Nat :=
  (cond (Nat.blt k 664) (cond (Nat.blt k 660) (cond (Nat.blt k 658) (cond (Nat.blt k 657) 0x180001c000060003b000018004340000600007000018001b4000060000b0000180000c0000600003 0x680000c0006a000030003880000c0048200003000018000140000600007000018000d4000060000b) (cond (Nat.blt k 659) 0x280001c00006000130000180002c0000e000030004a80000c01ea6000030000382ba6c0000600003 0x18000140000a000030000380000c0000a000030369880000c0000e000030000280000c0002200003)) (cond (Nat.blt k 662) (cond (Nat.blt k 661) 0x180001c000060001f0005680000c0263200003005f080000c0001a000030001d80142c0000600005 0x180000c0001a000030036980000c0002e000030000180007c0000600007000018000340000600821) (cond (Nat.blt k 663) 0x280000c001ca000030000280000c00016000030281480000c0000a000030000380000c00006002e7 0x18000bc00006000050000180004400006000030000380002c00006000030000280000c0001600003))) (cond (Nat.blt k 668) (cond (Nat.blt k 666) (cond (Nat.blt k 665) 0x180001400006000070000180001400006000050000280000c047aa000030000280000c0000600005 0x180000c00026000030000280000c0000e000030000280000c000fe0000300002800014000060002f) (cond (Nat.blt k 667) 0x580000c00006000030000680000c0000a000050000180003400006000050001480000c000060000b 0x380000c0000a00003000018000140000600005000018008ec00006000050000180000c0000a00003)) (cond (Nat.blt k 670) (cond (Nat.blt k 669) 0x3680000c0022a000030000380000c0000a00003000b080000c0000a000030000580000c0000a00003 0x180009400006000070000180025c000060000b000928001b400016000030000b80000c0002200003) (cond (Nat.blt k 671) 0x280000c0001a000030001280000c00006000070000180004c0000e000030000180000c0000e00003 0x280001400006000350000880000c0000a000030000380000c0000a000030000280000c0047200003))))

private def divisorWitnessGroup42 (k : Nat) : Nat :=
  (cond (Nat.blt k 680) (cond (Nat.blt k 676) (cond (Nat.blt k 674) (cond (Nat.blt k 673) 0x180002c00006000030005a80000c001a600003000038001941cec2000030000280000c0005200003 0x180005c00006009e3000018000340000600059000018000140000600007000098000140002600003) (cond (Nat.blt k 675) 0x280000c0004a000030003f80000c00022000030000980000c00266000030000980000c000060000b 0x180004400006000070000180020c000060000700002800ecc00006000030000280000c0000e00003)) (cond (Nat.blt k 678) (cond (Nat.blt k 677) 0x280000c00022000030000280000c0009e000030000280000c00022000030000280000c0000600005 0x180001400056000030000280000c0000e000030000280000c00026000030000280000c0000600003) (cond (Nat.blt k 679) 0x6e480000c000060000d0000180000c0000e000050000e8000140000600071000018000140000600007 0x21380000c00006000130000280000c0002e000030000280000c00006000050000380000c0059e00003))) (cond (Nat.blt k 684) (cond (Nat.blt k 682) (cond (Nat.blt k 681) 0x180004c0000a000030000680000c0000a0000300ebd80000c00006114f50000180002c0000600003 0x180000c0000600007000018001ac00006000050000180002c0000600005000018002740000600005) (cond (Nat.blt k 683) 0x180001c00006000030003080000c0000e000030000580000c0006a000030000180001c0000600017 0x280000c0000e000030000180339400006000070000180001400006000030000280000c0000602a73)) (cond (Nat.blt k 686) (cond (Nat.blt k 685) 0x3680000c0000e0000300be480000c00d5a000030000380000c0000a000030000280000c0003e00003 0xad5580000c0008e000030008780000c0001a014e70036980001400116000030000180001c0000600003) (cond (Nat.blt k 687) 0x180001c00006000050000180007c00006000030002380000c0000e000030000180002c0000600003 0x180001c000060000500001969e2c00006000070000180001400006000050000180002c0000600005))))

private def divisorWitnessGroup43 (k : Nat) : Nat :=
  (cond (Nat.blt k 696) (cond (Nat.blt k 692) (cond (Nat.blt k 690) (cond (Nat.blt k 689) 0x280000c00006000050000180001c00006000050000180037c00006000050000180004c0000600005 0x880000c0000e000050000280000c0002e000030000280000c0001a000030000680000c0003e00003) (cond (Nat.blt k 691) 0x280000c0000a000030003f80000c0000a000030004580000c0000a000030000380000c0008e00003 0x180001400006000430000180001400006000030000280000c00022000030000280000c0000e00003)) (cond (Nat.blt k 694) (cond (Nat.blt k 693) 0x18000140000e000050000980001c0000600059000018000d4000060000700001800014000060006d 0x180000c0000a000030000280000c002f6000030000280000c000560000b000018000140000600007) (cond (Nat.blt k 695) 0x980000c00026000030000380000c000060000d0072b80000c0009200003000018000440000600005 0x380000c00006000050000180001c00006000050008c8001640641200005000098013ac0006a00003))) (cond (Nat.blt k 700) (cond (Nat.blt k 698) (cond (Nat.blt k 697) 0x28000340007a000170000280004c001c600005000018000a400006000070000180000c0003e00003 0x280000c0001a000030000280000c0000e004d503b6f8000140001600067000028069a40096200313) (cond (Nat.blt k 699) 0x1800014000060000b0000180001400006000050000580000c0000e000030000b80000c0003e00003 0x1800014000060013300001800014000060001f0000280000c37382000030000280000c0005200003)) (cond (Nat.blt k 702) (cond (Nat.blt k 701) 0x180016400006000050000180000c0000a000030000280000c000b2000030000280000c0000e00007 0x380000c000060000d00001800014000060000d0000280000c0000e000030000280000c0000600005) (cond (Nat.blt k 703) 0x18000741ef7a000030000280000c0000600005000a580000c0000e000030001280000c0002600003 0x1e80000c000e2000030000880000c000fe000030000980000c001e2000030000880000c000060003b))))

private def divisorWitnessGroup44 (k : Nat) : Nat :=
  (cond (Nat.blt k 712) (cond (Nat.blt k 708) (cond (Nat.blt k 706) (cond (Nat.blt k 705) 0x880000c000060000700001800044000060000d0000180004400006000070000180005c0000600003 0xe080013c0000a0000d0000580001c0000a000070000180000c009020000b0000180000c0016a00003) (cond (Nat.blt k 707) 0x3f80000c000220000d0000180001400006000070000180001400006000030001780000c0002200003 0x280000c0000e000030000280007c00382000030000680000c0011600003000018000d4000060000b)) (cond (Nat.blt k 710) (cond (Nat.blt k 709) 0x180003400006000030000380000c0003e000030000580002c0000a00067000028000440002e0000b 0x185aebc00006000070000180002c00006000130000180001c00006000610000180007c0000600007) (cond (Nat.blt k 711) 0x280000c0014e0000300002800014000060003b00001800014000060000302e6b80002c0000600007 0x280001400006107e700001800014000160000b0000180000c0000a000030000380000c0002e00003))) (cond (Nat.blt k 716) (cond (Nat.blt k 714) (cond (Nat.blt k 713) 0x580000c0000a0000700001800014000060000d0000180001400006000030000280000c0000e00003 0x28000140000600025000018000140000600007000018000a4000060001700001800eb4000060011b) (cond (Nat.blt k 715) 0x380000c0000a000050000280000c000060000d0000180004c000060000b0000180019c0013a00003 0x1807d9c000060000b0000180001c000060002f0000180229400006000070000180002c0000600003)) (cond (Nat.blt k 718) (cond (Nat.blt k 717) 0x280007c0000e000050000880001400006000070000180002c0000600007000018000340000601837 0x180070400006000070000180000c00016000030000280000c00006000050000180001c000060163d) (cond (Nat.blt k 719) 0x6380000c0000a000030026780000c0000a00007000018002cc00006000130000180001c0000600025 0x580001400006000070000180000c0001a000030000380000c0003e00003000d180000c0000a00003))))

private def divisorWitnessGroup45 (k : Nat) : Nat :=
  (cond (Nat.blt k 728) (cond (Nat.blt k 724) (cond (Nat.blt k 722) (cond (Nat.blt k 721) 0x14800014002c2000030001480000c0000e000030036980000c0000e000050000180001c0000600005 0xa580000c0000a000030000680010c0000600007000018067f40000600005000218000940000a0002b) (cond (Nat.blt k 723) 0x180001c00006000030000180001c000060003d0000180000c247b2000030000380000c0017e00003 0x280000c0003e000030000280000c013de0000300002971f1c00006000070000184f034000060000d)) (cond (Nat.blt k 726) (cond (Nat.blt k 725) 0x180001400006004ff0000180005c00006000050001480000c0000a000030035080000c0000a00003 0x180011c00006000070000180000c00016000030000b80000c0000a00003000018000140000600199) (cond (Nat.blt k 727) 0x68000940000a000050000180000c0000a000030000280000c0004a000030008680000c0000e00003 0x1ac80000c00016000050000180000c0000600007000018001c400006000030000380000c0000600623))) (cond (Nat.blt k 732) (cond (Nat.blt k 730) (cond (Nat.blt k 729) 0x380000c0000600007000018047ec00006000df0000180001400006000030001e80000c00c4600003 0x18002b400006000050000180002c00006000050000180000c0000a000030000380000c0000a00003) (cond (Nat.blt k 731) 0x180001c000060001700001800044000a6000030000280000c0002600003000018000740000600005 0x180000c0000a000030000380000c1ff3a000030000880000c000060006b00002800044000060000b)) (cond (Nat.blt k 734) (cond (Nat.blt k 733) 0x180014c00006000050000880000c0000a0000500005800074000160000700001800044000060004f 0x51c80000c0000a000030000880000c0000a000030000580000c0000a000030000880000c0000600005) (cond (Nat.blt k 735) 0xe80000c0001600005000098000340004a000050000280002c0000a000030000880000c0000a00003 0x180002c000060006b0000180002c00006000030001580000c000ca0000301226800014006b600003))))

private def divisorWitnessGroup46 (k : Nat) : Nat :=
  (cond (Nat.blt k 744) (cond (Nat.blt k 740) (cond (Nat.blt k 738) (cond (Nat.blt k 737) 0x180002c000060000500001800d64000060000500001800014000060001100001800014000060003b 0x28880000c0009e000030000280000c0002e000030000280000c00016000050000980a41400c3e00005) (cond (Nat.blt k 739) 0x180043c0000600005000018000440000600005000018000140000600007000018000140000600003 0x180001400006000030000880000c0184a000590000180001400006000030000380000c0001600005)) (cond (Nat.blt k 742) (cond (Nat.blt k 741) 0x28000d400006000050000280004400006000df000018000140000600c83000018000140000600043 0x980000c0000a000030000180001400006001f70000180001400006000050000180000c0000e00003) (cond (Nat.blt k 743) 0x680000c0008e0000300a2680000c00052000030017c80000c00112000030000680000c0008e00003 0x380000c0000a000030000e80000c0000600017000018000f40000600003037e980000c0010600003))) (cond (Nat.blt k 748) (cond (Nat.blt k 746) (cond (Nat.blt k 745) 0x680000c0000a000030000180001c00322000030000280000c000ce000030000280000c0001600003 0x180000c00016000030001280002c0000a000610000180001c00006000290000180000c0000a00003) (cond (Nat.blt k 747) 0x180002c00006000950000180007c000060003d00001806cc4000060000b0000180000c0003e00003 0x380000c000060000b0009b80000c0001a000030000280000c0000a000030000980000c0000a00003)) (cond (Nat.blt k 750) (cond (Nat.blt k 749) 0x1800014000060002f0002480000c0000a000030000180001c000060000b0000180000c0002e00003 0x380000c0000a000030000280000c00ca6000030000280000c0000a000030000880000c0000a0001f) (cond (Nat.blt k 751) 0xc2480000c0000a000030000180001400006000430003f80000c0000e00003000748000140000600003 0x1d480000c0000e000030004180000c02a0a000030000380000c0004a000030000180001c0000600013))))

private def divisorWitnessGroup47 (k : Nat) : Nat :=
  (cond (Nat.blt k 760) (cond (Nat.blt k 756) (cond (Nat.blt k 754) (cond (Nat.blt k 753) 0x5a80000c0002e000430000180000c0007a000030004b80000c0002e000030000380000c0002600003 0x2fb280000c00086000030000180003400006000250000e80000c00016000030000680000c0050200003) (cond (Nat.blt k 755) 0x180001400006000130000180003400006000050000180001c00006002930000180002c0000600515 0x280000c00006000070000180002c00006000130000180030400006001bb000018000140000600007)) (cond (Nat.blt k 758) (cond (Nat.blt k 757) 0x280000c0002e000030000280000c00056000030000280000c00016000030000280000c0003a00003 0x18000a4000060025f000018000d400006000110000180000c0084e000030000280000c0000e00003) (cond (Nat.blt k 759) 0x18000140000600007000db80000c0000a00003019e980000c0000a000030003880000c0000a00003 0x180001400006000050000180001c00006000030000580000c0012e00003000018000a4001be0000b))) (cond (Nat.blt k 764) (cond (Nat.blt k 762) (cond (Nat.blt k 761) 0x180011c0000600003002ab80000c0000a000030000680000c0000a000030000980000c0000a00003 0x180001c00006000030000280000c00006000050000180000c0000a000030000680000c0000a00005) (cond (Nat.blt k 763) 0x580000c0000a000030003280000c0000a000050000180016400006000030379780000c0000a00003 0x18003c400006000050000180ca7c00006000050000180000c0000a000030008680000c0000a00003)) (cond (Nat.blt k 766) (cond (Nat.blt k 765) 0x180001c00006000030000380000c12df6000030002180001c00006000050000180019c00006003e5 0x1800014000060000d00023800a4c0020200011000018000140000600017000018037240000600005) (cond (Nat.blt k 767) 0x1800014000060000b0000180001400006000030000280000c000060000700001800014000060cfb5 0x180000c00272000030003880000c0039200e210000180025c0000a00003000018000140000600061))))

private def divisorWitnessGroup48 (k : Nat) : Nat :=
  (cond (Nat.blt k 776) (cond (Nat.blt k 772) (cond (Nat.blt k 770) (cond (Nat.blt k 769) 0x5380000c00166000030005180000c000060000500001800014000060000700001800014000060000b 0x180001400006000030000280000c0012e000110000180000c0007a000030002180000c0002200003) (cond (Nat.blt k 771) 0x748000bc0000a000030002c80000c0000a000030001d80000c0000a0000300033800014000060000d 0x18000140000600011000018000140000601cb5000018000140000600005000018000440006a00005)) (cond (Nat.blt k 774) (cond (Nat.blt k 773) 0x18006dc0000600005000018001240000600005000018001840000600005000018000140000600017 0x280000c0000600005000018000d40000600005000018000bc000060000500001804e1c0000600005) (cond (Nat.blt k 775) 0x980000c000b2000030000180000c00006000110000180001c000060002b0000180000c0004a00003 0x280000c011ea000050000180057400006000050000180001c00006000050000380000c0000a00003))) (cond (Nat.blt k 780) (cond (Nat.blt k 778) (cond (Nat.blt k 777) 0x18000340000a000030004480000c0000a0000300009800074000060000500001807c340012e00003 0x180002c0000600d3d0000180001400006000070000180000c00006000070000180092c000060001d) (cond (Nat.blt k 779) 0x280000c0000e000030000280000c00006000050000180002c00006000070000180000c0000600007 0x280000c03362000030000280000c00022000030000280000c00016000030000280000c0002e00003)) (cond (Nat.blt k 782) (cond (Nat.blt k 781) 0x16780000c0000e000030000580fc2c000060000b0000180001400006001750000280000c0002200003 0x180000c00016000030002180007400006000030000380002c00006000050000380000c0001a00003) (cond (Nat.blt k 783) 0x18000ec000060000b0000280000c0001a000030000280000c0000e000030000280000c0000a00003 0x180004c00006000070000180001400006000050000580000c0000600007000018000440000600007))))

private def divisorWitnessGroup49 (k : Nat) : Nat :=
  (cond (Nat.blt k 792) (cond (Nat.blt k 788) (cond (Nat.blt k 786) (cond (Nat.blt k 785) 0x680000c0000e000030000180000c0000e000030001d80000c0001a000030000380000c0003a00003 0x580000c00026000030000280000c00006000050000380000c000860017f000028060ec0002e002b3) (cond (Nat.blt k 787) 0x280000c0003a000030000280001400026000030000380000c0002200003000018000140051a00003 0x180001400006000130041980000c004be0000300001803614000060000b0000180004c0000600003)) (cond (Nat.blt k 790) (cond (Nat.blt k 789) 0x18000140000a000030005980000c0000a000030002c80000c0000a00003000018000140000601163 0x1800014000060001f000018000140000600003009ab80000c0355a0000301e0f8000140000600007) (cond (Nat.blt k 791) 0x15080000c0000a000030000380000c0000a004430000180000c0000e000070000180005c0000600151 0x180041c00006000070000180002c00006000050000180001c00006000050000180000c0000a00003))) (cond (Nat.blt k 796) (cond (Nat.blt k 794) (cond (Nat.blt k 793) 0x280000c0000e000030000280000c00022000030000280000c04832001b100001800014000060000d 0x28001c400026000050000580022c0000a000030000280000c00026000030000280000c0002200003) (cond (Nat.blt k 795) 0x280007c0000e000050000380007c001d216ec50005a8000140005e0000b007ac80001400a4e016bd 0x280000c00006000070000180001400006000fb000018000140000a000030000e80000c0000600003)) (cond (Nat.blt k 798) (cond (Nat.blt k 797) 0x18000ec0000600007000018000740005e000250000280000c00026000030000280000c0001a00003 0x18037f400006000030000280001c00006000050000180001c00006000030000180001c000060285d) (cond (Nat.blt k 799) 0x180001400006000030000280000c000b2000030000280000c000060016f0000180000c0000600007 0x180000c0000a000830000180001c00006000030000980000c0000e000030032980000c0000600017))))

private def divisorWitnessGroup50 (k : Nat) : Nat :=
  (cond (Nat.blt k 808) (cond (Nat.blt k 804) (cond (Nat.blt k 802) (cond (Nat.blt k 801) 0x18002fc00006632150000180007c000060000500001807b1c00006000050000180001c0000600005 0x280000c0000a00003000018000140000e000030000280000c0005e0000500001800044000060000b) (cond (Nat.blt k 803) 0x180001400016000050000e80ed140000e00005000b780001c0002e00005000038000340000a00007 0x180001c00006000110000180001c000060001d0004a80000c0000a000030000180001400006000ad)) (cond (Nat.blt k 806) (cond (Nat.blt k 805) 0x180054400006000070000380000c0000a00003000728000440000600005000018000a400006000a7 0x180002c00006000050000180000c0027a000030000380000c00016000030000180000c0000e00043) (cond (Nat.blt k 807) 0x2480001c0000a00007000ef80004c00006000030000580000c0003a000030000880000c000060119b 0x18000140000600007000018000140000e000030000280001c000060000b0000380000c0012a00003))) (cond (Nat.blt k 812) (cond (Nat.blt k 810) (cond (Nat.blt k 809) 0x209a8001ac00006000df000018000140000600bcf0000180001400006000030000280010c0000600003 0x1e80000c0000a0000d013d780005c0000a000110000980001400026000030000280000c0000e00003) (cond (Nat.blt k 811) 0x28000440000e0000500001802d1c000060003b000018002b4000060000d000018000740000600003 0x380000c0000a000030000380000c0000a0000b00003800014000e200007000178000140000e00017)) (cond (Nat.blt k 814) (cond (Nat.blt k 813) 0x380000c1da820000700001800014000060000b0000180000c0000a00003000018000140000600095 0x1800014000060000d0000180001400006000070000180001400006000050000180000c0000a00003) (cond (Nat.blt k 815) 0x180001400006000b5000018000140000600029000018000140000600007000018000140000600011 0x380000c00026000030000680000c0000e00003000018000ac00006000070000180110c000060000d))))

private def divisorWitnessGroup51 (k : Nat) : Nat :=
  (cond (Nat.blt k 824) (cond (Nat.blt k 820) (cond (Nat.blt k 818) (cond (Nat.blt k 817) 0x180001c00006000030000180004400006000030002780000c00006000110001580000c0003a00003 0x3880000c0000a000a7000158000ec0000a00a6f000068000440000a000430022a8000940000a0001d) (cond (Nat.blt k 819) 0x280000c00006000030000380000c00022000030000180001c00006000030000580000c0000a00003 0x1480000c0000a000030000380000c0000a000030000980000c0000a000030000280000c0004a00003)) (cond (Nat.blt k 822) (cond (Nat.blt k 821) 0x4b4780000c0000a000030000680002c00006000050000195d3ac00006000050000180000c0000a00003 0x180000c00006000050000180001400006000070000180001400006000590000680000c0000a00003) (cond (Nat.blt k 823) 0x2c80000c00006000070000180000c0026e000350000180001400006000050000180002c0000600005 0x980000c0000a00003003f080000c00016000030000180001c00006000030001e80000c0000e00003))) (cond (Nat.blt k 828) (cond (Nat.blt k 826) (cond (Nat.blt k 825) 0x180000c008d2000030000380000c0008e000030000580000c0000e000030000b80000c0000600003 0x180001c00caa000130000280095c00006000030000180004400006000050000380000c0000600035) (cond (Nat.blt k 827) 0x88000140000600005000028002d40000e000130000280003400006000070000b80000c0022a0006d 0x26080000c0000e000030000280000c00006000050000180028c000060000500038800014000520006d)) (cond (Nat.blt k 830) (cond (Nat.blt k 829) 0x1800b8c00006000110000180000c0004a000030000680000c0000a000030000e80000c0000a00003 0x180001c00022001cd0000380012400006000290000180000c0000e00011000018000340000600043) (cond (Nat.blt k 831) 0x1e8000ec000060000d0000180004c0000600003001e880000c0000a00003000018000140000600005 0x180005c0000600003000018007ac00006000030000280000c00006000030000b80000c0001600003))))

private def divisorWitnessGroup52 (k : Nat) : Nat :=
  (cond (Nat.blt k 840) (cond (Nat.blt k 836) (cond (Nat.blt k 834) (cond (Nat.blt k 833) 0x280000c00182000030000280000c0001a00003001a380000c000060000d000018001c4000060000d 0x180001400006001c10000580000c00076000030000880000c00006000030000280000c0000e00003) (cond (Nat.blt k 835) 0x1800034000060000b0000180000c0000a000030000580000c0000a000030000380000c0000a00003 0x380000c001c6000030000980000c0000e000030000680000c0000600005000018000340000600003)) (cond (Nat.blt k 838) (cond (Nat.blt k 837) 0x3880000c00026000030000380000c00892000030038480000c0000e000030000680000c0008e00003 0x180000c000da000030003080000c01ba60000300001c191ec00006000170000580001c0000a00007) (cond (Nat.blt k 839) 0x380007400006000050000180000c00006000050000280000c0000e000030000280000c0000a00007 0x180001c0000a000030003380001c000060004300001800ee400006000070000180000c0046600003))) (cond (Nat.blt k 844) (cond (Nat.blt k 842) (cond (Nat.blt k 841) 0x180007c00006000530000180000c00006000050000180007c00016000030000380000c000220001f 0x180001c000060015d00dc880000c0000e00005000098000140005200007000018000a40000600071) (cond (Nat.blt k 843) 0x280000c00006000050000180007400006000050000180025c0000600007000018005d40000600101 0x2800014000060000d0000180000c0000a870e9000018000140000600013000018000140000600003)) (cond (Nat.blt k 846) (cond (Nat.blt k 845) 0x680000c0000e000030000f80000c00056000030000180002c00006000130000180000c0001a00003 0x183e8840000a000070000180014c00006001330000180001c00006000030000380000c02c1e00003) (cond (Nat.blt k 847) 0x180001c00006000050000180003400006000050000180002c00006000050000180001c0000600007 0x180004400006000050000180001c00006000050000180004400006000050000182ebc40000600005))))

private def divisorWitnessGroup53 (k : Nat) : Nat :=
  (cond (Nat.blt k 856) (cond (Nat.blt k 852) (cond (Nat.blt k 850) (cond (Nat.blt k 849) 0x18000140000a0000300d9d80000c0000600049000018008e40000600011000018000140000600005 0x180002c00006000050000280000c0001a00003000018000140000600065000018000140000600011) (cond (Nat.blt k 851) 0x11c80000c0000a000030000e80000c0000a00003000728000140000600053000018000140000600003 0x180007400006000050000280013c00022000350000280002c00086000030004e80000c0001600003)) (cond (Nat.blt k 854) (cond (Nat.blt k 853) 0x380000c002b60008b000018000140000607d8d000018000140000600013000018000140000600005 0x17380000c0000a000030001280000c0000a000030000280001400006000070004180000c0002e00003) (cond (Nat.blt k 855) 0x33c80000c0000e0000301c948000ac00006000050000180001c00006000030008680000c0000a00003 0xb800014000160001100003800014000ce000050e9b28000940005e000050002480011c0000a00003))) (cond (Nat.blt k 860) (cond (Nat.blt k 858) (cond (Nat.blt k 857) 0x380000c0002e000030000280000c00006000030003680000c0000a000030003f8000d40000a00007 0x18002240000600003006f980000c00026000030000580000c0000e00003000b38001640000600007) (cond (Nat.blt k 859) 0x180074c0000600007000018000a4000060003b0000180005c00006000050000180000c0000a00c25 0x380000c0002600003000088000140043a00005000058000a40007600005000018572e40000600223)) (cond (Nat.blt k 862) (cond (Nat.blt k 861) 0x180000c0000a0042d0000180001c00006000110000180000c0000e000030000680000c0002200003 0x180000c0000a000030000580000c0000a00003000018000140000a0000b000018000340000600005) (cond (Nat.blt k 863) 0x18000d4000060000d0000180001c0000a000030005f80000c0000a000030008d80000c0000a00005 0x1a80000c0000a000030000680000c0000a00007000018000140000600007000018000140000600007))))

private def divisorWitnessGroup54 (k : Nat) : Nat :=
  (cond (Nat.blt k 872) (cond (Nat.blt k 868) (cond (Nat.blt k 866) (cond (Nat.blt k 865) 0x1780000c0000a000030007480000c0000a000030002180000c0000a000030000e80000c0000a00003 0x980000c00022000030000180001c000060002b0000180000c0339e000030001580000c0000a00003) (cond (Nat.blt k 867) 0x180000c00016000030000380000c0001a000030000180000c00026000030000180000c0001a00003 0x1800014000060000b0000180001400006000ad0000180001400006000070000280000c0000600007)) (cond (Nat.blt k 870) (cond (Nat.blt k 869) 0x380000c006b6000030000680000c0000e00097000018000140000600007000018000140000600007 0x280000c00026000030000280000c00766000030000280000c0000e000030000280000c0002e00003) (cond (Nat.blt k 871) 0x18000ec00006002dd0000180004c0000a000030001a80000c0000a000030001280005c0000600003 0x180004c00006011ef0000180001c00006000050000180001c0000600005000018002240000600005))) (cond (Nat.blt k 876) (cond (Nat.blt k 874) (cond (Nat.blt k 873) 0x9bd80000c0000a000130000180001400006000030000280000c0002e000030000280000c0000600007 0x180001400006000030000280007c000060637d000018005bc0000a00003000b380000c0000a00003) (cond (Nat.blt k 875) 0x280000c000060000500001800b3c00006000050000180005c00006000050000180009400006001d3 0x38025540002e000030000580000c0000e000030000680000c000760000300001800d1c0162a00003)) (cond (Nat.blt k 878) (cond (Nat.blt k 877) 0x1e80000c0000e000030000180000c0000e000030000b80000c046a6000030000380000c0000a00011 0x280000c0d9220317300a1780000c00022000030007d80000c0000a000030000680000c0000a00003) (cond (Nat.blt k 879) 0x38006bc00006000650000180001c000060000d0000180619c00006000030000280000c0052600003 0xaeed80000c0000a000030000380000c0000a000030004480000c0000a000030006380000c0000a00003))))

private def divisorWitnessGroup55 (k : Nat) : Nat :=
  (cond (Nat.blt k 888) (cond (Nat.blt k 884) (cond (Nat.blt k 882) (cond (Nat.blt k 881) 0x580000c01976000130000680000c000060000d000018000140002e000030001580000c0000a00003 0x180004c00006000050000180001c00006000050000280001400006b18c9000018000140002600003) (cond (Nat.blt k 883) 0x180001c000060000b000018022fc00006000030004580000c003e600003000358034fc0000600005 0x580000c00006000070000180001400006006c5000018000140000600007000018004cc0000600f0b)) (cond (Nat.blt k 886) (cond (Nat.blt k 885) 0x18000140000600007000018000140000600025000018000140000a000030003280000c0000a00003 0x5a80000c0000a0000300001800014000060000700001800014000060001700001800014000060000b) (cond (Nat.blt k 887) 0xb80000c0000a000030347f80000c0000a000030009c80000c0000a000030000380000c0000a00003 0x180001400006000070000180001400006000030000280000c0000600005000018001240000600005))) (cond (Nat.blt k 892) (cond (Nat.blt k 890) (cond (Nat.blt k 889) 0x280000c0000600005000018003c40000600005000018000ec00006000050000180001c0000600005 0x1804c6400006000050000180018400006000050000180002c00006000030000980000c0001600003) (cond (Nat.blt k 891) 0x180001c0000600005000018017540000a000030002380000c000a6000030000380000c0003a00005 0x280000c002ea000030000280000c0000e000030000280000c0002e000030000180001c0000600005)) (cond (Nat.blt k 894) (cond (Nat.blt k 893) 0x580000c14042000030000280000c0000e000030000280000c00566000030000280000c01af200003 0x280000c00026000030000380000c0000a00003000018000140000600035000018000140000600007) (cond (Nat.blt k 895) 0x180001dd3ea2000470000280003400026000070000280001400006000030000280000c0000e00003 0x280000c0068e000030000280000c0000e000030000280000c0002e00003000028000340000600005))))

private def divisorWitnessGroup56 (k : Nat) : Nat :=
  (cond (Nat.blt k 904) (cond (Nat.blt k 900) (cond (Nat.blt k 898) (cond (Nat.blt k 897) 0x280002c000060000500001800f5c00006000050000180109c00006030910000180000c0008e00003 0x7280000c0000e000030000980000c00016000030000380000c00006000030000280000c0007600003) (cond (Nat.blt k 899) 0xfc280000c0000e000030000280005c0000600f07000018017ec000060008b0000180001c0000600003 0x4480000c0490a000030000180146c00006000050000180001c00006000050000180000c0068e00003)) (cond (Nat.blt k 902) (cond (Nat.blt k 901) 0x280000c02866000030000280000c00182000030000280000c0000600239000018000140000600003 0x18000ec00006000030000280000c001a6000030030b80000c0000a000030000280000c0000e00003) (cond (Nat.blt k 903) 0x776480000c0007a000030000380000c00dfa0000300009800014000060000700001800034000060079f 0x18002cc00006000890001280000c0000e0000b0000180001400006000030000280000c0000e00003))) (cond (Nat.blt k 908) (cond (Nat.blt k 906) (cond (Nat.blt k 905) 0x580000c00006000050000180005c00006000050000180002c0000600007000018000ac0004a00003 0x55f9780000c0000a000030000680000c0000a000030005180000c0000a000030000580000c0000a00003) (cond (Nat.blt k 907) 0x280000c001f6000030000180000c0001600003045d180000c0000e000030000180002c0000600005 0x38000440000600017000018000140000600007000018000140000600049000018000140000600003)) (cond (Nat.blt k 910) (cond (Nat.blt k 909) 0x180001c000060001d0000880002c0000a0003b0014380000c00022000030000180000c0004a00003 0x280000c00022000030000280000c0000e000030000280000c00022000030000280000c0000600005) (cond (Nat.blt k 911) 0x1800014000060000300002800014000060005300002802b9c000060000d0000280000c0000600003 0x180034c00006000110000180001400006000c700001800014000060000b000018000140000600007))))

private def divisorWitnessGroup57 (k : Nat) : Nat :=
  (cond (Nat.blt k 920) (cond (Nat.blt k 916) (cond (Nat.blt k 914) (cond (Nat.blt k 913) 0x180007400006000030000380000c000060000700001800404000060000b00001943eac00006000a7 0xe80007c00006000050000180001c0000600005000018000140000600003000098000440000600007) (cond (Nat.blt k 915) 0x280001400006009eb0000180001400006000030000180001c000060018d000018000340000600007 0x180002c00006000130000180001c0016a00005000148000440000a0000b000a88003bc0000a00011)) (cond (Nat.blt k 918) (cond (Nat.blt k 917) 0x1280000c000060003d0000180000c00026000030000880000c0000a00003000018000340000600007 0x180005c00006000110000180001400006000030000280000c000160001d000018032e40000600003) (cond (Nat.blt k 919) 0x280000c00022000030000280000c00006000050000180002c00006000050000180001c0000600083 0x18000a400006000030001280001400006000070000280000c00006000050000280000c0000e00003))) (cond (Nat.blt k 924) (cond (Nat.blt k 922) (cond (Nat.blt k 921) 0x180004400006002330000180001c00006000050000180000c0000a000030001e80005c00006010bb 0x280000c006b6000030000280000c00006000030000280000c0000a000030000980000c00006006f1) (cond (Nat.blt k 923) 0x180014c00026000030008680000c0000a000030000880000c0000a000030000380000c0000a00003 0x280000c0104e0000b000018001fc00006000650000180005c0000600bcb0000180002c0000600003)) (cond (Nat.blt k 926) (cond (Nat.blt k 925) 0x180004c00006002330000180001c00006000030000680000c0000e000030005980000c0001600003 0x180007c000060003d0000180000c067d6000050000180001c000060000b000018000340000600007) (cond (Nat.blt k 927) 0x2480000c0000a000030000380000c0000a00003000018000140000600047000018000140000600007 0x183b78c000060000d0000280000c00022000050000280000c0001a000030000280000c0000600005))))

private def divisorWitnessGroup58 (k : Nat) : Nat :=
  (cond (Nat.blt k 936) (cond (Nat.blt k 932) (cond (Nat.blt k 930) (cond (Nat.blt k 929) 0xb80000c00022000030000180000c00016000110000180001c000060000b0000180000c0000e0045d 0x280000c01d1e000030000280000c00022000030000280000c0001a000030000880000c0012a00003) (cond (Nat.blt k 931) 0x380000c031b2000030000f80000c0003a0000d000018000140002e000030000280000c0001600003 0x18001ac000060003b0000180002c00006006850000180000c000c2000030000180002c0000600003)) (cond (Nat.blt k 934) (cond (Nat.blt k 933) 0x18006940000a0001d0000180010c000060000b0000180000c0000a00003000018000140006a00011 0x4480000c0000a000030000280000c00086000030000180002c0000600005000018000340000600007) (cond (Nat.blt k 935) 0x4b80000c00026000030000180004400006000050000180000c0000a000030016280000c0000a00003 0x180014c00006000050000180000c0000a0000700b3a8005740021e000030000180000c0000e00003))) (cond (Nat.blt k 940) (cond (Nat.blt k 938) (cond (Nat.blt k 937) 0x18002d400006000050000180128c00006000050000180004c0000600005000018028c40000600005 0x580000c0389e000030000380000c00aca000030000180001c00006000e90000180004c0000600007) (cond (Nat.blt k 939) 0x29480000c0001a000030000980000c00016000030000380000c0923e000030000980000c0000e00003 0x180000c000fe000030001280000c001ca000030000180000c0006a000030000280001c0000600003)) (cond (Nat.blt k 942) (cond (Nat.blt k 941) 0x180003400006001990000285cf5400006000070000181af8400006002870000180002c00006001cf 0x280000c0000a0000300d5580000c0000a000030000180001400006000070000180002c0000600003) (cond (Nat.blt k 943) 0xe480000c00166000030000280000c000da000030000280004400006000030001280000c0000600003 0x180001c000060074b0000380000c0000a000350055e80000c000060013d00001801de40000600003))))

private def divisorWitnessGroup59 (k : Nat) : Nat :=
  (cond (Nat.blt k 952) (cond (Nat.blt k 948) (cond (Nat.blt k 946) (cond (Nat.blt k 945) 0x28000bc00506000050000580079c0000a000130000280000c0003a000030000180013c000060000d 0x380000c0000e000030000180000c000060000b000018000140000600125000018000140004a00e9b) (cond (Nat.blt k 947) 0x2780000c0000e00003000028000140000e000030000280000c000060000700001800014000060007f 0x180001c00006000070000e80004c0000a0003b000028000340000e000170000380000c0002600003)) (cond (Nat.blt k 950) (cond (Nat.blt k 949) 0x27e80000c0000e000030000580000c00006000070000180003400006000130000180000c00a5200003 0x180000c0a1260000d0000180001c00006000030000380000c00092000050005a8000ac0000a00003) (cond (Nat.blt k 951) 0x280000c00016000030000280000c00022000030000280000c0000e000070000280001c0001600005 0x280000c0020e000030000280000c0000e000030000280000c00466000030000180000c0000e00003))) (cond (Nat.blt k 956) (cond (Nat.blt k 954) (cond (Nat.blt k 953) 0x1800014000060000d0000180001400006000050000181a00c00006000050000180007c0000600003 0x180001c0000600005000018000140000617d4d00006800014000060001f00001800014000060001d) (cond (Nat.blt k 955) 0x280002c000220000d0000280001c000060031d0000180000c0075a000030001280000c0000600005 0x280000c0000600005000018178b400006000050000b80002c0000a0001f000088000140003e01e01)) (cond (Nat.blt k 958) (cond (Nat.blt k 957) 0x280000c0022a000030000280000c000260007f00f0080025c0000a000030000380000c0000600003 0x680000c0000e000030049280000c0007a0000300003800094000060000b0000180001c0000e00003) (cond (Nat.blt k 959) 0x1800704000060000500001800014000060001f0000180001400006000030000280000c0002600003 0x280000c00022000030000280000c0003a0000300002800014000220000b0006f8021a40000600005))))

private def divisorWitnessGroup60 (k : Nat) : Nat :=
  (cond (Nat.blt k 968) (cond (Nat.blt k 964) (cond (Nat.blt k 962) (cond (Nat.blt k 961) 0x32380000c0013a000030017c80000c00006000050000187d48c0000600011000018000140000600003 0x280000c000b20000d0000180000c0000e000030000b80000c01352000030001580000c0014e00003) (cond (Nat.blt k 963) 0x180002c00006000050000180000c0000a000070000280000c0000e000030000280000c0014e00003 0x1480000c0000a000030000380000c0000a000030006080000c0000a000050003580000c0000600005)) (cond (Nat.blt k 966) (cond (Nat.blt k 965) 0x180001400006000070000180001400006000030000280000c000e2000050000180001c0000600003 0x18000340000600007000018000bc00006000030001280000c000c2000030000f80000c0000a00003) (cond (Nat.blt k 967) 0x180003400006000030000280000c00006000050000180000c0000a000030000380000c0000a00003 0x18000140000a0000d00002804eec00006000170001780000c0000600003002b280000c0000600005))) (cond (Nat.blt k 972) (cond (Nat.blt k 970) (cond (Nat.blt k 969) 0x280000c0000e000030000280001c00006000250000180001400006000030000280000c0000600013 0x2980000c0000e0000b00001800014000060a5350000180001400006000050000180001c0000600005) (cond (Nat.blt k 971) 0x280000c0000a000030000380000c00006000030000180001400006000070000180001c0000600003 0x180014c00006000070000180000c0003a000030000380000c00016000070000280000c0001600003)) (cond (Nat.blt k 974) (cond (Nat.blt k 973) 0x1800044000060000d0000180002c000060001d000018000440000a00003000518003040000a0000b 0x380000c0000600071000018000d4000060001700001800044000060000b0000180020c0000600017) (cond (Nat.blt k 975) 0x180001400006000050000180001c00006000070000180028c00006000350002180000c0000a00003 0x1800014000060000d0000280002c0000e00065000018000340000600007000018000140000600005))))

private def divisorWitnessGroup61 (k : Nat) : Nat :=
  (cond (Nat.blt k 984) (cond (Nat.blt k 980) (cond (Nat.blt k 978) (cond (Nat.blt k 977) 0x180001400006000050000180005c00006000050000180000c0000a000030000380000c0000a0000b 0x180000c0000a000030000280000c0000e00003000028000140000a000030000680000c000060000b) (cond (Nat.blt k 979) 0x180007c00006000170000180001c0000a00003000d280000c0000a00003000018000140000600083 0x18000ac000060000700001800694000060001d0000180001c000060061f0000180034c0000600007)) (cond (Nat.blt k 982) (cond (Nat.blt k 981) 0x8800014000ca001cd000028002b400026000110000280005c0001600005000448000140009e00025 0x180002c000060000500001803bb40000600005000018001ac000060000500001884704010e200017) (cond (Nat.blt k 983) 0x180001c000060000500001800014000060001d00001803b6c00006000ad000018000a40000600005 0x880000c001ca000030000180000c00022000030000e80000c00006000050000180004c0000600005))) (cond (Nat.blt k 988) (cond (Nat.blt k 986) (cond (Nat.blt k 985) 0x180005c00006000070000180000c00016000030000880000c01eb6000030007880000c0002e00003 0x380000c0000a00007000b080004c00006000050000180001c000060001700003805ccc0000e00003) (cond (Nat.blt k 987) 0x180038c00006000030000380000c005c6000030000680000c0000e000030014180000c0004a00003 0x180001c00006003010000180002c00006000250000180003400016000030002c80000c0067a00003)) (cond (Nat.blt k 990) (cond (Nat.blt k 989) 0x180007400006000170003680000c0003a000030000680000c00006000030000280000c000220000d 0x180001c00006000170000180004c00006000070000180000c0001a00003000038016540000600035) (cond (Nat.blt k 991) 0x180005c00006000130000180155c0000600065000018000bc00006000030003f80000c0000600029 0x280000c0000e000030000280000c00d3a000030000980001400296000030004580000c000060007f))))

private def divisorWitnessGroup62 (k : Nat) : Nat :=
  (cond (Nat.blt k 1000) (cond (Nat.blt k 996) (cond (Nat.blt k 994) (cond (Nat.blt k 993) 0x68000440005e00003000018000f400006000070000180002c0000600ddb0000180001c0000600017 0x25898000140002e000030015580000c0000e0000300001805c9c00006000070000180000c0000a00003) (cond (Nat.blt k 995) 0x1480001400016000030000380000c000060000b0000180001c00006000070000180002c0000e004e1 0x180000c0000a000030000380000c0000a0000d0001a8000440000a0000b0000380000c0002200013)) (cond (Nat.blt k 998) (cond (Nat.blt k 997) 0x180000c0003e000030000280000c0000e00003000028000d400006000050000180169c0000600005 0x1a80000c000060000d0000180000c0000a000030000380000c0000a000030004180000c000060000b) (cond (Nat.blt k 999) 0x180001c00006000050000180000c0001a000110000180000c0000e000030000e800034000060001d 0x380000c0000a000030001480001400006000070000180002c00006000050000180176c0000600005))) (cond (Nat.blt k 1004) (cond (Nat.blt k 1002) (cond (Nat.blt k 1001) 0x180000c0000a0001d0000180001400006000130000380000c001d2000030000180000c0000600003 0x280000c0000e000030000280001400006000030000280000c0016a000030000280001c0000600005) (cond (Nat.blt k 1003) 0x280000c0000e000030000280000c00026000030000280000c000060000d0000180000c0001600003 0x180000c00022000030005a80000c000060000b0000180004400006000890000180000c0017e00003)) (cond (Nat.blt k 1006) (cond (Nat.blt k 1005) 0x1800434000060f35f0000180001400006000070000180001400006000030003680000c000060000b 0x180001400006000030000180000c00676000030001480000c00026000030000180000c0000600059) (cond (Nat.blt k 1007) 0x180000c0000a000030000380000c0000a000030001580000c0000a000030005a80000c0000600011 0x18000340000e000030000180001c0000600067000018000ec00006000070000180000c0003a00011))))

private def divisorWitnessGroup63 (k : Nat) : Nat :=
  (cond (Nat.blt k 1016) (cond (Nat.blt k 1012) (cond (Nat.blt k 1010) (cond (Nat.blt k 1009) 0x18001b400006000050000180003400006000050000180001c0000600005000018000ec0000600005 0x180002c00006002f90000180001c00006000030000f80004c00006000050000180001c0000600005) (cond (Nat.blt k 1011) 0x180001400006000070000180001400006000170000580000c0000e000030000181225c0000600007 0x1809c6400006000130000180001400006000070000180001400006000f1000018000140000600d21)) (cond (Nat.blt k 1014) (cond (Nat.blt k 1013) 0x380000c0000a000030000880000c0000a000030000280000c0000a0000d0001780000c0000600005 0x280000c0000a000030000680000c0000a000030000380000c0000a0000300001800014000060000d) (cond (Nat.blt k 1015) 0x4b8000140000a000050000180000c00506000030000280000c0000a000030000680000c0000a00003 0x380000c002ce000030000880000c0000e000030002380000c0005200003000038000140000600003))) (cond (Nat.blt k 1020) (cond (Nat.blt k 1018) (cond (Nat.blt k 1017) 0x380000c00006000050000380000c00026000030000580000c0003e000030000880000c0003a00003 0x2800404000c2000050000980001c00006000050000180000c0000a00003000d780000c0000a00003) (cond (Nat.blt k 1019) 0x280000c0000e000030000280000c0034a000030000280000c00446000030000280000c0037600003 0x18000140000a000110000380001400026000030000280000c0000a002a5000038000140000e00003)) (cond (Nat.blt k 1022) (cond (Nat.blt k 1021) 0x3380000c0000a000030000380000c0000a00003000018000140000600013000018000140000600007 0x14080000c000920000300001800014000060000300001800a0400006000030111280000c0000a00003) (cond (Nat.blt k 1023) 0x180011c00006000050000180002c0000600005000018000d400006000050000880000c0001a00003 0x18000140000a000130000280000c0000a000030000580000c0000a0000500001801d440000600005))))

private def divisorWitnessGroup64 (k : Nat) : Nat :=
  (cond (Nat.blt k 1032) (cond (Nat.blt k 1028) (cond (Nat.blt k 1026) (cond (Nat.blt k 1025) 0x180001400006000030000280005c000060014b0000180000c0001600007000018000440000600047 0x3280007c0000600059000018000140000a000030000580000c0000a012410000180000c0000a00011) (cond (Nat.blt k 1027) 0x180002c000060051b0000180000c00026000030000180000c0000a000030000380000c0001600003 0x180005c0000600003000018000440000a00003002408002cc00006000030000180011c000060008b)) (cond (Nat.blt k 1030) (cond (Nat.blt k 1029) 0x180001c00006000030000180001c00006000290000180002c00006000050000180005c0000600011 0x280000c0005e000030000180146c000060000d0000180000c00006000030000280000c0001601307) (cond (Nat.blt k 1031) 0x180002c00006000050000180005c00006000050000180002c0002200003000018576bc000060003d 0x380000c00006000030000380000c00016000030000280000c0000e000030000280001c0000600005))) (cond (Nat.blt k 1036) (cond (Nat.blt k 1034) (cond (Nat.blt k 1033) 0x18002fc0036e000030000380000c0043a000030003680000c0000e000030007480000c0001600003 0x180001c000060000500001800124000060001700001800014000060109d00001800014000060000b) (cond (Nat.blt k 1035) 0x180011c0000600005000018007ac0000601f0d0000180020c000060000500001822f540000600005 0x280000c001be000050000180090400006000050000180003400006000050000180001c0000600005)) (cond (Nat.blt k 1038) (cond (Nat.blt k 1037) 0x18001ac00006000050000180005c0003a000030003280000c0000e00003000018000140000e00003 0x180000c0000a000030000180000c0000a000070000180002c00006000110000180001c000060006d) (cond (Nat.blt k 1039) 0x180001c00006000050000180003400006000050000180034c0000600005000018000140000600005 0x18000140000600083000c68000140005e000070000280014c00006000070000180769c0000600005))))

private def divisorWitnessGroup65 (k : Nat) : Nat :=
  (cond (Nat.blt k 1048) (cond (Nat.blt k 1044) (cond (Nat.blt k 1042) (cond (Nat.blt k 1041) 0xe53480000c000260000300001800af40000600007000018001240000600003000038000140000600013 0xb80000c0002e000030000280002c00006000290000180074c000060000d000018000ec0000600003) (cond (Nat.blt k 1043) 0x7880000c002ce000030000380000c0016a000030000180004c000060009d000018000740000600003 0x280000c0000e000030000280000c0000a0000300001800014000060352d0000180000c0000e00003)) (cond (Nat.blt k 1046) (cond (Nat.blt k 1045) 0x180001400006000030000280000c00006000050000280000c0000e00003000088000140000600003 0x1580000c0004a000030000880000c0000a000030007880000c0000a000030000280001c0000600035) (cond (Nat.blt k 1047) 0x180000c0000a00003000358000140000600061000018000140000600011000018000140000600175 0x18000f40000600007000018490b400006000030016280000c0010600003000038000140000600191))) (cond (Nat.blt k 1052) (cond (Nat.blt k 1050) (cond (Nat.blt k 1049) 0x280000c0000e00003000018000140000600335000018000140248e000030000e800014007ea00003 0x4adb80000c0000e000030000980000c000060000700001801b1400006000030000280000c0004a00003) (cond (Nat.blt k 1051) 0x180001400006000070000180000c0000a0001f0000180001c0000600005000018000bc0000600005 0x2d0080000c0000a000030000580001400006000030000180020c0000600003000f980000c0001600003)) (cond (Nat.blt k 1054) (cond (Nat.blt k 1053) 0x280000c00052000030000280000c23f1a000030000280000c00006000050000380000c0000a00003 0x980000c0000a009430000180001c00006000030000880000c000060000d000018002d40002600003) (cond (Nat.blt k 1055) 0x180046c00006000050000180001c000060000d00001800014000060000d0000e80000c0000a00003 0x2ea80000c0000a00003000a580001c000060002b0000180001400006000030000280000c0000600005))))

private def divisorWitnessGroup66 (k : Nat) : Nat :=
  (cond (Nat.blt k 1064) (cond (Nat.blt k 1060) (cond (Nat.blt k 1058) (cond (Nat.blt k 1057) 0x280000c0006a000030000280000c0001a000030000280000c00022000030000680000c0001600003 0x380000c00626000070000180001400006000610000e80000c0006a000130000280000c000d600003) (cond (Nat.blt k 1059) 0x18000140000602c81001b680000c0000a000030000280000c0089e000030000280000c0001600003 0x1800014000060000b0000180001c00006000c70000380000c0000600003000018000140000600029)) (cond (Nat.blt k 1062) (cond (Nat.blt k 1061) 0x1803d3c0000600025000018000d4000060000b00001800014000060000d000018000140000600011 0x380000c0000a0000319d6780000c0000a000030000580007c00006000030000580005c0000600005) (cond (Nat.blt k 1063) 0x180000c0002600003000ad80000c03266000030000180002c00006000050000180007c0000600005 0x280000c04f2a000030001780000c00006000030015280000c0008600003013af80000c0000a0001d))) (cond (Nat.blt k 1068) (cond (Nat.blt k 1066) (cond (Nat.blt k 1065) 0x1580001c032f2000030000280000c00006000050000180000c00006000430000280004c0000e0001d 0x1800454000060000700001800014000060004f0000280019c0001600013000028000340007a00003) (cond (Nat.blt k 1067) 0x180001400006012af0000180000c0000e000030008680000c00006000070000180000c0000a00bfb 0x380002c0000a003a1000038000140001a000070000280000c0000a000030000b80000c0000a00003)) (cond (Nat.blt k 1070) (cond (Nat.blt k 1069) 0x280001c00016000030000b80000c000060003d0000180049400052000050000180038c0000600005 0x28276940000600005000018000f40000a000030000380000c0228e0002f000028029ec0051a00007) (cond (Nat.blt k 1071) 0x180001400006001190000180001400006000070000180001400006000030000280000c0030a00003 0x18000ac0000a000030000680000c0000a000030000380000c0000a0000700001800014000060074b))))

private def divisorWitnessGroup67 (k : Nat) : Nat :=
  (cond (Nat.blt k 1080) (cond (Nat.blt k 1076) (cond (Nat.blt k 1074) (cond (Nat.blt k 1073) 0x17780000c0000a00003000fe80000c0000a000170000180000c0000600017000018013340000600025 0x3680000c0000e000030000880000c00006000070000180079c00006000110000180000c0000a00003) (cond (Nat.blt k 1075) 0x380000c0000a000030003580000c0a592000030000380000c037a2000030125d80000c0000e00003 0x180002c00006000070000180005c00006000050000180001c0000600005000018000140001a00003)) (cond (Nat.blt k 1078) (cond (Nat.blt k 1077) 0x180016400006000050000280000c6bc02000030000280000c00202000030000280000c0001600003 0x2801de400016000050000680000c00016000030001d80000c0005e000030000280000c0000600005) (cond (Nat.blt k 1079) 0x180001c000060000d0000680000c0000a000030000380000c0000a000030000f8006c400016023ef 0x980000c0002200003000e680000c000fe000030000580002c0000600003000ba80000c0000a0001f))) (cond (Nat.blt k 1084) (cond (Nat.blt k 1082) (cond (Nat.blt k 1081) 0x280000c0000a000030000b80000c0000a000030009280000c0000a000030000380000c0001600003 0x180005c00006000130000180001c000060001100001801b1400006000070000180005c0000a00003) (cond (Nat.blt k 1083) 0x1800014000060000700001800014000060000300001800014000060000d0000180020c0000600007 0x1e80000c0016a000030000e80000c0000600007000018000140000600011000018000140000600239)) (cond (Nat.blt k 1086) (cond (Nat.blt k 1085) 0x280001c0000a00283001d480001c0000a0000d0000380004c0000a008410000380000c0000a00003 0x380000c0014e000030000180000c0002200003000018000940005600007000028000340000e0002f) (cond (Nat.blt k 1087) 0x18000340000601f0f0000180000c0000a0000d0000f8000140001a000030000580000c000ce00003 0x1780000c0000a000030000180000c00026000110000180004c000060004f0000180002c0000600011))))

private def divisorWitnessGroup68 (k : Nat) : Nat :=
  (cond (Nat.blt k 1096) (cond (Nat.blt k 1092) (cond (Nat.blt k 1090) (cond (Nat.blt k 1089) 0xef80000c0000e000030000280000c00016000070000180002c000060006b0004a80000c0000e00003 0x680000c0000a00005000018000a400006000050000180020c00006000050000380000c0000a00003) (cond (Nat.blt k 1091) 0x15280000c00026000030000580000c000e20000300001800a0c000060000300cd580000c03d1200003 0x180001400006004490002c80005c00022000030000380000c0000a000030000380001c0000600003)) (cond (Nat.blt k 1094) (cond (Nat.blt k 1093) 0x1800014000060000b00001800014000060000700001800014000060037100001800014000060000d 0x380000c0058a0001300001811cbc000060001d000018000140000600007000018000140000600053) (cond (Nat.blt k 1095) 0x180001400006000bf000018000140000600013000018000140000a00003051098000740000a0000d 0x280000c00092000030000280000c0000a000030003580000c0000a0001f00001800014000060000b))) (cond (Nat.blt k 1100) (cond (Nat.blt k 1098) (cond (Nat.blt k 1097) 0x280000c00016000030000280000c00962000030000280000c0000e000030000280000c0000e00003 0x1805c8c00006000070000580004c000060000700001802aa4000060000d0000180001c0000e00003) (cond (Nat.blt k 1099) 0x280000c002fe000030000280000c0000e000030000280000c01cea000030000280000c0004a00355 0x380000c00006000050000380000c00006000170000280000c0000e000030000280000c000d600003)) (cond (Nat.blt k 1102) (cond (Nat.blt k 1101) 0x180110c000060000d0000180001c00006001070000180002c00006000070000180000c0001a00003 0x180001400006000130000180001400006000070000180001400006000c7000018000bc0000600007) (cond (Nat.blt k 1103) 0x38f80001c0000a00007000308003a40000a007510000580001c0000a000030000380000c0000a00003 0x180000c0000a000030000180001400006000030000380000c0093a00007000018000140000600007))))

private def divisorWitnessGroup69 (k : Nat) : Nat :=
  (cond (Nat.blt k 1112) (cond (Nat.blt k 1108) (cond (Nat.blt k 1106) (cond (Nat.blt k 1105) 0x280000c0000a000030001a80000c00006012730000180000c0003a00003000ef80000c0000600005 0x280000c0000600005000018001c400006000050000e80000c0000a000030001780000c0000a00003) (cond (Nat.blt k 1107) 0x180002c00006000170000181a3840000600005e4fbc80000c0000a000030000280000c0107e00003 0x5f8007240000600003020c980000c00006000030000180004c00006000170000180000c0000e00003)) (cond (Nat.blt k 1110) (cond (Nat.blt k 1109) 0x280000c00016000070000180000c0003a000030000380007c0000e000050000e80007c0000a00007 0x180001c01b6e000050000180000c0000a000030000180001406cc2000030000280000c0000e00003) (cond (Nat.blt k 1111) 0x380000c0003e000030000b80000c0004a000030004480001400006000030000280000c0000600005 0x1e380001400026000350000680001400006000030000280000c0005e000030000280000c0000a00003))) (cond (Nat.blt k 1116) (cond (Nat.blt k 1114) (cond (Nat.blt k 1113) 0x120b80000c00016000070000180000c00026000030000380000c0012a000030a431800014002ba0002f 0x280000c00052000030000280000c00022000030000b8000140000600005000018000340000600005) (cond (Nat.blt k 1115) 0x980000c0002e000030003680000c0000e000030002480007400006000070000280000c0001a00003 0x180002c00006000c50000180000c0009e000030000380000c0002e000030000380000c0003e00003)) (cond (Nat.blt k 1118) (cond (Nat.blt k 1117) 0x1800014000060005900001800014000da00003015d180000c00026000030000180005c0000600011 0x180001400006000e50000180001c0000600025000018000140000600025000018000140000600007) (cond (Nat.blt k 1119) 0x580000c0000a000030004e80000c0000a000030000380000c0000a000030000180001400006000e9 0x180001400016000070000280000c0001a000030000280000c00006000050000180000c0000a00003))))

private def divisorWitnessGroup70 (k : Nat) : Nat :=
  (cond (Nat.blt k 1128) (cond (Nat.blt k 1124) (cond (Nat.blt k 1122) (cond (Nat.blt k 1121) 0x180001c00006000050000180000c00006000050000180001c00006000050000180271c0000600005 0x1811fec000060003b0000180004c0000600003004aa80000c00116000030000280000c0000600005) (cond (Nat.blt k 1123) 0xe80000c000220000308e7c80000c0051a000030001d80001400006000030000280000c0008600005 0x180001400006000030003280000c0000a000030000580000c0000a000030000980000c0000a00003)) (cond (Nat.blt k 1126) (cond (Nat.blt k 1125) 0x225e80004c0000a0000b00001800014000060002b00001800014000060000d000018000140000600007 0x980000c0012a00003000058000340000600003005cd80001400006000070000180000c0000a00011) (cond (Nat.blt k 1127) 0x180000c0000a00003000018000140000600005000018014240000e00003000d880000c0006a00003 0x20780001400006000130007280000c00086000030000280000c20cea000030000280000c00006005ab))) (cond (Nat.blt k 1132) (cond (Nat.blt k 1130) (cond (Nat.blt k 1129) 0x180028c00076000030000180007c00006002dd00001800184000060000d00001800014000060000b 0x280000c0000600005000018002cc00006000050000680000c0003a000030000580000c0007a00003) (cond (Nat.blt k 1131) 0x280000c001f600003000018000ec0000600005000018000d400006000050000280000c02c7a00003 0x280000c0054a000030000280000c0002e000030000280000c00b96000030000280000c0031a00003)) (cond (Nat.blt k 1134) (cond (Nat.blt k 1133) 0x1780000c00006000050000180000c00006000030000380000c0013a000030000280000c0032200003 0x18000440000e000030000180001400006000110000380000c00006000030000380000c0000a00003) (cond (Nat.blt k 1135) 0x280000c00006000050000180004c00106000030000b80000c54aee0000d000018005fc0000601b73 0x280000c000220003d00001800094000060000700001800b3c0405a0000b0000280005c0002e00003))))

private def divisorWitnessGroup71 (k : Nat) : Nat :=
  (cond (Nat.blt k 1144) (cond (Nat.blt k 1140) (cond (Nat.blt k 1138) (cond (Nat.blt k 1137) 0x119780000c00016000050000180000c0000a000030000680000c00022000030000280000c0000e00003 0x4e80000c0000a000030000180001400006000170000180001400006001cf0000180001c000060003b) (cond (Nat.blt k 1139) 0x380000c0000a000030006980000c0000a000030028480000c0000a000030000380000c0000a00003 0x1800014000da000030000f80000c0000a000030000680000c0003a000030000e80000c0000a00003)) (cond (Nat.blt k 1142) (cond (Nat.blt k 1141) 0x1833f34000060000500001807a840000600005000018000ec00006000050000180004c0000600005 0x180001c000060001f0000180001c000060004f0000180002c00006000050000180002c0000600005) (cond (Nat.blt k 1143) 0x180064400006000490000280000c0009e00003000028000140000600287000018027ac000060dd5f 0x180005c0000a000030000380000c0000a0000300001800014000060058f000018130cc0000600011))) (cond (Nat.blt k 1148) (cond (Nat.blt k 1146) (cond (Nat.blt k 1145) 0x180002c00006000050000180011c00006000050000180001c00006000050000180013c090aa00003 0x280000c00052000430000880000c0000a008db000018014440001a000030000180000c0000e00005) (cond (Nat.blt k 1147) 0x2c80000c0005e000030002180000c00006000030019a80000c00026000030000280000c0000e00003 0x680000c0000e000030000180000c0000e000030001a80000c0018a000030000680000c0002e00003)) (cond (Nat.blt k 1150) (cond (Nat.blt k 1149) 0x180001400006000130000180019400006000250000180000c001be000030000380000c0001600003 0x180001c00006000030003080018400006000110000180001c0000600017000018000140000600377) (cond (Nat.blt k 1151) 0x880000c000060001d0000180011c00006000050000680000c0000600611000018000440000600005 0x180000c0002e00003000cc80000c000060000300002800044000060170f0000180000c0004a00003))))

private def divisorWitnessGroup72 (k : Nat) : Nat :=
  (cond (Nat.blt k 1160) (cond (Nat.blt k 1156) (cond (Nat.blt k 1154) (cond (Nat.blt k 1153) 0x180001400006000070000280000c0000e00003009ef80000c00026000030000880000c0000600007 0xcc80002c0000a0002b00001800014000060000700001800014000060008b00001800014000060021d) (cond (Nat.blt k 1155) 0xb5fd80000c000e2000030000180020c00006000070000180005c0003a000170000280014c002960000d 0x1800014000060026b0000980003400006000050000180043c00006000050000180001c0000600005)) (cond (Nat.blt k 1158) (cond (Nat.blt k 1157) 0x280000c00006000050003080000c0000e000030000580000c0007a000030000380000c0003a00003 0x18000d400006000070000180082c00006000030000380000c0003a000030000280000c0002600003) (cond (Nat.blt k 1159) 0x980000c0000e000030000580000c00bf6000030000380000c00006000030000380000c0000601c4f 0x18000140000602443000fb80000c0000e000030000b80000c00016000030000380000c1068200003))) (cond (Nat.blt k 1164) (cond (Nat.blt k 1162) (cond (Nat.blt k 1161) 0xe80000c002960001700002800044000e20000b00002800014000060000300002800014000060e2f3 0x280000c00006000050000180003400006000070000180237400006006f10000180001c0000600003) (cond (Nat.blt k 1163) 0x380000c000060000b000018000140000600083000018000140000600007000018002b40000600005 0x180000c00026000030000280000c010be000170001580000c0000a000030000380000c0000a00003)) (cond (Nat.blt k 1166) (cond (Nat.blt k 1165) 0x180002c000060001300001800014000060000b0000180001400006000130000180000c0000600029 0x2180002c0000600005000018000a40000600005000018000ac000060000500001800be40000600005) (cond (Nat.blt k 1167) 0x680000c0000a000030023180000c0001a000030000180000c00026000031782c80000c12bd200003 0x18074e40000600005000018003940000600005000018000340000a000030000b80000c0000a00003))))

private def divisorWitnessGroup73 (k : Nat) : Nat :=
  (cond (Nat.blt k 1176) (cond (Nat.blt k 1172) (cond (Nat.blt k 1170) (cond (Nat.blt k 1169) 0x580000c0000a000030000380000c00016000030000180005c000060025f00001800124000060000b 0x180000c004d600003009a480000c0000e000e50000180001c00006000050000180000c001de00003) (cond (Nat.blt k 1171) 0x1800014000060001d0000180002c0000600005000018003140000600005000018020140000600005 0x280000c0001a000030000180014c00006000710000180004c00006000030000180082c0000600003)) (cond (Nat.blt k 1174) (cond (Nat.blt k 1173) 0xcc80000c000160036d000018000140043a000030000280000c0000e000030000280000c0003e00003 0x28005bc00006000130000180001c000060000d0000280000c0000e000050001a8000340001600005) (cond (Nat.blt k 1175) 0x1580002c0014e000050001e8002fc0000a000130000180004400006000030000b80000c0000600003 0x180001400016000030000280000c003e60000d0000980001416a02000250003080005c0015a00005))) (cond (Nat.blt k 1180) (cond (Nat.blt k 1178) (cond (Nat.blt k 1177) 0x580000c0001a00003002fd80000c0000e0000300001800b140000600007000018000340000600005 0x880000c00006001a30000180000c00022000030000680000c0004a000030000680000c0001600005) (cond (Nat.blt k 1179) 0x180000c00c3e000030000380000c0002e000030000680163c00006000070000180000c0001a00003 0x18002b40000600005000018000ac00006000030022780000c0000e00035000098000340000600007)) (cond (Nat.blt k 1182) (cond (Nat.blt k 1181) 0xb80000c0000a000030000380000c0000a00003000018000140000600011000018000140000600007 0x280001c0000607a9b0000180000c0000a000030000380000c0000a000030000880000c0000a00003) (cond (Nat.blt k 1183) 0x14180000c0000a000470000180000c3062200003000018000140000a0000300bd280000c0000e00003 0x1d80000c0000600007000018029ec000060000d0000180000c0050e000030000882db6c0000600005))))

private def divisorWitnessGroup74 (k : Nat) : Nat :=
  (cond (Nat.blt k 1192) (cond (Nat.blt k 1188) (cond (Nat.blt k 1186) (cond (Nat.blt k 1185) 0xb80000c0000a000030003080000c0000a000030001d80001c00006000030000b80000c0000e00003 0x380000c0003a000030005980000c000060004300001800014000060000b0000180001c000060001d) (cond (Nat.blt k 1187) 0xcc80000c0000e000030000180001c00006000030000180001c0000a000030001780000c0000a00003 0x1580000c0007a0000b000018000140000600047000018000140000600007000018000140000600003)) (cond (Nat.blt k 1190) (cond (Nat.blt k 1189) 0xc3f800224000060002b0000180011c000060006b0000180003400006000290000180005c0000600003 0x280001c0000600017000018000a400006000070000180013c00006000130000180001c0000600067) (cond (Nat.blt k 1191) 0x280000c00016000030000280000c0001a000030000280003400052000050000180004c0000600003 0x180001400006004bd000018000140003a000030000280000c000a6000030000280000c0013a00003))) (cond (Nat.blt k 1196) (cond (Nat.blt k 1194) (cond (Nat.blt k 1193) 0x180003400006000050000180000c0000a000030000380000c00006015970000180001400006000a7 0x17780000c0002600003000038003940000a0025100001803ae400006000030000580000c005f200003) (cond (Nat.blt k 1195) 0x1800034001660000d00002800d1c00006001af00001800014000060000d000018000340000e00003 0x180001c00006024dd0000180003400006000070000180040400006000d30000180001c0000600095)) (cond (Nat.blt k 1198) (cond (Nat.blt k 1197) 0x180005c0015a000030002980002c0000a000030000e80000c0000a00003000018000140000600013 0x580000c0000a000050000180000c0004a000030000180dbdc0000600003000c280000c0000600005) (cond (Nat.blt k 1199) 0x180001400006001010000180001400006000070000180000c00022000030004b80000c0000e00003 0x680000c06d1600003000dd80000c0002e000030004580000c000060000700001800014000060017b))))

private def divisorWitnessGroup75 (k : Nat) : Nat :=
  (cond (Nat.blt k 1208) (cond (Nat.blt k 1204) (cond (Nat.blt k 1202) (cond (Nat.blt k 1201) 0x180001c00006000050000180002c00006000030000380000c0013a000030307a80000c0005200003 0x380000c013c6000030000380000c0000e000030000280000c00022000030000280000c0000600005) (cond (Nat.blt k 1203) 0x1824f1c00006000050000180014c0000600005000018000440000600005000018000d40000600003 0x1800014000060000d0000180001400006000070000280000c0014e000030000280000c0000600007)) (cond (Nat.blt k 1206) (cond (Nat.blt k 1205) 0x1800a4c00006000fb0000180000c0000a000030000680000c0000a000030000380000c0000a00003 0x180001400006000290000180001c000060000d000018000ac0000600007000018000740002e00007) (cond (Nat.blt k 1207) 0x180001400006000c50000580000c0000a000030000380000c0000a0000300001800014000060001f 0x1800014000060000b0000180001400006367eb0000180001400006000e50000180001400006013c3))) (cond (Nat.blt k 1212) (cond (Nat.blt k 1210) (cond (Nat.blt k 1209) 0x280000c00182000030000280000c00116000030000280000c0000600005000018000bc0000636fef 0x1280000c0000a0000700001800014000060000d0000180001477e2e000030000280000c0005200003) (cond (Nat.blt k 1211) 0x280000c00006000170000280000c0002200003000028000440000a000030000580000c0000a00003 0xc880000c0000a000030000380000c0000e000030000980000c00016000030000280000c0000e00003)) (cond (Nat.blt k 1214) (cond (Nat.blt k 1213) 0x380000c0006a000030000380000c00006000430000180001c00006000030000580000c0000600003 0x18000140000600011000018000140000600003003e780000c0000e000030000680000c0003a00003) (cond (Nat.blt k 1215) 0x18000740006a000030000580000c000520000300006800014000060001f000018000140000600007 0x280000c0002e000030000180001400006000470000180001400006000e30000180020c0000600007))))

private def divisorWitnessGroup76 (k : Nat) : Nat :=
  (cond (Nat.blt k 1224) (cond (Nat.blt k 1220) (cond (Nat.blt k 1218) (cond (Nat.blt k 1217) 0x380000c00006000130000180001c000060003d0000180000c0000e00003002ae8000140000600003 0x580000c00006000070000180007c00006000170000280000c0005e000030008d80000c1aef600003) (cond (Nat.blt k 1219) 0x1800044000060002f0000180001c00006000030000880000c0000e000030000180000c0004a00003 0xb80000c0000e000030004480000c0000a000650000280001c0000600035000018001240000600007)) (cond (Nat.blt k 1222) (cond (Nat.blt k 1221) 0x380000c00fd600003001fd80000c0000e000030000180001c000060000b0000380000c000d600003 0x280000c0001a000030000680000c0000e000030000280000c0000e000030000580000c0003e00003) (cond (Nat.blt k 1223) 0x580001400006000970000180001c00006005270000180001400006000030000280000c0001a00003 0x280000c00026000030000280000c00006000050000180000c0007a00003001e380000c0000e00003))) (cond (Nat.blt k 1228) (cond (Nat.blt k 1226) (cond (Nat.blt k 1225) 0x1a80000c0000e000030000180000c0000e000030c4d080000c00006000070000180052c0005600003 0xd780000c0000a000030004e80000c0000a0001d0000180001c00006000110000180000c0043a00003) (cond (Nat.blt k 1227) 0x180000c00b9e0000300003800034000060028d0000180001c00006008c30000380000c0000a0000d 0x180004c00006000030013580000c002ce000030001480000c0041600003000238000340000600067)) (cond (Nat.blt k 1230) (cond (Nat.blt k 1229) 0x180001400006001c1000018000140000e000030000e80000c00006000d300001800574000060201b 0x180001c00006000050000580000c0000a000030002c80000c000ce000030000280000c0000600011) (cond (Nat.blt k 1231) 0x57880007400006000170000180001c0006a00003000a880000c0000a00013000028000140000600005 0x380000c000060000700001805ad40001a000030000580000c0a696000030018080000c00a0600003))))

private def divisorWitnessGroup77 (k : Nat) : Nat :=
  (cond (Nat.blt k 1240) (cond (Nat.blt k 1236) (cond (Nat.blt k 1234) (cond (Nat.blt k 1233) 0x180001400006000130000380000c0000a000030000580000c0000a000030000e80000c0000a00003 0x98000340000613a810000180000c0000a000030000b80000c0000a000e9000018000140000600007) (cond (Nat.blt k 1235) 0x380000c000060004f0000180001c00006000110000180001c0000600a4900001800034001a600003 0x10e80000c00022000030000180000c00052000030003080000c0000e0000323b9a80000c0014e00003)) (cond (Nat.blt k 1238) (cond (Nat.blt k 1237) 0x380000c00056000030000180001c000060000d0000180001c0004a000030000880000c000a600003 0x1480000c0135a000030000380001400006005db0000280000c019e2000030000280000c0182200005) (cond (Nat.blt k 1239) 0x18000140000600007000018000140001a000050000180000c0000a000030005f80000c0007600003 0xfe80000c0000a008e900001800014000060000700001800014000060438b00001800014000060000d))) (cond (Nat.blt k 1244) (cond (Nat.blt k 1242) (cond (Nat.blt k 1241) 0x1800014000060003b0000180001400006000050000180066400006000050000180000c0000a00003 0x280000c0000e0000500005800014000060001100001800014000060001d000018000140000600011) (cond (Nat.blt k 1243) 0x380000c0001a000030005680001400006000030000180007400006000050000380000c0000a00003 0x18000d400006000030000680000c0026e000030000180000c00006000050000180002c0001600003)) (cond (Nat.blt k 1246) (cond (Nat.blt k 1245) 0x280000c00016000030000280000c000760000300001800044000060127d000018000940000600083 0x680000c00016000030002380000c0000a000030000880001400006000030000280000c000e200003) (cond (Nat.blt k 1247) 0x1280000c00056000030000180000c0005e000030000580000c0012a0000304a4f80000c0000e00003 0x380000c00052000030004e80000c0000600007000018000ac0000600003000018027640000600003))))

private def divisorWitnessGroup78 (k : Nat) : Nat :=
  (cond (Nat.blt k 1256) (cond (Nat.blt k 1252) (cond (Nat.blt k 1250) (cond (Nat.blt k 1249) 0x280000c03526000030000280000c080ba000030015580000c0045a000030000980000c0018e00003 0x280000c0000e000030000280000c0023200003000018000140000613c390007880000c0000e00003) (cond (Nat.blt k 1251) 0x180001400006010910000280000c0000e000030000280000c0009e000030000280000c001de00003 0x5180000c000060000b0000180001400006000030000280000c000a6000030000280000c0010600007)) (cond (Nat.blt k 1254) (cond (Nat.blt k 1253) 0x180022c0001a000030000280000c00676000030000280000c00052000030000280000c0000a00003 0x180001400006002ab00001800014000060003d0000180000c0001600003000028000140000600007) (cond (Nat.blt k 1255) 0xf80000c0000a000030001a80000c0000a000070000180000c000a6000030000380000c00006001c9 0x180001c00006000050000180002c00006000050000180001c00006000050000980000c0000a00003))) (cond (Nat.blt k 1260) (cond (Nat.blt k 1258) (cond (Nat.blt k 1257) 0x180007400006003fd0000180b15c0000600005000018000f400006000050000180001c0000600003 0x180010c00006000030007480000c0002e000030002780000c0000e000030000280000c0000600007) (cond (Nat.blt k 1259) 0x17c80000c0006a0000300d1180000c0005e000030000b80000c0002600003000e980000c000b200003 0x18000140000600007000018000140000600509000018000140000600029000018000140000600003)) (cond (Nat.blt k 1262) (cond (Nat.blt k 1261) 0x2800014000060000d000018003940432e000030000280000c000060001700001800014000060001f 0x880013c00006002870000180000c00006000b5000018000140fb96000030000280000c0003e00003) (cond (Nat.blt k 1263) 0x680002c0000a038c50000e80005c0000a0000b0000680001400006000050000680000c0000e00003 0x180001c0000600125000018003a40000600007000018021640000a00025000928000ec0000600005))))

private def divisorWitnessGroup79 (k : Nat) : Nat :=
  (cond (Nat.blt k 1272) (cond (Nat.blt k 1268) (cond (Nat.blt k 1266) (cond (Nat.blt k 1265) 0x180001c0000600005000018000ec0000e000030000380000c0000a00003000018001ac0000600017 0x18000140000600043000018000140000600011000018000140000600025000018000140000600005) (cond (Nat.blt k 1267) 0x148000f400022000030000280000c0000e0000300001800014000060003d000018000140000600011 0x680000c0000a000030000980000c0000a00003000038002fc00006000050000180004c0000600005)) (cond (Nat.blt k 1270) (cond (Nat.blt k 1269) 0x1e80000c000fe000030000180001400022000030000380000c0000a000030000380000c0000a00003 0x380000c0000a00003001b880000c0000a000030000680000c0000a00137000018000140000600003) (cond (Nat.blt k 1271) 0x11980000c0000e000030036f80000c0005600003000018000940000e000030000280000c0000600005 0x180000c0000a000350000180000c0000e000030000580000c01636000030000380000c00cf200003))) (cond (Nat.blt k 1276) (cond (Nat.blt k 1274) (cond (Nat.blt k 1273) 0x180002c0000600005000018000d400006000050000180002c00006000050000180007c0000600005 0x380000c0002e000030000580000c0000e0000300001809a040000600007000358001840000600005) (cond (Nat.blt k 1275) 0x58000a40026600005000308000740002e000050000980002c0000a00049000018003ec0000600003 0x280000c0000a000030001d80000c0000a000030000380002c0000600005000038000140027a00005)) (cond (Nat.blt k 1278) (cond (Nat.blt k 1277) 0x18000140000600003000338000140003e000070000280000c00016000030000280000c02dee00003 0x380000c0000a000030000180001c00006000050000e80000c0000a00043000018000140000a00007) (cond (Nat.blt k 1279) 0x180001c00006008410000180005c00006000050000180079c0000a000030000980000c0000a00003 0x380000c0001a000030000580000c0000e000030024e80000c0097a000030000380000c0001600007))))

private def divisorWitnessGroup80 (k : Nat) : Nat :=
  (cond (Nat.blt k 1288) (cond (Nat.blt k 1284) (cond (Nat.blt k 1282) (cond (Nat.blt k 1281) 0x380000c003d6000030000180001c00006000290000180001400006001c9000018000144869e00003 0x42080000c0005e000030000580000c0000a0001700001800014000060006b000018000140005e00003) (cond (Nat.blt k 1283) 0x19e80000c00016000030000380000c00006000030000280000c002c200003000018000940000e00003 0x880000c0000a000030000380000c000060009d0000180001c0000600abd000018002fc0000e00003)) (cond (Nat.blt k 1286) (cond (Nat.blt k 1285) 0x18000140000600013000018000a400006004d50000180001400006000030000280001c0000600003 0x180004c00006000050000180001c04382000050000180005c000060006700001800014000060008b) (cond (Nat.blt k 1287) 0x18000140000a000030000f80000c0000a00003001d480000c0000a000030001480000c0000a00005 0x280000c00b4e000030000280000c0000e000030000280000c0002e000030000280001c0000600007))) (cond (Nat.blt k 1292) (cond (Nat.blt k 1290) (cond (Nat.blt k 1289) 0x6f80046400006000030000280000c000da02d65000018000d40000600007000018000140003a00003 0x18000340000600007000018000a400006000050000180056c0001a000030044f80000c0029600003) (cond (Nat.blt k 1291) 0x980000c00006007b50000280000c00026000030000280000c0000e00005000018008b40000e00003 0x380000c0003e000030000180001c000060001100001800074000060003d000018002740000600003)) (cond (Nat.blt k 1294) (cond (Nat.blt k 1293) 0x180001c00022000030000180000c0012a000030000380000c0001a000030000180001c0006a00003 0xb80000c0000a00003012e7801a0c000160006d0000580000c0000a000030001280000c0003a00003) (cond (Nat.blt k 1295) 0x880000c0646a00199000018000740000a000030004a80000c0000a000030000b80000c0000a00003 0x880000c000060000b00001801754000060000300001800034000060000b0000180000c0005600003))))

private def divisorWitnessGroup81 (k : Nat) : Nat :=
  (cond (Nat.blt k 1304) (cond (Nat.blt k 1300) (cond (Nat.blt k 1298) (cond (Nat.blt k 1297) 0x50980000c0000e000030000380000c0000a00003001ef80000c0000e000030000680000c0000e00003 0x180004400006000e30000180002c00006000050000180001c0006a00003000028000440000600003) (cond (Nat.blt k 1299) 0x3590aac400006000110000180002c000060013d0000180004400006000250000180002c0000600223 0x180001c00006000250000180000c000560001d000018009ac000060000b000018000140000a00003)) (cond (Nat.blt k 1302) (cond (Nat.blt k 1301) 0x580000c0000a00003000bd80000c0000a0000300001800014000060000d000018000140000600017 0x180001c00006000030000580000c0000e0006d0000580001c0000614477000018001640000600007) (cond (Nat.blt k 1303) 0x180000c00016000030000e80000c002ba000030000680007c00006000030000380000c0023600003 0x1280000c0000a000030035180000c000160000300001800014000060001300001800014000060000d))) (cond (Nat.blt k 1308) (cond (Nat.blt k 1306) (cond (Nat.blt k 1305) 0x280000c00026000030000280000c001ca000030000280000c00022000030000180000c0001600007 0xb80001400006000070000180001400006000030000280000c0000a000030000280000c0005200003) (cond (Nat.blt k 1307) 0x1800034000060000b000058119e4000060007f0000180011c000060000b000018000740000600003 0x180001400006000030000280000c0001a000030000380000c0005e00003000298003040000600005)) (cond (Nat.blt k 1310) (cond (Nat.blt k 1309) 0x280000c0006a000030000280000c0000e000030001a80004400006000070000180002c0000e00007 0x680000c0002200003000018000a40000600005000018001b400006000050000280000c0003e00003) (cond (Nat.blt k 1311) 0x58000340000a000030000180001400006000030000280000c00006000050000f80001403d2a00095 0x1800014000060001100001800014000060003500001800014000060001100001800014000060009d))))

private def divisorWitnessGroup82 (k : Nat) : Nat :=
  (cond (Nat.blt k 1320) (cond (Nat.blt k 1316) (cond (Nat.blt k 1314) (cond (Nat.blt k 1313) 0x380000c00022000030000580000c0000e000030000f8000140000600011000018000140000617eb5 0x380000c0000a000030008780000c0000e000030000180004c00006000070000180000c0001a00003) (cond (Nat.blt k 1315) 0x180004c000060000b0000180000c0000a000030038f80000c0000a000030000f80000c0000a00003 0x3c6980140c00006000050000180001c00006000050000180000c00006005570000182444c000060e34d)) (cond (Nat.blt k 1318) (cond (Nat.blt k 1317) 0xe80000c0000a000030008380000c0000a000050000180002c00006000050000180013c0000600005 0x380000c0000a000030310480000c0000a000030002380000c0000a000030000380000c0000a00003) (cond (Nat.blt k 1319) 0x180001400006000250000180001400006000070001480004400016000030000f80000c0000a00003 0x380000c000220000300038800014000060000b000068000140012a00047000028000340000600017))) (cond (Nat.blt k 1324) (cond (Nat.blt k 1322) (cond (Nat.blt k 1321) 0x1280000c0000e000030005180000c000060000b000018000140000607de90000180001400006002a5 0x280000c00006000070000180002c00006000030000380000c00006000050000e80000c0000e00003) (cond (Nat.blt k 1323) 0x680000c0000e000030000b80000c0000a000030000380000c0000a000030000580000c0000a00003 0x680000c0000a000030000980000c0003e0000700001800014014ae0279d0000180001400006000c7)) (cond (Nat.blt k 1326) (cond (Nat.blt k 1325) 0x180001c00006000050000180002c00006000050000180007400006000050000380000c0000a00003 0x180004400006000030000580000c0000a000030000280000c0000a000050000180005c0000600005) (cond (Nat.blt k 1327) 0x18000a40000a000030000680000c00006000050000180004400006000050000180011c0000600005 0x18000940000600005000018000140000600007000018000140000601fbb000018000140000600017))))

private def divisorWitnessGroup83 (k : Nat) : Nat :=
  (cond (Nat.blt k 1336) (cond (Nat.blt k 1332) (cond (Nat.blt k 1330) (cond (Nat.blt k 1329) 0x380000c0000a00005000018004040001600003009e180000c0000e000030009e80005c0000600005 0x1280000c0000e000030000380000c000060000d0000180001c00006004250000680000c0000a00003) (cond (Nat.blt k 1331) 0x18000ac00006000110000180007400006005a7000018000a400006000110000180000c0000e00003 0xe80000c0000a000030000880000c0005200003002c780000c0000600011000018001240000600025)) (cond (Nat.blt k 1334) (cond (Nat.blt k 1333) 0x180000c00c0e000030000180355400006000290000180001c00006000050000180002c0000600003 0x280000c0000e000030000280000c0005e000030000980000c00016000030000380000c0000600007) (cond (Nat.blt k 1335) 0x24800014000060000500001800a1c0000600005000b780000c00006000030000580000c0001600003 0x1bae800014000160000d00001800014000060000b0000180001c000060000d0000180000c0000a00003))) (cond (Nat.blt k 1340) (cond (Nat.blt k 1338) (cond (Nat.blt k 1337) 0x180004c0000600007000018002740000600047000018000140072e000030000280001c0000600067 0x1280000c0000a000030000980000c0000a000030003880000c0000a000030000380000c0000e00003) (cond (Nat.blt k 1339) 0x280000c00016000030000280003400006000050000180004400006000050000180007c0001600003 0x980000c0000a000030000280000c0000600007000018086d400006000030001780000c0005200003)) (cond (Nat.blt k 1342) (cond (Nat.blt k 1341) 0x1800014000e2000030000980012400006000170001780001c00006000050000180001c0000600011 0x580000c0000e000030000180000c0000e00003000058000140001a000030001d8000140000600007) (cond (Nat.blt k 1343) 0x180001c00006000050000180007c0000600007000018008b400962000030000380000c000ce00003 0x38000140000e000050000380002c00026000050006280000c00272000030000280000c0001600003))))

private def divisorWitnessGroup84 (k : Nat) : Nat :=
  (cond (Nat.blt k 1352) (cond (Nat.blt k 1348) (cond (Nat.blt k 1346) (cond (Nat.blt k 1345) 0x180056c00006000170000180000c0003e000030000180010c00006002770000680001401e6200005 0x1800034000060000500001800044010a2000030001280000c000e2000030008080000c0003e00003) (cond (Nat.blt k 1347) 0x380000c0000a000030000280000c0067a000030002c80000c00006000050000180001c0000600005 0x18000340000600005000018000a400006000050000180003400006000030000280000c00d060004f)) (cond (Nat.blt k 1350) (cond (Nat.blt k 1349) 0x280000c00026000050000180003400006000050000180004c0000600005000018000ec0000600005 0x180000c0001a000030056080000c020f2000050000180001c000060002b0006080000c0005200003) (cond (Nat.blt k 1351) 0x2980000c0000e000030000880000c000d6000030000380000c00006000110000180001c000060001d 0x1801c7c00006000290000280009400006000030000180001c00006000030000680002c0000600007))) (cond (Nat.blt k 1356) (cond (Nat.blt k 1354) (cond (Nat.blt k 1353) 0x380000c00016000030000180001c00006000050000180007c00006000e50000180001c0000600e27 0x79280000c00076000030012b80000c000060000d0000180011c00006000030000980000c0009e00003) (cond (Nat.blt k 1355) 0x180007c00026000030000380000c19bee000050000380000c9b296000030008680000c0000600003 0x180001400006000030000180001c00006000250000180000c00052000030000280000c0000600f6b)) (cond (Nat.blt k 1358) (cond (Nat.blt k 1357) 0x380000c0000a00003028d080000c0000a000030001d80000c0000a000030000380000c0000a00003 0x180004c00006000030003680000c0098e000030000180001400006000030002180000c0000a00003) (cond (Nat.blt k 1359) 0x180001400006000970000180001400026000030000280002c00006004930000180001c0000600029 0xee8980000c0000a000030000380000c0001a000030000280000c0000600005000018037fc0000605045))))

private def divisorWitnessGroup85 (k : Nat) : Nat :=
  (cond (Nat.blt k 1368) (cond (Nat.blt k 1364) (cond (Nat.blt k 1362) (cond (Nat.blt k 1361) 0x180013c000060000b0000180004c0000600005000018000440000a000030008780000c0000a00003 0x180001400006000070000180316c000060002b0000180001c0000600097000018002240000600007) (cond (Nat.blt k 1363) 0x128000440000a000030000282cd140000a000030000380000c000ce000030000280000c0000a00071 0x38000140000600003000018019fc000da000050000f80002c0002200005000068000740005200005)) (cond (Nat.blt k 1366) (cond (Nat.blt k 1365) 0x180001400006000070000180000c0000a000030001580000c0000a000030000380000c0000a00003 0x280000c0000a000030000380000c0000a005d50000180001400006000070000180001400006036ad) (cond (Nat.blt k 1367) 0x180001400006000050000180000c0000a00003001af80000c0000a000030000280000c0000e00003 0x980001400086000030000280000c0000e00003000028000140000a000030000680000c0000a0001d))) (cond (Nat.blt k 1372) (cond (Nat.blt k 1370) (cond (Nat.blt k 1369) 0x180001400006000ad00001800014000060003d0000180001400656000030000280000c0000e0002b 0x18000140000600dbd0000180001400006001fd0000180004c0000e000030034e80000c0003e00013) (cond (Nat.blt k 1371) 0x180002c0003e000030000880000c0000a0000301eb980000c0000a00003000018000140000600067 0x180004c023de000030000280000c00022000030000180007400006000050000980001c0000600005)) (cond (Nat.blt k 1374) (cond (Nat.blt k 1373) 0x180002c0000600011000018005d4000060001f0000180014c00006000610000180000c0033200003 0xb80000c00016000030000e80000c0002200003000018003bc000060000b000018000440000a00003) (cond (Nat.blt k 1375) 0x180004400006000030001a80000c00006000110000180002c000060003d0000180000c0002200003 0x580000c000160001f0000180002c000060026b0000180004c00006000050000180001c0000600013))))

private def divisorWitnessGroup86 (k : Nat) : Nat :=
  (cond (Nat.blt k 1384) (cond (Nat.blt k 1380) (cond (Nat.blt k 1378) (cond (Nat.blt k 1377) 0x180001400006000050000180000c0000a04be30000180005c000060008b000018000340000600003 0x680004c00016000050000180004400006000070000180e12c00006000030000280000c0000a00003) (cond (Nat.blt k 1379) 0x880000c0000a000070000380001400016000070000280001c00c4600017000058005d40000a0002b 0x180001400006000ad0000980000c0000a000030000880000c0000a0000300a1d80000c0000a00003)) (cond (Nat.blt k 1382) (cond (Nat.blt k 1381) 0x6f80000c0002e0001f0001d80000c0000a000030002480000c0000a000030000380000c0000a00003 0x1800034000060000b0000180001c00006000710000280000c006da000030000380000c0000a00003) (cond (Nat.blt k 1383) 0x18000ac000060000b0000180001c00006000130000180000c0000e000030000580000c0000600007 0x180010c000060000500001805fd400006000050000180001c00006000050000181081c0000600007))) (cond (Nat.blt k 1388) (cond (Nat.blt k 1386) (cond (Nat.blt k 1385) 0x280000c0002e000030000280000c000160083f00001800014000060000300001806e740000600003 0x1800014002f6000030000280000c0001a000030000280000c00052000030000280000c009fa00003) (cond (Nat.blt k 1387) 0x18000340000600003005b7800014000060002f0000180001c000060000700001800014000060092f 0x1800014000060001d00001800014000060010f00001800014000060000700001800034000060000b)) (cond (Nat.blt k 1390) (cond (Nat.blt k 1389) 0x880000c0000a000030000f80000c0000a0000300001800014000060024100001800014000060016f 0x280000c00026000030000280000c0213a000030000280000c0000e000030000280000c0000a00003) (cond (Nat.blt k 1391) 0x180001c0000a000030000380000c0000a000030000580000c0000a000030000280000c0000e00003 0x18006dc000060000700001800d1c000060000b))))

def divisorWitness (i : Nat) : Nat :=
  let k := i / 16
  ((cond (Nat.blt k 1392) (cond (Nat.blt k 688) (cond (Nat.blt k 336) (cond (Nat.blt k 160) (cond (Nat.blt k 80) (cond (Nat.blt k 32) (cond (Nat.blt k 16) (divisorWitnessGroup0 k) (divisorWitnessGroup1 k)) (cond (Nat.blt k 48) (divisorWitnessGroup2 k) (cond (Nat.blt k 64) (divisorWitnessGroup3 k) (divisorWitnessGroup4 k)))) (cond (Nat.blt k 112) (cond (Nat.blt k 96) (divisorWitnessGroup5 k) (divisorWitnessGroup6 k)) (cond (Nat.blt k 128) (divisorWitnessGroup7 k) (cond (Nat.blt k 144) (divisorWitnessGroup8 k) (divisorWitnessGroup9 k))))) (cond (Nat.blt k 240) (cond (Nat.blt k 192) (cond (Nat.blt k 176) (divisorWitnessGroup10 k) (divisorWitnessGroup11 k)) (cond (Nat.blt k 208) (divisorWitnessGroup12 k) (cond (Nat.blt k 224) (divisorWitnessGroup13 k) (divisorWitnessGroup14 k)))) (cond (Nat.blt k 288) (cond (Nat.blt k 256) (divisorWitnessGroup15 k) (cond (Nat.blt k 272) (divisorWitnessGroup16 k) (divisorWitnessGroup17 k))) (cond (Nat.blt k 304) (divisorWitnessGroup18 k) (cond (Nat.blt k 320) (divisorWitnessGroup19 k) (divisorWitnessGroup20 k)))))) (cond (Nat.blt k 512) (cond (Nat.blt k 416) (cond (Nat.blt k 368) (cond (Nat.blt k 352) (divisorWitnessGroup21 k) (divisorWitnessGroup22 k)) (cond (Nat.blt k 384) (divisorWitnessGroup23 k) (cond (Nat.blt k 400) (divisorWitnessGroup24 k) (divisorWitnessGroup25 k)))) (cond (Nat.blt k 464) (cond (Nat.blt k 432) (divisorWitnessGroup26 k) (cond (Nat.blt k 448) (divisorWitnessGroup27 k) (divisorWitnessGroup28 k))) (cond (Nat.blt k 480) (divisorWitnessGroup29 k) (cond (Nat.blt k 496) (divisorWitnessGroup30 k) (divisorWitnessGroup31 k))))) (cond (Nat.blt k 592) (cond (Nat.blt k 544) (cond (Nat.blt k 528) (divisorWitnessGroup32 k) (divisorWitnessGroup33 k)) (cond (Nat.blt k 560) (divisorWitnessGroup34 k) (cond (Nat.blt k 576) (divisorWitnessGroup35 k) (divisorWitnessGroup36 k)))) (cond (Nat.blt k 640) (cond (Nat.blt k 608) (divisorWitnessGroup37 k) (cond (Nat.blt k 624) (divisorWitnessGroup38 k) (divisorWitnessGroup39 k))) (cond (Nat.blt k 656) (divisorWitnessGroup40 k) (cond (Nat.blt k 672) (divisorWitnessGroup41 k) (divisorWitnessGroup42 k))))))) (cond (Nat.blt k 1040) (cond (Nat.blt k 864) (cond (Nat.blt k 768) (cond (Nat.blt k 720) (cond (Nat.blt k 704) (divisorWitnessGroup43 k) (divisorWitnessGroup44 k)) (cond (Nat.blt k 736) (divisorWitnessGroup45 k) (cond (Nat.blt k 752) (divisorWitnessGroup46 k) (divisorWitnessGroup47 k)))) (cond (Nat.blt k 816) (cond (Nat.blt k 784) (divisorWitnessGroup48 k) (cond (Nat.blt k 800) (divisorWitnessGroup49 k) (divisorWitnessGroup50 k))) (cond (Nat.blt k 832) (divisorWitnessGroup51 k) (cond (Nat.blt k 848) (divisorWitnessGroup52 k) (divisorWitnessGroup53 k))))) (cond (Nat.blt k 944) (cond (Nat.blt k 896) (cond (Nat.blt k 880) (divisorWitnessGroup54 k) (divisorWitnessGroup55 k)) (cond (Nat.blt k 912) (divisorWitnessGroup56 k) (cond (Nat.blt k 928) (divisorWitnessGroup57 k) (divisorWitnessGroup58 k)))) (cond (Nat.blt k 992) (cond (Nat.blt k 960) (divisorWitnessGroup59 k) (cond (Nat.blt k 976) (divisorWitnessGroup60 k) (divisorWitnessGroup61 k))) (cond (Nat.blt k 1008) (divisorWitnessGroup62 k) (cond (Nat.blt k 1024) (divisorWitnessGroup63 k) (divisorWitnessGroup64 k)))))) (cond (Nat.blt k 1216) (cond (Nat.blt k 1120) (cond (Nat.blt k 1072) (cond (Nat.blt k 1056) (divisorWitnessGroup65 k) (divisorWitnessGroup66 k)) (cond (Nat.blt k 1088) (divisorWitnessGroup67 k) (cond (Nat.blt k 1104) (divisorWitnessGroup68 k) (divisorWitnessGroup69 k)))) (cond (Nat.blt k 1168) (cond (Nat.blt k 1136) (divisorWitnessGroup70 k) (cond (Nat.blt k 1152) (divisorWitnessGroup71 k) (divisorWitnessGroup72 k))) (cond (Nat.blt k 1184) (divisorWitnessGroup73 k) (cond (Nat.blt k 1200) (divisorWitnessGroup74 k) (divisorWitnessGroup75 k))))) (cond (Nat.blt k 1296) (cond (Nat.blt k 1248) (cond (Nat.blt k 1232) (divisorWitnessGroup76 k) (divisorWitnessGroup77 k)) (cond (Nat.blt k 1264) (divisorWitnessGroup78 k) (cond (Nat.blt k 1280) (divisorWitnessGroup79 k) (divisorWitnessGroup80 k)))) (cond (Nat.blt k 1344) (cond (Nat.blt k 1312) (divisorWitnessGroup81 k) (cond (Nat.blt k 1328) (divisorWitnessGroup82 k) (divisorWitnessGroup83 k))) (cond (Nat.blt k 1360) (divisorWitnessGroup84 k) (cond (Nat.blt k 1376) (divisorWitnessGroup85 k) (divisorWitnessGroup86 k)))))))) 0) / (2 ^ (21 * (i % 16)))) % 2097152

def rowIndex (w : Nat) : Nat :=
  (w % 4481 + (1 + w / 4481 % 4480) * sieveSalt (w % 1279)) % 4481

def blockedBits (w : Nat) : Nat :=
  let k := rowIndex w
  if rowKey k == w then rowBits k else 0

def properDivisor (p d : ℕ) : Bool := Nat.blt 1 d && Nat.blt d p && p % d == 0

def scanRow : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, v, mask, off =>
    if mask == 0 then true else
      if mask % 2 == 0 then scanRow fuel (2 * v) (mask / 2) off
      else properDivisor (v - 1) (divisorWitness off) && scanRow fuel (2 * v) (mask / 2) (off + 1)

def rowOK (k : ℕ) := scanRow 50 (rowKey k) (rowBits k) (rowOffset k)

def rowGroup : ℕ → ℕ → Bool
  | 0, start => (List.range' start 64).all rowOK
  | height + 1, start => rowGroup height start && rowGroup height (start + 64 * 2 ^ height)

theorem joinGroups {h a : ℕ} (lhs : rowGroup h a = true)
    (rhs : rowGroup h (a + 64 * 2 ^ h) = true) : rowGroup (h + 1) a = true := by
  simp [rowGroup, lhs, rhs]

theorem group_spec {k} : ∀ h a, rowGroup h a = true →
    a ≤ k → k < a + 64 * 2 ^ h → rowOK k = true
  | 0, a, hh, _, hi => by
    apply List.all_eq_true.mp hh
    refine List.mem_range'.mpr ⟨k - a, by simpa using (show k - a < 64 by norm_num at hi; omega), ?_⟩
    simp only [one_mul]; omega
  | h + 1, a, hh, lo, hi => by
    rw [rowGroup, Bool.and_eq_true] at hh
    by_cases hl : k < a + 64 * 2 ^ h
    · exact group_spec h a hh.1 lo hl
    · apply group_spec h (a + 64 * 2 ^ h) hh.2 (by omega)
      rw [pow_succ] at hi; omega

theorem scan_spec : ∀ fuel v mask off i, scanRow fuel v mask off = true →
    i < fuel → mask.testBit i = true → ¬ Nat.Prime (2 ^ i * v - 1)
  | 0, _, _, _, _, _, h, _ => by omega
  | f + 1, v, mask, off, i, h, bound, bit => by
    simp only [scanRow] at h
    split at h
    · rename_i hm
      have h0 : mask = 0 := beq_iff_eq.mp hm
      simp [h0] at bit
    split at h
    · rename_i hm
      cases i with
      | zero =>
        have := Nat.mod_two_eq_one_iff_testBit_zero.mpr bit
        have := beq_iff_eq.mp hm
        omega
      | succ i =>
        rw [Nat.testBit_succ] at bit
        have hh := scan_spec f (2 * v) (mask / 2) off i h (by omega) bit
        simpa only [pow_succ, mul_assoc] using hh
    · rw [Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [pow_zero, one_mul]
        intro hp
        have hd' : (1 < divisorWitness off ∧ divisorWitness off < v - 1) ∧ (v - 1) % divisorWitness off = 0 := by
          simpa only [properDivisor, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] using h.1
        obtain ⟨⟨h1, h2⟩, hd⟩ := hd'
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
      | succ i =>
        rw [Nat.testBit_succ] at bit
        have hh := scan_spec f (2 * v) (mask / 2) (off + 1) i h.2 (by omega) bit
        simpa only [pow_succ, mul_assoc] using hh

theorem unmarked (all : rowGroup 6 0 = true ∧ rowGroup 3 4096 = true) (hbits : ∀ k, rowBits k < 2 ^ 50) {i w : ℕ}
    (hp : Nat.Prime (2 ^ i * w - 1)) :
    (blockedBits w).testBit i = false := by
  by_cases hw : rowKey (rowIndex w) = w
  · simp only [blockedBits, hw, beq_self_eq_true, if_true]
    have hkBound : rowIndex w < 4481 := Nat.mod_lt _ (by decide)
    have hr : rowOK (rowIndex w) = true := by
      by_cases hk4 : rowIndex w < 4096
      · exact group_spec 6 0 all.1 (Nat.zero_le _) (by norm_num; exact hk4)
      · exact group_spec 3 4096 all.2 (by omega) (by norm_num; omega)
    by_cases hi : i < 50
    · apply Bool.eq_false_iff.mpr
      intro hb
      have hn := scan_spec 50 _ _ _ i hr hi hb
      rw [hw] at hn
      exact hn hp
    · exact Nat.testBit_lt_two_pow ((hbits (rowIndex w)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · simp [blockedBits, hw]

set_option maxHeartbeats 0 in
theorem rowBlock0 : rowGroup 0 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock1 : rowGroup 0 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock2 : rowGroup 0 128 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock3 : rowGroup 0 192 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock4 : rowGroup 0 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock5 : rowGroup 0 320 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock6 : rowGroup 0 384 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock7 : rowGroup 0 448 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock8 : rowGroup 0 512 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock9 : rowGroup 0 576 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock10 : rowGroup 0 640 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock11 : rowGroup 0 704 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock12 : rowGroup 0 768 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock13 : rowGroup 0 832 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock14 : rowGroup 0 896 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock15 : rowGroup 0 960 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock16 : rowGroup 0 1024 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock17 : rowGroup 0 1088 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock18 : rowGroup 0 1152 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock19 : rowGroup 0 1216 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock20 : rowGroup 0 1280 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock21 : rowGroup 0 1344 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock22 : rowGroup 0 1408 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock23 : rowGroup 0 1472 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock24 : rowGroup 0 1536 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock25 : rowGroup 0 1600 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock26 : rowGroup 0 1664 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock27 : rowGroup 0 1728 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock28 : rowGroup 0 1792 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock29 : rowGroup 0 1856 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock30 : rowGroup 0 1920 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock31 : rowGroup 0 1984 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock32 : rowGroup 0 2048 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock33 : rowGroup 0 2112 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock34 : rowGroup 0 2176 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock35 : rowGroup 0 2240 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock36 : rowGroup 0 2304 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock37 : rowGroup 0 2368 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock38 : rowGroup 0 2432 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock39 : rowGroup 0 2496 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock40 : rowGroup 0 2560 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock41 : rowGroup 0 2624 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock42 : rowGroup 0 2688 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock43 : rowGroup 0 2752 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock44 : rowGroup 0 2816 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock45 : rowGroup 0 2880 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock46 : rowGroup 0 2944 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock47 : rowGroup 0 3008 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock48 : rowGroup 0 3072 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock49 : rowGroup 0 3136 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock50 : rowGroup 0 3200 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock51 : rowGroup 0 3264 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock52 : rowGroup 0 3328 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock53 : rowGroup 0 3392 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock54 : rowGroup 0 3456 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock55 : rowGroup 0 3520 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock56 : rowGroup 0 3584 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock57 : rowGroup 0 3648 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock58 : rowGroup 0 3712 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock59 : rowGroup 0 3776 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock60 : rowGroup 0 3840 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock61 : rowGroup 0 3904 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock62 : rowGroup 0 3968 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock63 : rowGroup 0 4032 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock64 : rowGroup 0 4096 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock65 : rowGroup 0 4160 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock66 : rowGroup 0 4224 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock67 : rowGroup 0 4288 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock68 : rowGroup 0 4352 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock69 : rowGroup 0 4416 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock70 : rowGroup 0 4480 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem rowBlock71 : rowGroup 0 4544 = true := by decide +kernel

theorem allRows : rowGroup 6 0 = true ∧ rowGroup 3 4096 = true :=
  ⟨(joinGroups (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups rowBlock0 rowBlock1) (joinGroups rowBlock2 rowBlock3)) (joinGroups (joinGroups rowBlock4 rowBlock5) (joinGroups rowBlock6 rowBlock7))) (joinGroups (joinGroups (joinGroups rowBlock8 rowBlock9) (joinGroups rowBlock10 rowBlock11)) (joinGroups (joinGroups rowBlock12 rowBlock13) (joinGroups rowBlock14 rowBlock15)))) (joinGroups (joinGroups (joinGroups (joinGroups rowBlock16 rowBlock17) (joinGroups rowBlock18 rowBlock19)) (joinGroups (joinGroups rowBlock20 rowBlock21) (joinGroups rowBlock22 rowBlock23))) (joinGroups (joinGroups (joinGroups rowBlock24 rowBlock25) (joinGroups rowBlock26 rowBlock27)) (joinGroups (joinGroups rowBlock28 rowBlock29) (joinGroups rowBlock30 rowBlock31))))) (joinGroups (joinGroups (joinGroups (joinGroups (joinGroups rowBlock32 rowBlock33) (joinGroups rowBlock34 rowBlock35)) (joinGroups (joinGroups rowBlock36 rowBlock37) (joinGroups rowBlock38 rowBlock39))) (joinGroups (joinGroups (joinGroups rowBlock40 rowBlock41) (joinGroups rowBlock42 rowBlock43)) (joinGroups (joinGroups rowBlock44 rowBlock45) (joinGroups rowBlock46 rowBlock47)))) (joinGroups (joinGroups (joinGroups (joinGroups rowBlock48 rowBlock49) (joinGroups rowBlock50 rowBlock51)) (joinGroups (joinGroups rowBlock52 rowBlock53) (joinGroups rowBlock54 rowBlock55))) (joinGroups (joinGroups (joinGroups rowBlock56 rowBlock57) (joinGroups rowBlock58 rowBlock59)) (joinGroups (joinGroups rowBlock60 rowBlock61) (joinGroups rowBlock62 rowBlock63)))))), (joinGroups (joinGroups (joinGroups rowBlock64 rowBlock65) (joinGroups rowBlock66 rowBlock67)) (joinGroups (joinGroups rowBlock68 rowBlock69) (joinGroups rowBlock70 rowBlock71)))⟩

theorem rowBits_lt (k : ℕ) : rowBits k < 2 ^ 50 := Nat.mod_lt _ (by decide)

-- Section 2: Verifier and soundness
def shifts (lo hi w : ℕ) : List ℕ :=
  let a := (lo / w).log2 + 1
  let b := (hi / w).log2 + 1
  (List.range' a (b - a)).map (fun i => 2 ^ i * w - 1)

def lower (prior s pi : ℕ) : ℕ :=
  let v := 244 * s / (486 * pi - 244 * s) + 1
  cond (Nat.blt v prior) prior v

theorem lower_eq (prior s pi : ℕ) :
    lower prior s pi = max prior (244 * s / (486 * pi - 244 * s) + 1) := by
  unfold lower
  dsimp only
  cases h : Nat.blt (244 * s / (486 * pi - 244 * s) + 1) prior
  · simp only [cond_false]
    have hge : prior ≤ 244 * s / (486 * pi - 244 * s) + 1 := by
      by_contra hlt
      have ht := Nat.blt_eq.mpr (not_le.mp hlt)
      rw [ht] at h; cases h
    omega
  · simp only [cond_true]
    have hlt := Nat.blt_eq.mp h
    omega

def forFactors (hi : Nat) (k : Nat → Bool) : List Nat → Nat → Bool
  | [], v => k v
  | c :: cs, v =>
    forFactors hi k cs v && cond (Nat.blt hi (v * c)) true (forFactors hi k cs (v * c))

def bitAt (mask e : ℕ) : Bool := (mask / 2 ^ e) % 2 == 1

theorem bitAt_eq (mask e : ℕ) : bitAt mask e = mask.testBit e := by
  unfold bitAt
  induction e generalizing mask with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    cases hb : mask.testBit 0
    · apply Bool.eq_false_iff.mpr
      intro ht
      have h1 := beq_iff_eq.mp ht
      have h2 := Nat.mod_two_eq_one_iff_testBit_zero.mp h1
      rw [hb] at h2; cases h2
    · exact beq_iff_eq.mpr (Nat.mod_two_eq_one_iff_testBit_zero.mpr hb)
  | succ e ih =>
    rw [Nat.testBit_succ, ← ih (mask / 2)]
    congr 2
    rw [Nat.div_div_eq_div_mul, pow_succ']

def checkRange (k : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, pw, m =>
    (cond (Nat.beq (m % 2) 1) true (k (pw - 1))) && checkRange k n (2 * pw) (m / 2)

theorem checkRange_eq (k : ℕ → Bool) (mask w : ℕ) :
    ∀ (len a : ℕ),
      checkRange k len (2 ^ a * w) (mask / 2 ^ a) =
        (List.range' a len).all (fun e => bitAt mask e || k (2 ^ e * w - 1))
  | 0, _ => rfl
  | len + 1, a => by
    simp only [checkRange, List.range'_succ, List.all_cons]
    have hbit : cond (Nat.beq ((mask / 2 ^ a) % 2) 1) true (k (2 ^ a * w - 1)) =
        (bitAt mask a || k (2 ^ a * w - 1)) := by
      unfold bitAt
      by_cases h1 : (mask / 2 ^ a) % 2 = 1
      · have hbt : Nat.beq ((mask / 2 ^ a) % 2) 1 = true := Nat.beq_eq.mpr h1
        rw [hbt, cond_true]; simp [h1]
      · have hbf : Nat.beq ((mask / 2 ^ a) % 2) 1 = false :=
          Bool.eq_false_iff.mpr (fun ht => h1 (Nat.beq_eq.mp ht))
        have hbeq : ((mask / 2 ^ a) % 2 == 1) = false := beq_eq_false_iff_ne.mpr h1
        simp [hbf, hbeq]
    have hstep1 : 2 * (2 ^ a * w) = 2 ^ (a + 1) * w := by rw [← mul_assoc, ← pow_succ']
    have hstep2 : mask / 2 ^ a / 2 = mask / 2 ^ (a + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hbit, hstep1, hstep2, checkRange_eq k mask w len (a + 1)]

def scanSuccessors (ur : Bool) (O : List Nat) (s lo hi : Nat) (seen : Bool) (k : Nat → Bool) : Bool :=
  (List.range 6).all fun j =>
    let t := 3 ^ j
    if t * s % 729 == 0 then true else
      let reserved := ur && (!seen && t * s % 243 == 0)
      if reserved && Nat.blt hi 259 then true else
        forFactors (hi / (2 * t)) (fun d =>
          let w := t * d
          if reserved then
            let q := 2 * w - 1
            (!(isRootCand q && Nat.ble lo q && Nat.blt q hi) || bitAt (blockedBits w) 1) || k q
          else
            let a := log2Fast (lo / w) + 1
            let b := log2Fast (hi / w) + 1
            if Nat.ble b a then true else
              let mask := blockedBits w
              let p2a := 2 ^ a
              checkRange k (b - a) (p2a * w) (mask / p2a)) O 1

def memSkip (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => cond (Nat.beq v x) true (memSkip v t)

theorem memSkip_eq_false {v : ℕ} {l : List ℕ} (h : v ∉ l) : memSkip v l = false := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    unfold memSkip
    have hne : Nat.beq v x = false :=
      Bool.eq_false_iff.mpr (fun ht => h (by rw [Nat.beq_eq.mp ht]; exact List.mem_cons_self))
    rw [hne, cond_false]
    exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

def nextOpenList (cl q : ℕ) (O : List ℕ) : List ℕ :=
  let O2 := O.filter (fun c => (q + 1) % c != 0)
  if q != 61 && q != cl then q :: O2 else O2

def P2_64_bound : ℕ := 18446744073709551616

def verify (cl : ℕ) (ur : Bool) (skip : List ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, O, prior, s, pi, seen =>
    if upOkA pi s then true else
    if ur && (!seen && s % 243 == 0) then true else
    let pm := prefixMass s
    let tm := targetMass pi
    if Nat.blt pm tm then
      let lo := lower prior s pi
      let hi := upperT O.length (ledgerLeftA s) pm tm
      if Nat.blt hi P2_64_bound then
        Nat.ble hi lo || scanSuccessors ur O s lo hi seen fun q =>
          memSkip q skip ||
            verify cl ur skip fuel (nextOpenList cl q O)
              (q + 1) ((q + 1) * s) (q * pi) (seen || isRootCand q)
      else false
    else false

theorem factors_all (N : ℕ) (k : ℕ → Bool) : ∀ (O : List ℕ) (v d : ℕ),
    0 < v → 0 < d → d ∈ subProdsLe N O → v * d ≤ N → forFactors N k O v = true → k (v * d) = true
  | [], v, d, _, _, hd, _, hc => by
    have he : d = 1 := List.mem_singleton.mp hd
    simpa [he, forFactors] using hc
  | c :: cs, v, d, hv, hdpos, hd, hle, hc => by
    rw [forFactors, Bool.and_eq_true] at hc
    rw [subProdsLe, List.mem_append] at hd
    rcases hd with h | h
    · exact factors_all N k cs v d hv hdpos h hle hc.1
    · obtain ⟨⟨u, hu, rfl⟩, _⟩ := (show (∃ u ∈ subProdsLe N cs, c * u = d) ∧ _ from by
        simpa only [List.mem_filter, List.mem_map] using h)
      have hc0 : 0 < c := Nat.pos_of_mul_pos_right hdpos
      have hu0 : 0 < u := Nat.pos_of_mul_pos_left hdpos
      have hvc : v * c ≤ N := (Nat.le_mul_of_pos_right (v * c) (by omega : 0 < u)).trans
        (by simpa only [Nat.mul_assoc] using hle)
      have hblt : Nat.blt N (v * c) = false :=
        Bool.eq_false_iff.mpr (fun ht => not_lt_of_ge hvc (Nat.blt_eq.mp ht))
      have hcall : forFactors N k cs (v * c) = true := by
        simpa [hblt] using hc.2
      simpa only [Nat.mul_assoc] using factors_all N k cs (v * c) u
        (Nat.mul_pos hv hc0) hu0 hu (by simpa only [Nat.mul_assoc] using hle) hcall

private theorem shifted {p w i lo hi : ℕ} (hw : 0 < w) (hi1 : 1 ≤ i)
    (he : p + 1 = 2 ^ i * w) (hl : lo ≤ p) (hu : p < hi) : p ∈ shifts lo hi w := by
  have hlow : (lo / w).log2 < i := by
    by_cases h : lo / w = 0
    · simp only [h, Nat.log2_zero]; omega
    · apply (Nat.log2_lt h).mpr
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      omega
  have hhigh : 2 ^ i ≤ hi / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hhi : i ≤ (hi / w).log2 := (Nat.le_log2 (by
    have : 0 < 2 ^ i := by positivity
    omega)).mpr hhigh
  apply List.mem_map.mpr
  refine ⟨i, List.mem_range'.mpr ⟨i - ((lo / w).log2 + 1), by omega, ?_⟩, by omega⟩
  simp only [one_mul]; omega

private theorem largeRootCand (p : ℕ) (h : isRootCand p = true) : 259 ≤ p := by
  simp only [isRootCand, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  omega

theorem scan_accepted {m cl p lo hi : ℕ} {ur : Bool} {P : Finset ℕ} {X Y : List ℕ} (C : Ctx P m cl ur)
    (hs : St P X Y p) (hp : p ∈ P) (hn : p ∉ X) (hl : lo ≤ p) (hu : p < hi) (hhi64 : hi < 2 ^ 64)
    (accept : ℕ → Bool)
    (ok : scanSuccessors ur (opens cl X) (succProd X) lo hi (X.any isRootCand) accept = true) :
    accept p = true := by
  obtain ⟨i, j, d, hi1, hj, hd, hw, hshape, hbudget⟩ := factorShape C hs hp hn hu
  have hdpos : 0 < d := Nat.pos_of_mul_pos_left hw
  have hlim : 1 * d ≤ hi / (2 * 3 ^ j) := by
    rw [one_mul]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have h2 := Nat.mul_le_mul_right (3 ^ j * d) (show 2 ^ 1 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) hi1)
    calc d * (2 * 3 ^ j) = 2 * (3 ^ j * d) := by ring
         _ ≤ _ := h2
         _ ≤ hi := by omega
  have hjok := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  simp only [beq_iff_eq, hbudget, if_false] at hjok
  by_cases hfull : ur = true ∧ X.any isRootCand = false ∧ (3 ^ j * succProd X) % 243 = 0
  · obtain ⟨hur, hold, h243⟩ := hfull
    obtain ⟨rfl, hrc⟩ := spent C hs hp hn hshape hi1 hur h243 hold
    have hhi : ¬ hi < 259 := not_lt_of_ge ((largeRootCand p hrc).trans hu.le)
    have eq : 2 * (3 ^ j * d) - 1 = p := by
      simpa only [pow_one, Nat.add_sub_cancel] using congrArg (fun a : ℕ => a - 1) hshape.symm
    simp only [hur, hold, h243, beq_self_eq_true, Bool.not_false, Bool.true_and,
      Nat.blt_eq, hhi, if_false, if_true] at hjok
    have ans := factors_all _ _ _ 1 d (by decide) hdpos hd hlim hjok
    simp only [one_mul, bitAt_eq] at ans
    have pl : Nat.ble lo p = true := by rwa [Nat.ble_eq]
    have pu : Nat.blt p hi = true := by rwa [Nat.blt_eq]
    have nb : (blockedBits (3 ^ j * d)).testBit 1 = false :=
      unmarked allRows rowBits_lt (by simpa only [pow_one, eq] using (C.hP p hp).1)
    simpa [eq, hrc, pl, pu, nb] using ans
  · have hr : (ur && (!(X.any isRootCand) && (3 ^ j * succProd X) % 243 == 0)) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
      exact hfull ⟨ht.1, ht.2.1, ht.2.2⟩
    simp only [hr, Bool.false_and, Bool.false_eq_true, if_false] at hjok
    have ans := factors_all _ _ _ 1 d (by decide) hdpos hd hlim hjok
    simp only [one_mul] at ans
    have hlo64 : lo / (3 ^ j * d) < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt (hl.trans_lt (hu.trans hhi64))
    have hhi64' : hi / (3 ^ j * d) < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt hhi64
    rw [log2Fast_eq hlo64, log2Fast_eq hhi64'] at ans
    have sh := shifted hw hi1 hshape hl hu
    obtain ⟨k, hk, he⟩ := List.mem_map.mp sh
    have hba : Nat.ble ((hi / (3 ^ j * d)).log2 + 1) ((lo / (3 ^ j * d)).log2 + 1) = false := by
      obtain ⟨_, hlt_len, _⟩ := List.mem_range'.mp hk
      apply Bool.eq_false_iff.mpr
      intro ht
      have := Nat.ble_eq.mp ht
      omega
    have ans1 : checkRange accept
        ((hi / (3 ^ j * d)).log2 + 1 - ((lo / (3 ^ j * d)).log2 + 1))
        (2 ^ ((lo / (3 ^ j * d)).log2 + 1) * (3 ^ j * d))
        (blockedBits (3 ^ j * d) / 2 ^ ((lo / (3 ^ j * d)).log2 + 1)) = true := by
      simpa [hba] using ans
    rw [checkRange_eq] at ans1
    have passed := List.all_eq_true.mp ans1 k hk
    rw [bitAt_eq, Bool.or_eq_true] at passed
    rcases passed with bad | good
    · have prime : (2 ^ k * (3 ^ j * d) - 1).Prime := he ▸ (C.hP p hp).1
      have nb := unmarked allRows rowBits_lt prime
      simp [nb] at bad
    · exact he ▸ good

private theorem lower_le {m cl p prior : ℕ} {ur : Bool} {P : Finset ℕ} {X Y : List ℕ}
    (C : Ctx P m cl ur) (hs : St P X Y p) (hp : p ∈ P) (hx : p ∉ X) (hprior : prior ≤ p) :
    lower prior (succProd X) X.prod ≤ p := by
  rw [lower_eq]
  have hu : upOk (p :: X) = false := Bool.eq_false_iff.mpr (up_kill C (incl hs hp hx))
  have hu0 : upOk X = false := Bool.eq_false_iff.mpr (up_kill C hs)
  have lt_of_ble (a b : ℕ) (h : Nat.ble a b = false) : b < a := by
    by_contra! hle
    have ht : Nat.ble a b = true := by rwa [Nat.ble_eq]
    simp_all
  have hu1 := lt_of_ble _ _ hu
  have hu2 := lt_of_ble _ _ hu0
  change 244 * ((p + 1) * succProd X) < 2 * 243 * (p * X.prod) at hu1
  let v := 244 * succProd X
  let t := 486 * X.prod
  have hv : v < t := by simpa [v, t] using hu2
  have hh : v * (p + 1) < t * p := by
    calc
      _ = 244 * ((p + 1) * succProd X) := by dsimp [v]; ring
      _ < 2 * 243 * (p * X.prod) := hu1
      _ = t * p := by dsimp [t]; ring
  have hrs : t * p = (t - v) * p + v * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hv.le]
  have hsplit : v * (p + 1) = v * p + v := by ring
  have hd : v / (t - v) < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm p]; omega)
  exact max_le hprior (Nat.succ_le_of_lt hd)

private theorem nextOpen_eq {m cl p prior : ℕ} {ur : Bool} {P : Finset ℕ} {X Y skip : List ℕ}
    (C : Ctx P m cl ur) (hs : St P X Y p) (hp : p ∈ P) (hpskip : p ∉ skip)
    (prior_le : prior ≤ p)
    (past : ∀ x ∈ X, (∀ c, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ skip) ∨ x < prior) :
    opens cl (p :: X) = nextOpenList cl p (opens cl X) := by
  have pp := (C.hP p hp).1
  have p2 := (C.hP p hp).2
  have pod := pp.eq_two_or_odd.resolve_left p2
  have nd : ∀ x ∈ p :: X, ¬ p ∣ x + 1 := by
    intro x hx h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp h)
    rcases past x hx with hsk | hxlt
    · exact hpskip (hsk p pp p2 h)
    · have hxodd := (C.hP x (hs.1 x hx)).1.eq_two_or_odd.resolve_left (C.hP x (hs.1 x hx)).2
      have := Nat.le_of_dvd (Nat.succ_pos _) h
      omega
  have ha : (p :: X).all (fun x => (x + 1) % p != 0) = true :=
    List.all_eq_true.mpr fun x hx => bne_iff_ne.mpr fun h => nd x hx (Nat.dvd_of_mod_eq_zero h)
  rw [opens_cons]
  unfold opensCons nextOpenList
  simp only [ha, Bool.and_true]
  split_ifs <;> rfl

theorem verify_sound {m cl : ℕ} {ur : Bool} {P : Finset ℕ} (C : Ctx P m cl ur) (skip Y : List ℕ) :
    ∀ (fuel : ℕ) (X : List ℕ) (prior : ℕ),
    (∀ q ∈ skip, q ∈ X ∨ q ∈ Y) →
    (∀ x ∈ X, (∀ c, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ skip) ∨ x < prior) →
    verify cl ur skip fuel (opens cl X) prior (succProd X) X.prod (X.any isRootCand) = true →
    St P X Y prior → False
  | 0, _, _, _, _, test, _ => by cases test
  | fuel + 1, X, prior, hskip, past, test, hs => by
    classical
    rw [verify] at test
    split at test
    · rename_i excess
      exact up_kill C hs excess
    split at test
    · rename_i hres
      apply reserve_kill C hs
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hres
      simp [reserveOk, hres.1, hres.2.1, hres.2.2]
    dsimp only at test
    split at test
    · rename_i gap
      let lo := lower prior (succProd X) X.prod
      let hi := upper (opens cl X).length (ledgerLeftA (succProd X)) (succProd X) X.prod
      have hhi_eq : upperT (opens cl X).length (ledgerLeftA (succProd X)) (prefixMass (succProd X)) (targetMass X.prod) = hi := rfl
      rw [hhi_eq] at test
      split at test
      · rename_i hhi64
        have hhi64' : hi < 2 ^ 64 := by
          have := Nat.blt_eq.mp hhi64
          simpa [P2_64_bound] using this
        have closes : lowOk cl X hi = true := upper_closes (opens cl X) (Nat.blt_eq.mp gap)
        have hex : ∃ q, q ∈ P ∧ q ∉ X := by
          by_contra! no
          exact low_kill C (N := hi) ⟨hs.1, hs.2.1, hs.2.2.1, fun p hp _ => no p hp⟩ closes
        let p := Nat.find hex
        obtain ⟨hp, hx⟩ : p ∈ P ∧ p ∉ X := Nat.find_spec hex
        have least (q) (hq : q ∈ P) (hqX : q ∉ X) : p ≤ q := Nat.find_min' hex ⟨hq, hqX⟩
        have hst : St P X Y p :=
          ⟨hs.1, hs.2.1, hs.2.2.1, fun q hq hlt => by_contra fun n => (not_lt_of_ge (least q hq n)) hlt⟩
        have ps : prior ≤ p := le_of_not_gt fun h => hx (hs.2.2.2 _ hp h)
        have pl : lo ≤ p := lower_le C hst hp hx ps
        have pu : p < hi := by
          by_contra! h
          exact low_kill C (N := hi) ⟨hs.1, hs.2.1, hs.2.2.1, fun q hq hq' =>
            hst.2.2.2 _ hq (lt_of_lt_of_le hq' h)⟩ closes
        rw [Bool.or_eq_true] at test
        rcases test with h | allCandidates
        · have := Nat.ble_eq.mp h; omega
        have next := scan_accepted C hst hp hx pl pu hhi64' _ allCandidates
        have hpskip : p ∉ skip := fun hm => by
          rcases hskip p hm with hX | hY
          · exact hx hX
          · exact hs.2.2.1 p hY hp
        rw [memSkip_eq_false hpskip, Bool.false_or] at next
        have fresh := incl hst hp hx
        have st' : St P (p :: X) Y (p + 1) := by
          refine ⟨fresh.1, fresh.2.1, fresh.2.2.1, fun q hq hq' => ?_⟩
          by_cases he : q = p
          · simp [he]
          · exact List.mem_cons_of_mem _ (hst.2.2.2 _ hq (by omega))
        apply verify_sound C skip Y fuel (p :: X) (p + 1)
          (fun q hq => (hskip q hq).imp_left (List.mem_cons_of_mem _))
          (fun x hx' => by
            rcases List.mem_cons.mp hx' with rfl | hx'
            · exact Or.inr (by omega)
            · exact (past x hx').imp_right (by omega))
          _ st'
        rw [nextOpen_eq C hst hp hpskip ps past]
        simpa only [succProd, List.map_cons, List.prod_cons, List.any_cons, Bool.or_comm] using next
      · cases test
    · cases test

-- Section 3: Cut boundaries
def layer (cl : ℕ) (ur : Bool) (skip : List ℕ) (go : List ℕ → ℕ → ℕ → ℕ → Bool → Bool)
    (O : List ℕ) (prior s pi : ℕ) (seen : Bool) : Bool :=
  if upOkA pi s then true else
  if ur && (!seen && s % 243 == 0) then true else
  let pm := prefixMass s
  let tm := targetMass pi
  if Nat.blt pm tm then
    let lo := lower prior s pi
    let hi := upperT O.length (ledgerLeftA s) pm tm
    if Nat.blt hi P2_64_bound then
      Nat.ble hi lo || scanSuccessors ur O s lo hi seen fun q =>
        memSkip q skip ||
          go (nextOpenList cl q O)
            (q + 1) ((q + 1) * s) (q * pi) (seen || isRootCand q)
    else false
  else false

structure Boundary where
  fuel : ℕ
  prior : ℕ
  pi : ℕ
  mass : ℕ
  opened : List ℕ
  rootSeen : Bool

def Boundary.valid (cl : ℕ) (ur : Bool) (skip : List ℕ) (c : Boundary) : Prop :=
  verify cl ur skip c.fuel c.opened c.prior c.mass c.pi c.rootSeen = true

def hit (c : Boundary) (f : ℕ) (O : List ℕ) (n s pi : ℕ) (seen : Bool) : Bool :=
  c.fuel == f && c.prior == n && c.pi == pi && c.mass == s && c.rootSeen == seen && c.opened == O

def sectionCheck (cl : ℕ) (ur : Bool) (skip : List ℕ) (cuts : List Boundary) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, O, n, s, pi, seen =>
    cuts.any (fun c => hit c (f + 1) O n s pi seen) ||
      layer cl ur skip (sectionCheck cl ur skip cuts f) O n s pi seen

private theorem forFactors_mono (N : ℕ) {a b : ℕ → Bool} (h : ∀ q, a q = true → b q = true) :
    ∀ O v, forFactors N a O v = true → forFactors N b O v = true
  | [], v, hs => h v hs
  | c :: O, v, hs => by
    rw [forFactors, Bool.and_eq_true] at hs ⊢
    refine ⟨forFactors_mono N h O v hs.1, ?_⟩
    cases hlt : Nat.blt N (v * c)
    · exact forFactors_mono N h O _ (by simpa [hlt] using hs.2)
    · rfl

private theorem checkRange_mono {a b : ℕ → Bool} (h : ∀ q, a q = true → b q = true) :
    ∀ len pw m, checkRange a len pw m = true → checkRange b len pw m = true
  | 0, _, _, hs => hs
  | len + 1, pw, m, hs => by
    rw [checkRange, Bool.and_eq_true] at hs ⊢
    refine ⟨?_, checkRange_mono h len (2 * pw) (m / 2) hs.2⟩
    cases hm : Nat.beq (m % 2) 1
    · exact h _ (by simpa [hm] using hs.1)
    · rfl

private theorem scan_mono (ur : Bool) (O : List ℕ) (s lo hi : ℕ) (seen : Bool)
    {a b : ℕ → Bool} (h : ∀ q, a q = true → b q = true) :
    scanSuccessors ur O s lo hi seen a = true → scanSuccessors ur O s lo hi seen b = true := by
  intro ok
  apply List.all_eq_true.mpr
  intro j hj
  have p := List.all_eq_true.mp ok j hj
  dsimp only at p ⊢
  split
  · rfl
  · rename_i hn
    rw [if_neg hn] at p
    split
    · rfl
    · rename_i hskip
      rw [if_neg hskip] at p
      refine forFactors_mono _ (fun d => ?_) O 1 p
      try dsimp only
      split
      · intro hp
        rw [Bool.or_eq_true] at hp ⊢
        exact hp.imp_right (h _)
      · split
        · exact id
        · intro hp
          exact checkRange_mono h _ _ _ hp

private theorem layer_mono {cl : ℕ} {ur : Bool} {skip : List ℕ}
    {a b : List ℕ → ℕ → ℕ → ℕ → Bool → Bool}
    (h : ∀ O n s pi r, a O n s pi r = true → b O n s pi r = true)
    (O : List ℕ) (n s pi : ℕ) (r : Bool) :
    layer cl ur skip a O n s pi r = true → layer cl ur skip b O n s pi r = true := by
  unfold layer
  split
  · exact id
  split
  · exact id
  dsimp only
  split
  · split
    · simp only [Bool.or_eq_true]
      intro hh
      rcases hh with hl | ha
      · exact Or.inl hl
      · refine Or.inr (scan_mono _ _ _ _ _ _ (fun q hq => ?_) ha)
        rw [Bool.or_eq_true] at hq ⊢
        exact hq.imp_right (h _ _ _ _ _)
    · exact id
  · exact id

private theorem finishSection (cl : ℕ) (ur : Bool) (skip : List ℕ) (cuts : List Boundary)
    (hcut : ∀ c ∈ cuts, c.valid cl ur skip) :
    ∀ f O n s pi r, sectionCheck cl ur skip cuts f O n s pi r = true → verify cl ur skip f O n s pi r = true
  | 0, _, _, _, _, _, h => h
  | f + 1, O, n, s, pi, r, h => by
    rw [sectionCheck, Bool.or_eq_true] at h
    rcases h with hitCut | recursive
    · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hitCut
      obtain ⟨f', n', pi', s', O', r'⟩ := c
      simp only [hit, Bool.and_eq_true, beq_iff_eq] at he
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := he
      exact hcut _ hc
    · change layer cl ur skip (verify cl ur skip f) O n s pi r = true
      exact layer_mono (finishSection cl ur skip cuts hcut f) O n s pi r recursive

def ValidCuts (cl : ℕ) (ur : Bool) (skip : List ℕ) (cuts : List Boundary) : Prop :=
  ∀ c ∈ cuts, c.valid cl ur skip

theorem emptyCuts {cl : ℕ} {ur : Bool} {skip : List ℕ} : ValidCuts cl ur skip [] :=
  fun _ h => (List.not_mem_nil h).elim

theorem addCut {cl : ℕ} {ur : Bool} {skip : List ℕ} {c : Boundary} {cuts : List Boundary}
    (h : c.valid cl ur skip) (hs : ValidCuts cl ur skip cuts) :
    ValidCuts cl ur skip (c :: cuts) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx

theorem closeCuts {cl : ℕ} {ur : Bool} {skip : List ℕ} {c : Boundary} {cuts : List Boundary}
    (hs : ValidCuts cl ur skip cuts)
    (h : sectionCheck cl ur skip cuts c.fuel c.opened c.prior c.mass c.pi c.rootSeen = true) :
    c.valid cl ur skip :=
  finishSection cl ur skip cuts hs _ _ _ _ _ _ h

-- Section 4: Top-level case split
def skip_c1 : List ℕ := [3, 5, 7, 17, 19, 31, 61]
def skip_c2 : List ℕ := [3, 5, 7, 11, 19, 31, 43, 61, 257]
def skip_c3 : List ℕ := [3, 5, 7, 19, 31, 61]

def x0_c1 : List ℕ := [17, 19, 7, 5, 61, 31]
def x0_c2a : List ℕ := [11, 257, 43, 19, 7, 5, 61, 31]
def x0_c2b : List ℕ := [257, 43, 19, 7, 5, 61, 31]
def x0_c3 : List ℕ := [19, 7, 5, 61, 31]

theorem past_seed {x : ℕ} {skip : List ℕ} {d : ℕ} (hd : x + 1 = d)
    (h : ∀ c, c.Prime → c ≠ 2 → c ∣ d → c ∈ skip) :
    ∀ c, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ skip := by
  rwa [hd]

theorem odd_div_sub {k : ℕ} {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ 2 ^ k) : False :=
  hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))

theorem odd_div_pow2_mul_p {k p c : ℕ} (hp : p.Prime) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ 2 ^ k * p) : c = p := by
  rcases hc.dvd_mul.mp hd with h1 | h2
  · exact False.elim (odd_div_sub hc hc2 h1)
  · exact (Nat.prime_dvd_prime_iff_eq hc hp).mp h2

theorem past_x0_c1 : ∀ x ∈ x0_c1, (∀ c, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ skip_c1) ∨ x < 5 := by
  intro x hx
  left
  intro c hc hc2 hd
  simp only [x0_c1, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hc.dvd_mul.mp (show c ∣ 2 * 3 ^ 2 from hd) with h1 | h2
    · exact False.elim (odd_div_sub (k := 1) hc hc2 h1)
    · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h2)
      subst this; decide
  · have := odd_div_pow2_mul_p (k := 2) (p := 5) (by norm_num) hc hc2 hd; subst this; decide
  · exact False.elim (odd_div_sub (k := 3) hc hc2 hd)
  · have := odd_div_pow2_mul_p (k := 1) (p := 3) (by norm_num) hc hc2 hd; subst this; decide
  · have := odd_div_pow2_mul_p (k := 1) (p := 31) (by norm_num) hc hc2 hd; subst this; decide
  · exact False.elim (odd_div_sub (k := 5) hc hc2 hd)

theorem past_x0_c2a : ∀ x ∈ x0_c2a, (∀ c, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ skip_c2) ∨ x < 5 := by
  intro x hx
  left
  intro c hc hc2 hd
  simp only [x0_c2a, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := odd_div_pow2_mul_p (k := 2) (p := 3) (by norm_num) hc hc2 hd; subst this; decide
  · rcases hc.dvd_mul.mp (show c ∣ 2 * (3 * 43) from hd) with h1 | h2
    · exact False.elim (odd_div_sub (k := 1) hc hc2 h1)
    · rcases hc.dvd_mul.mp h2 with h3 | h43
      · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h3; subst this; decide
      · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h43; subst this; decide
  · have := odd_div_pow2_mul_p (k := 2) (p := 11) (by norm_num) hc hc2 hd; subst this; decide
  · have := odd_div_pow2_mul_p (k := 2) (p := 5) (by norm_num) hc hc2 hd; subst this; decide
  · exact False.elim (odd_div_sub (k := 3) hc hc2 hd)
  · have := odd_div_pow2_mul_p (k := 1) (p := 3) (by norm_num) hc hc2 hd; subst this; decide
  · have := odd_div_pow2_mul_p (k := 1) (p := 31) (by norm_num) hc hc2 hd; subst this; decide
  · exact False.elim (odd_div_sub (k := 5) hc hc2 hd)

theorem past_x0_c2b : ∀ x ∈ x0_c2b, (∀ c, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ skip_c2) ∨ x < 5 :=
  fun x hx => past_x0_c2a x (List.mem_cons_of_mem _ hx)

theorem past_x0_c3 : ∀ x ∈ x0_c3, (∀ c, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ skip_c3) ∨ x < 5 := by
  intro x hx
  left
  intro c hc hc2 hd
  simp only [x0_c3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have := odd_div_pow2_mul_p (k := 2) (p := 5) (by norm_num) hc hc2 hd; subst this; decide
  · exact False.elim (odd_div_sub (k := 3) hc hc2 hd)
  · have := odd_div_pow2_mul_p (k := 1) (p := 3) (by norm_num) hc hc2 hd; subst this; decide
  · have := odd_div_pow2_mul_p (k := 1) (p := 31) (by norm_num) hc hc2 hd; subst this; decide
  · exact False.elim (odd_div_sub (k := 5) hc hc2 hd)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem step_proof
    (v_c1 : verify 17 false skip_c1 60 (opens 17 x0_c1) 5 (succProd x0_c1) x0_c1.prod (x0_c1.any isRootCand) = true)
    (v_c2a : verify 257 false skip_c2 60 (opens 257 x0_c2a) 5 (succProd x0_c2a) x0_c2a.prod (x0_c2a.any isRootCand) = true)
    (v_c2b : verify 257 false skip_c2 60 (opens 257 x0_c2b) 5 (succProd x0_c2b) x0_c2b.prod (x0_c2b.any isRootCand) = true)
    (v_c3 : verify 61 true skip_c3 60 (opens 61 x0_c3) 5 (succProd x0_c3) x0_c3.prod (x0_c3.any isRootCand) = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1.H1 := by
  refine ⟨63, fun n h hS he _ hsieve c5 c7 c19 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have h5P : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c5, hn0⟩⟩, by decide⟩
  have h7P : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c7, hn0⟩⟩, by decide⟩
  have h19P : 19 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c19, hn0⟩⟩, by decide⟩
  have hs16 := hsieve 16 (by decide +kernel)
  have hs32 := hsieve 32 (by decide +kernel)
  have hs64 := hsieve 64 (by decide +kernel)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P h5P h7P h19P
  generalize padicValNat 2 n = m at E hm hs16 hs32 hs64
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have hK61 : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK61
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK61
  have hled : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 5 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 5 * 3 = 3 ^ 6 := by norm_num
      rw [e8]; exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e]; exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have E244 : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p := by
    have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
    have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
    rwa [e1, e2] at E
  have hcl5 : ∀ p ∈ P, p < 5 → False := fun p hp hp5 => by
    have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact hp2 rfl | exact h3P hp | exact absurd hpp (by norm_num)
  by_cases hm2 : m % 2 = 1
  · -- Odd m: 3 | 2^m + 1, so 243 cannot divide prod_{T} (p + 1)
    have h3top := three_dvd_two_pow_add_one hm2
    have hno243 : ∀ T : Finset ℕ, T ⊆ P → 243 ∣ ∏ p ∈ T, (p + 1) → False := fun T hT h243 => by
      have hp243 : 243 ∣ ∏ p ∈ P, (p + 1) := h243.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
      have h1 : 3 ^ 5 * 3 ∣ (2 ^ m + 1) * ((1 + 3 ^ 5) * ∏ p ∈ P, (p + 1)) := by
        have e : 3 ^ 5 * 3 = 3 * 243 := by norm_num
        rw [e]
        exact mul_dvd_mul h3top (hp243.mul_left _)
      rw [← mul_assoc, E] at h1
      have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
        have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
        rwa [e]
      have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
      rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
      · exact absurd ((Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
          (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)) (by norm_num)
      · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
        exact h3P (((Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd) ▸ hp)
    have C : Ctx P m 61 true :=
      { hP := hP, E := E244,
        s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd,
        s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd',
        s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp,
        hc61 := hc61, hcl := hc61, led := hled,
        hroot := fun _ T hT h243 => False.elim (hno243 T hT h243), hm := hm }
    exact verify_sound C skip_c3 [3] 60 x0_c3 5 (by decide) past_x0_c3 v_c3
      ⟨fun x hx => by simp only [x0_c3, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption,
       by decide,
       fun y hy => (List.mem_singleton.mp hy) ▸ h3P,
       fun p hp hp5 => False.elim (hcl5 p hp hp5)⟩
  · by_cases hm4 : m % 4 = 2
    · -- m % 4 = 2: 5 | 2^m + 1, contradicts 5 | 19 + 1 with 19 in P
      have h5top := five_dvd_two_pow_add_one hm4
      exact S4 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) h5top 19 h19P (by norm_num)
    · by_cases hm8 : m % 8 = 4
      · -- m % 8 = 4: 17 | 2^m + 1
        have h17d := dvd17 hm8
        have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17d
        have hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) h17d
        have C : Ctx P m 17 false :=
          { hP := hP, E := E244,
            s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd,
            s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd',
            s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp,
            hc61 := hc61, hcl := hc17, led := hled,
            hroot := fun h => Bool.noConfusion h, hm := hm }
        exact verify_sound C skip_c1 [3] 60 x0_c1 5 (by decide) past_x0_c1 v_c1
          ⟨fun x hx => by simp only [x0_c1, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption,
           by decide,
           fun y hy => (List.mem_singleton.mp hy) ▸ h3P,
           fun p hp hp5 => False.elim (hcl5 p hp hp5)⟩
      · by_cases hm16 : m % 16 = 8
        · -- m % 16 = 8: 257 | 2^m + 1, 43 | 257 + 1
          have h257d := dvd257 hm16
          have h257P := S2 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) h257d
          have hc257 := S4 257 (by norm_num) (by norm_num) (hn3 (by norm_num)) h257d
          have h43P := S1 43 (by norm_num) (by norm_num) (hn3 (by norm_num)) 257 h257P (by norm_num)
          have C : Ctx P m 257 false :=
            { hP := hP, E := E244,
              s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd,
              s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd',
              s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp,
              hc61 := hc61, hcl := hc257, led := hled,
              hroot := fun h => Bool.noConfusion h, hm := hm }
          by_cases h11P : 11 ∈ P
          · exact verify_sound C skip_c2 [3] 60 x0_c2a 5 (by decide) past_x0_c2a v_c2a
              ⟨fun x hx => by simp only [x0_c2a, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption,
               by decide,
               fun y hy => (List.mem_singleton.mp hy) ▸ h3P,
               fun p hp hp5 => False.elim (hcl5 p hp hp5)⟩
          · exact verify_sound C skip_c2 [11, 3] 60 x0_c2b 5 (by decide) past_x0_c2b v_c2b
              ⟨fun x hx => by simp only [x0_c2b, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption,
               by decide,
               fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> assumption,
               fun p hp hp5 => False.elim (hcl5 p hp hp5)⟩
        · -- Remaining case: m % 16 = 0 -> sieve gives 128 | m
          have h128 : 128 ∣ m := ⟨m / 128, by omega⟩
          obtain ⟨r, hr, hr2, hr3, hrd, hr3m, hrCand⟩ := root_of_128 (by omega) h128
          have hrP : r ∈ P := S2 r hr hr2 (hn3 hr3) hrd
          have C : Ctx P m 61 true :=
            { hP := hP, E := E244,
              s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd,
              s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd',
              s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp,
              hc61 := hc61, hcl := hc61, led := hled,
              hroot := fun _ T hT h243 => by
                by_cases hrT : r ∈ T
                · exact ⟨r, hrT, hrCand⟩
                · exfalso
                  apply hled
                  have hins : insert r T ⊆ P := Finset.insert_subset hrP hT
                  have hd1 := Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hins
                  rw [Finset.prod_insert hrT] at hd1
                  have hr1 : 3 ∣ r + 1 := by omega
                  exact (show 3 * 243 ∣ (r + 1) * ∏ p ∈ T, (p + 1) from mul_dvd_mul hr1 h243).trans hd1,
              hm := hm }
          exact verify_sound C skip_c3 [3] 60 x0_c3 5 (by decide) past_x0_c3 v_c3
            ⟨fun x hx => by simp only [x0_c3, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption,
             by decide,
             fun y hy => (List.mem_singleton.mp hy) ▸ h3P,
             fun p hp hp5 => False.elim (hcl5 p hp hp5)⟩


-- Section 5: Certified boundary cuts
def cut_c1_0 : Boundary := ⟨56, 44, 4863717173315, 9630103633920, [43, 37, 13], false⟩
def cut_c1_1 : Boundary := ⟨48, 131072, 94954833281562464558661932893486745938405, 189130155813265424774429626270241091747840, [131071, 18541, 9133, 8191, 191], false⟩
def cut_c1_2 : Boundary := ⟨50, 9134, 39073049614099274320807488082855, 77820546675449661739766026076160, [9133, 8191, 191, 127, 73], false⟩
def cut_c1_3 : Boundary := ⟨55, 104, 850471847119895, 1684392671969280, [103, 73, 11], false⟩
def cut_c1_4 : Boundary := ⟨56, 48, 5316155980135, 10505567600640, [47, 37, 13, 11], false⟩
def cut_c1_5 : Boundary := ⟨57, 38, 113109701705, 218865991680, [37, 13, 11], false⟩
def cut_c1_6 : Boundary := ⟨49, 190754, 121815895020365250815661515882730277465, 242631306380103460744071445762371747840, [190753, 131071, 8191, 1663, 607, 43], false⟩
def cut_c1_7 : Boundary := ⟨50, 131072, 638605395565811551145520730382905, 1271959205993601501116995951656960, [131071, 8191, 1663, 751, 607, 127, 43], false⟩
def cut_c1_8 : Boundary := ⟨52, 3302, 1180707494377062681864835, 2350699202524081784094720, [3301, 751, 607, 43], false⟩
def cut_c1_9 : Boundary := ⟨53, 752, 357681761398686059335, 711901636136911503360, [751, 607, 127, 43, 13], false⟩
def cut_c1_10 : Boundary := ⟨53, 8192, 3163933072800713628415, 6301086821977769902080, [8191, 607, 103, 47, 43], false⟩
def cut_c1_11 : Boundary := ⟨55, 104, 636358238811295, 1265091508961280, [103, 47, 43, 19], false⟩
def cut_c1_12 : Boundary := ⟨57, 44, 131451815495, 253423779840, [43, 13, 19], false⟩
def cut_c1_13 : Boundary := ⟨52, 131072, 316265528975056517567766055, 629935248087767867814051840, [131071, 1213, 367, 127, 13, 11], false⟩
def cut_c1_14 : Boundary := ⟨54, 608, 1989227457874942285, 3958834050084372480, [607, 367, 127, 13, 11], false⟩
def cut_c1_15 : Boundary := ⟨57, 24, 70311436195, 138231152640, [23, 13, 11, 19], false⟩
def cut_c1_16 : Boundary := ⟨59, 12, 235155305, 411402240, [11, 19, 7], false⟩
def cut_c1_17 : Boundary := ⟨60, 5, 21377755, 34283520, [19, 7], false⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c1_0 : cut_c1_17.valid 17 false skip_c1 := by
  have closed_c1_0 : cut_c1_0.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_1 : cut_c1_1.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_2 : cut_c1_2.valid 17 false skip_c1 := closeCuts (addCut closed_c1_1 emptyCuts) (by decide +kernel)
  have closed_c1_3 : cut_c1_3.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_4 : cut_c1_4.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_5 : cut_c1_5.valid 17 false skip_c1 := closeCuts (addCut closed_c1_0 (addCut closed_c1_2 (addCut closed_c1_3 (addCut closed_c1_4 emptyCuts)))) (by decide +kernel)
  have closed_c1_6 : cut_c1_6.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_7 : cut_c1_7.valid 17 false skip_c1 := closeCuts (addCut closed_c1_6 emptyCuts) (by decide +kernel)
  have closed_c1_8 : cut_c1_8.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_9 : cut_c1_9.valid 17 false skip_c1 := closeCuts (addCut closed_c1_7 (addCut closed_c1_8 emptyCuts)) (by decide +kernel)
  have closed_c1_10 : cut_c1_10.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_11 : cut_c1_11.valid 17 false skip_c1 := closeCuts (addCut closed_c1_10 emptyCuts) (by decide +kernel)
  have closed_c1_12 : cut_c1_12.valid 17 false skip_c1 := closeCuts (addCut closed_c1_9 (addCut closed_c1_11 emptyCuts)) (by decide +kernel)
  have closed_c1_13 : cut_c1_13.valid 17 false skip_c1 := closeCuts emptyCuts (by decide +kernel)
  have closed_c1_14 : cut_c1_14.valid 17 false skip_c1 := closeCuts (addCut closed_c1_13 emptyCuts) (by decide +kernel)
  have closed_c1_15 : cut_c1_15.valid 17 false skip_c1 := closeCuts (addCut closed_c1_14 emptyCuts) (by decide +kernel)
  have closed_c1_16 : cut_c1_16.valid 17 false skip_c1 := closeCuts (addCut closed_c1_5 (addCut closed_c1_12 (addCut closed_c1_15 emptyCuts))) (by decide +kernel)
  have closed_c1_17 : cut_c1_17.valid 17 false skip_c1 := closeCuts (addCut closed_c1_16 emptyCuts) (by decide +kernel)
  exact closed_c1_17

theorem closed_c1_17 : cut_c1_17.valid 17 false skip_c1 := group_c1_0

theorem closed_c1 : cut_c1_17.valid 17 false skip_c1 := closed_c1_17

def cut_c2a_0 : Boundary := ⟨54, 128, 3300001811721975124765, 6526711675629317652480, [127, 103, 73, 47], false⟩
def cut_c2a_1 : Boundary := ⟨44, 131072, 2135482945316014162030092777510699267980653571763018557530895, 4253433842386971232709359047458648655016358774401841988894720, [131071, 16381, 12241, 9397, 1663, 733], false⟩
def cut_c2a_2 : Boundary := ⟨42, 262112, 96542884437721906617408181428117498995389746101060536149741638957493755, 192293669973298318972456123926485232660600237801880543648029120103710720, [262111, 150343, 131071, 12241, 1663, 733], false⟩
def cut_c2a_3 : Boundary := ⟨40, 783422, 59260469582658102107456077850598072433979609942736360103997828905422569906794246385, 118034955589172340277876942881547476370577160897756888109351215260518269612636241920, [783421, 524287, 150343, 131071, 8191, 1663, 733], false⟩
def cut_c2a_4 : Boundary := ⟨42, 391712, 144278224897026396309241413581991345838149153736365599596168978553661755, 287372337216841011175904701865963341838408925763987270760044495078686720, [391711, 150343, 131071, 8191, 1663, 733], false⟩
def cut_c2a_5 : Boundary := ⟨44, 131072, 2449919479355585992737411242766532650214298429530700674664435, 4879687195325402108871913926134650398142928018929814329098240, [131071, 18793, 12241, 8191, 1663, 733], false⟩
def cut_c2a_6 : Boundary := ⟨45, 18794, 18691544882968665782189891301405594297856111798419945485, 37229058802226273413634597214772418198722290183485521920, [18793, 12241, 8191, 1663, 733], false⟩
def cut_c2a_7 : Boundary := ⟨52, 1532, 33878804373923814177391764245, 67380346697799471133769072640, [1531, 733, 127, 37, 13], false⟩
def cut_c2a_8 : Boundary := ⟨54, 368, 15055095095019798573755, 29960456091038530928640, [367, 191, 127, 37, 13], false⟩
def cut_c2a_9 : Boundary := ⟨53, 1532, 37485007686179682893849585, 74586555438640422746849280, [1531, 367, 103, 37], false⟩
def cut_c2a_10 : Boundary := ⟨52, 11744, 40716609857020014171386115989005, 81097554406046355286808403640320, [11743, 9343, 8191, 13], false⟩
def cut_c2a_11 : Boundary := ⟨54, 8192, 371113028255819904299245, 739024583578950429573120, [8191, 367, 73, 13], false⟩
def cut_c2a_12 : Boundary := ⟨51, 76334, 6641819551398419350659231182401138385, 13229015233052852432551565734560399360, [76333, 8191, 6143, 73], false⟩
def cut_c2a_13 : Boundary := ⟨52, 24572, 56015671708712651585421248461985, 111570813343960903406412009308160, [24571, 8191, 367, 73, 13], false⟩
def cut_c2a_14 : Boundary := ⟨54, 6144, 278323444338359378843885, 554268437684212822179840, [6143, 367, 73, 13], false⟩
def cut_c2a_15 : Boundary := ⟨53, 8192, 1852419275799797462307464915, 3689210721226120544429015040, [8191, 4783, 383, 73], false⟩
def cut_c2a_16 : Boundary := ⟨57, 38, 1691143071262645, 3312755650068480, [37, 23, 13], false⟩
def cut_c2a_17 : Boundary := ⟨49, 8192, 1124641459797253898571773605928384525165, 2240052192114032508985346987795341639680, [8191, 6007, 1471, 1213, 127, 103], false⟩
def cut_c2a_18 : Boundary := ⟨52, 8192, 51275406423793280939215510505, 102101399419879660472846254080, [8191, 607, 367, 127, 103, 47], false⟩
def cut_c2a_19 : Boundary := ⟨55, 128, 28100718870642513095, 55704509322583080960, [127, 103, 47, 23, 19], false⟩
def cut_c2a_20 : Boundary := ⟨54, 368, 12261870375231465733745, 24342870573968806379520, [367, 151, 103, 47], false⟩
def cut_c2a_21 : Boundary := ⟨58, 24, 45706569493585, 87177780264960, [23, 13, 19], false⟩
def cut_c2a_22 : Boundary := ⟨59, 14, 1987242151895, 3632407511040, [13, 19], false⟩
def cut_c2a_23 : Boundary := ⟨60, 5, 152864780915, 259457679360, [19, 7], false⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c2a_0 : cut_c2a_23.valid 257 false skip_c2 := by
  have closed_c2a_0 : cut_c2a_0.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_1 : cut_c2a_1.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_2 : cut_c2a_2.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_3 : cut_c2a_3.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_4 : cut_c2a_4.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_3 emptyCuts) (by decide +kernel)
  have closed_c2a_5 : cut_c2a_5.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_2 (addCut closed_c2a_4 emptyCuts)) (by decide +kernel)
  have closed_c2a_6 : cut_c2a_6.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_5 emptyCuts) (by decide +kernel)
  have closed_c2a_7 : cut_c2a_7.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_1 (addCut closed_c2a_6 emptyCuts)) (by decide +kernel)
  have closed_c2a_8 : cut_c2a_8.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_9 : cut_c2a_9.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_10 : cut_c2a_10.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_11 : cut_c2a_11.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_10 emptyCuts) (by decide +kernel)
  have closed_c2a_12 : cut_c2a_12.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_13 : cut_c2a_13.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_14 : cut_c2a_14.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_12 (addCut closed_c2a_13 emptyCuts)) (by decide +kernel)
  have closed_c2a_15 : cut_c2a_15.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_16 : cut_c2a_16.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_7 (addCut closed_c2a_8 (addCut closed_c2a_9 (addCut closed_c2a_11 (addCut closed_c2a_14 (addCut closed_c2a_15 emptyCuts)))))) (by decide +kernel)
  have closed_c2a_17 : cut_c2a_17.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_18 : cut_c2a_18.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_19 : cut_c2a_19.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_17 (addCut closed_c2a_18 emptyCuts)) (by decide +kernel)
  have closed_c2a_20 : cut_c2a_20.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2a_21 : cut_c2a_21.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_16 (addCut closed_c2a_19 (addCut closed_c2a_20 emptyCuts))) (by decide +kernel)
  have closed_c2a_22 : cut_c2a_22.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_0 (addCut closed_c2a_21 emptyCuts)) (by decide +kernel)
  have closed_c2a_23 : cut_c2a_23.valid 257 false skip_c2 := closeCuts (addCut closed_c2a_22 emptyCuts) (by decide +kernel)
  exact closed_c2a_23

theorem closed_c2a_23 : cut_c2a_23.valid 257 false skip_c2 := group_c2a_0

theorem closed_c2a : cut_c2a_23.valid 257 false skip_c2 := closed_c2a_23

def cut_c2b_0 : Boundary := ⟨50, 8192, 2935176977352098197093190879245, 5846276189880419200145597399040, [8191, 2143, 127, 103, 73, 23], false⟩
def cut_c2b_1 : Boundary := ⟨51, 2144, 358341713753155682711902195, 713656761460012109392773120, [2143, 127, 103, 73, 23], false⟩
def cut_c2b_2 : Boundary := ⟨56, 38, 2613584746496815, 4969133475102720, [37, 23, 17, 13], false⟩
def cut_c2b_3 : Boundary := ⟨59, 14, 180658377445, 302700625920, [13, 19], false⟩
def cut_c2b_4 : Boundary := ⟨60, 5, 13896798265, 21621473280, [19, 7], false⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c2b_0 : cut_c2b_4.valid 257 false skip_c2 := by
  have closed_c2b_0 : cut_c2b_0.valid 257 false skip_c2 := closeCuts emptyCuts (by decide +kernel)
  have closed_c2b_1 : cut_c2b_1.valid 257 false skip_c2 := closeCuts (addCut closed_c2b_0 emptyCuts) (by decide +kernel)
  have closed_c2b_2 : cut_c2b_2.valid 257 false skip_c2 := closeCuts (addCut closed_c2b_1 emptyCuts) (by decide +kernel)
  have closed_c2b_3 : cut_c2b_3.valid 257 false skip_c2 := closeCuts (addCut closed_c2b_2 emptyCuts) (by decide +kernel)
  have closed_c2b_4 : cut_c2b_4.valid 257 false skip_c2 := closeCuts (addCut closed_c2b_3 emptyCuts) (by decide +kernel)
  exact closed_c2b_4

theorem closed_c2b_4 : cut_c2b_4.valid 257 false skip_c2 := group_c2b_0

theorem closed_c2b : cut_c2b_4.valid 257 false skip_c2 := closed_c2b_4

def cut_c3_0 : Boundary := ⟨59, 14, 16347695, 26664960, [13, 19], false⟩
def cut_c3_1 : Boundary := ⟨56, 44, 286101010195, 535005757440, [43, 37, 13], false⟩
def cut_c3_2 : Boundary := ⟨49, 16382, 55878639743799384228258312105335, 111292240249054435129338007388160, [16381, 13183, 367, 127, 43, 37], false⟩
def cut_c3_3 : Boundary := ⟨45, 524288, 302670438599201920786652358591612072316169025107106365, 602858508650279874513486902159894536338241431231528960, [524287, 524221, 131071, 13183, 9397, 367, 43], false⟩
def cut_c3_4 : Boundary := ⟨47, 262112, 1101251472882026607830106025902592013210495, 2193462602205733493345917009257148301967360, [262111, 131071, 13183, 9397, 367, 43], false⟩
def cut_c3_5 : Boundary := ⟨48, 131072, 4201469884446004203677472620006760545, 8368417326203048671353913629506273280, [131071, 13183, 9397, 8191, 367, 43], false⟩
def cut_c3_6 : Boundary := ⟨48, 131072, 3742536664875174646422252975554834945, 7454391161933298209676908500069908480, [131071, 11743, 9397, 8191, 103, 43], false⟩
def cut_c3_7 : Boundary := ⟨48, 262112, 7484188171045440270909531091360051745, 14906962404149327547720595098650542080, [262111, 11743, 9397, 103, 43], false⟩
def cut_c3_8 : Boundary := ⟨49, 11744, 28553506609968449515318056439295, 56872491164652238538184421539840, [11743, 9397, 8191, 103, 43], false⟩
def cut_c3_9 : Boundary := ⟨49, 16382, 39830962426798362557304358556765, 79332863612000423342348194283520, [16381, 9397, 367, 103, 43], false⟩
def cut_c3_10 : Boundary := ⟨47, 150344, 900463946099729394569332642569911901448385, 1793500321633622086065590129603166464901120, [150343, 131071, 8191, 367, 103, 43], false⟩
def cut_c3_11 : Boundary := ⟨45, 2113472, 219161883142826072264546909048252820469427799952894345, 436527340848432391480158279594637441222482491835678720, [2113471, 524287, 131071, 18793, 8191, 367, 103], false⟩
def cut_c3_12 : Boundary := ⟨46, 524288, 118944764176903612324358167359291700053320783935, 236914218486514943080920193760059877347578347520, [524287, 150343, 33023, 8191, 367, 103], false⟩
def cut_c3_13 : Boundary := ⟨48, 33024, 1509013163581802735256351469411428535, 3005627166525409658205478024548188160, [33023, 18793, 8191, 367, 103], false⟩
def cut_c3_14 : Boundary := ⟨47, 131072, 395581718124879956653257637826935549742665, 787907127941636989440616831267160237015040, [131071, 66047, 18793, 8191, 367, 103], false⟩
def cut_c3_15 : Boundary := ⟨48, 39552, 1807315496254849044063954121875402295, 3599762769210665055757723680563527680, [39551, 18793, 8191, 367, 43], false⟩
def cut_c3_16 : Boundary := ⟨47, 131072, 318318493999469999489010608772361252777165, 634019017015536014940496356410293003223040, [131071, 53147, 18793, 8191, 367], false⟩
def cut_c3_17 : Boundary := ⟨49, 18794, 45695823019768123285478347497545, 91013419528991329281900376227840, [18793, 8191, 367, 103, 43], false⟩
def cut_c3_18 : Boundary := ⟨50, 9398, 2431534242524776421299332065, 4842684874374339112583823360, [9397, 8191, 367, 103, 43], false⟩
def cut_c3_19 : Boundary := ⟨43, 2096894, 238542342230827950033093838565946110926770593607687763527884963405, 475129218990631950061203562360733567500644698575065789579468472320, [2096893, 1048573, 131071, 37591, 13183, 11743, 43], false⟩
def cut_c3_20 : Boundary := ⟨45, 1048448, 108490207188341005503467558969312893286886783713156645, 216090750120029662128987800709342269031251870188830720, [1048447, 524287, 131071, 37591, 13183, 11743, 43], false⟩
def cut_c3_21 : Boundary := ⟨46, 524288, 103477054336882079402647495743049379975226963035, 206105357747861278889356268226313817214827888640, [524287, 131071, 37591, 13183, 11743, 8191, 43], false⟩
def cut_c3_22 : Boundary := ⟨47, 131072, 197367194564965523468343666242057079376805, 393114772315714414385521446659686693601280, [131071, 37591, 13183, 11743, 8191, 43], false⟩
def cut_c3_23 : Boundary := ⟨48, 33024, 1322820755802890947355915933581926115, 2634775892972114633751252480326369280, [33023, 13183, 11743, 8191, 127, 37], false⟩
def cut_c3_24 : Boundary := ⟨49, 13184, 40057558544132602954180902207005, 79783669239707928589851395358720, [13183, 11743, 8191, 127, 43, 37], false⟩
def cut_c3_25 : Boundary := ⟨43, 566912, 3088963134301494191389768006702282436487150126318662150539311085, 6152602131574577738856540720770291001908505942230765685933342720, [566911, 563663, 524287, 131071, 75181, 16381], false⟩
def cut_c3_26 : Boundary := ⟨45, 524288, 9666701620453511107421330516888621666977561634094845, 19254084941411073624020546724402887105472990585815040, [524287, 131071, 75181, 16381, 11743, 103, 43], false⟩
def cut_c3_27 : Boundary := ⟨45, 210944, 3889325960634776360147739164282228093195611914430205, 7746760738145861653414516846146474108842648556011520, [210943, 131071, 75181, 16381, 11743, 43], false⟩
def cut_c3_28 : Boundary := ⟨45, 393144, 7248694083908154726905195328896469658832966511687205, 14437919559871893174823634760701463028324267217387520, [393143, 131071, 75181, 11743, 103, 43], false⟩
def cut_c3_29 : Boundary := ⟨48, 37592, 1871089291893453464962050577574103185, 3726740601037331886930148774662635520, [37591, 16381, 11743, 103, 43], false⟩
def cut_c3_30 : Boundary := ⟨49, 16382, 49774927293592973450082481912535, 99136534396609169156473419202560, [16381, 11743, 127, 103, 43, 37], false⟩
def cut_c3_31 : Boundary := ⟨49, 14208, 43169061233140551480698481199645, 85980459083568738577412668784640, [14207, 11743, 8191, 127, 103, 43], false⟩
def cut_c3_32 : Boundary := ⟨50, 11744, 3038576844734324732927323235, 6051552581895322253477806080, [11743, 8191, 127, 103, 43, 37], false⟩
def cut_c3_33 : Boundary := ⟨44, 1048574, 5939347059621427024399659618116400854464567160461778304715, 11830002742468614652205052412899628984971305855941418680320, [1048573, 131071, 52321, 16381, 14207, 367, 43], false⟩
def cut_c3_34 : Boundary := ⟨45, 524288, 5664218952444347722475840612066494993161722798948455, 11281991297198494958109825737525085482733031579975680, [524287, 131071, 52321, 16381, 14207, 367, 43], false⟩
def cut_c3_35 : Boundary := ⟨50, 14208, 3676152706560551092625264515, 7321224377006874878866882560, [14207, 8191, 367, 127, 103, 43], false⟩
def cut_c3_36 : Boundary := ⟨46, 524288, 541122643620354738406257284140414038710796274915, 1077809524566545053447148665487382300578839265280, [524287, 262111, 131071, 11743, 9887, 127, 43, 37], false⟩
def cut_c3_37 : Boundary := ⟨48, 131072, 3937688624627099258186316395584830595, 7843053820940248212096751569343610880, [131071, 11743, 9887, 8191, 127, 43, 37], false⟩
def cut_c3_38 : Boundary := ⟨49, 16382, 41907920135549155113766967441815, 83469180186790826347003505541120, [16381, 9887, 367, 127, 43, 37], false⟩
def cut_c3_39 : Boundary := ⟨47, 524288, 2064472554622402597388092340942528646461365, 4112019001673120854623781686788023061053440, [524287, 131071, 13183, 8807, 8191, 127, 43, 37], false⟩
def cut_c3_40 : Boundary := ⟨48, 131072, 3937676415059695543448707179355064395, 7843053820940248212096751569343610880, [131071, 13183, 8807, 8191, 127, 43, 37], false⟩
def cut_c3_41 : Boundary := ⟨45, 210944, 6272757913594552399655639293562222560703343167432515, 12494027924707106015435535929192772093134636643778560, [210943, 131071, 75181, 35227, 8191, 43], false⟩
def cut_c3_42 : Boundary := ⟨44, 524222, 4085950215169939526557917327037657159576059919562429575255, 8138370223991947461490791383877145936248389562214498959360, [524221, 131071, 75181, 35227, 103, 43], false⟩
def cut_c3_43 : Boundary := ⟨47, 75182, 226875080221598963925028531303804925906755, 451882339967219647831547026249128786001920, [75181, 35227, 8191, 103, 43], false⟩
def cut_c3_44 : Boundary := ⟨50, 8808, 2278867944441386180949581515, 4538664436421491690108354560, [8807, 8191, 127, 103, 43, 37], false⟩
def cut_c3_45 : Boundary := ⟨51, 8192, 258756437429474983643645, 515288877886182071992320, [8191, 367, 127, 103, 43, 37], false⟩
def cut_c3_46 : Boundary := ⟨48, 524288, 97851250033468921302744698481224004995, 194898742837429561771759358804314030080, [524287, 131071, 8191, 5503, 367, 127, 103, 37], false⟩
def cut_c3_47 : Boundary := ⟨45, 1048574, 22692202390838987923124154124421911211122579626348057335, 45198309874283550462885309486396180287688614305899479040, [1048573, 1048447, 210943, 131071, 5503, 367, 127, 37], false⟩
def cut_c3_48 : Boundary := ⟨45, 1048448, 17019178844419888850247385401133967835977410650597077245, 33898797062536894065299940404783564017425124336305438720, [1048447, 786431, 524287, 210943, 131071, 5503, 367, 127, 37], false⟩
def cut_c3_49 : Boundary := ⟨47, 524288, 20641036235810034666364874931724835285660285, 41112720409098741478382006183617218761195520, [524287, 210943, 131071, 8191, 5503, 367, 127, 37], false⟩
def cut_c3_50 : Boundary := ⟨43, 16777184, 567821868435622419814116482696453823438987132958626273142218646729685, 1130989417577116494577564263175037073367212647015946877827035179253760, [16777183, 4194271, 1048447, 372871, 210943, 5503, 37], false⟩
def cut_c3_51 : Boundary := ⟨46, 524288, 7696443822282723436082137280667171057799436128235, 15329782284381465932527255409697719593924495933440, [524287, 372871, 210943, 131071, 8191, 5503, 37], false⟩
def cut_c3_52 : Boundary := ⟨44, 2096894, 18479253090825191225056908078567358730205116444171670675350435, 36807033794554738894269265320489923054801429072693207268065280, [2096893, 524287, 407221, 210943, 131071, 367, 127], false⟩
def cut_c3_53 : Boundary := ⟨46, 524288, 8405463416982798126871770734571919149861866917985, 16742004230434007702309677322104971058371562045440, [524287, 407221, 210943, 131071, 8191, 367, 127], false⟩
def cut_c3_54 : Boundary := ⟨45, 16777184, 90768630993396217054130800460551621882346322012992374205, 180793239497134201851541237945584721150754457223597916160, [16777183, 262111, 210943, 131071, 5503, 367, 127, 37], false⟩
def cut_c3_55 : Boundary := ⟨46, 524288, 5410242648804403996435563733229328301559702961635, 10776137371869689326381664404800276443934480138240, [524287, 262111, 210943, 131071, 5503, 367, 127, 37], false⟩
def cut_c3_56 : Boundary := ⟨47, 262112, 10319238601766597295823783029579845202264605, 20553850883235338833583191690064003837460480, [262111, 210943, 131071, 5503, 367, 127, 37], false⟩
def cut_c3_57 : Boundary := ⟨48, 210944, 39369727336001149497059577925305863555, 78416291063497050244106304518923223040, [210943, 131071, 8191, 5503, 367, 127, 37], false⟩
def cut_c3_58 : Boundary := ⟨47, 524288, 36485893451229590155075718467392475966490645, 72672284039278035556959455636082181023989760, [524287, 372871, 131071, 8191, 5503, 103, 37], false⟩
def cut_c3_59 : Boundary := ⟨44, 786432, 8713723937919290782485401227721092260911087769237751180339195, 17356007228290435301619278306473706796838518918278335357255680, [786431, 745741, 524287, 407221, 131071, 8191, 103], false⟩
def cut_c3_60 : Boundary := ⟨45, 745742, 11080087048856531319957378622817630867693526538549155845, 22069304438642419562809344363497043351285958504077066240, [745741, 524287, 407221, 131071, 8191, 103], false⟩
def cut_c3_61 : Boundary := ⟨47, 524288, 25647888997522572431583715663612105173244445, 51085299282604337295119389054916359052328960, [524287, 262111, 131071, 5503, 367, 127, 103, 37], false⟩
def cut_c3_62 : Boundary := ⟨45, 745742, 7131785189032084005504010029456614576266985088061906895, 14205100719070781727036070914157233712550562482922455040, [745741, 524287, 262111, 131071, 5503, 103, 37], false⟩
def cut_c3_63 : Boundary := ⟨44, 4534472, 22732713374665330824297922222136599895672486675627778930685145, 45279089139831694744591951936716179127160817737111322052526080, [4534471, 524287, 524221, 372871, 131071, 37], false⟩
def cut_c3_64 : Boundary := ⟨44, 4194272, 21027184970125717372932558293252531327473951506465031965886145, 41882013113037231673233217766812639279729824626079812372398080, [4194271, 524287, 524221, 372871, 5503, 103, 37], false⟩
def cut_c3_65 : Boundary := ⟨47, 372872, 18240685003433690145162957775429696460245685, 36331706455427636062442315741891427292938240, [372871, 262111, 131071, 5503, 103, 37], false⟩
def cut_c3_66 : Boundary := ⟨46, 524288, 10444359005460139468161952276251785080753776137345, 20803057744460703441993107849721149566007503749120, [524287, 407221, 262111, 131071, 367, 127, 103], false⟩
def cut_c3_67 : Boundary := ⟨47, 407222, 19921071866096507195795341628252817790167935, 39678683747216612705217567157213496334090240, [407221, 262111, 131071, 367, 127, 103], false⟩
def cut_c3_68 : Boundary := ⟨41, 9677048, 644846203189322576881980143236845230403040862771652936586336148226901355685197645, 1284406741239126119913645599103517299102017106994839288477319317424908482925035520, [9677047, 2795521, 1048573, 524221, 131071, 37], false⟩
def cut_c3_69 : Boundary := ⟨45, 1048574, 14098233872878865474598437467857429144546689654621503685, 28080851314705172214846905706701279039428356303885434880, [1048573, 524221, 131071, 5503, 367, 127, 103, 37], false⟩
def cut_c3_70 : Boundary := ⟨45, 786432, 10573692211111671818799381422451832976411749770186380695, 21060678656085519949251537563140512999116629922902179840, [786431, 524287, 524221, 131071, 5503, 367, 127, 103, 37], false⟩
def cut_c3_71 : Boundary := ⟨46, 524288, 13445162018170280442657247008894401386023376202345, 26780037760525410905522076369146363575129992069120, [524287, 524221, 131071, 5503, 367, 127, 103, 37], false⟩
def cut_c3_72 : Boundary := ⟨48, 262112, 48919559320606027674887448408242251235, 97437475743492769804228571042854993920, [262111, 131071, 5503, 367, 127, 103, 37], false⟩
def cut_c3_73 : Boundary := ⟨47, 524288, 19087941195278815947447711077430847878379645, 38019287562783059473940641640675146475765760, [524287, 195071, 131071, 8191, 5503, 367, 103, 37], false⟩
def cut_c3_74 : Boundary := ⟨47, 407222, 14825869230941516209510448194714855229829535, 29530125274451528635210143986127881046589440, [407221, 195071, 131071, 8191, 367, 103], false⟩
def cut_c3_75 : Boundary := ⟨48, 162948, 30411907293531329824158028681657199095, 60574265189883179152650154110804295680, [162947, 131071, 8191, 5503, 127, 103], false⟩
def cut_c3_76 : Boundary := ⟨47, 524288, 12923312443170273905374795073113735563694645, 25740666764024997082319802036003362580725760, [524287, 132071, 131071, 8191, 367, 127, 103, 37], false⟩
def cut_c3_77 : Boundary := ⟨39, 33554168, 235950565546515031372578020336567032165202988060088680261685334244897277139493463575747300378745, 469967107366854274191451236129811267889544015338223441690636456330909479506765684398297962250240, [33554167, 5591041, 3145327, 1209631, 1048573, 37], false⟩
def cut_c3_78 : Boundary := ⟨47, 524288, 19235892285329420956457461061534458573932085, 38313974461953252971339541791187269289246720, [524287, 196583, 131071, 5503, 367, 127, 103, 37], false⟩
def cut_c3_79 : Boundary := ⟨46, 524288, 7833259292324132131309563750939123754935197585785, 15602293308345527581494830887290862174505627811840, [524287, 407221, 196583, 131071, 367, 127, 103], false⟩
def cut_c3_80 : Boundary := ⟨49, 131072, 186636803951783891843102534453885, 371739850687846301597136228188160, [131071, 8191, 5503, 367, 127, 103, 37], false⟩
def cut_c3_81 : Boundary := ⟨48, 262112, 78730143218306088271423755289727286755, 156813437524683676403680356522094755840, [262111, 210943, 5503, 367, 127, 37], false⟩
def cut_c3_82 : Boundary := ⟨49, 210944, 300369474071313635335501964014205, 598268822200752641632891117240320, [210943, 8191, 5503, 367, 127, 37], false⟩
def cut_c3_83 : Boundary := ⟨47, 524288, 11933057792831568421791018724483748633145245, 23768291486510209917189597324903704596316160, [524287, 131071, 121951, 8191, 5503, 367, 127], false⟩
def cut_c3_84 : Boundary := ⟨46, 1397762, 33355085234281872590690221940313641216698137494045, 66436718348459585382009727485889247429918006968320, [1397761, 1048447, 131071, 121951, 367], false⟩
def cut_c3_85 : Boundary := ⟨49, 121952, 173650501474193356227984811126685, 345874162834810120944015177154560, [121951, 8191, 5503, 367, 127], false⟩
def cut_c3_86 : Boundary := ⟨48, 131072, 20274542650086235954808071420259981435, 40382843459922119435100102740536197120, [131071, 108631, 8191, 5503, 127, 103], false⟩
def cut_c3_87 : Boundary := ⟨48, 210944, 32629436337840871520130913852827103355, 64991138693312160965864227848050442240, [210943, 108631, 8191, 5503, 127], false⟩
def cut_c3_88 : Boundary := ⟨49, 108632, 154683664960870337105904978372485, 308096645049454646569062063144960, [108631, 8191, 5503, 127, 103], false⟩
def cut_c3_89 : Boundary := ⟨49, 262112, 373229465866637377260320348576285, 743388944576208265718296593039360, [262111, 5503, 367, 127, 103, 37], false⟩
def cut_c3_90 : Boundary := ⟨49, 79104, 112637662816320629250291367143805, 224350808325282240612334168965120, [79103, 8191, 5503, 367, 127, 37], false⟩
def cut_c3_91 : Boundary := ⟨50, 8192, 1423936675174400834990978435, 2836149983885546124245729280, [8191, 5503, 367, 127, 103, 37], false⟩
def cut_c3_92 : Boundary := ⟨50, 7622, 1324846954157503206380935985, 2638810446432572333862420480, [7621, 5503, 367, 127], false⟩
def cut_c3_93 : Boundary := ⟨46, 210944, 159513160153281482007738944776403221067642568065, 317717914231580441850071939079762073732062904320, [210943, 131071, 75181, 11743, 5503], false⟩
def cut_c3_94 : Boundary := ⟨48, 75182, 5769322123486568419477493018316191105, 11491179257616127356527786921809674240, [75181, 11743, 5503, 103], false⟩
def cut_c3_95 : Boundary := ⟨50, 11744, 2041422094563910268013558755, 4065886890960919639055400960, [11743, 5503, 127, 103, 37], false⟩
def cut_c3_96 : Boundary := ⟨51, 5504, 173841615819118646684285, 346209714829778579619840, [5503, 367, 127, 103, 37], false⟩
def cut_c3_97 : Boundary := ⟨51, 3182, 100488856972672435962695, 200152491385965741342720, [3181, 367, 127, 103], false⟩
def cut_c3_98 : Boundary := ⟨48, 524288, 15757440543113609444820613310505107015, 31385683288874721419482369965781155840, [524287, 15241, 8191, 367, 127, 43], false⟩
def cut_c3_99 : Boundary := ⟨48, 131072, 4233993119617649335984022352046475795, 8433280797112348876360716847845212160, [131071, 16381, 7621, 367, 127, 43], false⟩
def cut_c3_100 : Boundary := ⟨47, 524288, 4130216177628718908229333024461206876105165, 8226564218213530980703362956470830319534080, [524287, 243871, 16381, 367, 127, 43], false⟩
def cut_c3_101 : Boundary := ⟨49, 16382, 32303050404877122597554167985645, 64340826393984595309148535521280, [16381, 7621, 367, 127, 43], false⟩
def cut_c3_102 : Boundary := ⟨50, 8192, 1971982809650028850348218545, 3927531827248479752725463040, [8191, 7621, 367, 127, 43], false⟩
def cut_c3_103 : Boundary := ⟨46, 1572608, 6457307438455406239983210410093749493079085883515, 12861680951713524645047728192224289812276502855680, [1572607, 524287, 131071, 37591, 8191, 367, 103, 43], false⟩
def cut_c3_104 : Boundary := ⟨46, 1048448, 4305045451232415540622467663460458572784102040315, 8574802920029747710205595118224740180071368622080, [1048447, 524287, 131071, 37591, 6143, 367, 103, 43], false⟩
def cut_c3_105 : Boundary := ⟨46, 1048574, 4305562821902421067232890918928399267716865257585, 8575833419556594771968778323290605456425264087040, [1048573, 131071, 37591, 8191, 6143, 367, 103, 43], false⟩
def cut_c3_106 : Boundary := ⟨47, 524288, 4106116428615290558914725936037261371136645, 8178567673389379072882579887819653602344960, [524287, 131071, 37591, 8191, 6143, 367, 103, 43], false⟩
def cut_c3_107 : Boundary := ⟨48, 131072, 7831810494281358414217262560462611835, 15599379870203741212620887542380625920, [131071, 37591, 8191, 6143, 367, 103, 43], false⟩
def cut_c3_108 : Boundary := ⟨48, 210944, 12604356425869891798874137042455346555, 25105251978609146014061740888518819840, [210943, 37591, 8191, 6143, 367, 43], false⟩
def cut_c3_109 : Boundary := ⟨49, 37592, 59752428029704194018640756234885, 119013823472623758030860042895360, [37591, 8191, 6143, 367, 103, 43], false⟩
def cut_c3_110 : Boundary := ⟨50, 8192, 1589540795129264824522911235, 3165934865732702650320814080, [8191, 6143, 367, 127, 103, 43, 37], false⟩
def cut_c3_111 : Boundary := ⟨49, 24572, 62859632335623041316346645601905, 125198675103761700952177398251520, [24571, 13183, 367, 127, 43, 37], false⟩
def cut_c3_112 : Boundary := ⟨47, 524288, 3079090922827846493880784395921874592629915, 6132927394730341265224327179062027841699840, [524287, 131071, 24571, 9397, 367, 103, 43], false⟩
def cut_c3_113 : Boundary := ⟨43, 1572512, 217936627044141497341080109144944061837530872996831062901511027985, 434086672475837486577156668762818704884979344215218605346112143360, [1572511, 1048573, 699007, 131071, 11743, 103, 37], false⟩
def cut_c3_114 : Boundary := ⟨45, 1572512, 119631640556218297016160371154072325617258073398167515, 238282682410551026145527002958968534117335830668247040, [1572511, 210943, 131071, 11743, 127, 43, 37], false⟩
def cut_c3_115 : Boundary := ⟨47, 131072, 360651089203268563294701936295364770426555, 718342125117139076982860488048501252423680, [131071, 49141, 11743, 127, 103, 43, 37], false⟩
def cut_c3_116 : Boundary := ⟨50, 11744, 2278839892223532759659693155, 4538664436421491690108354560, [11743, 6143, 127, 103, 43, 37], false⟩
def cut_c3_117 : Boundary := ⟨51, 6144, 194059430488251107865085, 386466658414636553994240, [6143, 367, 127, 103, 43, 37], false⟩
def cut_c3_118 : Boundary := ⟨48, 113648, 5464435379485197445641174172772107645, 10883948047122849373649935640328929280, [113647, 26161, 8191, 367, 43], false⟩
def cut_c3_119 : Boundary := ⟨47, 210944, 1443747446066916747290186539142276632717105, 2875627516840286968144719348407822954004480, [210943, 131071, 28411, 8191, 367, 127, 43], false⟩
def cut_c3_120 : Boundary := ⟨48, 131072, 6844253879327196196556351901424918735, 13632184451040498749169065479026769920, [131071, 28411, 8191, 367, 127, 103, 43], false⟩
def cut_c3_121 : Boundary := ⟨48, 56822, 2967073949823001389205304540217632485, 5909789923683343657877232655710289920, [56821, 8191, 367, 127, 103, 43], false⟩
def cut_c3_122 : Boundary := ⟨49, 28412, 52217911508474004139408045268785, 104005313499759664529182933647360, [28411, 8191, 367, 127, 103, 43], false⟩
def cut_c3_123 : Boundary := ⟨51, 7104, 224386152491949799636285, 446852073791923515555840, [7103, 367, 127, 103, 43], false⟩
def cut_c3_124 : Boundary := ⟨51, 8808, 278216084048514977530165, 554036186086607872327680, [8807, 127, 103, 43, 37], false⟩
def cut_c3_125 : Boundary := ⟨52, 368, 31590335420519470595, 62901474351340584960, [367, 127, 103, 43, 37], false⟩
def cut_c3_126 : Boundary := ⟨46, 131072, 5711263995806900375630510302780659913651195, 11375518075344497216448964144765986542714880, [131071, 8191, 6091, 5503, 1471, 823, 37], false⟩
def cut_c3_127 : Boundary := ⟨47, 25448, 105229563535002264618734371602924374155, 209592998131719654494714789059708846080, [25447, 8191, 1523, 1471, 823], false⟩
def cut_c3_128 : Boundary := ⟨50, 1524, 158708645150329881680888815, 315960647420116297674915840, [1523, 1471, 823, 43, 37], false⟩
def cut_c3_129 : Boundary := ⟨51, 888, 62836448085325978348285, 125070009784152505712640, [887, 823, 127, 43, 23], false⟩
def cut_c3_130 : Boundary := ⟨46, 131072, 286100634778450654723369412372552239255114315, 569851461615451786363596369311080878062960640, [131071, 65983, 37591, 8191, 1471, 823], false⟩
def cut_c3_131 : Boundary := ⟨43, 524288, 23483542620750088305817706930094509250845927743770831705091885, 46774479866060392454494507391087117143973080635899972199383040, [524287, 524221, 131071, 75181, 1471, 1031, 823], false⟩
def cut_c3_132 : Boundary := ⟨48, 37592, 33081115919883249723731340914754955, 65889028020031328039834891247943680, [37591, 8191, 1471, 1031, 823], false⟩
def cut_c3_133 : Boundary := ⟨52, 824, 70841542373535488555, 140844605612784353280, [823, 127, 43, 37, 23], false⟩
def cut_c3_134 : Boundary := ⟨46, 126584, 1564637864502679349828225751483410821196718445, 3116383157045883068523545748054809699722199040, [126583, 18793, 16381, 383, 103], false⟩
def cut_c3_135 : Boundary := ⟨47, 18794, 12360568674329723184220833377968691065915, 24619092121009630510361070499074209218560, [18793, 16381, 15823, 383, 103], false⟩
def cut_c3_136 : Boundary := ⟨47, 18794, 9947462110596956274805155144482098426345, 19813094281735500466890511137821656350720, [18793, 15823, 13183, 8191, 383], false⟩
def cut_c3_137 : Boundary := ⟨44, 524288, 106395384907246512610073837649235979765893985234869760365, 211918513113742041008982199277626127610666285712162160640, [524287, 150343, 131071, 16381, 13183, 383, 43, 23], false⟩
def cut_c3_138 : Boundary := ⟨49, 13184, 33452405441567250289487256775855, 66621868574349168897709697925120, [13183, 9397, 8191, 383, 43, 23], false⟩
def cut_c3_139 : Boundary := ⟨51, 8192, 270037372031304955682605, 537692742142103031644160, [8191, 383, 127, 103, 43, 37, 23], false⟩
def cut_c3_140 : Boundary := ⟨41, 4811582, 6051327754252071520758405484521420397592389173650294654741740493669133650215, 12053052818214163528490881902027549637132596367317715618803699791703771709440, [4811581, 524287, 524221, 131071, 13183, 5503, 383, 23], false⟩
def cut_c3_141 : Boundary := ⟨42, 2405792, 1257658917983937404515980399066631196189441510732188578918600870206515, 2505008294198075295919487998339745563337088792691824771728653858897920, [2405791, 524287, 524221, 131071, 13183, 5503, 383, 23], false⟩
def cut_c3_142 : Boundary := ⟨43, 524288, 522763165205929112094932768086101908349246260681908186920061165, 1041240595279257432030486425401591477291922490677425468090613760, [524287, 524221, 131071, 75181, 13183, 5503, 383, 23], false⟩
def cut_c3_143 : Boundary := ⟨45, 262112, 1902048010753494259837122640169178283728632387802895, 3788488132575064199181983833774747674600456490844160, [262111, 131071, 75181, 13183, 5503, 383, 23], false⟩
def cut_c3_144 : Boundary := ⟨46, 131072, 7256650849271851466886634441779163345791028945, 14453699687824533783962519204671085927391559680, [131071, 75181, 13183, 8191, 5503, 383, 23], false⟩
def cut_c3_145 : Boundary := ⟨47, 75182, 55364274700519958395729295128435453653295, 110272977354618330260944512975090682429440, [75181, 13183, 8191, 5503, 383, 23], false⟩
def cut_c3_146 : Boundary := ⟨48, 37592, 736413119013047956208740175422453195, 1466747058532871302451976709519441920, [37591, 13183, 8191, 5503, 383, 23], false⟩
def cut_c3_147 : Boundary := ⟨45, 524288, 23695001252611501343054271201470070416877822770558095, 47195715271843731396971595530708969951112812895928320, [524287, 262111, 131071, 94207, 9397, 5503, 383, 103], false⟩
def cut_c3_148 : Boundary := ⟨47, 131072, 172425859447851598969396611794523297308335, 343435947222405566537061460133051860254720, [131071, 94207, 9397, 8191, 5503, 383, 103], false⟩
def cut_c3_149 : Boundary := ⟨47, 131072, 179454162018570867601690209821113353903535, 357434695071144923868735160953692561080320, [131071, 98047, 9397, 8191, 5503, 103, 23], false⟩
def cut_c3_150 : Boundary := ⟨49, 9398, 13964089140934884195027563835055, 27813013094145769539820553502720, [9397, 8191, 5503, 383, 103, 23], false⟩
def cut_c3_151 : Boundary := ⟨42, 2405792, 105052611966261879212067204897309632388005701246681970621189336722195, 209244124220227026478007041003044755361138308399709883899864636456960, [2405791, 524287, 131071, 98047, 94207, 16381, 5503, 103], false⟩
def cut_c3_152 : Boundary := ⟨46, 94208, 6480954120895651007124854756632100597217459955, 12908524752011564174198132587443112347917352960, [94207, 75181, 16381, 5503, 383, 103], false⟩
def cut_c3_153 : Boundary := ⟨44, 524288, 645423720571118581771604565476558508665389413186274775785, 1285556685308969606677522819952782756774955569059421224960, [524287, 281887, 131071, 52321, 16381, 5503, 37], false⟩
def cut_c3_154 : Boundary := ⟨43, 1568768, 1462710860633877436652737324351279043450137993252703785251649885, 2913430063331557404774590318117910816163678367963913071697592320, [1568767, 524287, 407221, 131071, 52321, 16381, 23], false⟩
def cut_c3_155 : Boundary := ⟨42, 4194272, 4100673572399157562653253368073114719248788720554827360629217927577865, 8167733359842652204060327962593763063004573195308054077837069223198720, [4194271, 1048573, 407221, 52321, 16381, 383, 23], false⟩
def cut_c3_156 : Boundary := ⟨43, 1048574, 977684458729337604235218317574881241400183421756683666989857815, 1947354239267899698460263893851844387537234875398651798890741760, [1048573, 407221, 131071, 52321, 16381, 383, 23], false⟩
def cut_c3_157 : Boundary := ⟨46, 131072, 4367176915070136706876058039908869988604160265, 8698507159322257362638668624457975461671075840, [131071, 52321, 16381, 5503, 383, 37, 23], false⟩
def cut_c3_158 : Boundary := ⟨45, 524288, 1645683959249159545376462132514109832909035180082935, 3277875849861724886477854775091747809172434850938880, [524287, 94207, 52321, 16381, 5503, 383, 37], false⟩
def cut_c3_159 : Boundary := ⟨47, 52322, 33319169877929799168969932631237039380215, 66364342951372202778920506473220637982720, [52321, 16381, 5503, 383, 37, 23], false⟩
def cut_c3_160 : Boundary := ⟨49, 16382, 24342422498420170054139249035015, 48481887689752712981628038676480, [16381, 5503, 383, 127, 103, 37, 23], false⟩
def cut_c3_161 : Boundary := ⟨45, 524288, 4363600336935948167162528665887671396204001665440945, 8691414418159897070132457278699490568210011641610240, [524287, 150343, 131071, 13183, 5503, 383, 23], false⟩
def cut_c3_162 : Boundary := ⟨51, 5504, 181420541849379950081965, 361262311126725474385920, [5503, 383, 127, 103, 37, 23], false⟩
def cut_c3_163 : Boundary := ⟨50, 25448, 2668622883694596915673171585, 5314936279085276019849953280, [25447, 383, 127, 103, 23], false⟩
def cut_c3_164 : Boundary := ⟨52, 384, 32967570752204243155, 65636321062268436480, [383, 127, 103, 43, 37, 23], false⟩
def cut_c3_165 : Boundary := ⟨42, 4194272, 815463494213591914729307619175659058984515452467896160061122992895, 1624242641882505303891754519334294059789130421178143611005981163520, [4194271, 1048573, 16381, 12721, 1471, 617, 127], false⟩
def cut_c3_166 : Boundary := ⟨50, 3182, 248513324279009023397258095, 494776958706107312599203840, [3181, 1471, 617, 127], false⟩
def cut_c3_167 : Boundary := ⟨46, 524288, 535154156268539526431322179429328999788373115, 1065916977382105331153983043757805625703137280, [524287, 131071, 8191, 4933, 1471, 127, 43, 37], false⟩
def cut_c3_168 : Boundary := ⟨43, 10102784, 5943765440650560712357013130793407767575738521102868962733672645, 11838807056786281364054313405113457013280067586618331887860449280, [10102783, 4194271, 524287, 262111, 1471, 127, 43, 37], false⟩
def cut_c3_169 : Boundary := ⟨44, 4194272, 588329516792606622586767738235435500057334550400901312315, 1171836105452346735717037343876050107898977904171595857920, [4194271, 524287, 262111, 4933, 1471, 127, 43, 37], false⟩
def cut_c3_170 : Boundary := ⟨45, 524288, 140269791053703163812440287772400853463530265545765, 279389630775578392559432803565445948164300718735360, [524287, 262111, 131071, 4933, 1471, 127, 43, 37], false⟩
def cut_c3_171 : Boundary := ⟨45, 524222, 140252133156006779181862720411407774374541614296495, 279354459809179794510442701627130901028797247651840, [524221, 131071, 4933, 1471, 127, 43, 37], false⟩
def cut_c3_172 : Boundary := ⟨47, 131072, 1020727495185918259333766008749652384645, 2033075289501391088779417121425257922560, [131071, 8191, 4933, 1471, 127, 43, 37], false⟩
def cut_c3_173 : Boundary := ⟨50, 2468, 192732590693591719811705665, 383755353264196369420124160, [2467, 1471, 127, 43, 37], false⟩
def cut_c3_174 : Boundary := ⟨52, 618, 53109637478094041845, 105633454209588264960, [617, 127, 43, 37, 23], false⟩
def cut_c3_175 : Boundary := ⟨50, 3182, 171489026126854672100119255, 341503661715628416848363520, [3181, 823, 761, 23], false⟩
def cut_c3_176 : Boundary := ⟨53, 128, 86077208230298285, 170927919432990720, [127, 103, 43, 37, 23], false⟩
def cut_c3_177 : Boundary := ⟨54, 104, 677773293151955, 1335374370570240, [103, 43, 37, 23], false⟩
def cut_c3_178 : Boundary := ⟨48, 131072, 496442310164380573516008433345493095, 988801734986912360944423356459909120, [131071, 9343, 8191, 733, 383, 43, 13], false⟩
def cut_c3_179 : Boundary := ⟨43, 4194272, 235315982917534341754228503821504487038421667194782224421854538155, 468703115658095660997951493983572953160599568315254573801742008320, [4194271, 2096893, 524287, 98047, 9343, 733, 43, 13], false⟩
def cut_c3_180 : Boundary := ⟨46, 524288, 25519501525702004751298884735488226954529988455, 50829738645649769452472275437712136941212794880, [524287, 131071, 98047, 9343, 8191, 733, 43, 13], false⟩
def cut_c3_181 : Boundary := ⟨48, 76232, 288731250590450179671314317296429295, 575091048137834954067346811749662720, [76231, 9343, 8191, 383, 43], false⟩
def cut_c3_182 : Boundary := ⟨49, 9344, 3787583143215360938087055361945, 7543958549399660956912409640960, [9343, 8191, 733, 383, 43, 13], false⟩
def cut_c3_183 : Boundary := ⟨45, 25100288, 27551858595605392964801787520099460506448780064110905, 54877879608872031627641186555967173419739419005419520, [25100287, 131071, 50221, 16381, 733, 13], false⟩
def cut_c3_184 : Boundary := ⟨48, 25112, 166755529815512243393511355783115965, 332135034069962848077123817108930560, [25111, 16381, 733, 383, 13], false⟩
def cut_c3_185 : Boundary := ⟨50, 8192, 405392608714049121062512615, 807358577632669194875043840, [8191, 733, 383, 73, 43, 13], false⟩
def cut_c3_186 : Boundary := ⟨50, 6278, 310664070919068042108337405, 618725238083239404959170560, [6277, 733, 383, 13], false⟩
def cut_c3_187 : Boundary := ⟨49, 8192, 1408118782529646530461900997215, 2804028936393633078606016020480, [8191, 1663, 1531, 367, 73, 43], false⟩
def cut_c3_188 : Boundary := ⟨50, 1664, 171910484987137898969832865, 342288688524613412915773440, [1663, 1531, 367, 73, 43], false⟩
def cut_c3_189 : Boundary := ⟨46, 11744, 1025206438647005888057896782650666450208445, 2041842073623338674913549412316805049876480, [11743, 8191, 6121, 5503, 73, 13], false⟩
def cut_c3_190 : Boundary := ⟨44, 131072, 2294542917832543828397627690129865684583398538249465, 4570201294573378415902654923346307142358235936194560, [131071, 16381, 12241, 5503, 367, 73, 13], false⟩
def cut_c3_191 : Boundary := ⟨45, 16382, 17506106750025130108091245890623140775483505415, 34867868763529803588124503504534203661790740480, [16381, 12241, 5503, 367, 73, 13], false⟩
def cut_c3_192 : Boundary := ⟨43, 131072, 104132625477179685940723494120016889474274978106661219155, 207410859765038568983214218813551874193225542665324462080, [131071, 30367, 24481, 8191, 5503, 367], false⟩
def cut_c3_193 : Boundary := ⟨45, 24482, 26162444255379110565666430049956969008278596915, 52108116412448825017974856232328554147720724480, [24481, 8191, 5503, 367, 73, 13], false⟩
def cut_c3_194 : Boundary := ⟨47, 8192, 87303622468449790348113495925288806115, 173862574388908265915663267397548113920, [8191, 6121, 5503, 367, 73, 13], false⟩
def cut_c3_195 : Boundary := ⟨42, 524288, 385317838669114722490484338231302143303624665139573773355856595, 767474809960168512319446342339774057716260477420014822846627840, [524287, 391711, 131071, 11743, 9343, 5503, 13], false⟩
def cut_c3_196 : Boundary := ⟨45, 60728, 40245106636741009226604921835214606180026087555, 80158814161581203941820420467918947737319505920, [60727, 8191, 6121, 5503, 367], false⟩
def cut_c3_197 : Boundary := ⟨48, 6122, 10658481561280648314993712113940765, 21223458787708528554158113695989760, [6121, 5503, 367, 73, 13], false⟩
def cut_c3_198 : Boundary := ⟨37, 16158368, 3126304170482585599644971168276869736070300727478266441494308661734015296744834066667821083085, 6226982067043564568991989511075160000812694137524712989577675253768199445279096355019387043840, [16158367, 6267367, 4194271, 524287, 16381, 9343, 13], false⟩
def cut_c3_199 : Boundary := ⟨38, 6267368, 193478967923094307713457131421564427647317376036716237568704106159614724479573589748755, 385371967456339932906094817934283957440051751360330015356605026805194648697139238010880, [6267367, 4194271, 524287, 16381, 11743, 9343, 43, 13], false⟩
def cut_c3_200 : Boundary := ⟨41, 524288, 9395003343870752479072190937660907271281052183242644598432613457415, 18712963477979505962890671598452358866616229419303713976369796874240, [524287, 391711, 131071, 16381, 11743, 9343, 43, 13], false⟩
def cut_c3_201 : Boundary := ⟨46, 11744, 1740596721111934583340892175232632499418045, 3466383055221016820202072258119227177697280, [11743, 9343, 8191, 6121, 43, 13], false⟩
def cut_c3_202 : Boundary := ⟨48, 8192, 15864732412947445093242503348226205, 31588403777054554127119052942868480, [8191, 6121, 367, 73, 43, 13], false⟩
def cut_c3_203 : Boundary := ⟨44, 60728, 1051258519725002948749978624429372051330950267731155, 2093829316793897065155034712582283716624984875991040, [60727, 12241, 11743, 8191, 43], false⟩
def cut_c3_204 : Boundary := ⟨47, 8192, 120429183746684055702803842916385122155, 239819161475398174933087849942257500160, [8191, 7591, 6121, 367, 43], false⟩
def cut_c3_205 : Boundary := ⟨45, 12242, 14314653461958095620256917503109408308689603455, 28511325602604290316488938267304842214108037120, [12241, 11743, 8191, 6277, 13], false⟩
def cut_c3_206 : Boundary := ⟨44, 131072, 2005653564160029106211269967693972454052957949109655, 3994785067834948478347672829993796936192416274186240, [131071, 12553, 12241, 8191, 367, 13], false⟩
def cut_c3_207 : Boundary := ⟨43, 131072, 196407636577499170283951034126367640508044013082461185185, 391201312122940834587630904895632546367450940898510110720, [131071, 97927, 12553, 8191, 367, 13], false⟩
def cut_c3_208 : Boundary := ⟨46, 12242, 1218994589283666492400316571839343294617185, 2427735490684970224496673898782769262100480, [12241, 8191, 6277, 367, 13], false⟩
def cut_c3_209 : Boundary := ⟨47, 8192, 99582925356071112850283193516815888785, 198311998912348490810053414375328317440, [8191, 6277, 6121, 367, 13], false⟩
def cut_c3_210 : Boundary := ⟨50, 3062, 316426935986547870563234155, 629860555446133575930347520, [3061, 367, 73, 43, 13], false⟩
def cut_c3_211 : Boundary := ⟨52, 384, 67520387433858564205, 134270454865361633280, [383, 367, 73, 43, 13], false⟩
def cut_c3_212 : Boundary := ⟨49, 131072, 161850050517314168722145240392585, 322368151768366714666266572881920, [131071, 8191, 1471, 1117, 191, 73], false⟩
def cut_c3_213 : Boundary := ⟨53, 192, 91749446858424355, 182432683240980480, [191, 73, 43, 23, 13], false⟩
def cut_c3_214 : Boundary := ⟨51, 8192, 371113028255819904299245, 739024583578950429573120, [8191, 367, 257, 73, 13], false⟩
def cut_c3_215 : Boundary := ⟨52, 368, 45307414022197522195, 90212961862664847360, [367, 257, 73, 13], false⟩
def cut_c3_216 : Boundary := ⟨55, 44, 6580323234485, 12840138178560, [43, 37, 23, 13], false⟩
def cut_c3_217 : Boundary := ⟨45, 524288, 10051078284433351871183841361059129217105718606845, 20019736407286249353685572782124802329595336458240, [524287, 262111, 131071, 18541, 523, 367, 103], false⟩
def cut_c3_218 : Boundary := ⟨47, 131072, 73140566362285033363369422562389717085, 145680536815193727750286667546665943040, [131071, 18541, 8191, 523, 367, 103], false⟩
def cut_c3_219 : Boundary := ⟨44, 1048448, 2968049314036319199057341531792453860248335114903177665, 5911763439732011358049548686463144792952108547907256320, [1048447, 524287, 131071, 52321, 523, 367, 73], false⟩
def cut_c3_220 : Boundary := ⟨48, 26162, 787359175651551738623958933698335, 1568216328238390983506244686315520, [26161, 8191, 523, 367, 73], false⟩
def cut_c3_221 : Boundary := ⟨46, 4194272, 271032931851861471647375016999268512419608435, 539844236566141369254991383064631279332884480, [4194271, 16381, 523, 367, 127, 103, 73], false⟩
def cut_c3_222 : Boundary := ⟨48, 16382, 493013671356143458980890305910035, 981978437780036736174577648926720, [16381, 523, 367, 127, 103, 73], false⟩
def cut_c3_223 : Boundary := ⟨49, 8192, 30096677330818842499291270735, 59942524586743788070722600960, [8191, 523, 367, 127, 103, 73], false⟩
def cut_c3_224 : Boundary := ⟨50, 524, 3674359337177248504369585, 7317202708342747567226880, [523, 367, 127, 103, 73], false⟩
def cut_c3_225 : Boundary := ⟨54, 104, 1150638381397505, 2245856895959040, [103, 73, 23, 11], false⟩
def cut_c3_226 : Boundary := ⟨46, 210944, 57395443812030303595908556955961352415568235, 114319047683414454866511793710545884057436160, [210943, 131071, 8191, 6007, 1627, 367, 127], false⟩
def cut_c3_227 : Boundary := ⟨46, 262112, 71317735942956509131979671154216949806331595, 142049047265601911379186605322069377474887680, [262111, 131071, 6007, 1627, 367, 127, 103], false⟩
def cut_c3_228 : Boundary := ⟨48, 8192, 2075896455526805495329347412805995, 4134676109363386601589829659525120, [8191, 6007, 1627, 367, 127, 103], false⟩
def cut_c3_229 : Boundary := ⟨50, 1628, 42190155832861610490551635, 84008189872881620924497920, [1627, 751, 367, 127, 103], false⟩
def cut_c3_230 : Boundary := ⟨52, 368, 34528971273591049255, 68619790201462456320, [367, 127, 103, 47, 37, 11], false⟩
def cut_c3_231 : Boundary := ⟨45, 524288, 648609159829900980743032887284460731726146294093253365, 1291898915563385478355023686365427998060819799731077120, [524287, 524221, 131071, 9343, 9151, 1471, 127, 47], false⟩
def cut_c3_232 : Boundary := ⟨46, 524288, 153451320870397413286062463757634517689162795505, 305644830645591593186039279116409195871684526080, [524287, 131071, 18541, 16381, 9151, 1471, 47], false⟩
def cut_c3_233 : Boundary := ⟨48, 18302, 2204126905941589583489522078432806465, 4390148242626010954617922474664263680, [18301, 16381, 1471, 127, 73, 47], false⟩
def cut_c3_234 : Boundary := ⟨42, 4194272, 152181787441657022122174894753929809258175320955303975325683975634235155, 303116140128651242020048603738406017230916304255734764157095216037232640, [4194271, 1048573, 770047, 262111, 18541, 18301, 1471], false⟩
def cut_c3_235 : Boundary := ⟨45, 524222, 44929916803947002302554158400253918623715431273284365, 89491320013565340344798944160289407640834413313392640, [524221, 131071, 18541, 18301, 1471, 47], false⟩
def cut_c3_236 : Boundary := ⟨47, 131072, 326991115259485508035221903755201811894415, 651296533689569613504915197420233304309760, [131071, 18541, 18301, 8191, 1471, 47], false⟩
def cut_c3_237 : Boundary := ⟨49, 18302, 134553867647981782765980225775765, 267986097095959648066043369226240, [18301, 8191, 1471, 127, 73, 47], false⟩
def cut_c3_238 : Boundary := ⟨50, 9152, 7352268599966219483415126265, 14642448754013749757733765120, [9151, 8191, 1471, 127, 73, 47], false⟩
def cut_c3_239 : Boundary := ⟨50, 26408, 8550282681647659306805606155, 17030223121778792695993466880, [26407, 1471, 73, 47, 11], false⟩
def cut_c3_240 : Boundary := ⟨52, 1472, 98088000906643412665, 195302479804162375680, [1471, 127, 73, 47, 13, 11], false⟩
def cut_c3_241 : Boundary := ⟨52, 1034, 68881648495283919295, 137189377797217320960, [1033, 127, 73, 23, 13], false⟩
def cut_c3_242 : Boundary := ⟨50, 8192, 2699361616364138595475861255, 5376524151864423739167866880, [8191, 2287, 2161, 127, 73], false⟩
def cut_c3_243 : Boundary := ⟨49, 9344, 36402128358180662399978022562195, 72502916962814650888473154682880, [9343, 8191, 3301, 2161, 11], false⟩
def cut_c3_244 : Boundary := ⟨50, 8192, 3896192695941417360588464365, 7759301900986156987208171520, [8191, 3301, 2161, 73, 11], false⟩
def cut_c3_245 : Boundary := ⟨53, 128, 66681169888948615, 132678315084349440, [127, 73, 47, 23, 13, 11], false⟩
def cut_c3_246 : Boundary := ⟨55, 48, 7192446326065, 14007423467520, [47, 37, 23, 13, 11], false⟩
def cut_c3_247 : Boundary := ⟨56, 38, 153030772895, 291821322240, [37, 23, 13, 11], false⟩
def cut_c3_248 : Boundary := ⟨47, 9662, 26085354877402058299999242238379851405, 51951058805389312389794368390441205760, [9661, 8191, 5503, 751, 127, 103, 23], false⟩
def cut_c3_249 : Boundary := ⟨43, 1048448, 30570942174552662404212262986787353116129920721119542081865, 60891261973707452677462635381974028133499326827067594506240, [1048447, 524287, 131071, 26161, 6007, 5503, 4831, 23], false⟩
def cut_c3_250 : Boundary := ⟨46, 26162, 424313295359582392076181039066651438017335, 845139179424891731109163319924547995566080, [26161, 8191, 6007, 5503, 4831, 23], false⟩
def cut_c3_251 : Boundary := ⟨44, 131072, 3432056629043761600391579715495202345278208276789435, 6835961178774209071496236493453453417029912410193920, [131071, 52321, 9661, 6007, 5503, 23], false⟩
def cut_c3_252 : Boundary := ⟨48, 6008, 1980137613056667723762485735938585, 3943368386911937309653754991083520, [6007, 5503, 4831, 127, 103, 23], false⟩
def cut_c3_253 : Boundary := ⟨47, 9662, 28474418816746168309666626953652147445, 56708205178557229076650538751775211520, [9661, 8191, 6007, 127, 103, 43, 23], false⟩
def cut_c3_254 : Boundary := ⟨49, 6008, 359828750328305964703341038695, 716455012156965354224882810880, [6007, 4831, 127, 103, 43, 23], false⟩
def cut_c3_255 : Boundary := ⟨51, 752, 12399414866341368200335, 24679256719412932116480, [751, 151, 127, 103, 43, 23], false⟩
def cut_c3_256 : Boundary := ⟨48, 28388, 4647615439105107925083012976275685, 9257079573747256172242648820613120, [28387, 8191, 1471, 823, 127, 43], false⟩
def cut_c3_257 : Boundary := ⟨48, 8192, 1323586396507020289140320713504615, 2636121997822066327194926485340160, [8191, 5503, 2161, 823, 151, 127], false⟩
def cut_c3_258 : Boundary := ⟨46, 131072, 10531613131778006435358635821487342974196455, 20976289929093783841109562203931884723896320, [131071, 69151, 8191, 4831, 823, 127, 43], false⟩
def cut_c3_259 : Boundary := ⟨51, 824, 13588173681756253034455, 27042164277654595829760, [823, 151, 127, 47, 43, 23], false⟩
def cut_c3_260 : Boundary := ⟨43, 155384, 196764013696785019489981765393838762647757597710396645, 391910066643081074381051979031547438980861637752258560, [155383, 131071, 8191, 5503, 823, 751, 733, 127], false⟩
def cut_c3_261 : Boundary := ⟨46, 8192, 497415423845920544222760962135564443555, 990675735757515102290470932602714849280, [8191, 5503, 823, 751, 733, 607, 127], false⟩
def cut_c3_262 : Boundary := ⟨46, 8192, 542971915508349029465041813474166020795, 1081391682491124770087418125559068098560, [8191, 6007, 823, 733, 607, 127, 43], false⟩
def cut_c3_263 : Boundary := ⟨52, 368, 40128263912551759945, 79454493917482844160, [367, 127, 103, 47, 43, 19], false⟩
def cut_c3_264 : Boundary := ⟨54, 104, 860955264274105, 1686788678615040, [103, 47, 43, 23, 19], false⟩
def cut_c3_265 : Boundary := ⟨56, 44, 177846573905, 337898373120, [43, 23, 13, 19], false⟩
def cut_c3_266 : Boundary := ⟨50, 15392, 494695711551762158052247127495, 985286596677607962213592596480, [15391, 8191, 5503, 541], false⟩
def cut_c3_267 : Boundary := ⟨53, 542, 713074438496885465, 1419708398127022080, [541, 43, 37, 13], false⟩
def cut_c3_268 : Boundary := ⟨54, 74, 553219551039155, 1101333670133760, [73, 67, 13, 11], false⟩
def cut_c3_269 : Boundary := ⟨45, 292352, 9272494603470754196298107802428672135078957292459485, 18468892265537300771437020843811637086233183733678080, [292351, 262111, 131071, 69247, 18541], false⟩
def cut_c3_270 : Boundary := ⟨47, 131072, 121005959084523734043592073740699327949885, 241017109931105376386560727823851370577920, [131071, 69247, 18541, 8191, 571], false⟩
def cut_c3_271 : Boundary := ⟨49, 16382, 11778946212332890274845221865805, 23460704980774089588638188830720, [16381, 571, 541, 127, 73], false⟩
def cut_c3_272 : Boundary := ⟨52, 542, 153742165565223840605, 305624498796798935040, [541, 127, 73, 13, 11], false⟩
def cut_c3_273 : Boundary := ⟨49, 149504, 20013357080977022019693279703494635, 39862470995264703805911123225477120, [149503, 131071, 8191, 541, 103, 11], false⟩
def cut_c3_274 : Boundary := ⟨45, 4431872, 18033302713138262386129216621541588966196691658227626325985, 35918789855290557091405647899308953437973220252861606133760, [4431871, 1048573, 262111, 210943, 131071, 73, 11], false⟩
def cut_c3_275 : Boundary := ⟨44, 33554168, 572652434762156528333638569403694267533138110132385326823024757495, 1140610994417575306138966603973581490655685793497470529659658567680, [33554167, 1048573, 262111, 210943, 541, 73, 11], false⟩
def cut_c3_276 : Boundary := ⟨49, 210944, 28238079387922222001566252854419435, 56244308390578965643956790304440320, [210943, 131071, 8191, 541, 73, 11], false⟩
def cut_c3_277 : Boundary := ⟨49, 262112, 35087730934175021361469838306673995, 69887307346364124330954197418639360, [262111, 131071, 541, 103, 73, 11], false⟩
def cut_c3_278 : Boundary := ⟨50, 69248, 70723604516100850251937564565, 140866820508082956542693867520, [69247, 8191, 103, 73, 11], false⟩
def cut_c3_279 : Boundary := ⟨51, 8192, 1021323732668575537596395, 2034236663991493711626240, [8191, 541, 103, 73, 11], false⟩
def cut_c3_280 : Boundary := ⟨55, 74, 8257008224465, 16196083384320, [73, 17, 13, 11], false⟩
def cut_c3_281 : Boundary := ⟨48, 274424, 1918344213109691894240466831340265708705, 3820942475390753661633852999946249175040, [274423, 16381, 13183, 127, 43, 19], false⟩
def cut_c3_282 : Boundary := ⟨50, 16382, 203785803104497989657899561945, 405885601594806649856710410240, [16381, 13183, 127, 67, 43, 19], false⟩
def cut_c3_283 : Boundary := ⟨49, 131072, 37578100018778239388216411414757005, 74847947476795305316598222338129920, [131071, 34303, 13183, 5503, 127, 19], false⟩
def cut_c3_284 : Boundary := ⟨53, 128, 115207920298836365, 229403260291645440, [127, 103, 67, 43, 19], false⟩
def cut_c3_285 : Boundary := ⟨50, 8192, 5081498915491327614294364355, 10121124908526340890395934720, [8191, 5503, 823, 151, 67], false⟩
def cut_c3_286 : Boundary := ⟨55, 68, 8807271638165, 17232817029120, [67, 43, 13, 19], false⟩
def cut_c3_287 : Boundary := ⟨57, 18, 3057018965, 5759631360, [17, 13, 11, 19], false⟩
def cut_c3_288 : Boundary := ⟨58, 14, 179824645, 319979520, [13, 11, 19], false⟩
def cut_c3_289 : Boundary := ⟨59, 12, 13832665, 22855680, [11, 19, 7], false⟩
def cut_c3_290 : Boundary := ⟨60, 5, 1257515, 1904640, [19, 7], false⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_0 : cut_c3_0.valid 61 true skip_c3 ∧ cut_c3_1.valid 61 true skip_c3 ∧ cut_c3_2.valid 61 true skip_c3 ∧ cut_c3_18.valid 61 true skip_c3 ∧ cut_c3_24.valid 61 true skip_c3 ∧ cut_c3_29.valid 61 true skip_c3 := by
  have closed_c3_0 : cut_c3_0.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_1 : cut_c3_1.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_2 : cut_c3_2.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_3 : cut_c3_3.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_4 : cut_c3_4.valid 61 true skip_c3 := closeCuts (addCut closed_c3_3 emptyCuts) (by decide +kernel)
  have closed_c3_5 : cut_c3_5.valid 61 true skip_c3 := closeCuts (addCut closed_c3_4 emptyCuts) (by decide +kernel)
  have closed_c3_6 : cut_c3_6.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_7 : cut_c3_7.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_8 : cut_c3_8.valid 61 true skip_c3 := closeCuts (addCut closed_c3_6 (addCut closed_c3_7 emptyCuts)) (by decide +kernel)
  have closed_c3_9 : cut_c3_9.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_10 : cut_c3_10.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_11 : cut_c3_11.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_12 : cut_c3_12.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_13 : cut_c3_13.valid 61 true skip_c3 := closeCuts (addCut closed_c3_11 (addCut closed_c3_12 emptyCuts)) (by decide +kernel)
  have closed_c3_14 : cut_c3_14.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_15 : cut_c3_15.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_16 : cut_c3_16.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_17 : cut_c3_17.valid 61 true skip_c3 := closeCuts (addCut closed_c3_10 (addCut closed_c3_13 (addCut closed_c3_14 (addCut closed_c3_15 (addCut closed_c3_16 emptyCuts))))) (by decide +kernel)
  have closed_c3_18 : cut_c3_18.valid 61 true skip_c3 := closeCuts (addCut closed_c3_5 (addCut closed_c3_8 (addCut closed_c3_9 (addCut closed_c3_17 emptyCuts)))) (by decide +kernel)
  have closed_c3_19 : cut_c3_19.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_20 : cut_c3_20.valid 61 true skip_c3 := closeCuts (addCut closed_c3_19 emptyCuts) (by decide +kernel)
  have closed_c3_21 : cut_c3_21.valid 61 true skip_c3 := closeCuts (addCut closed_c3_20 emptyCuts) (by decide +kernel)
  have closed_c3_22 : cut_c3_22.valid 61 true skip_c3 := closeCuts (addCut closed_c3_21 emptyCuts) (by decide +kernel)
  have closed_c3_23 : cut_c3_23.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_24 : cut_c3_24.valid 61 true skip_c3 := closeCuts (addCut closed_c3_22 (addCut closed_c3_23 emptyCuts)) (by decide +kernel)
  have closed_c3_25 : cut_c3_25.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_26 : cut_c3_26.valid 61 true skip_c3 := closeCuts (addCut closed_c3_25 emptyCuts) (by decide +kernel)
  have closed_c3_27 : cut_c3_27.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_28 : cut_c3_28.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_29 : cut_c3_29.valid 61 true skip_c3 := closeCuts (addCut closed_c3_26 (addCut closed_c3_27 (addCut closed_c3_28 emptyCuts))) (by decide +kernel)
  exact ⟨closed_c3_0, closed_c3_1, closed_c3_2, closed_c3_18, closed_c3_24, closed_c3_29⟩

theorem closed_c3_0 : cut_c3_0.valid 61 true skip_c3 := group_c3_0.1
theorem closed_c3_1 : cut_c3_1.valid 61 true skip_c3 := group_c3_0.2.1
theorem closed_c3_2 : cut_c3_2.valid 61 true skip_c3 := group_c3_0.2.2.1
theorem closed_c3_18 : cut_c3_18.valid 61 true skip_c3 := group_c3_0.2.2.2.1
theorem closed_c3_24 : cut_c3_24.valid 61 true skip_c3 := group_c3_0.2.2.2.2.1
theorem closed_c3_29 : cut_c3_29.valid 61 true skip_c3 := group_c3_0.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_1 : cut_c3_45.valid 61 true skip_c3 ∧ cut_c3_46.valid 61 true skip_c3 ∧ cut_c3_57.valid 61 true skip_c3 ∧ cut_c3_58.valid 61 true skip_c3 ∧ cut_c3_59.valid 61 true skip_c3 := by
  have closed_c3_30 : cut_c3_30.valid 61 true skip_c3 := closeCuts (addCut closed_c3_29 emptyCuts) (by decide +kernel)
  have closed_c3_31 : cut_c3_31.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_32 : cut_c3_32.valid 61 true skip_c3 := closeCuts (addCut closed_c3_24 (addCut closed_c3_30 (addCut closed_c3_31 emptyCuts))) (by decide +kernel)
  have closed_c3_33 : cut_c3_33.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_34 : cut_c3_34.valid 61 true skip_c3 := closeCuts (addCut closed_c3_33 emptyCuts) (by decide +kernel)
  have closed_c3_35 : cut_c3_35.valid 61 true skip_c3 := closeCuts (addCut closed_c3_34 emptyCuts) (by decide +kernel)
  have closed_c3_36 : cut_c3_36.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_37 : cut_c3_37.valid 61 true skip_c3 := closeCuts (addCut closed_c3_36 emptyCuts) (by decide +kernel)
  have closed_c3_38 : cut_c3_38.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_39 : cut_c3_39.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_40 : cut_c3_40.valid 61 true skip_c3 := closeCuts (addCut closed_c3_39 emptyCuts) (by decide +kernel)
  have closed_c3_41 : cut_c3_41.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_42 : cut_c3_42.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_43 : cut_c3_43.valid 61 true skip_c3 := closeCuts (addCut closed_c3_41 (addCut closed_c3_42 emptyCuts)) (by decide +kernel)
  have closed_c3_44 : cut_c3_44.valid 61 true skip_c3 := closeCuts (addCut closed_c3_40 (addCut closed_c3_43 emptyCuts)) (by decide +kernel)
  have closed_c3_45 : cut_c3_45.valid 61 true skip_c3 := closeCuts (addCut closed_c3_2 (addCut closed_c3_18 (addCut closed_c3_32 (addCut closed_c3_35 (addCut closed_c3_37 (addCut closed_c3_38 (addCut closed_c3_44 emptyCuts))))))) (by decide +kernel)
  have closed_c3_46 : cut_c3_46.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_47 : cut_c3_47.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_48 : cut_c3_48.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_49 : cut_c3_49.valid 61 true skip_c3 := closeCuts (addCut closed_c3_47 (addCut closed_c3_48 emptyCuts)) (by decide +kernel)
  have closed_c3_50 : cut_c3_50.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_51 : cut_c3_51.valid 61 true skip_c3 := closeCuts (addCut closed_c3_50 emptyCuts) (by decide +kernel)
  have closed_c3_52 : cut_c3_52.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_53 : cut_c3_53.valid 61 true skip_c3 := closeCuts (addCut closed_c3_52 emptyCuts) (by decide +kernel)
  have closed_c3_54 : cut_c3_54.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_55 : cut_c3_55.valid 61 true skip_c3 := closeCuts (addCut closed_c3_54 emptyCuts) (by decide +kernel)
  have closed_c3_56 : cut_c3_56.valid 61 true skip_c3 := closeCuts (addCut closed_c3_55 emptyCuts) (by decide +kernel)
  have closed_c3_57 : cut_c3_57.valid 61 true skip_c3 := closeCuts (addCut closed_c3_49 (addCut closed_c3_51 (addCut closed_c3_53 (addCut closed_c3_56 emptyCuts)))) (by decide +kernel)
  have closed_c3_58 : cut_c3_58.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_59 : cut_c3_59.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed_c3_45, closed_c3_46, closed_c3_57, closed_c3_58, closed_c3_59⟩

theorem closed_c3_45 : cut_c3_45.valid 61 true skip_c3 := group_c3_1.1
theorem closed_c3_46 : cut_c3_46.valid 61 true skip_c3 := group_c3_1.2.1
theorem closed_c3_57 : cut_c3_57.valid 61 true skip_c3 := group_c3_1.2.2.1
theorem closed_c3_58 : cut_c3_58.valid 61 true skip_c3 := group_c3_1.2.2.2.1
theorem closed_c3_59 : cut_c3_59.valid 61 true skip_c3 := group_c3_1.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_2 : cut_c3_80.valid 61 true skip_c3 ∧ cut_c3_82.valid 61 true skip_c3 ∧ cut_c3_85.valid 61 true skip_c3 ∧ cut_c3_88.valid 61 true skip_c3 ∧ cut_c3_89.valid 61 true skip_c3 := by
  have closed_c3_60 : cut_c3_60.valid 61 true skip_c3 := closeCuts (addCut closed_c3_59 emptyCuts) (by decide +kernel)
  have closed_c3_61 : cut_c3_61.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_62 : cut_c3_62.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_63 : cut_c3_63.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_64 : cut_c3_64.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_65 : cut_c3_65.valid 61 true skip_c3 := closeCuts (addCut closed_c3_62 (addCut closed_c3_63 (addCut closed_c3_64 emptyCuts))) (by decide +kernel)
  have closed_c3_66 : cut_c3_66.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_67 : cut_c3_67.valid 61 true skip_c3 := closeCuts (addCut closed_c3_66 emptyCuts) (by decide +kernel)
  have closed_c3_68 : cut_c3_68.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_69 : cut_c3_69.valid 61 true skip_c3 := closeCuts (addCut closed_c3_68 emptyCuts) (by decide +kernel)
  have closed_c3_70 : cut_c3_70.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_71 : cut_c3_71.valid 61 true skip_c3 := closeCuts (addCut closed_c3_69 (addCut closed_c3_70 emptyCuts)) (by decide +kernel)
  have closed_c3_72 : cut_c3_72.valid 61 true skip_c3 := closeCuts (addCut closed_c3_61 (addCut closed_c3_65 (addCut closed_c3_67 (addCut closed_c3_71 emptyCuts)))) (by decide +kernel)
  have closed_c3_73 : cut_c3_73.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_74 : cut_c3_74.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_75 : cut_c3_75.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_76 : cut_c3_76.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_77 : cut_c3_77.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_78 : cut_c3_78.valid 61 true skip_c3 := closeCuts (addCut closed_c3_77 emptyCuts) (by decide +kernel)
  have closed_c3_79 : cut_c3_79.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_80 : cut_c3_80.valid 61 true skip_c3 := closeCuts (addCut closed_c3_46 (addCut closed_c3_57 (addCut closed_c3_58 (addCut closed_c3_60 (addCut closed_c3_72 (addCut closed_c3_73 (addCut closed_c3_74 (addCut closed_c3_75 (addCut closed_c3_76 (addCut closed_c3_78 (addCut closed_c3_79 emptyCuts))))))))))) (by decide +kernel)
  have closed_c3_81 : cut_c3_81.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_82 : cut_c3_82.valid 61 true skip_c3 := closeCuts (addCut closed_c3_81 emptyCuts) (by decide +kernel)
  have closed_c3_83 : cut_c3_83.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_84 : cut_c3_84.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_85 : cut_c3_85.valid 61 true skip_c3 := closeCuts (addCut closed_c3_83 (addCut closed_c3_84 emptyCuts)) (by decide +kernel)
  have closed_c3_86 : cut_c3_86.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_87 : cut_c3_87.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_88 : cut_c3_88.valid 61 true skip_c3 := closeCuts (addCut closed_c3_86 (addCut closed_c3_87 emptyCuts)) (by decide +kernel)
  have closed_c3_89 : cut_c3_89.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed_c3_80, closed_c3_82, closed_c3_85, closed_c3_88, closed_c3_89⟩

theorem closed_c3_80 : cut_c3_80.valid 61 true skip_c3 := group_c3_2.1
theorem closed_c3_82 : cut_c3_82.valid 61 true skip_c3 := group_c3_2.2.1
theorem closed_c3_85 : cut_c3_85.valid 61 true skip_c3 := group_c3_2.2.2.1
theorem closed_c3_88 : cut_c3_88.valid 61 true skip_c3 := group_c3_2.2.2.2.1
theorem closed_c3_89 : cut_c3_89.valid 61 true skip_c3 := group_c3_2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_3 : cut_c3_96.valid 61 true skip_c3 ∧ cut_c3_97.valid 61 true skip_c3 ∧ cut_c3_102.valid 61 true skip_c3 ∧ cut_c3_117.valid 61 true skip_c3 ∧ cut_c3_118.valid 61 true skip_c3 ∧ cut_c3_119.valid 61 true skip_c3 := by
  have closed_c3_90 : cut_c3_90.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_91 : cut_c3_91.valid 61 true skip_c3 := closeCuts (addCut closed_c3_80 (addCut closed_c3_82 (addCut closed_c3_85 (addCut closed_c3_88 (addCut closed_c3_89 (addCut closed_c3_90 emptyCuts)))))) (by decide +kernel)
  have closed_c3_92 : cut_c3_92.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_93 : cut_c3_93.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_94 : cut_c3_94.valid 61 true skip_c3 := closeCuts (addCut closed_c3_93 emptyCuts) (by decide +kernel)
  have closed_c3_95 : cut_c3_95.valid 61 true skip_c3 := closeCuts (addCut closed_c3_94 emptyCuts) (by decide +kernel)
  have closed_c3_96 : cut_c3_96.valid 61 true skip_c3 := closeCuts (addCut closed_c3_91 (addCut closed_c3_92 (addCut closed_c3_95 emptyCuts))) (by decide +kernel)
  have closed_c3_97 : cut_c3_97.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_98 : cut_c3_98.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_99 : cut_c3_99.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_100 : cut_c3_100.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_101 : cut_c3_101.valid 61 true skip_c3 := closeCuts (addCut closed_c3_99 (addCut closed_c3_100 emptyCuts)) (by decide +kernel)
  have closed_c3_102 : cut_c3_102.valid 61 true skip_c3 := closeCuts (addCut closed_c3_98 (addCut closed_c3_101 emptyCuts)) (by decide +kernel)
  have closed_c3_103 : cut_c3_103.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_104 : cut_c3_104.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_105 : cut_c3_105.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_106 : cut_c3_106.valid 61 true skip_c3 := closeCuts (addCut closed_c3_103 (addCut closed_c3_104 (addCut closed_c3_105 emptyCuts))) (by decide +kernel)
  have closed_c3_107 : cut_c3_107.valid 61 true skip_c3 := closeCuts (addCut closed_c3_106 emptyCuts) (by decide +kernel)
  have closed_c3_108 : cut_c3_108.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_109 : cut_c3_109.valid 61 true skip_c3 := closeCuts (addCut closed_c3_107 (addCut closed_c3_108 emptyCuts)) (by decide +kernel)
  have closed_c3_110 : cut_c3_110.valid 61 true skip_c3 := closeCuts (addCut closed_c3_109 emptyCuts) (by decide +kernel)
  have closed_c3_111 : cut_c3_111.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_112 : cut_c3_112.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_113 : cut_c3_113.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_114 : cut_c3_114.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_115 : cut_c3_115.valid 61 true skip_c3 := closeCuts (addCut closed_c3_113 (addCut closed_c3_114 emptyCuts)) (by decide +kernel)
  have closed_c3_116 : cut_c3_116.valid 61 true skip_c3 := closeCuts (addCut closed_c3_115 emptyCuts) (by decide +kernel)
  have closed_c3_117 : cut_c3_117.valid 61 true skip_c3 := closeCuts (addCut closed_c3_110 (addCut closed_c3_111 (addCut closed_c3_112 (addCut closed_c3_116 emptyCuts)))) (by decide +kernel)
  have closed_c3_118 : cut_c3_118.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_119 : cut_c3_119.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed_c3_96, closed_c3_97, closed_c3_102, closed_c3_117, closed_c3_118, closed_c3_119⟩

theorem closed_c3_96 : cut_c3_96.valid 61 true skip_c3 := group_c3_3.1
theorem closed_c3_97 : cut_c3_97.valid 61 true skip_c3 := group_c3_3.2.1
theorem closed_c3_102 : cut_c3_102.valid 61 true skip_c3 := group_c3_3.2.2.1
theorem closed_c3_117 : cut_c3_117.valid 61 true skip_c3 := group_c3_3.2.2.2.1
theorem closed_c3_118 : cut_c3_118.valid 61 true skip_c3 := group_c3_3.2.2.2.2.1
theorem closed_c3_119 : cut_c3_119.valid 61 true skip_c3 := group_c3_3.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_4 : cut_c3_125.valid 61 true skip_c3 ∧ cut_c3_133.valid 61 true skip_c3 ∧ cut_c3_139.valid 61 true skip_c3 ∧ cut_c3_146.valid 61 true skip_c3 ∧ cut_c3_148.valid 61 true skip_c3 ∧ cut_c3_149.valid 61 true skip_c3 := by
  have closed_c3_120 : cut_c3_120.valid 61 true skip_c3 := closeCuts (addCut closed_c3_119 emptyCuts) (by decide +kernel)
  have closed_c3_121 : cut_c3_121.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_122 : cut_c3_122.valid 61 true skip_c3 := closeCuts (addCut closed_c3_120 (addCut closed_c3_121 emptyCuts)) (by decide +kernel)
  have closed_c3_123 : cut_c3_123.valid 61 true skip_c3 := closeCuts (addCut closed_c3_118 (addCut closed_c3_122 emptyCuts)) (by decide +kernel)
  have closed_c3_124 : cut_c3_124.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_125 : cut_c3_125.valid 61 true skip_c3 := closeCuts (addCut closed_c3_45 (addCut closed_c3_96 (addCut closed_c3_97 (addCut closed_c3_102 (addCut closed_c3_117 (addCut closed_c3_123 (addCut closed_c3_124 emptyCuts))))))) (by decide +kernel)
  have closed_c3_126 : cut_c3_126.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_127 : cut_c3_127.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_128 : cut_c3_128.valid 61 true skip_c3 := closeCuts (addCut closed_c3_126 (addCut closed_c3_127 emptyCuts)) (by decide +kernel)
  have closed_c3_129 : cut_c3_129.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_130 : cut_c3_130.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_131 : cut_c3_131.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_132 : cut_c3_132.valid 61 true skip_c3 := closeCuts (addCut closed_c3_130 (addCut closed_c3_131 emptyCuts)) (by decide +kernel)
  have closed_c3_133 : cut_c3_133.valid 61 true skip_c3 := closeCuts (addCut closed_c3_128 (addCut closed_c3_129 (addCut closed_c3_132 emptyCuts))) (by decide +kernel)
  have closed_c3_134 : cut_c3_134.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_135 : cut_c3_135.valid 61 true skip_c3 := closeCuts (addCut closed_c3_134 emptyCuts) (by decide +kernel)
  have closed_c3_136 : cut_c3_136.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_137 : cut_c3_137.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_138 : cut_c3_138.valid 61 true skip_c3 := closeCuts (addCut closed_c3_136 (addCut closed_c3_137 emptyCuts)) (by decide +kernel)
  have closed_c3_139 : cut_c3_139.valid 61 true skip_c3 := closeCuts (addCut closed_c3_135 (addCut closed_c3_138 emptyCuts)) (by decide +kernel)
  have closed_c3_140 : cut_c3_140.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_141 : cut_c3_141.valid 61 true skip_c3 := closeCuts (addCut closed_c3_140 emptyCuts) (by decide +kernel)
  have closed_c3_142 : cut_c3_142.valid 61 true skip_c3 := closeCuts (addCut closed_c3_141 emptyCuts) (by decide +kernel)
  have closed_c3_143 : cut_c3_143.valid 61 true skip_c3 := closeCuts (addCut closed_c3_142 emptyCuts) (by decide +kernel)
  have closed_c3_144 : cut_c3_144.valid 61 true skip_c3 := closeCuts (addCut closed_c3_143 emptyCuts) (by decide +kernel)
  have closed_c3_145 : cut_c3_145.valid 61 true skip_c3 := closeCuts (addCut closed_c3_144 emptyCuts) (by decide +kernel)
  have closed_c3_146 : cut_c3_146.valid 61 true skip_c3 := closeCuts (addCut closed_c3_145 emptyCuts) (by decide +kernel)
  have closed_c3_147 : cut_c3_147.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_148 : cut_c3_148.valid 61 true skip_c3 := closeCuts (addCut closed_c3_147 emptyCuts) (by decide +kernel)
  have closed_c3_149 : cut_c3_149.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed_c3_125, closed_c3_133, closed_c3_139, closed_c3_146, closed_c3_148, closed_c3_149⟩

theorem closed_c3_125 : cut_c3_125.valid 61 true skip_c3 := group_c3_4.1
theorem closed_c3_133 : cut_c3_133.valid 61 true skip_c3 := group_c3_4.2.1
theorem closed_c3_139 : cut_c3_139.valid 61 true skip_c3 := group_c3_4.2.2.1
theorem closed_c3_146 : cut_c3_146.valid 61 true skip_c3 := group_c3_4.2.2.2.1
theorem closed_c3_148 : cut_c3_148.valid 61 true skip_c3 := group_c3_4.2.2.2.2.1
theorem closed_c3_149 : cut_c3_149.valid 61 true skip_c3 := group_c3_4.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_5 : cut_c3_177.valid 61 true skip_c3 ∧ cut_c3_178.valid 61 true skip_c3 ∧ cut_c3_179.valid 61 true skip_c3 := by
  have closed_c3_150 : cut_c3_150.valid 61 true skip_c3 := closeCuts (addCut closed_c3_148 (addCut closed_c3_149 emptyCuts)) (by decide +kernel)
  have closed_c3_151 : cut_c3_151.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_152 : cut_c3_152.valid 61 true skip_c3 := closeCuts (addCut closed_c3_151 emptyCuts) (by decide +kernel)
  have closed_c3_153 : cut_c3_153.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_154 : cut_c3_154.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_155 : cut_c3_155.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_156 : cut_c3_156.valid 61 true skip_c3 := closeCuts (addCut closed_c3_155 emptyCuts) (by decide +kernel)
  have closed_c3_157 : cut_c3_157.valid 61 true skip_c3 := closeCuts (addCut closed_c3_153 (addCut closed_c3_154 (addCut closed_c3_156 emptyCuts))) (by decide +kernel)
  have closed_c3_158 : cut_c3_158.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_159 : cut_c3_159.valid 61 true skip_c3 := closeCuts (addCut closed_c3_157 (addCut closed_c3_158 emptyCuts)) (by decide +kernel)
  have closed_c3_160 : cut_c3_160.valid 61 true skip_c3 := closeCuts (addCut closed_c3_152 (addCut closed_c3_159 emptyCuts)) (by decide +kernel)
  have closed_c3_161 : cut_c3_161.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_162 : cut_c3_162.valid 61 true skip_c3 := closeCuts (addCut closed_c3_146 (addCut closed_c3_150 (addCut closed_c3_160 (addCut closed_c3_161 emptyCuts)))) (by decide +kernel)
  have closed_c3_163 : cut_c3_163.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_164 : cut_c3_164.valid 61 true skip_c3 := closeCuts (addCut closed_c3_139 (addCut closed_c3_162 (addCut closed_c3_163 emptyCuts))) (by decide +kernel)
  have closed_c3_165 : cut_c3_165.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_166 : cut_c3_166.valid 61 true skip_c3 := closeCuts (addCut closed_c3_165 emptyCuts) (by decide +kernel)
  have closed_c3_167 : cut_c3_167.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_168 : cut_c3_168.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_169 : cut_c3_169.valid 61 true skip_c3 := closeCuts (addCut closed_c3_168 emptyCuts) (by decide +kernel)
  have closed_c3_170 : cut_c3_170.valid 61 true skip_c3 := closeCuts (addCut closed_c3_169 emptyCuts) (by decide +kernel)
  have closed_c3_171 : cut_c3_171.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_172 : cut_c3_172.valid 61 true skip_c3 := closeCuts (addCut closed_c3_167 (addCut closed_c3_170 (addCut closed_c3_171 emptyCuts))) (by decide +kernel)
  have closed_c3_173 : cut_c3_173.valid 61 true skip_c3 := closeCuts (addCut closed_c3_172 emptyCuts) (by decide +kernel)
  have closed_c3_174 : cut_c3_174.valid 61 true skip_c3 := closeCuts (addCut closed_c3_166 (addCut closed_c3_173 emptyCuts)) (by decide +kernel)
  have closed_c3_175 : cut_c3_175.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_176 : cut_c3_176.valid 61 true skip_c3 := closeCuts (addCut closed_c3_125 (addCut closed_c3_133 (addCut closed_c3_164 (addCut closed_c3_174 (addCut closed_c3_175 emptyCuts))))) (by decide +kernel)
  have closed_c3_177 : cut_c3_177.valid 61 true skip_c3 := closeCuts (addCut closed_c3_176 emptyCuts) (by decide +kernel)
  have closed_c3_178 : cut_c3_178.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_179 : cut_c3_179.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed_c3_177, closed_c3_178, closed_c3_179⟩

theorem closed_c3_177 : cut_c3_177.valid 61 true skip_c3 := group_c3_5.1
theorem closed_c3_178 : cut_c3_178.valid 61 true skip_c3 := group_c3_5.2.1
theorem closed_c3_179 : cut_c3_179.valid 61 true skip_c3 := group_c3_5.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_6 : cut_c3_185.valid 61 true skip_c3 ∧ cut_c3_186.valid 61 true skip_c3 ∧ cut_c3_188.valid 61 true skip_c3 ∧ cut_c3_197.valid 61 true skip_c3 ∧ cut_c3_202.valid 61 true skip_c3 ∧ cut_c3_204.valid 61 true skip_c3 ∧ cut_c3_209.valid 61 true skip_c3 := by
  have closed_c3_180 : cut_c3_180.valid 61 true skip_c3 := closeCuts (addCut closed_c3_179 emptyCuts) (by decide +kernel)
  have closed_c3_181 : cut_c3_181.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_182 : cut_c3_182.valid 61 true skip_c3 := closeCuts (addCut closed_c3_178 (addCut closed_c3_180 (addCut closed_c3_181 emptyCuts))) (by decide +kernel)
  have closed_c3_183 : cut_c3_183.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_184 : cut_c3_184.valid 61 true skip_c3 := closeCuts (addCut closed_c3_183 emptyCuts) (by decide +kernel)
  have closed_c3_185 : cut_c3_185.valid 61 true skip_c3 := closeCuts (addCut closed_c3_182 (addCut closed_c3_184 emptyCuts)) (by decide +kernel)
  have closed_c3_186 : cut_c3_186.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_187 : cut_c3_187.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_188 : cut_c3_188.valid 61 true skip_c3 := closeCuts (addCut closed_c3_187 emptyCuts) (by decide +kernel)
  have closed_c3_189 : cut_c3_189.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_190 : cut_c3_190.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_191 : cut_c3_191.valid 61 true skip_c3 := closeCuts (addCut closed_c3_190 emptyCuts) (by decide +kernel)
  have closed_c3_192 : cut_c3_192.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_193 : cut_c3_193.valid 61 true skip_c3 := closeCuts (addCut closed_c3_192 emptyCuts) (by decide +kernel)
  have closed_c3_194 : cut_c3_194.valid 61 true skip_c3 := closeCuts (addCut closed_c3_189 (addCut closed_c3_191 (addCut closed_c3_193 emptyCuts))) (by decide +kernel)
  have closed_c3_195 : cut_c3_195.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_196 : cut_c3_196.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_197 : cut_c3_197.valid 61 true skip_c3 := closeCuts (addCut closed_c3_194 (addCut closed_c3_195 (addCut closed_c3_196 emptyCuts))) (by decide +kernel)
  have closed_c3_198 : cut_c3_198.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_199 : cut_c3_199.valid 61 true skip_c3 := closeCuts (addCut closed_c3_198 emptyCuts) (by decide +kernel)
  have closed_c3_200 : cut_c3_200.valid 61 true skip_c3 := closeCuts (addCut closed_c3_199 emptyCuts) (by decide +kernel)
  have closed_c3_201 : cut_c3_201.valid 61 true skip_c3 := closeCuts (addCut closed_c3_200 emptyCuts) (by decide +kernel)
  have closed_c3_202 : cut_c3_202.valid 61 true skip_c3 := closeCuts (addCut closed_c3_201 emptyCuts) (by decide +kernel)
  have closed_c3_203 : cut_c3_203.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_204 : cut_c3_204.valid 61 true skip_c3 := closeCuts (addCut closed_c3_203 emptyCuts) (by decide +kernel)
  have closed_c3_205 : cut_c3_205.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_206 : cut_c3_206.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_207 : cut_c3_207.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_208 : cut_c3_208.valid 61 true skip_c3 := closeCuts (addCut closed_c3_206 (addCut closed_c3_207 emptyCuts)) (by decide +kernel)
  have closed_c3_209 : cut_c3_209.valid 61 true skip_c3 := closeCuts (addCut closed_c3_205 (addCut closed_c3_208 emptyCuts)) (by decide +kernel)
  exact ⟨closed_c3_185, closed_c3_186, closed_c3_188, closed_c3_197, closed_c3_202, closed_c3_204, closed_c3_209⟩

theorem closed_c3_185 : cut_c3_185.valid 61 true skip_c3 := group_c3_6.1
theorem closed_c3_186 : cut_c3_186.valid 61 true skip_c3 := group_c3_6.2.1
theorem closed_c3_188 : cut_c3_188.valid 61 true skip_c3 := group_c3_6.2.2.1
theorem closed_c3_197 : cut_c3_197.valid 61 true skip_c3 := group_c3_6.2.2.2.1
theorem closed_c3_202 : cut_c3_202.valid 61 true skip_c3 := group_c3_6.2.2.2.2.1
theorem closed_c3_204 : cut_c3_204.valid 61 true skip_c3 := group_c3_6.2.2.2.2.2.1
theorem closed_c3_209 : cut_c3_209.valid 61 true skip_c3 := group_c3_6.2.2.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_7 : cut_c3_216.valid 61 true skip_c3 ∧ cut_c3_225.valid 61 true skip_c3 ∧ cut_c3_230.valid 61 true skip_c3 ∧ cut_c3_238.valid 61 true skip_c3 ∧ cut_c3_239.valid 61 true skip_c3 := by
  have closed_c3_210 : cut_c3_210.valid 61 true skip_c3 := closeCuts (addCut closed_c3_197 (addCut closed_c3_202 (addCut closed_c3_204 (addCut closed_c3_209 emptyCuts)))) (by decide +kernel)
  have closed_c3_211 : cut_c3_211.valid 61 true skip_c3 := closeCuts (addCut closed_c3_185 (addCut closed_c3_186 (addCut closed_c3_188 (addCut closed_c3_210 emptyCuts)))) (by decide +kernel)
  have closed_c3_212 : cut_c3_212.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_213 : cut_c3_213.valid 61 true skip_c3 := closeCuts (addCut closed_c3_212 emptyCuts) (by decide +kernel)
  have closed_c3_214 : cut_c3_214.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_215 : cut_c3_215.valid 61 true skip_c3 := closeCuts (addCut closed_c3_214 emptyCuts) (by decide +kernel)
  have closed_c3_216 : cut_c3_216.valid 61 true skip_c3 := closeCuts (addCut closed_c3_177 (addCut closed_c3_211 (addCut closed_c3_213 (addCut closed_c3_215 emptyCuts)))) (by decide +kernel)
  have closed_c3_217 : cut_c3_217.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_218 : cut_c3_218.valid 61 true skip_c3 := closeCuts (addCut closed_c3_217 emptyCuts) (by decide +kernel)
  have closed_c3_219 : cut_c3_219.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_220 : cut_c3_220.valid 61 true skip_c3 := closeCuts (addCut closed_c3_219 emptyCuts) (by decide +kernel)
  have closed_c3_221 : cut_c3_221.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_222 : cut_c3_222.valid 61 true skip_c3 := closeCuts (addCut closed_c3_221 emptyCuts) (by decide +kernel)
  have closed_c3_223 : cut_c3_223.valid 61 true skip_c3 := closeCuts (addCut closed_c3_218 (addCut closed_c3_220 (addCut closed_c3_222 emptyCuts))) (by decide +kernel)
  have closed_c3_224 : cut_c3_224.valid 61 true skip_c3 := closeCuts (addCut closed_c3_223 emptyCuts) (by decide +kernel)
  have closed_c3_225 : cut_c3_225.valid 61 true skip_c3 := closeCuts (addCut closed_c3_224 emptyCuts) (by decide +kernel)
  have closed_c3_226 : cut_c3_226.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_227 : cut_c3_227.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_228 : cut_c3_228.valid 61 true skip_c3 := closeCuts (addCut closed_c3_226 (addCut closed_c3_227 emptyCuts)) (by decide +kernel)
  have closed_c3_229 : cut_c3_229.valid 61 true skip_c3 := closeCuts (addCut closed_c3_228 emptyCuts) (by decide +kernel)
  have closed_c3_230 : cut_c3_230.valid 61 true skip_c3 := closeCuts (addCut closed_c3_229 emptyCuts) (by decide +kernel)
  have closed_c3_231 : cut_c3_231.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_232 : cut_c3_232.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_233 : cut_c3_233.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_234 : cut_c3_234.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_235 : cut_c3_235.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_236 : cut_c3_236.valid 61 true skip_c3 := closeCuts (addCut closed_c3_234 (addCut closed_c3_235 emptyCuts)) (by decide +kernel)
  have closed_c3_237 : cut_c3_237.valid 61 true skip_c3 := closeCuts (addCut closed_c3_236 emptyCuts) (by decide +kernel)
  have closed_c3_238 : cut_c3_238.valid 61 true skip_c3 := closeCuts (addCut closed_c3_231 (addCut closed_c3_232 (addCut closed_c3_233 (addCut closed_c3_237 emptyCuts)))) (by decide +kernel)
  have closed_c3_239 : cut_c3_239.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed_c3_216, closed_c3_225, closed_c3_230, closed_c3_238, closed_c3_239⟩

theorem closed_c3_216 : cut_c3_216.valid 61 true skip_c3 := group_c3_7.1
theorem closed_c3_225 : cut_c3_225.valid 61 true skip_c3 := group_c3_7.2.1
theorem closed_c3_230 : cut_c3_230.valid 61 true skip_c3 := group_c3_7.2.2.1
theorem closed_c3_238 : cut_c3_238.valid 61 true skip_c3 := group_c3_7.2.2.2.1
theorem closed_c3_239 : cut_c3_239.valid 61 true skip_c3 := group_c3_7.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_8 : cut_c3_247.valid 61 true skip_c3 ∧ cut_c3_265.valid 61 true skip_c3 ∧ cut_c3_267.valid 61 true skip_c3 ∧ cut_c3_268.valid 61 true skip_c3 ∧ cut_c3_269.valid 61 true skip_c3 := by
  have closed_c3_240 : cut_c3_240.valid 61 true skip_c3 := closeCuts (addCut closed_c3_238 (addCut closed_c3_239 emptyCuts)) (by decide +kernel)
  have closed_c3_241 : cut_c3_241.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_242 : cut_c3_242.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_243 : cut_c3_243.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_244 : cut_c3_244.valid 61 true skip_c3 := closeCuts (addCut closed_c3_243 emptyCuts) (by decide +kernel)
  have closed_c3_245 : cut_c3_245.valid 61 true skip_c3 := closeCuts (addCut closed_c3_240 (addCut closed_c3_241 (addCut closed_c3_242 (addCut closed_c3_244 emptyCuts)))) (by decide +kernel)
  have closed_c3_246 : cut_c3_246.valid 61 true skip_c3 := closeCuts (addCut closed_c3_230 (addCut closed_c3_245 emptyCuts)) (by decide +kernel)
  have closed_c3_247 : cut_c3_247.valid 61 true skip_c3 := closeCuts (addCut closed_c3_216 (addCut closed_c3_225 (addCut closed_c3_246 emptyCuts))) (by decide +kernel)
  have closed_c3_248 : cut_c3_248.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_249 : cut_c3_249.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_250 : cut_c3_250.valid 61 true skip_c3 := closeCuts (addCut closed_c3_249 emptyCuts) (by decide +kernel)
  have closed_c3_251 : cut_c3_251.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_252 : cut_c3_252.valid 61 true skip_c3 := closeCuts (addCut closed_c3_250 (addCut closed_c3_251 emptyCuts)) (by decide +kernel)
  have closed_c3_253 : cut_c3_253.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_254 : cut_c3_254.valid 61 true skip_c3 := closeCuts (addCut closed_c3_253 emptyCuts) (by decide +kernel)
  have closed_c3_255 : cut_c3_255.valid 61 true skip_c3 := closeCuts (addCut closed_c3_248 (addCut closed_c3_252 (addCut closed_c3_254 emptyCuts))) (by decide +kernel)
  have closed_c3_256 : cut_c3_256.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_257 : cut_c3_257.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_258 : cut_c3_258.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_259 : cut_c3_259.valid 61 true skip_c3 := closeCuts (addCut closed_c3_256 (addCut closed_c3_257 (addCut closed_c3_258 emptyCuts))) (by decide +kernel)
  have closed_c3_260 : cut_c3_260.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_261 : cut_c3_261.valid 61 true skip_c3 := closeCuts (addCut closed_c3_260 emptyCuts) (by decide +kernel)
  have closed_c3_262 : cut_c3_262.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_263 : cut_c3_263.valid 61 true skip_c3 := closeCuts (addCut closed_c3_261 (addCut closed_c3_262 emptyCuts)) (by decide +kernel)
  have closed_c3_264 : cut_c3_264.valid 61 true skip_c3 := closeCuts (addCut closed_c3_255 (addCut closed_c3_259 (addCut closed_c3_263 emptyCuts))) (by decide +kernel)
  have closed_c3_265 : cut_c3_265.valid 61 true skip_c3 := closeCuts (addCut closed_c3_264 emptyCuts) (by decide +kernel)
  have closed_c3_266 : cut_c3_266.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_267 : cut_c3_267.valid 61 true skip_c3 := closeCuts (addCut closed_c3_266 emptyCuts) (by decide +kernel)
  have closed_c3_268 : cut_c3_268.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_269 : cut_c3_269.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  exact ⟨closed_c3_247, closed_c3_265, closed_c3_267, closed_c3_268, closed_c3_269⟩

theorem closed_c3_247 : cut_c3_247.valid 61 true skip_c3 := group_c3_8.1
theorem closed_c3_265 : cut_c3_265.valid 61 true skip_c3 := group_c3_8.2.1
theorem closed_c3_267 : cut_c3_267.valid 61 true skip_c3 := group_c3_8.2.2.1
theorem closed_c3_268 : cut_c3_268.valid 61 true skip_c3 := group_c3_8.2.2.2.1
theorem closed_c3_269 : cut_c3_269.valid 61 true skip_c3 := group_c3_8.2.2.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group_c3_9 : cut_c3_290.valid 61 true skip_c3 := by
  have closed_c3_270 : cut_c3_270.valid 61 true skip_c3 := closeCuts (addCut closed_c3_269 emptyCuts) (by decide +kernel)
  have closed_c3_271 : cut_c3_271.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_272 : cut_c3_272.valid 61 true skip_c3 := closeCuts (addCut closed_c3_270 (addCut closed_c3_271 emptyCuts)) (by decide +kernel)
  have closed_c3_273 : cut_c3_273.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_274 : cut_c3_274.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_275 : cut_c3_275.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_276 : cut_c3_276.valid 61 true skip_c3 := closeCuts (addCut closed_c3_274 (addCut closed_c3_275 emptyCuts)) (by decide +kernel)
  have closed_c3_277 : cut_c3_277.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_278 : cut_c3_278.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_279 : cut_c3_279.valid 61 true skip_c3 := closeCuts (addCut closed_c3_273 (addCut closed_c3_276 (addCut closed_c3_277 (addCut closed_c3_278 emptyCuts)))) (by decide +kernel)
  have closed_c3_280 : cut_c3_280.valid 61 true skip_c3 := closeCuts (addCut closed_c3_272 (addCut closed_c3_279 emptyCuts)) (by decide +kernel)
  have closed_c3_281 : cut_c3_281.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_282 : cut_c3_282.valid 61 true skip_c3 := closeCuts (addCut closed_c3_281 emptyCuts) (by decide +kernel)
  have closed_c3_283 : cut_c3_283.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_284 : cut_c3_284.valid 61 true skip_c3 := closeCuts (addCut closed_c3_282 (addCut closed_c3_283 emptyCuts)) (by decide +kernel)
  have closed_c3_285 : cut_c3_285.valid 61 true skip_c3 := closeCuts emptyCuts (by decide +kernel)
  have closed_c3_286 : cut_c3_286.valid 61 true skip_c3 := closeCuts (addCut closed_c3_284 (addCut closed_c3_285 emptyCuts)) (by decide +kernel)
  have closed_c3_287 : cut_c3_287.valid 61 true skip_c3 := closeCuts (addCut closed_c3_267 (addCut closed_c3_268 (addCut closed_c3_280 (addCut closed_c3_286 emptyCuts)))) (by decide +kernel)
  have closed_c3_288 : cut_c3_288.valid 61 true skip_c3 := closeCuts (addCut closed_c3_1 (addCut closed_c3_247 (addCut closed_c3_265 (addCut closed_c3_287 emptyCuts)))) (by decide +kernel)
  have closed_c3_289 : cut_c3_289.valid 61 true skip_c3 := closeCuts (addCut closed_c3_288 emptyCuts) (by decide +kernel)
  have closed_c3_290 : cut_c3_290.valid 61 true skip_c3 := closeCuts (addCut closed_c3_0 (addCut closed_c3_289 emptyCuts)) (by decide +kernel)
  exact closed_c3_290

theorem closed_c3_290 : cut_c3_290.valid 61 true skip_c3 := group_c3_9

theorem closed_c3 : cut_c3_290.valid 61 true skip_c3 := closed_c3_290

end Erdos1052StepH1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1.H1 :=
  Erdos1052StepH1.step_proof
    Erdos1052StepH1.closed_c1
    Erdos1052StepH1.closed_c2a
    Erdos1052StepH1.closed_c2b
    Erdos1052StepH1.closed_c3
