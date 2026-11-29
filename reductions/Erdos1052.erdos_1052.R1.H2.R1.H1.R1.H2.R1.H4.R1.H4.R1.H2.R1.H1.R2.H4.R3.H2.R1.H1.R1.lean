import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! For the branch with 541, 271, 13 and 11 present, the ordinary prime chains
can be cancelled outside a fixed set of stops. The resulting integer signature
constrains each seed separately and excludes small primes from the binary exponent.
Candidate binary seed factors come from the Cunningham tables. For the 17-seed
we use trial search and FactorDB. All divisions and primality certificates are checked here. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H2.R1.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1

def H1 : Prop :=
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  ∃ A : ℕ, ∀ a e : ℕ, a % 8 = 4 → 0 < e → (e % 1024 = 512 ∨ e % 2048 = 1024) →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) →
    (let X := terminal (2^a+1)
    let Y := terminal (1+17^e)
    69632*X < 77363*2^a ∧ 69632*Y < 77363*17^e ∧ 69632*X*Y = 77363*2^a*17^e) → a ≤ A

def H2 : Prop :=
  let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  ∃ A : ℕ, ∀ a e : ℕ, a % 8 = 4 → 0 < e → (32768 ∣ e ∧ e % 131072 ≠ 65536 ∧ e % 262144 ≠ 131072 ∧ e % 33554432 ≠ 16777216) →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) →
    (let X := terminal (2^a+1)
    let Y := terminal (1+17^e)
    69632*X < 77363*2^a ∧ 69632*Y < 77363*17^e ∧ 69632*X*Y = 77363*2^a*17^e) → a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem smaller {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  obtain ⟨prime, dv, _⟩ := Nat.mem_primeFactorsList'.mp hq
  have le := Nat.le_of_dvd (by omega : 0 < p+1) dv
  have neq : q ≠ p := by
    intro eq
    subst q
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp dv)
  rcases prime.eq_two_or_odd with two | odd
  · have := hp.two_le; omega
  · have := hp.eq_two_or_odd.resolve_left h2
    omega

private theorem binaryPower {p : ℕ} (x : ZMod p) (n : ℕ) :
    x^n = npowBinRec n x := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ,npowBinRec_succ,ih]

/-- Lucas certificates use the complete factorization of p-1. -/
private theorem certify (p g : ℕ) (f : List (ℕ × ℕ))
    (prod : p-1 = (f.map (fun z => z.1^z.2)).prod)
    (primes : ∀ z ∈ f, Nat.Prime z.1)
    (power : npowBinRec (p-1) (g : ZMod p) = 1)
    (tests : ∀ z ∈ f, npowBinRec ((p-1)/z.1) (g : ZMod p) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rwa [binaryPower]
  intro q hq hd
  rw [prod] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have eq := (Nat.prime_dvd_prime_iff_eq hq (primes z hz)).mp (hq.dvd_of_dvd_pow hqx)
  rw [eq,binaryPower]
  exact tests z hz

private theorem prime_6115414751 : Nat.Prime 6115414751 := by
  apply certify 6115414751 19 [(2,1), (5,3), (167,1), (146477,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_150292432920577 : Nat.Prime 150292432920577 := by
  apply certify 150292432920577 5 [(2,13), (3,1), (6115414751,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> first | exact prime_6115414751 | norm_num

private theorem prime_52556480513 : Nat.Prime 52556480513 := by
  apply certify 52556480513 3 [(2,14), (1709,1), (1877,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> first | norm_num

private theorem prime_4169729 : Nat.Prime 4169729 := by
  apply certify 4169729 3 [(2,13), (509,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl <;> first | norm_num

private theorem prime_17787322369 : Nat.Prime 17787322369 := by
  apply certify 17787322369 7 [(2,16), (3,2), (53,1), (569,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_1060999004161 : Nat.Prime 1060999004161 := by
  apply certify 1060999004161 7 [(2,19), (3,2), (5,1), (44971,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_330301441 : Nat.Prime 330301441 := by
  apply certify 330301441 22 [(2,20), (3,2), (5,1), (7,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_167772161 : Nat.Prime 167772161 := by
  apply certify 167772161 3 [(2,25), (5,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl <;> first | norm_num

private theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply certify 2931542417 3 [(2,4), (11,1), (1913,1), (8707,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply certify 291280009243618888211558641 17 [(2,4), (3,1), (5,1), (23,1), (89,1), (353,1), (397,1), (683,1), (2113,1), (2931542417,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_2931542417 | norm_num

private theorem prime_2512412641 : Nat.Prime 2512412641 := by
  apply certify 2512412641 13 [(2,5), (3,4), (5,1), (193859,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_135667172247150443 : Nat.Prime 135667172247150443 := by
  apply certify 135667172247150443 2 [(2,1), (37,1), (729713,1), (2512412641,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime_2512412641 | norm_num

private theorem prime_487824887233 : Nat.Prime 487824887233 := by
  apply certify 487824887233 5 [(2,6), (3,5), (1091,1), (28751,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply certify 20988936657440586486151264256610222593863921 17 [(2,4), (3,3), (5,1), (7,1), (13,1), (19,1), (37,1), (73,1), (97,1), (109,1), (241,1), (257,1), (433,1), (577,1), (673,1), (38737,1), (487824887233,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_487824887233 | norm_num

private theorem prime_457159771 : Nat.Prime 457159771 := by
  apply certify 457159771 12 [(2,1), (3,2), (5,1), (29,1), (71,1), (2467,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_60345089773 : Nat.Prime 60345089773 := by
  apply certify 60345089773 2 [(2,2), (3,1), (11,1), (457159771,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime_457159771 | norm_num

private theorem prime_99187775777725549 : Nat.Prime 99187775777725549 := by
  apply certify 99187775777725549 6 [(2,2), (3,1), (136973,1), (60345089773,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime_60345089773 | norm_num

private theorem prime_4165886582664473059 : Nat.Prime 4165886582664473059 := by
  apply certify 4165886582664473059 7 [(2,1), (3,1), (7,1), (99187775777725549,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime_99187775777725549 | norm_num

private theorem prime_3855260977 : Nat.Prime 3855260977 := by
  apply certify 3855260977 5 [(2,4), (3,1), (7,1), (43,1), (266837,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_1198107457 : Nat.Prime 1198107457 := by
  apply certify 1198107457 5 [(2,6), (3,1), (7,1), (13,1), (47,1), (1459,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_599053729 : Nat.Prime 599053729 := by
  apply certify 599053729 11 [(2,5), (3,1), (7,1), (13,1), (47,1), (1459,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_1692645313 : Nat.Prime 1692645313 := by
  apply certify 1692645313 11 [(2,6), (3,1), (41,1), (53,1), (4057,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_846322657 : Nat.Prime 846322657 := by
  apply certify 846322657 5 [(2,5), (3,1), (41,1), (53,1), (4057,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_423161329 : Nat.Prime 423161329 := by
  apply certify 423161329 11 [(2,4), (3,1), (41,1), (53,1), (4057,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

private theorem prime_1416167 : Nat.Prime 1416167 := by
  apply certify 1416167 5 [(2,1), (71,1), (9973,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> first | norm_num

private theorem prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply certify 19602880710043505617 11 [(2,4), (3,3), (7,1), (73,1), (2347,1), (26717,1), (1416167,1)] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro z hz
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1416167 | norm_num

/- Paths ending at a forbidden terminal give exclusions on every odd multiple
of a signed order. Actual factorizations are needed only along the indicated path. -/
set_option maxHeartbeats 3500000 in
private theorem prime_sieves {a e : ℕ} (period : a%8=4) (co : a.Coprime 4849845)
    (mult : e%256=0) (Bad : ℕ → Prop)
    (base : ∀ d ∈ ({3,5,7} : Finset ℕ), Bad d)
    (step : ∀ {q r : ℕ}, q.Prime → q ∉ ({2,3,5,7,11,13,17,271,541} : Finset ℕ) → r ∣ q+1 → Bad r → Bad q)
    (reject : ∀ {q : ℕ}, Bad q → (q ∣ 2^a+1 ∨ q ∣ 1+17^e) → False) :
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) ∧ ((e % 1024 = 512 ∨ e % 2048 = 1024) ∨ (32768 ∣ e ∧ e % 131072 ≠ 65536 ∧ e % 262144 ≠ 131072 ∧ e % 33554432 ≠ 16777216)) := by
  have badLevel {r t : ℕ} (bad : Bad r) (hd : r ∣ 1+17^t) : e % (2*t) ≠ t :=
    fun eq => reject bad (Or.inr (hd.trans (one_add_pow_dvd_of_odd_mul eq)))
  have badIndex {r t : ℕ} (bad : Bad r) (hd : r ∣ 1+2^t) : a % (2*t) ≠ t := by
    intro eq
    apply reject bad (Or.inl ?_)
    simpa only [Nat.add_comm 1] using hd.trans (one_add_pow_dvd_of_odd_mul eq)
  have level8 : e % 512 ≠ 256 := by
    refine badLevel (r:=150292432920577) (t:=256) ?_ ?_
    · apply step prime_150292432920577 (by decide) (r:=5717) (by decide)
      apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have level11 : e % 4096 ≠ 2048 := by
    refine badLevel (r:=52556480513) (t:=2048) ?_ ?_
    · apply step prime_52556480513 (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have level12 : e % 8192 ≠ 4096 := by
    refine badLevel (r:=4169729) (t:=4096) ?_ ?_
    · apply step prime_4169729 (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have level13 : e % 16384 ≠ 8192 := by
    refine badLevel (r:=65537) (t:=8192) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have level14 : e % 32768 ≠ 16384 := by
    refine badLevel (r:=17787322369) (t:=16384) ?_ ?_
    · apply step prime_17787322369 (by decide) (r:=5) (by decide)
      exact base 5 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have level16 : e % 131072 ≠ 65536 := by
    refine badLevel (r:=1060999004161) (t:=65536) ?_ ?_
    · apply step prime_1060999004161 (by decide) (r:=109) (by decide)
      apply step (by norm_num) (by decide) (r:=5) (by decide)
      exact base 5 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have level17 : e % 262144 ≠ 131072 := by
    refine badLevel (r:=330301441) (t:=131072) ?_ ?_
    · apply step prime_330301441 (by decide) (r:=251) (by decide)
      apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have level24 : e % 33554432 ≠ 16777216 := by
    refine badLevel (r:=167772161) (t:=16777216) ?_ ?_
    · apply step prime_167772161 (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      reduce_mod_char

  have index23 : a % 184 ≠ 92 := by
    refine badIndex (r:=291280009243618888211558641) (t:=92) ?_ ?_
    · apply step prime_291280009243618888211558641 (by decide) (r:=135667172247150443) (by decide)
      apply step prime_135667172247150443 (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index29 : a % 232 ≠ 116 := by
    refine badIndex (r:=59393) (t:=116) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index31 : a % 248 ≠ 124 := by
    refine badIndex (r:=290657) (t:=124) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index37 : a % 296 ≠ 148 := by
    refine badIndex (r:=20988936657440586486151264256610222593863921) (t:=148) ?_ ?_
    · apply step prime_20988936657440586486151264256610222593863921 (by decide) (r:=4165886582664473059) (by decide)
      apply step prime_4165886582664473059 (by decide) (r:=5) (by decide)
      exact base 5 (by decide)
    · decide +kernel

  have index41 : a % 328 ≠ 164 := by
    refine badIndex (r:=13121) (t:=164) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index43 : a % 344 ≠ 172 := by
    refine badIndex (r:=3855260977) (t:=172) ?_ ?_
    · apply step prime_3855260977 (by decide) (r:=3727) (by decide)
      apply step (by norm_num) (by decide) (r:=233) (by decide)
      apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index47 : a % 376 ≠ 188 := by
    refine badIndex (r:=1198107457) (t:=188) ?_ ?_
    · apply step prime_1198107457 (by decide) (r:=599053729) (by decide)
      apply step prime_599053729 (by decide) (r:=5) (by decide)
      exact base 5 (by decide)
    · decide +kernel

  have index53 : a % 424 ≠ 212 := by
    refine badIndex (r:=1692645313) (t:=212) ?_ ?_
    · apply step prime_1692645313 (by decide) (r:=846322657) (by decide)
      apply step prime_846322657 (by decide) (r:=423161329) (by decide)
      apply step prime_423161329 (by decide) (r:=5) (by decide)
      exact base 5 (by decide)
    · decide +kernel

  have index59 : a % 472 ≠ 236 := by
    refine badIndex (r:=1889) (t:=236) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index61 : a % 488 ≠ 244 := by
    refine badIndex (r:=977) (t:=244) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index67 : a % 536 ≠ 268 := by
    refine badIndex (r:=75041) (t:=268) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index71 : a % 568 ≠ 284 := by
    refine badIndex (r:=2273) (t:=284) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index73 : a % 584 ≠ 292 := by
    refine badIndex (r:=19602880710043505617) (t:=292) ?_ ?_
    · apply step prime_19602880710043505617 (by decide) (r:=29) (by decide)
      apply step (by norm_num) (by decide) (r:=3) (by decide)
      exact base 3 (by decide)
    · decide +kernel

  have index79 : a % 632 ≠ 316 := by
    refine badIndex (r:=504337) (t:=316) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=252169) (by decide)
      apply step (by norm_num) (by decide) (r:=5) (by decide)
      exact base 5 (by decide)
    · decide +kernel

  have index83 : a % 664 ≠ 332 := by
    refine badIndex (r:=11953) (t:=332) ?_ ?_
    · apply step (by norm_num) (by decide) (r:=139) (by decide)
      apply step (by norm_num) (by decide) (r:=5) (by decide)
      exact base 5 (by decide)
    · decide +kernel
  constructor
  · intro p pp hd
    by_cases hi : 89 ≤ p
    · exact Or.inr hi
    have ht : ∀ j : Fin 89, j.val.Prime → j.val ∈ ({2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) := by decide +kernel
    have h := ht ⟨p,by omega⟩ pp
    change p ∈ _ at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl

    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hd (by decide) co).elim

    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5) hd (by decide) co).elim

    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 7) hd (by decide) co).elim

    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 11) hd (by decide) co).elim

    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 13) hd (by decide) co).elim

    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 17) hd (by decide) co).elim

    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 19) hd (by decide) co).elim

    · exact (index23 (by clear * - hd period; omega)).elim

    · exact (index29 (by clear * - hd period; omega)).elim

    · exact (index31 (by clear * - hd period; omega)).elim

    · exact (index37 (by clear * - hd period; omega)).elim

    · exact (index41 (by clear * - hd period; omega)).elim

    · exact (index43 (by clear * - hd period; omega)).elim

    · exact (index47 (by clear * - hd period; omega)).elim

    · exact (index53 (by clear * - hd period; omega)).elim

    · exact (index59 (by clear * - hd period; omega)).elim

    · exact (index61 (by clear * - hd period; omega)).elim

    · exact (index67 (by clear * - hd period; omega)).elim

    · exact (index71 (by clear * - hd period; omega)).elim

    · exact (index73 (by clear * - hd period; omega)).elim

    · exact (index79 (by clear * - hd period; omega)).elim

    · exact (index83 (by clear * - hd period; omega)).elim
  · by_cases l : e % 1024 = 512 ∨ e % 2048 = 1024
    · exact Or.inl l
    right
    refine ⟨?_,level16,level17,level24⟩
    have v9 : 512 ∣ e := by clear * - mult level8; omega
    have v10 : 1024 ∣ e := by clear * - v9 l; omega
    have v11 : 2048 ∣ e := by clear * - v10 l; omega
    have v12 : 4096 ∣ e := by clear * - v11 level11; omega
    have v13 : 8192 ∣ e := by clear * - v12 level12; omega
    have v14 : 16384 ∣ e := by clear * - v13 level13; omega
    clear * - v14 level14
    omega

/- The signature of either seed is less than 77363/69632 times the
corresponding power. The product is determined exactly by the two exponents. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3500000 in
theorem normalized_seeds {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 17)
    (present : ({3,7,11,13,271,541} : Finset ℕ) ⊆ P) (five : 5 ∉ P)
    (balance : (2^a+1)*(1+17^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*17^e*(∏ p ∈ P,p))
    (period : a%8=4) (co : a.Coprime 4849845) (mult : e%256=0) :
    let stops : Finset ℕ := {2,3,5,7,11,13,17,271,541}
  let nodes (p : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ) p fun z rec =>
    if z ∈ stops then z else
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 1).prod
  let terminal (x : ℕ) := (x.primeFactorsList.map nodes).prod
  (let X := terminal (2^a+1)
    let Y := terminal (1+17^e)
    69632*X < 77363*2^a ∧ 69632*Y < 77363*17^e ∧ 69632*X*Y = 77363*2^a*17^e) ∧ (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 89 ≤ p) ∧ ((e % 1024 = 512 ∨ e % 2048 = 1024) ∨ (32768 ∣ e ∧ e % 131072 ≠ 65536 ∧ e % 262144 ≠ 131072 ∧ e % 33554432 ≠ 16777216)) := by
  intro stops nodes terminal
  have atPrime {p : ℕ} (hp : p.Prime) : terminal p = nodes p := by
    simp [terminal,Nat.primeFactorsList_prime hp]

  have fixed {p : ℕ} (hp : p.Prime) (hs : p ∈ stops) : terminal p = p := by
    rw [atPrime hp]
    unfold nodes
    rw [Nat.strongRecOn_eq]
    simp [hs]

  have unfoldPrime {p : ℕ} (hp : p.Prime) (hs : p ∉ stops) :
      terminal p = terminal (p+1) := by
    rw [atPrime hp]
    unfold nodes
    rw [Nat.strongRecOn_eq]
    simp only [hs,if_false]
    unfold terminal
    congr 1
    apply List.map_congr_left
    intro q hq
    have h2 : p ≠ 2 := fun e => hs (e ▸ (by decide : 2 ∈ stops))
    simp [smaller hp h2 hq,nodes]

  have times {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      terminal (x*y) = terminal x * terminal y := by
    simpa [terminal] using ((Nat.perm_primeFactorsList_mul hx hy).map nodes).prod_eq

  have power {p : ℕ} (hp : p.Prime) (hs : p ∈ stops) (k : ℕ) :
      terminal (p^k) = p^k := by
    have h := fixed hp hs
    rw [atPrime hp] at h
    simp [terminal,hp.primeFactorsList_pow,h]

  have bigprod (P : Finset ℕ) (f : ℕ → ℕ) (pos : ∀ p ∈ P, 0 < f p) :
      terminal (∏ p ∈ P, f p) = ∏ p ∈ P, terminal (f p) := by
    induction P using Finset.induction_on with
    | empty => simp [terminal]
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, times
        (pos p (Finset.mem_insert_self ..)).ne'
        (Finset.prod_pos fun q hq => pos q (Finset.mem_insert_of_mem hq)).ne',
        ih fun q hq => pos q (Finset.mem_insert_of_mem hq)]

  have input_le_terminal {x : ℕ} (hx : x ≠ 0) : x ≤ terminal x := by
    have combine (l : List ℕ) (h : ∀ p ∈ l, p ≤ nodes p) :
        l.prod ≤ (l.map nodes).prod := by
      induction l with
      | nil => simp
      | cons p l ih =>
        exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem p hq))
    have primeBound (p : ℕ) (hp : p.Prime) : p ≤ nodes p := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        rw [← atPrime hp]
        by_cases hs : p ∈ stops
        · exact (fixed hp hs).ge
        rw [unfoldPrime hp hs]
        have h2 : p ≠ 2 := fun e => hs (e ▸ (by decide : 2 ∈ stops))
        have H := combine (p+1).primeFactorsList fun q hq =>
          ih q (smaller hp h2 hq) (Nat.prime_of_mem_primeFactorsList hq)
        rw [Nat.prod_primeFactorsList (by omega : p+1 ≠ 0)] at H
        exact (Nat.le_succ p).trans H
    have h := combine x.primeFactorsList fun p hp => primeBound p (Nat.prime_of_mem_primeFactorsList hp)
    rwa [Nat.prod_primeFactorsList hx] at h

  let anchors : Finset ℕ := {3,7,11,13,271,541}

  have exact_balance {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 17)
      (allAnchors : anchors ⊆ P) (miss : 5 ∉ P)
      (bal : (2^a+1)*(1+17^e)*(∏ p ∈ P, (p+1)) =
        2^(a+1)*17^e*(∏ p ∈ P,p)) :
      69632 * terminal (2^a+1) * terminal (1+17^e) = 77363 * 2^a * 17^e := by
    classical
    let R := P \ anchors
    have split : anchors ∪ R = P := Finset.union_sdiff_of_subset allAnchors
    have dis : Disjoint anchors R := Finset.disjoint_sdiff
    have free (p : ℕ) (hp : p ∈ R) : p ∉ stops := by
      obtain ⟨pm,out⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨_,h2,h17⟩ := hP p pm
      have h5 : p ≠ 5 := fun e => miss (e ▸ pm)
      simp [stops,anchors] at out ⊢
      tauto
    have same : (∏ p ∈ R, terminal (p+1)) = ∏ p ∈ R, terminal p := by
      exact Finset.prod_congr rfl fun p hp => (unfoldPrime (hP p (Finset.mem_sdiff.mp hp).1).1 (free p hp)).symm
    have eqn := congrArg terminal bal
    rw [times (by positivity) (Finset.prod_pos fun p _ => Nat.succ_pos p).ne',
        times (by positivity) (by positivity),
        times (by positivity) (Finset.prod_pos fun p hp => (hP p hp).1.pos).ne',
        times (by positivity) (by positivity), power Nat.prime_two (by decide),
        power (by decide : Nat.Prime 17) (by decide), bigprod P _ (fun p _ => Nat.succ_pos p),
        bigprod P _ (fun p hp => (hP p hp).1.pos)] at eqn
    have L : (∏ p ∈ P, terminal (p+1)) =
        (∏ p ∈ anchors, terminal (p+1)) * ∏ p ∈ R, terminal p := by
      rw [←same,←Finset.prod_union dis,split]
    have D : (∏ p ∈ P, terminal p) = (∏ p ∈ anchors, terminal p) * ∏ p ∈ R, terminal p := by
      rw [←Finset.prod_union dis,split]
    rw [L,D,←mul_assoc,←mul_assoc] at eqn
    have pos : 0 < ∏ p ∈ R, terminal p := Finset.prod_pos fun p hp =>
      (hP p (Finset.mem_sdiff.mp hp).1).1.pos.trans_le (input_le_terminal (hP p (Finset.mem_sdiff.mp hp).1).1.ne_zero)
    have eq := Nat.eq_of_mul_eq_mul_right pos eqn
    have val1 : (∏ p ∈ anchors, terminal (p+1)) = 4*8*12*14*272*542 := by decide +kernel
    have val2 : (∏ p ∈ anchors, terminal p) = 3*7*11*13*271*541 := by decide +kernel
    rw [val1,val2,pow_succ] at eq
    nlinarith only [eq]


  have eq := exact_balance primes present five balance
  have hx := input_le_terminal (x:=2^a+1) (by positivity)
  have hy := input_le_terminal (x:=1+17^e) (by positivity)
  have xpos : 0 < terminal (2^a+1) := (by positivity : 0 < 2^a+1).trans_le hx
  have ypos : 0 < terminal (1+17^e) := (by positivity : 0 < 1+17^e).trans_le hy
  refine ⟨⟨?_,?_,eq⟩,?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := 17^e)
    rw [←eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^a)
    calc
      _ < 69632 * terminal (1+17^e) * terminal (2^a+1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = _ := by nlinarith only [eq]
  let Bad (x : ℕ) := ∃ d ∈ ({3,5,7} : Finset ℕ), d ∣ terminal x
  have divides {d x : ℕ} (hd : d ∣ x) (hx : x ≠ 0) : terminal d ∣ terminal x := by
    obtain ⟨k,rfl⟩ := hd
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hx
    rw [times h1 h2]
    exact dvd_mul_right _ _
  apply prime_sieves period co mult Bad
  · intro d hd
    have tab : ∀ j ∈ ({3,5,7} : Finset ℕ), j.Prime ∧ j ∈ stops := by decide
    obtain ⟨pr,hs⟩ := tab d hd
    exact ⟨d,hd,(fixed pr hs).symm ▸ dvd_refl d⟩
  · rintro q r hp hs hr ⟨d,hd,bad⟩
    exact ⟨d,hd,unfoldPrime hp hs ▸ bad.trans (divides hr (by omega))⟩
  · rintro q ⟨d,hd,bad⟩ source
    have div : d ∣ 69632 * terminal (2^a+1) * terminal (1+17^e) := by
      rcases source with h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (bad.trans (divides h (by positivity))) _) _
      · exact dvd_mul_of_dvd_right (bad.trans (divides h (by positivity))) _
    rw [eq,mul_assoc] at div
    have tab : ∀ j ∈ ({3,5,7} : Finset ℕ), j.Prime ∧ j.Coprime 77363 ∧ j.Coprime 2 ∧ j.Coprime 17 := by decide
    obtain ⟨pp,c1,c2,c3⟩ := tab d hd
    have c := c1.mul_right ((c2.pow_right a).mul_right (c3.pow_right e))
    exact pp.not_dvd_one (c.dvd_of_dvd_mul_left (by simpa using div : d ∣ 77363 * (2^a * 17^e) * 1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1.H1 := by
  rintro ⟨A,low⟩ ⟨B,high⟩
  refine ⟨max A B,fun n hn rep he ha hc h7 h11 h13 h5 _ _ h271 h541 => ?_⟩
  obtain ⟨hd,hs⟩ := simple_of_unique_repeated hn.2.ne' rep
  have p17 : Nat.Prime 17 := by decide
  have ep := p17.factorization_pos_of_dvd hn.2.ne' hd
  obtain ⟨hP,E⟩ := kernel_balance_one hn (p17.mem_primeFactors hd hn.2.ne') (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({17} : Finset ℕ))
  have member (p : ℕ) (pr : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (dv : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,pr.mem_primeFactors dv hn.2.ne'⟩,by simpa using h17⟩
  have primes (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 17 :=
    ⟨(hP p hp).1,(hP p hp).2,by simpa using (Finset.mem_filter.mp hp).2⟩
  have s11 := member 11 (by decide) (by decide) (by decide) h11
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c pc dv => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc p17).mp (pc.dvd_of_dvd_pow dv))
  have close := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E).1
  have s3 := close 3 (by decide) (by decide) (by decide) 11 s11 (by decide)
  have allSix : ({3,7,11,13,271,541} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact s3
    · exact member _ (by norm_num) (by decide) (by decide) h7
    · exact s11
    · exact member _ (by norm_num) (by decide) (by decide) h13
    · exact member _ (by norm_num) (by decide) (by decide) h271
    · exact member _ (by norm_num) (by decide) (by decide) h541
  have no5 : 5 ∉ P := fun h => h5 (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  obtain ⟨signature,rough,levels⟩ := normalized_seeds primes allSix no5 E ha hc he
  rcases levels with h | h
  · exact (low _ _ ha ep h rough signature).trans (le_max_left _ _)
  · exact (high _ _ ha ep h rough signature).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1_H1_R1
