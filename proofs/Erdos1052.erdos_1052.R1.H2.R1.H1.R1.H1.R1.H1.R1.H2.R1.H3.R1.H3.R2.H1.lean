import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2

-- Eliminate binary exponent level 2^39 (for 3^7) via explicit Proth Fermat factor
-- 46179488366593 = 21 * 2^41 + 1 of F_39 and prime-forest collision on 11 via 263
-- (cf. @sepivip PR #49287 and @mattdorman PR #67460).

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 H3 main

private theorem cert_46179488366593 : Nat.Prime 46179488366593 := by
  refine lucas_primality 46179488366593 (11 : ZMod 46179488366593) ?_ (fun q hq hd => ?_)
  · rw [show 46179488366593 - 1 = 46179488366592 from by norm_num]
    reduce_mod_char
  · have e : 46179488366593 - 1 = [2 ^ 41, 3 ^ 1, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 2 = 23089744183296 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 23089744183296 = ((46179488366592 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 3 = 15393162788864 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 15393162788864 = ((14020222384135 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (46179488366593 - 1) / 7 = 6597069766656 from by norm_num]
      have h2 : (11 : ZMod 46179488366593) ^ 6597069766656 = ((31432408609832 : ℕ) : ZMod 46179488366593) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem dvd_F39 : 46179488366593 ∣ 2 ^ 2 ^ 39 + 1 := by
  apply dvd_two_pow_two_pow_add_one (by norm_num)
  have s0 : (2 : ZMod 46179488366593) ^ 2 ^ 0 = ((2 : ℕ) : ZMod 46179488366593) := by norm_num
  have s1 : (2 : ZMod 46179488366593) ^ 2 ^ 1 = ((4 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s0]
    exact zmod_sq_step (by norm_num)
  have s2 : (2 : ZMod 46179488366593) ^ 2 ^ 2 = ((16 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s1]
    exact zmod_sq_step (by norm_num)
  have s3 : (2 : ZMod 46179488366593) ^ 2 ^ 3 = ((256 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s2]
    exact zmod_sq_step (by norm_num)
  have s4 : (2 : ZMod 46179488366593) ^ 2 ^ 4 = ((65536 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s3]
    exact zmod_sq_step (by norm_num)
  have s5 : (2 : ZMod 46179488366593) ^ 2 ^ 5 = ((4294967296 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s4]
    exact zmod_sq_step (by norm_num)
  have s6 : (2 : ZMod 46179488366593) ^ 2 ^ 6 = ((24189255411615 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s5]
    exact zmod_sq_step (by norm_num)
  have s7 : (2 : ZMod 46179488366593) ^ 2 ^ 7 = ((16076306067800 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s6]
    exact zmod_sq_step (by norm_num)
  have s8 : (2 : ZMod 46179488366593) ^ 2 ^ 8 = ((33922102573782 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s7]
    exact zmod_sq_step (by norm_num)
  have s9 : (2 : ZMod 46179488366593) ^ 2 ^ 9 = ((12407247998604 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s8]
    exact zmod_sq_step (by norm_num)
  have s10 : (2 : ZMod 46179488366593) ^ 2 ^ 10 = ((43643020783623 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s9]
    exact zmod_sq_step (by norm_num)
  have s11 : (2 : ZMod 46179488366593) ^ 2 ^ 11 = ((26082429835325 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s10]
    exact zmod_sq_step (by norm_num)
  have s12 : (2 : ZMod 46179488366593) ^ 2 ^ 12 = ((33920043846503 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s11]
    exact zmod_sq_step (by norm_num)
  have s13 : (2 : ZMod 46179488366593) ^ 2 ^ 13 = ((14420268820240 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s12]
    exact zmod_sq_step (by norm_num)
  have s14 : (2 : ZMod 46179488366593) ^ 2 ^ 14 = ((29759709845312 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s13]
    exact zmod_sq_step (by norm_num)
  have s15 : (2 : ZMod 46179488366593) ^ 2 ^ 15 = ((18584939129939 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s14]
    exact zmod_sq_step (by norm_num)
  have s16 : (2 : ZMod 46179488366593) ^ 2 ^ 16 = ((43003483782906 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s15]
    exact zmod_sq_step (by norm_num)
  have s17 : (2 : ZMod 46179488366593) ^ 2 ^ 17 = ((12296445842333 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s16]
    exact zmod_sq_step (by norm_num)
  have s18 : (2 : ZMod 46179488366593) ^ 2 ^ 18 = ((4083526170261 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s17]
    exact zmod_sq_step (by norm_num)
  have s19 : (2 : ZMod 46179488366593) ^ 2 ^ 19 = ((8964053667787 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s18]
    exact zmod_sq_step (by norm_num)
  have s20 : (2 : ZMod 46179488366593) ^ 2 ^ 20 = ((45840580781774 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s19]
    exact zmod_sq_step (by norm_num)
  have s21 : (2 : ZMod 46179488366593) ^ 2 ^ 21 = ((24618353990046 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s20]
    exact zmod_sq_step (by norm_num)
  have s22 : (2 : ZMod 46179488366593) ^ 2 ^ 22 = ((26394528855115 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s21]
    exact zmod_sq_step (by norm_num)
  have s23 : (2 : ZMod 46179488366593) ^ 2 ^ 23 = ((15974775408033 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s22]
    exact zmod_sq_step (by norm_num)
  have s24 : (2 : ZMod 46179488366593) ^ 2 ^ 24 = ((4268762501562 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s23]
    exact zmod_sq_step (by norm_num)
  have s25 : (2 : ZMod 46179488366593) ^ 2 ^ 25 = ((6370128346161 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s24]
    exact zmod_sq_step (by norm_num)
  have s26 : (2 : ZMod 46179488366593) ^ 2 ^ 26 = ((3959354400238 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s25]
    exact zmod_sq_step (by norm_num)
  have s27 : (2 : ZMod 46179488366593) ^ 2 ^ 27 = ((19323171221951 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s26]
    exact zmod_sq_step (by norm_num)
  have s28 : (2 : ZMod 46179488366593) ^ 2 ^ 28 = ((38353574019963 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s27]
    exact zmod_sq_step (by norm_num)
  have s29 : (2 : ZMod 46179488366593) ^ 2 ^ 29 = ((6694621938276 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s28]
    exact zmod_sq_step (by norm_num)
  have s30 : (2 : ZMod 46179488366593) ^ 2 ^ 30 = ((35969968943266 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s29]
    exact zmod_sq_step (by norm_num)
  have s31 : (2 : ZMod 46179488366593) ^ 2 ^ 31 = ((29623620067852 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s30]
    exact zmod_sq_step (by norm_num)
  have s32 : (2 : ZMod 46179488366593) ^ 2 ^ 32 = ((6361985867857 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s31]
    exact zmod_sq_step (by norm_num)
  have s33 : (2 : ZMod 46179488366593) ^ 2 ^ 33 = ((23910275205453 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s32]
    exact zmod_sq_step (by norm_num)
  have s34 : (2 : ZMod 46179488366593) ^ 2 ^ 34 = ((25433927423930 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s33]
    exact zmod_sq_step (by norm_num)
  have s35 : (2 : ZMod 46179488366593) ^ 2 ^ 35 = ((31057378126373 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s34]
    exact zmod_sq_step (by norm_num)
  have s36 : (2 : ZMod 46179488366593) ^ 2 ^ 36 = ((24689038998232 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s35]
    exact zmod_sq_step (by norm_num)
  have s37 : (2 : ZMod 46179488366593) ^ 2 ^ 37 = ((30041667640666 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s36]
    exact zmod_sq_step (by norm_num)
  have s38 : (2 : ZMod 46179488366593) ^ 2 ^ 38 = ((33713464306378 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s37]
    exact zmod_sq_step (by norm_num)
  have s39 : (2 : ZMod 46179488366593) ^ 2 ^ 39 = ((46179488366592 : ℕ) : ZMod 46179488366593) := by
    rw [pow_succ, pow_mul, s38]
    exact zmod_sq_step (by norm_num)
  exact s39

private theorem k_fermat_39 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hd : 2 ^ 2 ^ 39 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have gF : 46179488366593 ∈ P :=
    S2 46179488366593 cert_46179488366593 (by norm_num) (hnz (by norm_num)) (dvd_F39.trans hd)
  have g263 : 263 ∈ P :=
    S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 46179488366593 gF (by norm_num)
  exact absurd
    (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 46179488366593 gF 263 g263 (by norm_num) (by norm_num))
    (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2.H1 := by
  intro n h hiff he h39
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, ha] at E
  have h39' : padicValNat 2 n % (2 * 2 ^ 39) = 2 ^ 39 := by
    simpa [show 2 * 2 ^ 39 = 2 ^ 40 from by norm_num] using h39
  exact k_fermat_39 hP E (two_pow_add_one_dvd_of_odd_mul h39')
