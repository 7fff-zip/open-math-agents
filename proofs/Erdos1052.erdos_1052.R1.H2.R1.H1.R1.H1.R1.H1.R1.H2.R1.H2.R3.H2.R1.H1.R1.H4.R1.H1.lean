import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H1

Proves hypothesis `H1` of reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1`:
no unitary perfect number `n = 2 ^ m * 3 ^ 7 * (simple odd primes)` exists with `m = 4 mod 8`,
`128 <= m`, and the divisibility assumptions of `H1` (giving `A = 127`).

Closed by a certified recursive frontier search with incremental open-prime/3-ledger tracking,
a Mersenne-tight tail bound, and a 3-tier primorial `Nat.gcd` filter checked by the Lean kernel.
-/

namespace OMA.P_Erdos1052_z3_e7_H4_R1_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1 (hK37 seventeen_dvd sum_v3_le_seven fprod3)

-- Section 1. Low-memory kernel-primitive checker with 3-tier Nat.gcd primorial filter.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def smallPrimes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]

def mersennes : List ℕ :=
  [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def memL (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => Nat.beq a v || memL v t

def hasFactor (v : ℕ) : List ℕ → Bool
  | [] => false
  | f :: t => (Nat.blt 1 f && Nat.blt f v && Nat.beq (v % f) 0) || hasFactor v t

def filterO (y1 : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: t => if Nat.beq (y1 % c) 0 then filterO y1 t else c :: filterO y1 t

def v3 (n : ℕ) : ℕ :=
  if Nat.beq (n % 9) 0 then 2
  else if Nat.beq (n % 3) 0 then 1
  else 0

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v ||
  (Nat.blt 7 v && Nat.blt 1 (Nat.gcd v 105)) ||
  (Nat.blt 47 v && Nat.blt 1 (Nat.gcd v 307444891294245705)) ||
  (Nat.blt 499 v && Nat.blt 1 (Nat.gcd v 62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445)) ||
  hasFactor v F || memL v X || memL v Y

def findMersenne (X Y : List ℕ) (N : ℕ) : List ℕ → ℕ
  | [] => if Nat.ble 2305843009213693952 N then N else 2305843009213693952
  | m :: t => if Nat.ble N m && !(memL m X) && !(memL m Y) then m else findMersenne X Y N t

def nextMersenne (X Y : List ℕ) (N : ℕ) : ℕ :=
  findMersenne X Y N mersennes

def openNum (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t =>
      let b := 2 * c - 1
      ((if Nat.ble N b then b else N) + 1) * openNum N t

def openDen (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t =>
      let b := 2 * c - 1
      ((if Nat.ble N b then b else N) - 1) * openDen N t

structure Frame where
  X : List ℕ
  Y : List ℕ
  O : List ℕ
  sp : ℕ
  xp : ℕ
  ll : ℕ
  N : ℕ
  deriving DecidableEq

def Frame.setN (f : Frame) (N' : ℕ) : Frame :=
  { f with N := N' }

def Frame.incl (f : Frame) (y : ℕ) : Frame :=
  {
    X := y :: f.X
    Y := f.Y
    O := y :: filterO (y + 1) f.O
    sp := f.sp * (y + 1)
    xp := f.xp * y
    ll := f.ll - v3 (y + 1)
    N := f.N
  }

def Frame.excl (f : Frame) (y : ℕ) : Frame :=
  { f with Y := y :: f.Y }

def checkJ (f : Frame) (F : List ℕ) (N' d : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
      let w := 3 ^ j * d
      (Nat.blt f.N w || candOk f.X f.Y F N' (2 ^ (Nat.log2 (f.N / w) + 1) * w - 1)) &&
      checkJ f F N' d j

def checkSubProds (f : Frame) (F : List ℕ) (N' : ℕ) : List ℕ → ℕ → Bool
  | [], d => checkJ f F N' d (f.ll + 1)
  | c :: t, d =>
      checkSubProds f F N' t d &&
      (Nat.blt f.N (c * d) || checkSubProds f F N' t (c * d))

def winOk (f : Frame) (F : List ℕ) (N' : ℕ) : Bool :=
  Nat.blt N' (2 * f.N) && checkSubProds f F N' f.O 1

def upOk (f : Frame) : Bool :=
  Nat.ble (4374 * f.xp) (2188 * f.sp)

def lowOk (f : Frame) : Bool :=
  Nat.ble 5 f.N &&
    let M := nextMersenne f.X f.Y f.N
    let mz := if Nat.ble 5 f.N then f.N else 5
    Nat.blt (744537818823013358057863641060708846667916 * f.sp * (M + 1) * openNum f.N f.O * (mz + 1) ^ f.ll)
      (1488395072912184839188800532906554156908544 * f.xp * (M - 3) * openDen f.N f.O * (mz - 1) ^ f.ll)

inductive T where
  | u : T
  | l : T
  | e : T → T
  | d : List ℕ → T → T
  | s : ℕ → T → T → T
  | b : ℕ → List ℕ → T → T → T

def chk : T → Frame → Bool
  | T.u, f => upOk f
  | T.l, f => lowOk f
  | T.e t, f =>
      let N' := 2 * f.N - 1
      winOk f [] N' && chk t (f.setN N')
  | T.d F t, f =>
      let N' := 2 * f.N - 1
      winOk f F N' && chk t (f.setN N')
  | T.s p t1 t2, f =>
      (Nat.beq p f.N || winOk f [] p) &&
        let f' := f.setN p
        !(memL p f'.X) && Nat.ble (v3 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)
  | T.b p F t1 t2, f =>
      (Nat.beq p f.N || winOk f F p) &&
        let f' := f.setN p
        !(memL p f'.X) && Nat.ble (v3 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)

-- Section 2. Context and frame invariant.

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hm : 128 ≤ m

def Frame.Holds (P : Finset ℕ) (f : Frame) : Prop :=
  (∀ x ∈ f.X, x ∈ P) ∧
  f.X.Nodup ∧
  (∀ y ∈ f.Y, y ∉ P) ∧
  (∀ p ∈ P, p < f.N → p ∈ f.X) ∧
  (∀ c ∈ f.O, c ∈ f.X) ∧
  f.O.Nodup ∧
  (∀ c ∈ f.X, (∀ x ∈ f.X, ¬ c ∣ x + 1) → (∃ p ∈ P, c ∣ p + 1) → c ∈ f.O) ∧
  f.sp = succProd f.X ∧
  f.xp = f.X.prod ∧
  (∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ f.X) → ¬ 3 ^ (f.ll + 1) ∣ ∏ q ∈ T, (q + 1))

-- Section 3. Elementary lemmas.

private theorem memL_eq_true (v : ℕ) : ∀ l : List ℕ, memL v l = true ↔ v ∈ l
  | [] => by simp [memL]
  | a :: t => by
    simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_eq_true v t]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

private theorem mem_filterO (y1 : ℕ) : ∀ (l : List ℕ) (c : ℕ), c ∈ filterO y1 l ↔ c ∈ l ∧ ¬ c ∣ y1
  | [], _ => by simp [filterO]
  | a :: t, c => by
    unfold filterO
    by_cases hd : a ∣ y1
    · have hbeq : Nat.beq (y1 % a) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      rw [hbeq, if_pos rfl, mem_filterO y1 t c]
      constructor
      · intro h; exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro ⟨hm, hnd⟩
        rcases List.mem_cons.mp hm with rfl | ht
        · exact absurd hd hnd
        · exact ⟨ht, hnd⟩
    · have hbeq : Nat.beq (y1 % a) 0 = false := by
        cases h : Nat.beq (y1 % a) 0
        · rfl
        · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) hd
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_filterO y1 t c]
      constructor
      · rintro (rfl | ⟨ht, hnd⟩)
        · exact ⟨Or.inl rfl, hd⟩
        · exact ⟨Or.inr ht, hnd⟩
      · rintro ⟨rfl | ht, hnd⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, hnd⟩

private theorem nodup_filterO (y1 : ℕ) : ∀ l : List ℕ, l.Nodup → (filterO y1 l).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hn => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    unfold filterO
    split_ifs
    · exact nodup_filterO y1 t ht
    · exact List.nodup_cons.mpr ⟨fun h => ha ((mem_filterO y1 t a).mp h).1, nodup_filterO y1 t ht⟩

private theorem v3_dvd (n : ℕ) : 3 ^ v3 n ∣ n := by
  unfold v3
  split_ifs with h1 h2
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)
  · simp

private theorem incl_holds {P : Finset ℕ} {f : Frame} (h : f.Holds P) (y : ℕ)
    (hyP : y ∈ P) (hyX : y ∉ f.X) (hyll : v3 (y + 1) ≤ f.ll) : (f.incl y).Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.incl]
  refine ⟨?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact hXP x hx
  · intro p hp hpN
    exact List.mem_cons_of_mem _ (hcl p hp hpN)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hOX c ((mem_filterO (y + 1) f.O c).mp hc).1)
  · refine List.nodup_cons.mpr ⟨fun hyO => hyX (hOX y ((mem_filterO (y + 1) f.O y).mp hyO).1), nodup_filterO _ _ hOn⟩
  · intro c hc hno hex
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ((mem_filterO (y + 1) f.O c).mpr ⟨?_, hno y List.mem_cons_self⟩)
      exact hOcov c hc (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hex
  · simp [succProd, hsp, mul_comm]
  · simp [hxp, mul_comm]
  · intro T hTP hTX hdvd
    have hyT : y ∉ T := fun h => hTX y h List.mem_cons_self
    have hTsub : insert y T ⊆ P := Finset.insert_subset hyP hTP
    have hTX' : ∀ q ∈ insert y T, q ∉ f.X := fun q hq => by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hyX
      · exact fun h => hTX q hq (List.mem_cons_of_mem _ h)
    have hmul := Nat.mul_dvd_mul (v3_dvd (y + 1)) hdvd
    rw [← pow_add, show v3 (y + 1) + (f.ll - v3 (y + 1) + 1) = f.ll + 1 by omega,
      ← Finset.prod_insert (f := fun q => q + 1) hyT] at hmul
    exact hled (insert y T) hTsub hTX' hmul

private theorem excl_holds {P : Finset ℕ} {f : Frame} (h : f.Holds P) (y : ℕ)
    (hyP : y ∉ P) : (f.excl y).Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.excl]
  refine ⟨hXP, hXn, ?_, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hyP
  · exact hY x hx

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w)
    (h1 : N < t) (h2 : t < 2 * N) : 2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. Window extension.

private theorem not_prime_of_hasFactor {v : ℕ} (hv : v.Prime) :
    ∀ L : List ℕ, hasFactor v L = true → False
  | [], h => by simp [hasFactor] at h
  | f :: t, h => by
    simp only [hasFactor, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases h with ⟨⟨hf1, hfv⟩, hmod⟩ | ht
    · rcases (Nat.dvd_prime hv).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact not_prime_of_hasFactor hv t ht

private theorem le_of_prime_dvd_prod {v B : ℕ} (hv : v.Prime) :
    ∀ L : List ℕ, (∀ x ∈ L, 0 < x ∧ x ≤ B) → v ∣ L.prod → v ≤ B
  | [], _, h => by
      rw [List.prod_nil, Nat.dvd_one] at h
      exact absurd h hv.ne_one
  | x :: t, hL, h => by
      rw [List.prod_cons] at h
      rcases hv.dvd_mul.mp h with hx | ht
      · exact (Nat.le_of_dvd (hL x List.mem_cons_self).1 hx).trans (hL x List.mem_cons_self).2
      · exact le_of_prime_dvd_prod hv t (fun y hy => hL y (List.mem_cons_of_mem _ hy)) ht

private theorem not_prime_of_gcd {v P B : ℕ} (hv : v.Prime) (hB : B < v)
    (L : List ℕ) (hP : P = L.prod) (hL : ∀ x ∈ L, 0 < x ∧ x ≤ B) (hg : 1 < Nat.gcd v P) : False := by
  rcases (Nat.dvd_prime hv).mp (Nat.gcd_dvd_left v P) with h1 | hEq
  · omega
  · have hle := le_of_prime_dvd_prod hv L hL (hP ▸ hEq ▸ Nat.gcd_dvd_right v P)
    omega

private theorem hM7 : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide +kernel
private theorem hL7 : ∀ x ∈ ([3, 5, 7] : List ℕ), 0 < x ∧ x ≤ 7 := by decide
private theorem hM47 : (307444891294245705 : ℕ) = ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).prod := by decide +kernel
private theorem hL47 : ∀ x ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), 0 < x ∧ x ≤ 47 := by decide
private theorem hM499 : (62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445 : ℕ) = smallPrimes.prod := by decide +kernel
private theorem hL499 : ∀ x ∈ smallPrimes, 0 < x ∧ x ≤ 499 := by decide

private theorem checkJ_spec (f : Frame) (F : List ℕ) (N' d : ℕ) :
    ∀ (k j : ℕ), checkJ f F N' d k = true → j < k →
      f.N < 3 ^ j * d ∨ candOk f.X f.Y F N' (2 ^ (Nat.log2 (f.N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1) = true
  | 0, _, _, hj => by omega
  | k + 1, j, hchk, hj => by
    simp only [checkJ, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hchk
    by_cases hjk : j = k
    · subst hjk; exact hchk.1
    · exact checkJ_spec f F N' d k j hchk.2 (by omega)

private theorem checkSubProds_spec (f : Frame) (F : List ℕ) (N' : ℕ) :
    ∀ (l : List ℕ) (acc d : ℕ), (∀ c ∈ l, c.Prime) →
      checkSubProds f F N' l acc = true → d ∣ l.prod →
      f.N < d * acc ∨ checkJ f F N' (d * acc) (f.ll + 1) = true
  | [], acc, d, _, hchk, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd, one_mul]
    exact Or.inr hchk
  | c :: t, acc, d, hl, hchk, hd => by
    simp only [checkSubProds, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hchk
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ t.prod := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
      have hd'pos : 0 < d' := Nat.pos_of_dvd_of_pos hd' (List.prod_pos fun x hx => (ht x hx).pos)
      rcases hchk.2 with hgt | hsub
      · left
        have h1 : c * acc ≤ d' * (c * acc) := Nat.le_mul_of_pos_left _ hd'pos
        have h2 : d' * (c * acc) = c * d' * acc := by ring
        omega
      · have hres := checkSubProds_spec f F N' t (c * acc) d' ht hsub hd'
        rwa [show d' * (c * acc) = c * d' * acc by ring] at hres
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact checkSubProds_spec f F N' t acc d ht hchk.1 (Nat.Coprime.dvd_of_dvd_mul_right hcop hd)

private theorem extend_holds {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (F : List ℕ) (N' : ℕ) (hchk : winOk f F N' = true) : (f.setN N').Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.setN]
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_, hOX, hOn, hOcov, hsp, hxp, hled⟩
  by_cases hpN : p < f.N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, Nat.blt_eq] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ f.O := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ f.X := hcl c hcP (by omega)
    refine hOcov c hcX (fun x hx hcx => ?_) ⟨p, hp, hcp⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ f.O.prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hchkJ := checkSubProds_spec f F N' f.O 1 d
    (fun c hc => (C.hP c (hXP c (hOX c hc))).1) hall hdD
  rw [mul_one] at hchkJ
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < f.ll + 1 := by
    by_contra hj
    have h1 : 3 ^ (f.ll + 1) ∣ ∏ q ∈ ({p} : Finset ℕ), (q + 1) := by
      rw [Finset.prod_singleton]
      exact (pow_dvd_pow 3 (by omega)).trans hjdvd
    exact hled {p} (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX) h1
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ f.N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  rcases hchkJ with hNd | hchkJ
  · have hd_le : d ≤ 3 ^ j * d := Nat.le_mul_of_pos_left d (by positivity)
    omega
  rcases checkJ_spec f F N' d (f.ll + 1) j hchkJ hjL with hlt | h1
  · omega
  · have hv : 2 ^ (Nat.log2 (f.N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, memL_eq_true] at h1
    rcases h1 with (((((h1 | ⟨hb, hg⟩) | ⟨hb, hg⟩) | ⟨hb, hg⟩) | h1) | h1) | h1
    · omega
    · exact not_prime_of_gcd hpp hb [3, 5, 7] hM7 hL7 hg
    · exact not_prime_of_gcd hpp hb [3,5,7,11,13,17,19,23,29,31,37,41,43,47] hM47 hL47 hg
    · exact not_prime_of_gcd hpp hb smallPrimes hM499 hL499 hg
    · exact not_prime_of_hasFactor hpp F h1
    · exact hpX h1
    · exact hY p h1 hp

-- Section 5. Mersenne-tight lower bound and upper contradiction.

private theorem not_prime_of_dvd {a b : ℕ} (ha : 1 < a) (hab : a < b) (hd : a ∣ b) : ¬ b.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem not_prime_mersenne_even {k : ℕ} (hk : 4 ≤ k) (he : k % 2 = 0) : ¬ (2 ^ k - 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have h4 : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have h3 : 3 ∣ 2 ^ (2 * t) - 1 := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have hmod := h4 t
    have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlt : 3 < 2 ^ (2 * t) - 1 := by
    have : 2 ^ 4 ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact not_prime_of_dvd (by norm_num) hlt h3

private theorem mersenne_mem_of_lt_62 {k : ℕ} (hk : k < 62) (hp : (2 ^ k - 1).Prime) :
    2 ^ k - 1 ∈ mersennes := by
  by_cases he : k % 2 = 0 ∧ 4 ≤ k
  · exact absurd hp (not_prime_mersenne_even he.2 he.1)
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 ∨ k = 31 ∨ k = 33 ∨ k = 35 ∨ k = 37 ∨ k = 39 ∨ k = 41 ∨ k = 43 ∨ k = 45 ∨ k = 47 ∨ k = 49 ∨ k = 51 ∨ k = 53 ∨ k = 55 ∨ k = 57 ∨ k = 59 ∨ k = 61 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hp
  · norm_num at hp
  · decide
  · decide
  · decide
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 23) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 233) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 223) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 13367) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 431) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 2351) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 127) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 6361) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 179951) (by norm_num) (by norm_num) (by norm_num))
  · decide

private theorem findMersenne_ge (X Y : List ℕ) (N : ℕ) : ∀ l : List ℕ, N ≤ findMersenne X Y N l
  | [] => by
    unfold findMersenne
    split_ifs with h
    · exact le_rfl
    · have : ¬ 2305843009213693952 ≤ N := fun hle => h (Nat.ble_eq.mpr hle)
      omega
  | m :: t => by
    unfold findMersenne
    split_ifs with h
    · simp only [Bool.and_eq_true, Nat.ble_eq] at h
      exact h.1.1
    · exact findMersenne_ge X Y N t

private theorem nextMersenne_ge (X Y : List ℕ) (N : ℕ) : N ≤ nextMersenne X Y N :=
  findMersenne_ge X Y N mersennes

private theorem findMersenne_le_of_mem (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q)
    (hqX : q ∉ X) (hqY : q ∉ Y) :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → q ∈ l → findMersenne X Y N l ≤ q
  | [], _, hm => by cases hm
  | m :: t, hpw, hm => by
    obtain ⟨hmle, htpw⟩ := List.pairwise_cons.mp hpw
    unfold findMersenne
    split_ifs with h
    · rcases List.mem_cons.mp hm with rfl | ht
      · exact le_rfl
      · exact hmle q ht
    · rcases List.mem_cons.mp hm with rfl | ht
      · exfalso
        apply h
        have hb1 : Nat.ble N q = true := Nat.ble_eq.mpr hqN
        have hb2 : memL q X = false := by
          cases hx : memL q X
          · rfl
          · exact absurd ((memL_eq_true q X).mp hx) hqX
        have hb3 : memL q Y = false := by
          cases hy : memL q Y
          · rfl
          · exact absurd ((memL_eq_true q Y).mp hy) hqY
        simp [hb1, hb2, hb3]
      · exact findMersenne_le_of_mem X Y N q hqN hqX hqY t htpw ht

private theorem findMersenne_le_bound (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q)
    (hqB : 2305843009213693952 ≤ q) :
    ∀ l : List ℕ, (∀ m ∈ l, m ≤ 2305843009213693952) → findMersenne X Y N l ≤ q
  | [], _ => by
    unfold findMersenne
    split_ifs <;> omega
  | m :: t, hle => by
    unfold findMersenne
    split_ifs
    · exact (hle m List.mem_cons_self).trans hqB
    · exact findMersenne_le_bound X Y N q hqN hqB t fun x hx => hle x (List.mem_cons_of_mem _ hx)

private theorem mersennes_pairwise : mersennes.Pairwise (· ≤ ·) := by decide
private theorem mersennes_le_bound : ∀ m ∈ mersennes, m ≤ 2305843009213693952 := by decide

private theorem nextMersenne_le {X Y : List ℕ} {N q : ℕ} (hq : q.Prime)
    (hqN : N ≤ q) (hqX : q ∉ X) (hqY : q ∉ Y) (hpow : ∃ k, q + 1 = 2 ^ k) :
    nextMersenne X Y N ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have hqeq : q = 2 ^ k - 1 := by omega
  by_cases h62 : k < 62
  · have hmem : q ∈ mersennes := hqeq ▸ mersenne_mem_of_lt_62 h62 (hqeq ▸ hq)
    exact findMersenne_le_of_mem X Y N q hqN hqX hqY mersennes mersennes_pairwise hmem
  · have hbig : 2305843009213693952 ≤ q := by
      have : 2 ^ 62 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact findMersenne_le_bound X Y N q hqN hbig mersennes mersennes_le_bound

private theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (hchk : upOk f = true) : False := by
  obtain ⟨hXP, hXn, -, -, -, -, -, hsp, hxp, -⟩ := h
  simp only [upOk, Nat.ble_eq] at hchk
  rw [hsp, hxp] at hchk
  have hsub : f.X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 : (∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X = ∏ p ∈ P, (p + 1) := by
    rw [← Finset.prod_sdiff hsub]
    congr 1
    rw [List.prod_toFinset _ hXn]
    rfl
  have h2 : (∏ p ∈ P \ f.X.toFinset, p) * f.X.prod = ∏ p ∈ P, p := by
    rw [← Finset.prod_sdiff hsub]
    congr 1
    simpa using (List.prod_toFinset (f := id) hXn).symm
  have hQ : ∏ p ∈ P \ f.X.toFinset, p ≤ ∏ p ∈ P \ f.X.toFinset, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have hpos : 0 < ∏ p ∈ P \ f.X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd f.X := List.prod_pos fun y hy => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact Nat.succ_pos x
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod)
        = 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, p) * (4374 * f.X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (2188 * succProd f.X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (2188 * succProd f.X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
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

private theorem if_ble_eq_max (a b : ℕ) : (if Nat.ble a b then b else a) = max a b := by
  split_ifs with h
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm
  · have : ¬ a ≤ b := fun hab => h (Nat.ble_eq.mpr hab)
    exact (max_eq_left (by omega)).symm

private theorem openDen_pos (N : ℕ) (hN : 5 ≤ N) : ∀ O : List ℕ, 0 < openDen N O
  | [] => by simp [openDen]
  | c :: t => by
    rw [openDen, if_ble_eq_max]
    exact Nat.mul_pos (by omega) (openDen_pos N hN t)

private theorem open_prod_eq (N : ℕ) (hN : 5 ≤ N) : ∀ O : List ℕ, O.Nodup →
    ∏ c ∈ O.toFinset, (((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1) =
      (openNum N O : ℚ) / (openDen N O : ℚ)
  | [], _ => by simp [openNum, openDen]
  | c :: t, hn => by
    obtain ⟨hc, ht⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hc), open_prod_eq N hN t ht]
    rw [openNum, openDen, if_ble_eq_max]
    have h1 : 1 ≤ max N (2 * c - 1) := by omega
    have hsub : ((max N (2 * c - 1) - 1 : ℕ) : ℚ) = ((max N (2 * c - 1) : ℕ) : ℚ) - 1 :=
      Nat.cast_sub h1
    have hpos1 : (0 : ℚ) < ((max N (2 * c - 1) : ℕ) : ℚ) - 1 := by
      have : (5 : ℚ) ≤ (max N (2 * c - 1) : ℕ) := by exact_mod_cast (by omega : 5 ≤ max N (2 * c - 1))
      linarith
    have hpos2 : (0 : ℚ) < (openDen N t : ℚ) := by exact_mod_cast openDen_pos N hN t
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]
    field_simp

private theorem one_le_finset_prod {α : Type*} {s : Finset α} {f : α → ℚ}
    (h1 : ∀ x ∈ s, (1 : ℚ) ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1a := h1 a (Finset.mem_insert_self a t)
    have h1t := ih fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    nlinarith

private theorem prod_le_prod_of_subset_one_le {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, (1 : ℚ) ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : (0 : ℚ) ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hdiff : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := one_le_finset_prod fun x hx => h1 x (Finset.sdiff_subset hx)
  rw [← Finset.prod_sdiff hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hdiff hs0

private theorem final_ineq {S Pi M ON OD mz ll : ℕ}
    (hM : 5 ≤ M) (hPi : 0 < Pi) (hOD : 0 < OD) (hmz : 5 ≤ mz)
    (h : 744537818823013358057863641060708846667916 * S * (M + 1) * ON * (mz + 1) ^ ll <
      1488395072912184839188800532906554156908544 * Pi * (M - 3) * OD * (mz - 1) ^ ll) :
    (1 + 1 / (2 : ℚ) ^ 128) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((ON : ℚ) / OD) * (((mz : ℚ) + 1) / ((mz : ℚ) - 1)) ^ ll *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) < 2 := by
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  have hM3 : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := Nat.cast_sub (by omega)
  have hmz1 : ((mz - 1 : ℕ) : ℚ) = (mz : ℚ) - 1 := Nat.cast_sub (by omega)
  push_cast at hq
  rw [hM3, hmz1] at hq
  have hMpos : (0 : ℚ) < (M : ℚ) - 3 := by
    have : (5 : ℚ) ≤ M := by exact_mod_cast hM
    linarith
  have hmzpos : (0 : ℚ) < (mz : ℚ) - 1 := by
    have : (5 : ℚ) ≤ mz := by exact_mod_cast hmz
    linarith
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hODq : (0 : ℚ) < OD := by exact_mod_cast hOD
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((ON : ℚ) / OD) * (((mz : ℚ) + 1) / ((mz : ℚ) - 1)) ^ ll *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) =
      (744537818823013358057863641060708846667916 * S * (M + 1) * ON * ((mz : ℚ) + 1) ^ ll) /
        ((1488395072912184839188800532906554156908544 / 2 : ℚ) * Pi * ((M : ℚ) - 3) * OD * ((mz : ℚ) - 1) ^ ll) := by
    rw [div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

private theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (hchk : lowOk f = true) : False := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  simp only [lowOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  rw [hsp, hxp] at hnum
  have hmz_eq : (if 5 ≤ f.N then f.N else 5) = max f.N 5 := by split_ifs <;> omega
  rw [hmz_eq] at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hn3 : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∉ f.X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ f.X), f.N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hn3 hcN, C.s1 _ hc hc2 (hn3 hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ f.X), g q ∈ P.filter (fun p => p ∉ f.X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ f.X)).card
    (P.filter (fun p => p ∉ f.X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ f.X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ f.X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ f.X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ f.X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ f.O := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ f.X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine hOcov (g q) hcX (fun x hx hcx => ?_) ⟨q, hqP, (hg q).1⟩
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ) := by
    have hstep1 : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ q ∈ R.filter (fun q => g q ≠ 1),
          (((max f.N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * g q - 1) : ℕ) : ℚ) - 1) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, -, -, -, h2c⟩ := hgp q (hRP q hqR) h1
      have hqN := hQN q (hRQ q hqR)
      exact B_anti (by omega) (max_le hqN (by omega))
    have hinj : Set.InjOn g ((R.filter (fun q => g q ≠ 1) : Finset ℕ) : Set ℕ) := by
      intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    have hstep2 : ∏ q ∈ R.filter (fun q => g q ≠ 1),
        (((max f.N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * g q - 1) : ℕ) : ℚ) - 1) =
        ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) :=
      (Finset.prod_image (f := fun c => (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1))
        (fun a ha b hb he => hinj ha hb he)).symm
    have hsub : (R.filter (fun q => g q ≠ 1)).image g ⊆ f.O.toFinset := by
      intro c hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact List.mem_toFinset.mpr (hA q hqR h1)
    have hstep3 : ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
        (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) ≤
        ∏ c ∈ f.O.toFinset,
          (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) := by
      refine prod_le_prod_of_subset_one_le hsub fun c _ => ?_
      have hc2 : (2 : ℚ) ≤ (max f.N (2 * c - 1) : ℕ) := by exact_mod_cast (by omega : 2 ≤ max f.N (2 * c - 1))
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [← open_prod_eq f.N hN5 f.O hOn]
    exact (hstep1.trans_eq hstep2).trans hstep3
  set Bset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)
  have hBsub : Bset ⊆ P := fun q hq => hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ Bset, q ∉ f.X := fun q hq => hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hcardB : Bset.card ≤ f.ll := by
    by_contra hgt
    have hpow : 3 ^ Bset.card ∣ ∏ q ∈ Bset, (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact hled Bset hBsub hBX ((pow_dvd_pow 3 (by omega : f.ll + 1 ≤ Bset.card)).trans hpow)
  have hmz5 : 5 ≤ max f.N 5 := by omega
  have hBmz : (1 : ℚ) ≤ ((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ) := by
    have : (5 : ℚ) ≤ (max f.N 5 : ℕ) := by exact_mod_cast hmz5
    rw [le_div_iff₀ (by linarith)]; linarith
  have hprodB : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ)) ^ f.ll := by
    have h1 : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ _q ∈ Bset, (((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ)) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) fun q hq => ?_
      have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq3 := (Finset.mem_filter.mp hq).2
      have hqN := hQN q (hRQ q hqR)
      have hq2 := two_mul_le (by norm_num) (by norm_num) (C.hP q (hRP q hqR)).1 (C.hP q (hRP q hqR)).2 hq3
      exact B_anti (by omega) (max_le hqN (by omega))
    rw [Finset.prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ hBmz hcardB)
  set Cset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1)
  have hpowC : ∀ q ∈ Cset, ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hzq (this ▸ hcd)
  have hM5 : 5 ≤ nextMersenne f.X f.Y f.N := hN5.trans (nextMersenne_ge f.X f.Y f.N)
  have hprodC : ∏ q ∈ Cset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3) := by
    refine tail_bound _ _ (nextMersenne f.X f.Y f.N) rfl (by omega) (fun q hq => ?_) (fun q hq q' hq' hlt => ?_)
    · have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hqP := hRP q hqR
      exact nextMersenne_le (C.hP q hqP).1 (hQN q (hRQ q hqR)) (hQX q (hRQ q hqR))
        (fun hqY => hY q hqY hqP) (hpowC q hq)
    · obtain ⟨k, hk⟩ := hpowC q hq
      obtain ⟨k', hk'⟩ := hpowC q' hq'
      have hkk : k < k' := by
        by_contra hge
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
        omega
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
      rw [pow_succ] at this
      omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
      (((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ)) ^ f.ll *
      (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    have hAB0 : (0 : ℚ) ≤ (openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hB0 : (0 : ℚ) ≤ (((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ)) ^ f.ll :=
      pow_nonneg (le_trans zero_le_one hBmz) _
    refine mul_le_mul (mul_le_mul hprodA hprodB ?_ hAB0) hprodC ?_ (mul_nonneg hAB0 hB0)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ f.X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ f.X) = f.X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ f.X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list f.X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hfin := final_ineq hM5 (List.prod_pos hXpos) (openDen_pos f.N hN5 f.O) hmz5 hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd f.X : ℚ) / (f.X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (2188 / 2187) * ((succProd f.X : ℚ) / (f.X.prod : ℚ)) *
        ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
        (((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ)) ^ f.ll *
        (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)) ≤
        (succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3))) :=
      mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (2188 / 2187) * ((succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 5 : ℕ) + 1 : ℚ) / ((max f.N 5 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Recursive tree soundness.

private theorem holds_cast {P : Finset ℕ} {f1 f2 : Frame} (heq : f1 = f2) (h : f1.Holds P) : f2.Holds P :=
  heq ▸ h

private theorem setN_self (f : Frame) : f.setN f.N = f := rfl

private theorem chk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (f : Frame), chk t f = true → f.Holds P → False
  | T.u, f, h, hf => up_kill C hf h
  | T.l, f, h, hf => low_kill C hf h
  | T.e t, f, h, hf => by
    simp only [chk, Bool.and_eq_true] at h
    exact chk_sound C t (f.setN (2 * f.N - 1)) h.2 (extend_holds C hf [] (2 * f.N - 1) h.1)
  | T.d F t, f, h, hf => by
    simp only [chk, Bool.and_eq_true] at h
    exact chk_sound C t (f.setN (2 * f.N - 1)) h.2 (extend_holds C hf F (2 * f.N - 1) h.1)
  | T.s p t1 t2, f, h, hf => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨hwin, ⟨⟨hpX, hpll⟩, ht1⟩, ht2⟩ := h
    have hpX' : p ∉ (f.setN p).X := fun hm => by
      have := (memL_eq_true p (f.setN p).X).mpr hm
      rw [hpX] at this; exact Bool.false_ne_true this
    have hf' : (f.setN p).Holds P := by
      rcases hwin with heq | hwin
      · rw [heq, setN_self]; exact hf
      · exact extend_holds C hf [] p hwin
    by_cases hpP : p ∈ P
    · exact chk_sound C t1 ((f.setN p).incl p) ht1 (incl_holds hf' p hpP hpX' hpll)
    · exact chk_sound C t2 ((f.setN p).excl p) ht2 (excl_holds hf' p hpP)
  | T.b p F t1 t2, f, h, hf => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨hwin, ⟨⟨hpX, hpll⟩, ht1⟩, ht2⟩ := h
    have hpX' : p ∉ (f.setN p).X := fun hm => by
      have := (memL_eq_true p (f.setN p).X).mpr hm
      rw [hpX] at this; exact Bool.false_ne_true this
    have hf' : (f.setN p).Holds P := by
      rcases hwin with heq | hwin
      · rw [heq, setN_self]; exact hf
      · exact extend_holds C hf F p hwin
    by_cases hpP : p ∈ P
    · exact chk_sound C t1 ((f.setN p).incl p) ht1 (incl_holds hf' p hpP hpX' hpll)
    · exact chk_sound C t2 ((f.setN p).excl p) ht2 (excl_holds hf' p hpP)

-- Section 7. Certified search trees.

section Trees
open T

set_option maxRecDepth 200000 in
private def tree_0 : T :=
  (s 8191 u (s 9931 u (s 15607 u (e (s 39727 u (s 40063 u (e (s 131071 (s 249727 (s 318007 (s 524287 (s 572311
  (s 1048573 (s 1144621 (e (s 4194271 l l)) (e l)) (s 1144621 (e l) (e l))) (s 1048573 (e l) (e l))) (s 572311
  (e (s 1144621 (e l) (e l))) (e (e l)))) (s 388111 (s 524287 (s 572311 (s 776221 (s 1048573 (s 1144621 (e (s
  4194271 l l)) (e (s 4194271 l l))) (s 1144621 (e (s 4194271 l l)) (e l))) (s 1048573 (s 1144621 (e (s
  3104887 l l)) (e l)) (s 1144621 (e l) (e l)))) (s 776221 (s 1048573 (e (s 2289247 l l)) (e l)) (s 1048573 (e
  l) (e l)))) (s 572311 (s 776221 (s 1144621 (e l) (e l)) (s 1144621 (e l) (e l))) (s 776221 (e l) (e l)))) (s
  524287 (s 572311 (s 1048573 (s 1144621 (e l) (e l)) (s 1144621 (e l) (e l))) (b 1048573 [887] (s 1261363 l
  (s 1397761 l (s 2289247 l l))) (s 1261363 l (s 1397761 l (s 2289247 l l))))) (s 572311 (e l) (d [887] l)))))
  (s 318007 (s 524287 (s 572311 (b 1048573 [967] (s 1144621 (d [739] l) (d [739] l)) (s 1144621 (d [739] l) (d
  [739] l))) (b 1048573 [967] (d [739] l) (d [739] l))) (s 572311 (d [967] l) (d [967] l))) (s 388111 (s
  524287 (s 572311 (s 776221 (b 1048573 [967] (s 1144621 (e l) (e l)) (s 1144621 (e l) (e l))) (b 1048573
  [967] (s 1144621 l l) (s 1144621 l l))) (s 776221 (b 1048573 [967] (e l) (e l)) (b 1048573 [967] (e l) (e
  l)))) (s 572311 (s 776221 l l) (s 776221 (d [967] l) (d [967] l)))) (s 524287 (s 572311 (b 1048573 [967] l
  l) (b 1048573 [887,967] (s 1261363 l l) (s 1261363 l l))) (s 572311 (d [967] l) (d [887,967] l)))))) (s
  249727 (s 318007 (s 524287 (s 572311 l (s 1048573 l l)) (s 572311 l l)) (s 388111 (s 524287 (s 572311 l (s
  776221 l l)) l) (s 524287 (s 572311 (s 1048573 l l) (b 1048573 [887] l l)) (s 572311 l (d [887] l))))) (s
  318007 (s 524287 (s 572311 l l) l) (s 388111 (s 524287 l l) (s 524287 (s 572311 l (b 1048573 [887,967] l l))
  l))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_0 : chk tree_0 (Frame.mk [5503,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3301,2503,1663,1117,3,19,47,103] [5503,313,127,1951,191,13] 24100964001594021413384952018370560 12056289525334793525322524425952515 0 5503) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_1 : T :=
  (s 131071 u (s 262111 (s 318007 u (s 388111 u (s 499423 (s 524221 u (s 524287 u (e (e (d [839,1583] (e (e (s
  30369763 l l)))))))) (s 524221 (s 524287 u (e (e (d [839,1583] (e (d [1447] (s 30369763 l l))))))) (s 524287
  (e (s 1048573 u (e (d [839,1583] (e (e (s 16777183 (s 30369763 l l) (s 30369763 l l)))))))) (e (e (d
  [839,1583] (e l))))))))) (s 318007 (s 499423 (s 524287 u (s 1048447 (e (s 2096893 u (d [839] (e (e (e (b
  63926143 [1367] (e l) (e l)))))))) (e (d [839] (e (e l)))))) (s 524287 (s 1048447 (s 1048573 u (s 2096893 u
  (d [839] (e (e (s 16777183 (e (s 47694991 (e l) (d [1367] l))) (e (s 47694991 l (d [1367] l))))))))) (s
  1048573 (e (d [839] (e (d [1531] (e (s 47694991 l (d [1367] l))))))) (e (d [839] (e (d [1531] l)))))) (s
  1048447 (e (s 2096893 (d [839] (e l)) (d [839] (e l)))) (e (d [839] l))))) (s 388111 (s 499423 (s 524287 u
  (s 776221 (s 1048447 u (e (d [839] (e (e (d [1531] l)))))) (s 1048447 (e (s 2096893 (b 3104887 [839] u (e (e
  (d [907] (e l))))) (b 3104887 [839] (e (s 6209773 (e (e (e l))) (e (e (e l))))) (e (e (d [907] l)))))) (e (b
  3104887 [839] (e (s 6209773 (e l) (e l))) (e l)))))) (s 524287 (s 776221 (s 1048447 u (s 1048573 u (e (d
  [839] (e (d [1531] (s 16777183 (e l) (e l)))))))) (s 1048447 (s 1048573 u (s 2096893 (b 3104887 [839] (e (s
  6209773 u (e (s 16777183 u (e (s 39079927 u (e (e (b 164102143 [653] (e (e (e (s 2147483647 l l)))) (b
  328203661 [2297] (e (s 656407321 (e l) (e l))) (e (e l)))))))))))) (e (e (b 16777183 [907] (e (s 39079927 l
  (e l))) (e (s 39079927 l l)))))) (b 3104887 [839] (e (s 6209773 (e (s 16777183 (e (s 39079927 l (e l))) (e
  (s 39079927 l l)))) (e (s 16777183 (e l) (e l))))) (e (e (b 16777183 [907] l l)))))) (s 1048573 (e (b
  3104887 [839] (e (s 6209773 (e (d [1531] (s 39079927 l l))) (e (d [1531] l)))) (e (e (d [907,1531] l))))) (e
  (b 3104887 [839] (e (s 6209773 (e l) (e l))) (e (e l))))))) (s 776221 (s 1048447 (e (s 2096893 (d [839] (e
  (e l))) (d [839] (e l)))) (e (d [839] (e l)))) (s 1048447 (e (s 2096893 (b 3104887 [839] (e l) (e l)) (b
  3104887 [839] (e l) (e l)))) (e (b 3104887 [839] l l)))))) (s 499423 (s 524287 (s 1048447 (s 1048573 (s
  2096893 u (d [839,1583] (e (e (s 30369763 l (d [1367] l)))))) (s 2096893 (d [839,1583] (e (e l))) (d
  [839,1583] (e (e l))))) (s 1048573 (e (d [839,1583] (e (d [1531] l)))) (e (d [839,1583] (e l))))) (s 1048447
  (e (s 2096893 (d [839,1583] (e l)) (d [839,1583] l))) (e (d [839,1583] l)))) (s 524287 (s 1048447 (s 1048573
  (s 2096893 (d [839,1583] (e l)) (d [839,1583] (e l))) (s 2096893 (d [839,1583] (e l)) (d [839,1583] l))) (s
  1048573 (e (d [839,1583] l)) (e (d [839,1583] l)))) (s 1048447 (e (s 2096893 (d [839,1583] l) (d [839,1583]
  l))) (e l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_1 : chk tree_1 (Frame.mk [71551,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [71551,15607,8191,313,127,191] 40060370942193117764497082813116089190318080 20039469488894158150304829221611788312721435 0 71551) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_2 : T :=
  (s 405781 u (s 499423 u (s 524287 u (s 776221 u (s 851863 u (s 1048447 u (e (s 3104887 (s 3445471 (s 4194271
  u (s 6209773 u (s 6492511 u (e (s 13631383 (d [1531] (e (e (e l)))) (b 25970047 [1531] (e (s 51940093 (s
  67108351 (e (e l)) (e (e l))) (s 67108351 (e (e l)) (e l)))) (e (s 67108351 (s 109051903 (e l) (d [14639]
  l)) (s 109051903 l l))))))))) (s 4194271 (s 6209773 (s 6492511 u (e (d [1531] (s 25970047 u (s 33554167 u (e
  (s 109051903 (e (s 220510207 u (e (d [547] (e (s 2147483647 (d [33601] (d [9241] l)) (d [33601] l))))))) (d
  [1123,14639] (s 220510207 (s 436204183 (d [631] (e (s 2147483647 (s 3489633463 l l) l))) (d [631] (e (s
  2147483647 l l)))) (s 436204183 (e (e l)) (e (e l)))))))))))) (s 6492511 (e (d [1531] (s 33554167 u (e (e (s
  220510207 (e (d [631] l)) (e (e l)))))))) (e (d [1531] (s 25970047 (s 33554167 (s 51940093 (e (e l)) (e l))
  (s 51940093 (e l) (e l))) (s 33554167 (e (s 109051903 l l)) (e (s 109051903 l l)))))))) (s 6209773 (s
  6492511 (e (d [1531] (e (s 67108351 (e l) (e l))))) (e (s 13631383 (d [1531] (e (e l))) (b 25970047 [1531]
  (e l) (e l))))) (s 6492511 (e (d [1531] (e l))) (e (s 13631383 (d [1531] (e l)) (b 25970047 [1531] l (e
  l)))))))) (s 3445471 (s 4194271 (s 6492511 (d [907] (d [1531] (s 33554167 (e (e (s 198712831 (e (s 397425661
  (e (s 1073733343 l l)) (e l))) (e (e l))))) (e (e (s 198712831 (e l) (e l))))))) (d [907] (d [1531] (s
  25970047 (s 33554167 (s 51940093 (e l) (e l)) (s 51940093 (e l) (e l))) (s 33554167 (e (s 109051903 l l)) (e
  l)))))) (s 6492511 (d [907] (d [1531] (e l))) (d [907] (s 13631383 (d [1531] l) (b 25970047 [1531] l (e
  l)))))) (s 4194271 (s 6492511 (d [907] (d [1531] (s 33554167 l l))) (d [907] (d [1531] l))) (s 6492511 (d
  [907] (d [1531] l)) (d [907] (s 13631383 (d [1531] l) (b 25970047 [1531] l l))))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_2 : chk tree_2 (Frame.mk [388111,131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,107671,15607,8191,13] 3066641200091734971141788552202187655169036412853944320 1534022832105224431381844160656601787915529070809902435 0 388111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_3 : T :=
  (s 405781 (s 524287 u (s 811561 u (s 1048447 u (e (s 3445471 (s 4194271 (e (d [1531] (d [887] (s 33554167 (e
  l) (e l))))) (e (d [1531] (b 33292033 [887] l l)))) (s 4194271 (e (d [1531] (d [887] l))) (e (d [1531]
  l)))))))) (s 499423 (s 524287 u (b 851863 [887] (e (e (s 3445471 u (s 4194271 u (d [953] (e (s 33292033 (s
  63926143 (d [4441] l) (d [4441] l)) (s 63926143 (s 67108351 (b 99356671 [4441] l (e l)) (b 99356671 [4441] l
  l)) (s 67108351 (b 99356671 [4441] l l) (b 99356671 [4441] l l)))))))))) (s 1048447 (s 1261363 u (s 2096893
  u (s 2542591 u (b 3445471 [1069] (s 4194271 u (e (b 13631383 [1667] u (s 20181823 (e (s 63926143 u (s
  67108351 u (e (s 161454583 (e (e (d [8941] (s 2147483647 l l)))) (e (e (d [8941] l)))))))) (b 33292033
  [4007] (s 63926143 (s 109038487 (e (d [3229] (e (e l)))) (s 109051903 (e (e (e (d [547] l)))) (e (e (s
  865592857 l l))))) (s 109038487 (e (d [3229] (e l))) (s 109051903 (e (e (e l))) (e (e l))))) (s 63926143 (s
  67108351 (s 99356671 (s 109038487 (d [1699] (d [3229] (s 536866807 (e l) (e l)))) (s 109051903 (d [1699] (e
  (s 536866807 (d [547] (e l)) (d [547] l)))) (d [1699] (e (s 536866807 (e l) (e l)))))) (s 109038487 (e (d
  [3229] (s 536866807 (e l) (e l)))) (s 109051903 (e (e (s 536866807 (d [547] l) (d [547] l)))) (e (e (s
  536866807 l l)))))) (s 99356671 (s 109038487 (d [1699] (d [3229] l)) (s 109051903 (d [1699] (e (e l))) (d
  [1699] (e l)))) (s 109038487 (e (d [3229] l)) (s 109051903 (e (e l)) (e (e l)))))) (s 67108351 (s 99356671
  (s 109038487 (d [1699] (d [3229] l)) (s 109051903 (d [1699] (e l)) (d [1699] (e l)))) (s 109038487 (e (d
  [3229] l)) (s 109051903 (e (e l)) (e (e l))))) (s 99356671 (s 109038487 (d [1699] (d [3229] l)) (s 109051903
  (d [1699] (e l)) (d [1699] (e l)))) (s 109038487 (e (d [3229] l)) (s 109051903 (e (e l)) (e (e l))))))))))))
  (s 4194271 (e (d [1667] (s 20181823 (s 33554167 (s 63926143 (e (s 161454583 (s 220510207 (e (d [631] (s
  1073733343 (e l) (e l)))) (e (e l))) (s 220510207 (e (d [631] l)) (e (e l))))) (e (s 161454583 (s 220510207
  (e l) (e l)) (s 220510207 (e l) (e l))))) (s 63926143 (e (s 161454583 (s 220510207 (e l) (e l)) (s 220510207
  l l))) (e (s 161454583 l l)))) (b 33554167 [4007] (s 63926143 (b 99356671 [4441] (s 109038487 (d [1699] l)
  (s 109051903 (d [1699] (s 220510207 (e l) (e l))) (d [1123,1699] l))) (s 109038487 (e l) (s 109051903 (e (s
  220510207 (e l) (e l))) (d [1123] l)))) (b 99356671 [4441] (s 109038487 (d [1699] l) (s 109051903 (d [1699]
  l) (d [1123,1699] l))) (s 109038487 (e l) (s 109051903 (e l) (d [1123] l))))) (s 63926143 (b 99356671 [4441]
  (s 109038487 l (s 109051903 (d [1699] l) (d [1123,1699] l))) (s 109038487 (e l) (s 109051903 (e l) (d [1123]
  l)))) (b 99356671 [4441] (s 109038487 l l) (s 109038487 l (s 109051903 (e l) (d [1123] l))))))))) (e (b
  13631383 [1667] (e (e l)) (s 20181823 (e l) (b 33292033 [4007] (s 63926143 l l) (s 63926143 l l)))))))))) (s
  1261363 (e (s 3445471 (s 4194271 u (e (d [1531] (e (s 63926143 l l))))) (s 4194271 (e (d [1531] (e (s
  33554167 (s 63926143 l l) (s 63926143 l l))))) (e (d [1531] (e l)))))) (e (s 2542591 (s 3445471 (s 4194271
  (d [587] (d [1531] (d [887] l))) (d [587] (d [1531] (b 33292033 [887] l l)))) (s 4194271 (d [587] (d [1531]
  (d [887] l))) (d [587] (d [1531] l)))) (b 3445471 [1069] (s 4194271 (e (d [1531,1667] (s 20181823 l l))) (e
  (b 13631383 [1667] l (b 20181823 [1531] l l)))) (s 4194271 (e (d [1531,1667] l)) (e (b 13631383 [1667] l
  l)))))))))) (s 524287 (b 851863 [887] (s 1048573 u (e (s 3445471 u (s 4194271 u (d [953] (e (s 16777183 (s
  33292033 (s 47694991 (e l) (d [4441] l)) (s 47694991 (s 67108351 (d [2017] l) (d [2017] l)) (s 67108351 (b
  99356671 [4441] l l) (b 99356671 [4441] l l)))) (s 33292033 (s 47694991 (e l) (d [4441] l)) (s 47694991 (s
  67108351 l l) (s 67108351 l l)))))))))) (s 1048447 (s 1048573 u (s 1261363 u (s 2096893 u (s 2542591 (s
  3445471 u (s 4194271 u (d [587] (e (s 16777183 u (s 33292033 (e (e (s 220510207 (e (d [631] l)) (e (e l)))))
  (e (s 67108351 (e (s 220510207 (e l) (e l))) (e (s 220510207 (e l) (e l))))))))))) (b 3445471 [1069] (s
  4194271 u (s 6492511 (e (s 16777183 u (s 33292033 u (e (s 67108351 u (s 99356671 u (e (e (e (d [8941] (s
  2147483647 (s 4260888607 l l) (s 4260888607 l l)))))))))))) (d [1667] (s 13631383 (s 16777183 (e (s 47694991
  (e (d [2017] (e (e (e (s 1526239711 (s 1744817023 (s 2147483647 (s 4260888607 l (b 4261412863 [3931] (d
  [9241] l) (d [9241] l))) (s 4260888607 l l)) (s 2147483647 (s 4260888607 l l) (s 4260888607 l l))) (s
  1744817023 (s 2147483647 (s 4260888607 l l) (s 4260888607 l l)) (s 2147483647 (s 4260888607 l l) (s
  4260888607 l l))))))))) (e (s 99356671 (e (d [1699] (e (e l)))) (e (e (e l))))))) (e (s 47694991 (e (d
  [2017] (e l))) (e (s 99356671 (e l) (e l)))))) (b 16777183 [557] (s 20181823 (e (s 67108351 (e (s 161454583
  (e (s 536866807 l l)) (e (s 536866807 l l)))) (e (s 161454583 (e l) (e l))))) (s 25970047 (s 33292033 (s
  51940093 (e (e (e (e (e l))))) (e (e (e (e l))))) (s 51940093 (s 67108351 (s 99356671 (e (d [1699] (s
  536866807 (e l) (e l)))) (e (e (s 536866807 (e l) (e l))))) (s 99356671 (e (d [1699] (e l))) (e (e l)))) (s
  67108351 (s 99356671 (e (d [1699] l)) (e (e l))) (s 99356671 (e (d [1699] l)) (e (e l)))))) (b 33292033
  [4007] (s 47694991 (e (b 109038487 [2017] (e (d [3229] l)) (s 109051903 (e (e l)) (e (e l))))) (e (s
  109038487 (e l) (s 109051903 (e (e l)) (e l))))) (s 47694991 (s 67108351 (b 109038487 [2017] (e (d [3229]
  l)) (s 109051903 (e (e l)) (e (e l)))) (b 109038487 [2017] (e l) (s 109051903 (e l) (e l)))) (s 51534313 (s
  67108351 (e (e l)) (e (e l))) (s 67108351 (s 99356671 (s 109038487 (d [1699] l) (s 109051903 (d [1699] (e
  l)) (d [1699] l))) (s 109038487 (e l) (s 109051903 (e (e l)) (e l)))) (s 99356671 (s 109038487 (d [1699] l)
  (s 109051903 (d [1699] l) (d [1699] l))) (s 109038487 (e l) (s 109051903 (e l) (e l)))))))))) (s 20181823 (e
  (s 67108351 (e l) (e l))) (s 25970047 (s 33292033 (s 51940093 (e (e l)) (e (e l))) (s 51940093 (s 67108351
  (s 99356671 (e l) (e l)) (s 99356671 (e l) (e l))) (s 67108351 (s 99356671 (e l) (e l)) (s 99356671 (e l) (e
  l))))) (b 33292033 [4007] (s 47694991 (e (b 109038487 [2017] l (s 109051903 (e l) (e l)))) (e (s 109038487 l
  (s 109051903 (e l) (e l))))) (s 47694991 (s 67108351 (b 109038487 [2017] l (s 109051903 (e l) (e l))) (b
  109038487 [2017] l l)) (s 51534313 (s 67108351 (e l) (e l)) (s 67108351 (s 99356671 l (s 109038487 l (s
  109051903 (e l) (e l)))) (s 99356671 l (s 109038487 l l))))))))))))) (s 4194271 (s 6492511 (e (s 16777183 u
  (s 33554167 (e (b 99356671 [4441] (e (b 220510207 [1699] (e (d [631] (s 1073733343 (e l) (e l)))) (e (e
  l)))) (e (s 220510207 (e (d [631] l)) (e (e l)))))) (e (b 99356671 [4441] (e (b 220510207 [1699] (e l) (e
  l))) (e (s 220510207 (e l) (e l)))))))) (d [1667] (b 16777183 [557] (s 20181823 (s 33554167 (e (e (s
  161454583 (s 220510207 l l) (s 220510207 l l)))) (e (e l))) (s 25970047 (s 33554167 (s 51940093 (b 99356671
  [4441] (e (b 220510207 [1699] (e l) (e l))) (e (s 220510207 (e l) (e l)))) (b 99356671 [4441] (e l) (e l)))
  (s 51940093 (b 99356671 [4441] (e l) (e l)) (b 99356671 [4441] (e l) (e l)))) (b 33554167 [4007] (s 47694991
  (e (b 109038487 [2017] (e l) (s 109051903 (e l) (d [1123] l)))) (s 51534313 (d [4441] (e l)) (b 99356671
  [4441] (s 109038487 l (s 109051903 (d [1699] l) (d [1123,1699] l))) (s 109038487 (e l) (s 109051903 (e l) (d
  [1123] l)))))) (s 47694991 (e (b 109038487 [2017] l (s 109051903 (e l) (d [1123] l)))) (s 51534313 (d [4441]
  l) (b 99356671 [4441] l (s 109038487 l l))))))) (s 20181823 (s 33554167 (e (e l)) (e (e l))) (s 25970047 (s
  33554167 (s 51940093 (b 99356671 [4441] l (e l)) (b 99356671 [4441] l (e l))) (s 51940093 (b 99356671 [4441]
  l l) (b 99356671 [4441] l l))) (b 33554167 [4007] (s 47694991 (e l) (s 51534313 (d [4441] l) (b 99356671
  [4441] l l))) (s 47694991 (e l) (s 51534313 (d [4441] l) (b 99356671 [4441] l l))))))))) (s 6492511 (e (s
  16777183 (s 33292033 (e l) (e l)) (s 33292033 (e l) (e l)))) (d [1667] (s 13631383 (s 16777183 (e (s
  47694991 l l)) (e (s 47694991 l l))) (b 16777183 [557] (s 20181823 (e l) (s 25970047 (s 33292033 l (s
  51940093 l l)) (b 33292033 [4007] (s 47694991 l l) (s 47694991 l l)))) (s 20181823 (e l) (s 25970047 (s
  33292033 l l) (b 33292033 [4007] l (s 47694991 l l)))))))))))))) (s 1048573 (s 1261363 u (e (s 2542591 (s
  3445471 u (s 4194271 u (d [587] (d [1531] (b 33292033 [887] (e (e (s 220510207 (e (d [631] l)) (e (e l)))))
  (e (s 67108351 (e (s 220510207 (e l) (e l))) (e (s 220510207 (e l) (e l)))))))))) (b 3445471 [1069] (s
  4194271 u (s 6492511 (e (d [1531] (b 33292033 [887] u (e (s 67108351 u (s 99356671 u (d [8807] (e (e (d
  [8941] (s 2147205121 (s 2147477503 (s 2147483647 (s 4261412863 l l) (s 4261412863 l l)) (s 2147483647 (s
  3204439087 l (s 4261412863 l l)) (s 3204439087 l l))) (s 2147477503 (s 2147483647 (s 4261412863 l l) (s
  4261412863 l l)) (s 2147483647 (s 3204439087 l (s 4261412863 l l)) (s 3204439087 l l)))))))))))))) (d [1667]
  (s 13631383 (d [1531] (b 47694991 [887] (e (d [2017] (e l))) (e (s 99356671 (e l) (d [8807] l))))) (b
  20181823 [1531] (e (s 67108351 (e l) (e l))) (s 25970047 (b 33292033 [887] (s 51940093 (d [8807] (e l)) (d
  [8807] (e l))) (s 51940093 (s 67108351 (s 99356671 (e l) (d [8807] l)) (s 99356671 (e l) (d [8807] l))) (s
  67108351 (s 99356671 (e l) (d [8807] l)) (s 99356671 (e l) (d [8807] l))))) (s 27046681 (s 47694991 (s
  67108351 (d [2017] l) (d [2017] l)) (s 67108351 (e l) (e l))) (b 33292033 [887] (s 47694991 (e (b 109051903
  [2017] (e l) (d [14639] l))) (s 81353011 l (b 109051903 [8807] (e l) (d [14639] l)))) (s 47694991 (s
  67108351 (b 109051903 [2017] (e l) (d [14639] l)) (b 109051903 [2017] l l)) (s 51534313 (s 67108351 (d
  [8807] l) (d [8807] l)) (s 67108351 (s 81353011 l (s 99356671 l (b 109051903 [8807] (e l) (d [14639] l))))
  (s 81353011 l (s 99356671 l (b 109051903 [8807] l l)))))))))))))) (s 4194271 (s 6492511 (e (d [1531] (b
  33554167 [887] (e (b 99356671 [4441] (e (b 220510207 [1699] (e (d [631] (s 1073733343 (e l) (e l)))) (e (e
  l)))) (d [8807] (s 220510207 (e (d [631] l)) (e (e l)))))) (e (b 99356671 [4441] (e (b 220510207 [1699] (e
  l) (e l))) (d [8807] (s 220510207 (e l) (e l)))))))) (d [1667] (b 20181823 [1531] (s 33554167 (e (e l)) (e
  (e l))) (s 25970047 (b 33554167 [887] (s 51940093 (b 99356671 [4441] l (d [8807] l)) (b 99356671 [4441] l (d
  [8807] l))) (s 51940093 (b 99356671 [4441] l l) (b 99356671 [4441] l l))) (s 27046681 (s 33554167 (s
  47694991 (e l) (d [4441] l)) (s 47694991 (e l) (d [4441] l))) (b 33554167 [887] (s 47694991 (e l) (s
  51534313 (d [4441,8807] l) (s 81353011 l (b 99356671 [4441] l l)))) (s 47694991 (e l) (s 51534313 (d
  [4441,8807] l) (s 81353011 l l))))))))) (s 6492511 (e (d [1531] (b 33292033 [887] (e l) (e l)))) (d [1667]
  (s 13631383 (d [1531] (b 47694991 [887] l l)) (b 20181823 [1531] (e l) (s 25970047 (b 33292033 [887] l l) (s
  27046681 l (b 33292033 [887] l (s 47694991 l l))))))))))))) (s 1261363 (e (s 3445471 (s 4194271 (e (d [1531]
  (s 16777183 (s 33554167 u (e (e (e (e (e l)))))) (s 33554167 (e (e (e l))) (e (e (e l))))))) (e (d [1531] (s
  16777183 (e (s 67108351 l l)) (e (s 67108351 l l)))))) (s 4194271 (e (d [1531] (s 16777183 (s 33554167 (e l)
  (e l)) (s 33554167 l l)))) (e (d [1531] (s 16777183 (e l) (e l))))))) (e (s 2542591 (s 3445471 (s 4194271 (d
  [587] (d [1531] (s 16777183 (b 33554167 [887] l l) (b 33554167 [887] l l)))) (d [587] (d [1531] (s 16777183
  (b 33292033 [887] l l) (b 33292033 [887] l l))))) (s 4194271 (d [587] (d [1531] (s 16777183 (b 33554167
  [887] l l) (b 33554167 [887] l l)))) (d [587] (d [1531] l)))) (b 3445471 [1069] (s 4194271 (s 6492511 (e (b
  16777183 [1531] (b 33554167 [887] l l) (b 33554167 [887] l l))) (d [1667] (b 16777183 [557,1531] (s 20181823
  l l) (s 20181823 l l)))) (s 6492511 (e (b 16777183 [1531] l l)) (d [1667] (s 13631383 l (b 16777183
  [557,1531] l l))))) (s 4194271 (s 6492511 (e (b 16777183 [1531] l l)) (d [1667] (b 16777183 [557,1531] l
  l))) (s 6492511 (e l) (d [1667] l)))))))))) (b 851863 [887] (e (e (s 3445471 (s 4194271 (d [953] l) (d [953]
  l)) (s 4194271 (d [953] l) (d [953] l))))) (s 1048447 (s 1261363 (s 2096893 (s 3445471 (s 4194271 (e (e (e
  l))) (e (e l))) (s 4194271 (e (e l)) (e (e l)))) (s 3445471 (s 4194271 (e (e l)) (e l)) (s 4194271 (e l) (e
  l)))) (s 2096893 (s 2542591 (s 3445471 (s 4194271 (d [587] (e l)) (d [587] (e l))) (s 4194271 (d [587] (e
  l)) (d [587] l))) (b 3445471 [1069] (s 4194271 (s 6492511 (e l) (d [1667] l)) (s 6492511 (e l) (d [1667]
  l))) (s 4194271 (s 6492511 (e l) (d [1667] l)) (s 6492511 l (d [1667] l))))) (s 2542591 (s 3445471 (s
  4194271 (d [587] l) (d [587] l)) (s 4194271 (d [587] l) (d [587] l))) (b 3445471 [1069] (s 4194271 (s
  6492511 l (d [1667] l)) (s 6492511 l (d [1667] l))) (s 4194271 (s 6492511 l l) (s 6492511 l l)))))) (s
  1261363 (e (s 3445471 (s 4194271 l l) (s 4194271 l l))) (e (s 2542591 (s 3445471 (s 4194271 l l) (s 4194271
  l l)) (b 3445471 [1069] (s 4194271 (s 6492511 l l) (s 6492511 l l)) (s 4194271 (s 6492511 l l) (s 6492511 l
  l)))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_3 : chk tree_3 (Frame.mk [131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,262111,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,15607,8191,127,191,13] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 0 388111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_4 : T :=
  (s 262111 (s 388111 (s 405781 (s 524221 (s 524287 u (s 776221 u (s 811561 u (e (s 3104887 u (s 3445471 u (e
  (d [907] (d [1447] (e l)))))))))) (s 524287 (s 776221 u (s 811561 u (s 1048573 u (e (s 3104887 u (s 3445471
  u (e (d [907] (s 16777183 (d [761] (e (e l))) (d [761] (e l))))))))))) (s 776221 (s 811561 u (e (e (s
  3445471 (e (e (e l))) (e (e l)))))) (s 811561 (e (s 3104887 (s 3445471 (s 6209773 (e (e (d [761] (e (d
  [1373] l))))) (e (e (d [761] l)))) (s 6209773 (e (e l)) (e (e l)))) (s 3445471 (e (d [907] (e l))) (e (d
  [907] l))))) (e (s 3104887 (s 3445471 (s 6209773 l l) (s 6209773 l l)) (s 3445471 (e l) (e l)))))))) (s
  499423 (s 524221 (s 524287 u (s 776221 u (e (e (s 3104887 (s 3445471 (s 6209773 u (e (d [1447] (e (s
  63926143 (s 109051903 (e (e (e (d [547] (s 2147483647 (e (b 8182546303 [9241] (e (e (e (e l)))) (e (e (e
  l))))) (e (s 8182546303 (e l) (e l)))))))) (e (e (e (e l))))) (s 109051903 (e (e (e l))) (e (e l)))))))) (s
  6209773 (e (d [1447] (e (s 63926143 (s 109051903 l l) (s 109051903 l l))))) (e (d [1447] (e l))))) (s
  3445471 (e (d [907] (d [1447] (e l)))) (e (d [907] (d [1447] l))))))))) (s 524287 (s 776221 u (s 1048573 u
  (e (s 3104887 (s 3445471 (s 6209773 u (e (b 16777183 [557] u (d [761] (s 63926143 (s 109051903 (e (e (d
  [5197] (d [547] (s 2147483647 (e (b 8182546303 [9241] (e (e (e l))) (e (e l)))) (e (s 8182546303 (e l) (e
  l)))))))) (e (e (b 872413567 [5197] (e l) (e l))))) (s 109051903 (e (e (d [5197] l))) (e (e (b 872413567
  [5197] l l))))))))) (s 6209773 (e (b 16777183 [557] (d [761] (s 63926143 (s 109051903 (e l) (d [1123] l)) (s
  109051903 (e l) (d [1123] l)))) (d [761] (s 63926143 (s 109051903 l l) (s 109051903 l l))))) (e (b 16777183
  [557] (d [761] (s 63926143 l l)) (d [761] (s 63926143 l l)))))) (s 3445471 (e (d [557,907] (s 16777183 (d
  [761] (s 63926143 l l)) (d [761] (s 63926143 l l))))) (e (d [557,907] (s 16777183 (d [761] l) (d [761]
  l))))))))) (s 776221 (e (e (s 3445471 (e (e l)) (e (e l))))) (e (e (s 3104887 (s 3445471 (s 6209773 l l) (s
  6209773 l l)) (s 3445471 (e l) (e l)))))))) (s 524221 (s 524287 (s 776221 u (s 1048573 u (e (s 3104887 (s
  3445471 (s 6209773 u (s 6492511 u (e (b 16777183 [557,1447] (s 25970047 (e (s 51940093 (e (e (e (e (e (s
  2147483647 (e (d [9241] l)) (e l))))))) (e (e (e (e l)))))) (e (e (s 109051903 (e (e l)) (e l))))) (s
  25970047 (e (s 51940093 (e (e l)) (e (e l)))) (e (e l))))))) (s 6209773 (s 6492511 (e (b 16777183 [1447] (e
  (e (e (s 220510207 (e l) (e l))))) (e (e (e l))))) (e (b 16777183 [557,1447] (s 25970047 (e (s 51940093 (e
  l) (e l))) (e (e l))) (s 25970047 (e l) (e l))))) (s 6492511 (e (b 16777183 [1447] (e (e l)) (e (e l)))) (e
  (b 16777183 [557,1447] (s 25970047 (e l) (e l)) (s 25970047 l (e l))))))) (s 3445471 (s 6492511 (d [907] (b
  16777183 [1447] (e (e l)) (e (e l)))) (d [907] (b 16777183 [557,1447] (s 25970047 l (e l)) (s 25970047 l (e
  l))))) (s 6492511 (d [907] (b 16777183 [1447] (e l) (e l))) (d [907] (b 16777183 [557,1447] l l)))))))) (s
  776221 (e (e (s 3445471 (s 6492511 (e l) (e l)) (s 6492511 l (e l))))) (e (e (s 3104887 (s 3445471 (s
  6209773 l l) (s 6209773 l l)) (s 3445471 (s 6492511 l l) (s 6492511 l l))))))) (s 524287 (s 776221 (s
  1048573 (e (s 3445471 (s 6492511 u (e (e (s 25970047 (d [761] (s 51940093 (s 99356287 (e (e l)) (e (e l)))
  (s 99356287 (e l) (e l)))) (d [761] (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e
  l)))))))) (s 6492511 (e (e (d [761] l))) (e (e (s 25970047 l (d [761] l))))))) (e (s 3445471 (s 6492511 (e
  l) (e l)) (s 6492511 (e l) (e l))))) (s 1048573 (e (s 3104887 (s 3445471 (s 6209773 (s 6492511 (e (e l)) (e
  (e l))) (s 6492511 (e l) (e l))) (s 6209773 (s 6492511 (e l) (e l)) (s 6492511 (e l) (e l)))) (s 3445471 (s
  6492511 (d [907] l) (d [907] l)) (s 6492511 l (d [907] l))))) (e (s 3104887 (s 3445471 (s 6209773 l l) (s
  6209773 l l)) (s 3445471 (s 6492511 l l) (s 6492511 l l)))))) (s 776221 (e (e l)) (e (e l))))))) (s 405781
  (s 524221 (s 524287 (s 811561 u (s 1048573 u (e (s 3445471 (e (e (b 16777183 [1447] (e l) (e l)))) (e (e (b
  16777183 [1447] l l))))))) (s 811561 (e (e (s 3445471 (e (e l)) (e l)))) (e (e (s 3445471 (e l) (e l))))))
  (s 524287 (s 811561 (s 1048573 (e (s 3445471 (e (e (e (d [761] l)))) (e (e (e l))))) (e (s 3445471 (e (e l))
  (e (e l))))) (s 1048573 (e (s 3445471 (e (e l)) (e l))) (e (s 3445471 (e l) (e l))))) (s 811561 (e (e l)) (e
  (e l))))) (s 499423 (s 524221 (s 524287 (d [887] (s 1048573 (s 1261363 u (e (s 2542591 u (b 3445471 [1069]
  (e (d [1667] (b 20181823 [1447] (e (s 63926143 u (e (s 161454583 (e (e (e (s 2147477503 l l)))) (e (e (e
  l))))))) (e (s 63926143 (s 99356671 (s 109051903 (d [1699] (e (e l))) (d [1699] (s 436206367 l l))) (s
  109051903 (e (s 400504843 l l)) (e (s 400504843 l l)))) (s 99356671 (s 109051903 (d [1699] (e l)) (d [1699]
  (s 436206367 l l))) (s 109051903 (e (s 400504843 l l)) (e (s 400504843 l l))))))))) (e (d [1667] (b 20181823
  [1447] (e l) (e l)))))))) (s 1261363 (e (s 3445471 (e (e (b 16777183 [1447] (e (s 63926143 l l)) (e (s
  63926143 l l))))) (e (e (b 16777183 [1447] (e l) (e l)))))) (e (s 2542591 (s 3445471 (d [587] (e (b 16777183
  [1447] (e l) (e l)))) (d [587] (e l))) (b 3445471 [1069] (e (d [557,1667] (b 16777183 [1447] l l))) (e (d
  [557,1667] l)))))))) (d [887] (s 1261363 (e (s 3445471 l l)) (e (s 2542591 (s 3445471 l l) (b 3445471 [1069]
  (e l) (e l))))))) (s 524287 (d [887] (s 1048573 (s 1261363 (e (s 3445471 (e (e l)) (e l))) (e (s 2542591 (s
  3445471 (d [587] (e l)) (d [587] l)) (b 3445471 [1069] (e (d [1667] l)) (e l))))) (s 1261363 (e (s 3445471
  (e l) (e l))) (e (s 2542591 (s 3445471 (d [587] l) (d [587] l)) (b 3445471 [1069] (e l) (e l))))))) (d [887]
  (s 1261363 (e l) (e l))))) (s 524221 (s 524287 (d [887] (s 1048573 (s 1261363 (e (s 3445471 (e (e l)) (e
  l))) (e (s 2542591 (s 3445471 (d [587] (e l)) (d [587] l)) (b 3445471 [1069] (s 6492511 l (d [1667] l)) (s
  6492511 l l))))) (s 1261363 (e (s 3445471 (e l) (e l))) (e (s 2542591 (s 3445471 (d [587] l) (d [587] l)) (b
  3445471 [1069] (s 6492511 l l) (s 6492511 l l))))))) (d [887] (s 1261363 (e l) (e l)))) (s 524287 (d [887]
  (s 1048573 (s 1261363 (e (s 3445471 l l)) (e (s 2542591 (s 3445471 l l) (b 3445471 [1069] l l)))) (s 1261363
  (e l) (e (s 2542591 l (b 3445471 [1069] l l)))))) (d [887] (s 1261363 l (e l)))))))) (s 388111 (s 405781 (s
  524287 (s 776221 (s 811561 (s 1048447 (s 1048573 u (s 2096893 (s 3445471 u (e (e (s 16777183 u (e (e (s
  99356287 (d [1373] (s 220510207 (d [1069] l) (d [1069] l))) (d [1373] (s 220510207 (s 397425151 l l) (s
  397425151 l l)))))))))) (s 3445471 (e (e (s 16777183 (e (e l)) (e (e l))))) (e (e (s 16777183 (e l) (e
  l))))))) (s 1048573 (e (s 3445471 (e (e (d [1531] (e l)))) (e (e (d [1531] l))))) (e (s 3445471 (e (e l)) (e
  l))))) (s 1048447 (s 1048573 (s 2096893 (s 3445471 (e (e (e (e (s 99356287 (e (e (e l))) (e (e l))))))) (e
  (e (e (e l))))) (s 3445471 (e (e (e l))) (e (e l)))) (s 2096893 (s 3445471 (e (e l)) (e (e l))) (s 3445471
  (e l) (e l)))) (s 1048573 (e (s 3445471 (e l) (e l))) (e (s 3445471 (e l) (e l)))))) (s 811561 (s 1048447 (s
  1048573 (s 2096893 (s 3104887 (s 3445471 u (s 6209773 u (e (e (e (e (d [1373] l))))))) (s 3445471 (e (d
  [907] (e (e (d [1373] (s 198712831 l l)))))) (e (d [907] (e l))))) (s 3104887 (s 3445471 (s 6209773 (e (e (e
  (e (d [1373] l))))) (e (e (e l)))) (s 6209773 (e (e (e l))) (e (e l)))) (s 3445471 (e (d [907] (e l))) (e (d
  [907] l))))) (s 2096893 (s 3104887 (s 3445471 (s 6209773 (e (s 16777183 (e l) (e l))) (e (s 16777183 l l)))
  (s 6209773 (e l) (e l))) (s 3445471 (e (d [907] l)) (e (d [907] l)))) (s 3104887 (s 3445471 (s 6209773 (e l)
  (e l)) (s 6209773 (e l) (e l))) (s 3445471 (e l) (e l))))) (s 1048573 (e (s 3104887 (s 3445471 (s 6209773 (e
  l) (e l)) (s 6209773 (e l) (e l))) (s 3445471 (e l) (e l)))) (e (s 3104887 (s 3445471 (s 6209773 l l) (s
  6209773 l l)) (s 3445471 (e l) (e l)))))) (s 1048447 (s 1048573 (s 2096893 (s 3104887 (s 3445471 (s 6209773
  (e l) (e l)) (s 6209773 (e l) (e l))) (s 3445471 (e (d [907] l)) (e l))) (s 3104887 (s 3445471 (s 6209773 (e
  l) (e l)) (s 6209773 l l)) (s 3445471 (e l) (e l)))) (s 2096893 (s 3104887 (s 3445471 (s 6209773 l l) (s
  6209773 l l)) (s 3445471 (e l) (e l))) (s 3104887 (s 3445471 l l) (s 3445471 l l)))) (s 1048573 (e (s
  3104887 (s 3445471 l l) (s 3445471 l l))) (e (s 3104887 l l)))))) (s 776221 (s 811561 (s 1048447 (e (s
  2096893 (s 3445471 (e l) (e l)) (s 3445471 l l))) (e (s 3445471 l l))) (s 1048447 (e (s 2096893 (s 3445471 l
  l) (s 3445471 l l))) (e l))) (s 811561 (s 1048447 (e (s 2096893 (s 3104887 l l) (s 3104887 l l))) (e l)) (s
  1048447 (e l) (e l))))) (s 499423 (s 524287 (s 776221 (s 851863 (s 1048573 (e (s 3445471 (d [953] (e l)) (d
  [953] (e l)))) (e (s 3445471 (d [953] l) (d [953] l)))) (s 1048447 (s 1048573 (s 2096893 (s 3445471 (e (e (e
  l))) (e (e (e l)))) (s 3445471 (e (e l)) (e (e l)))) (s 2096893 (s 3445471 (e (d [557] l)) (e (d [557] l)))
  (s 3445471 (e l) (e l)))) (s 1048573 (e (s 3445471 (e l) (e l))) (e (s 3445471 (e l) (e l)))))) (s 851863 (s
  1048573 (e (s 3104887 (s 3445471 (s 6209773 l l) (s 6209773 l l)) (s 3445471 (d [953] l) (d [953] l)))) (e
  (s 3104887 l l))) (s 1048447 (s 1048573 (s 2096893 (s 3104887 (s 3445471 (s 6209773 (e l) (e l)) (s 6209773
  (e l) (e l))) (s 3445471 (e l) (e l))) (s 3104887 (s 3445471 (s 6209773 l l) (s 6209773 l l)) (s 3445471 (e
  l) (e l)))) (s 2096893 (s 3104887 (s 3445471 (s 6209773 l l) (s 6209773 l l)) (s 3445471 (e l) (e l))) (s
  3104887 (s 3445471 (s 6209773 l l) (s 6209773 l l)) (s 3445471 l l)))) (s 1048573 (e (s 3104887 (s 3445471
  (s 6209773 l l) (s 6209773 l l)) (s 3445471 l l))) (e (s 3104887 l l)))))) (s 776221 (s 851863 (e (e l)) (s
  1048447 (e (s 2096893 (s 3445471 l l) (s 3445471 l l))) (e l))) (s 851863 (e l) (s 1048447 (e l) (e l)))))
  (s 524287 (s 776221 (s 851863 (s 1048573 (e (s 3445471 l l)) (e (s 3445471 l l))) (s 1048447 (s 1048573 (s
  2096893 (s 3445471 (s 6492511 l l) (s 6492511 l l)) (s 3445471 (s 6492511 l l) (s 6492511 l l))) (s 2096893
  (s 3445471 l l) (s 3445471 l l))) (s 1048573 (e (s 3445471 l l)) (e (s 3445471 l l))))) (s 851863 (s 1048573
  (e (s 3104887 l l)) (e l)) (s 1048447 (s 1048573 (s 2096893 (s 3104887 l l) (s 3104887 l l)) (s 2096893 (s
  3104887 l l) (s 3104887 l l))) (s 1048573 (e (s 3104887 l l)) (e l))))) (s 776221 (s 851863 (e l) (s 1048447
  (e l) (e l))) (s 851863 (e l) (s 1048447 (e l) (e l))))))) (s 405781 (s 524287 (s 811561 (s 1048447 (s
  1048573 (s 2096893 (s 3445471 (e l) (e l)) (s 3445471 (e l) (e l))) (s 2096893 (s 3445471 l l) (s 3445471 l
  l))) (s 1048573 (e (s 3445471 l l)) (e (s 3445471 l l)))) (s 1048447 (s 1048573 (s 2096893 (s 3445471 l l)
  (s 3445471 l l)) (s 2096893 (s 3445471 l l) (s 3445471 l l))) (s 1048573 (e (s 3445471 l l)) (e l)))) (s
  811561 (s 1048447 (e l) (e l)) (s 1048447 (e l) (e l)))) (s 499423 (s 524287 (b 851863 [887] (s 1048573 (e
  (s 3445471 l l)) (e l)) (s 1048447 (s 1048573 (s 1261363 (s 2096893 (s 3445471 l l) (s 3445471 l l)) (s
  2096893 (s 2542591 l (b 3445471 [1069] l l)) (s 2542591 l (b 3445471 [1069] l l)))) (s 1261363 (s 2096893 l
  l) (s 2096893 (s 2542591 l l) (s 2542591 l l)))) (s 1048573 (s 1261363 (e l) (e l)) (s 1261363 (e l) (e
  l))))) (b 851863 [887] (e l) (s 1048447 (s 1261363 l (s 2096893 l l)) (s 1261363 l (e l))))) (s 524287 (b
  851863 [887] (s 1048573 (e l) (e l)) (s 1048447 (s 1048573 (s 1261363 l (s 2096893 l l)) (s 1261363 l (s
  2096893 l l))) (s 1048573 (s 1261363 l (e l)) (s 1261363 l (e l))))) (b 851863 [887] (e l) (s 1048447 (s
  1261363 l l) (s 1261363 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_4 : chk tree_4 (Frame.mk [107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [131071,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,15607,8191,127,191,13] 60283154350511758943690321733198730368122880 30155689219420034691359607372645565532543635 0 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_5 : T :=
  (s 405781 (s 524221 (s 524287 u (s 811561 (e (e (s 4194271 u (e (d [1447] (e (s 33640447 (s 67108351 u (s
  67280893 u (d [1373] (s 162819583 u (e (d [1069] (d [8941] (s 2147483647 (e l) (e l))))))))) (b 67108351
  [1213] (d [1373,2129] (s 162819583 (s 279176983 (s 400504843 (s 536866807 (e (e (s 2147483647 l l))) (e (e
  l))) (s 536866807 (e (e l)) (e (e l)))) (s 400504843 (b 536866807 [1069] (e (e l)) (e (e l))) (b 536866807
  [1069] (e (e l)) (e (e l))))) (s 242957347 (s 279176983 (s 536866807 (e (e l)) (e l)) (b 536866807 [1069] (e
  l) (e l))) (s 279176983 (s 400504843 (s 536866807 (e l) (e l)) (s 536866807 (e l) (e l))) (s 400504843 (b
  536866807 [1069,1409] (e l) (e l)) (b 536866807 [1069,1409] (e l) (e l))))))) (d [1373,2129] (s 162819583 (s
  279176983 (s 400504843 l (e l)) (s 400504843 l (d [1069] l))) (s 242957347 (s 279176983 l (d [1069] l)) (s
  279176983 (s 400504843 l l) (s 400504843 l l))))))))))))) (e (e (s 4194271 (e (d [1447] l)) (e (d [1447]
  l))))))) (s 524287 (s 811561 (s 1048573 u (e (s 4194271 u (e (e (s 16777183 u (d [761] (s 33640447 (s
  67108351 u (s 67280893 u (d [1373] (s 162819583 u (e (d [1069,5197] (d [8941] (s 2147483647 (e l) (e
  l))))))))) (b 67108351 [1213] (s 90166183 (b 162819583 [1373] (e (b 536866807 [1069] u (s 721329463 (e (s
  2147483647 u (e (d [761] (e (s 20840906623 (e l) (e l))))))) (e (s 2147483647 (e (d [761,9241] (e l))) (e (d
  [761] l))))))) (s 242957347 (d [1069] (s 536866807 (s 721329463 (e (s 2147483647 (e (b 7774635103 [9241] u
  (e (e (e (d [20897] l)))))) (e (s 7774635103 (e (e l)) (e (e l)))))) (e (s 2147483647 (e (b 7774635103
  [9241] (e l) (e l))) (e (s 7774635103 l l))))) (s 721329463 (e (s 2147483647 (e (b 7774635103 [9241] l l))
  (e l))) (e (s 2147483647 (e l) (e l)))))) (d [1069] (s 536866807 (s 721329463 (e (s 2147483647 (e l) (e l)))
  (e (s 2147483647 (e l) l))) (s 721329463 (e (s 2147483647 l l)) (e (s 2147483647 l l))))))) (b 162819583
  [1373,2129] (b 279176983 [1487] (b 536866807 [5197] (e (e l)) (e (e l))) (b 536866807 [1069,5197] (e (e l))
  (e (e l)))) (b 242957347 [1487] (s 279176983 (b 536866807 [5197] (e (e l)) (e l)) (b 536866807 [1069,5197]
  (e l) (e l))) (s 279176983 (b 536866807 [5197] (e l) (e l)) (b 536866807 [1069,1409,5197] (e l) (e l))))))
  (s 90166183 (b 162819583 [1373] (e (d [1069] (s 721329463 (d [8941] l) (d [8941] l)))) (s 242957347 (d
  [1069] (s 721329463 l l)) (d [1069] (s 721329463 l l)))) (b 162819583 [1373,2129] (b 279176983 [1487] (d
  [5197] l) (d [1069,5197] l)) (b 242957347 [1487] (s 279176983 (d [5197] l) (d [1069,5197] l)) (s 279176983
  (d [5197] l) (d [1069,1409,5197] l)))))))))))))) (s 1048573 (e (s 4194271 (e (e (d [761] (s 33554167 (s
  33640447 (e (s 67280893 u (e (s 162819583 (e (d [5197] (s 831039487 (s 1073733343 (e (s 2147477503 (s
  2147483647 (e l) l) (s 2147483647 (e l) l))) (e (s 2147477503 (s 2147483647 l l) (s 2147483647 l l)))) (s
  1073733343 (e (s 2147477503 (s 2147483647 l l) (s 2147483647 l l))) (e l))))) (e (d [5197] (s 831039487 (s
  1073733343 l l) (s 1073733343 l l)))))))) (e (s 90166183 (s 162819583 (e (e l)) (s 242957347 (e l) (e l)))
  (b 139588663 [2129] (s 162819583 (d [1487] (d [5197] l)) (b 242957347 [1487] (e l) (e l))) (s 162819583 (d
  [1487] (d [5197] l)) (b 242957347 [1487] (e l) (d [1409] l))))))) (s 33640447 (e (s 67280893 (e (s 162819583
  (e (d [5197] l)) (e (d [5197] l)))) (e (s 162819583 (e (d [5197] l)) (e l))))) (e (s 90166183 (s 162819583
  (e l) (s 242957347 l l)) (b 139588663 [2129] (s 162819583 (d [1487] l) (b 242957347 [1487] l l)) (s
  162819583 (d [1487] l) (b 242957347 [1487] l l)))))))))) (e (e (d [761] (s 33640447 (s 67108351 l l) (b
  67108351 [1213] l l))))))) (e (s 4194271 (e (e l)) (e (e l)))))) (s 811561 (e (e (s 4194271 (e l) (e l))))
  (e (e (s 4194271 l l)))))) (s 499423 (s 524221 (s 524287 u (e (e (s 2542591 (s 4194271 (d [587] (d [1447]
  l)) (d [587] (d [1447] l))) (s 4194271 (s 4579327 (e (d [1447] l)) (d [1181] (d [1447,1667] l))) (s 4579327
  (e l) (d [1181] l))))))) (s 524287 (e (s 1048573 (e (s 2542591 (s 4194271 (d [587] (e (d [761] (s 33554167
  (s 63926143 (s 90166183 (s 162819583 l l) (b 162819583 [2129] l l)) (s 90166183 (s 162819583 l l) (b
  162819583 [2129] l l))) (s 63926143 (s 90166183 (s 162819583 l l) (b 162819583 [2129] l l)) (s 90166183 l (b
  162819583 [2129] l l))))))) (d [587] (e (d [761] (b 63926143 [1213] l l))))) (s 4194271 (s 4579327 (e (e (b
  33554167 [761] (s 63926143 l l) (s 63926143 l l)))) (d [1181] (d [1667] (s 27332863 l (b 33554167 [761] l
  l))))) (s 4579327 (e (e (d [761] l))) (d [1181] (b 13631383 [1667] (e l) (e l))))))) (e (s 2542591 (s
  4194271 (d [587] (e l)) (d [587] (e l))) (s 4194271 (s 4579327 (e (s 16777183 l l)) (d [1181] (b 16777183
  [557,1667] l l))) (s 4579327 (e (s 16777183 l l)) (d [1181] (b 13631383 [1667] l l)))))))) (e (e (s 2542591
  (s 4194271 l l) (s 4194271 l l)))))) (s 524221 (s 524287 (e (s 1048573 (e (s 2542591 (s 4194271 (d [587] (d
  [1447] (s 21475231 (s 33554167 (d [1109] (e l)) (d [1109] l)) (s 33554167 (e (d [2129] l)) (e l))))) (d
  [587] (d [1447] (s 21475231 (e l) (e l))))) (s 4194271 (s 4579327 (e (d [1447] (s 33554167 (s 47694991 l l)
  (s 47694991 l l)))) (s 6492511 (e (d [1447] (s 33554167 l l))) (d [1181,1667] (b 21475231 [1447] (s 33554167
  l l) (s 25970047 l l))))) (s 4579327 (e (d [1447] (e l))) (s 6492511 (e (d [1447] l)) (d [1181,1667] (s
  13631383 (b 21475231 [1447] l l) (b 21475231 [1447] l l)))))))) (e (s 2542591 (s 4194271 (d [587] (d [1447]
  l)) (d [587] (d [1447] l))) (s 4194271 (s 4579327 (e (b 16777183 [1447] l l)) (s 6492511 (e l) (d
  [1181,1667] l))) (s 4579327 (e l) (s 6492511 (e l) (d [1181,1667] l)))))))) (e (e (s 2542591 (s 4194271 l l)
  (s 4194271 l l))))) (s 524287 (e (s 1048573 (e (s 2542591 (s 4194271 (d [587] l) (d [587] l)) (s 4194271 (s
  4579327 (e l) (s 6492511 l l)) (s 4579327 (e l) (s 6492511 l l))))) (e (s 2542591 (s 4194271 l l) (s 4194271
  (s 4579327 l l) (s 4579327 l l)))))) (e (e (s 2542591 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_5 : chk tree_5 (Frame.mk [318007,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [318007,262111,131071,15607,43,191,13] 6116853298417484755539361994664098157430799283498516480 3059842357680846890175353338406688737345384793869957395 0 318007) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_6 : T :=
  (s 388111 (s 499423 (s 524221 u (s 524287 u (s 776221 (e (s 2799463 u (s 4194271 u (e (e (d [761] (s
  63926143 (s 67108351 (s 99356287 (e (e (b 536866807 [5197] (s 716662783 l l) (s 716662783 l l)))) (e (e l)))
  (s 99356287 (e (e l)) (e (e l)))) (s 67108351 (s 99356287 (e (e l)) (e (e l))) (s 99356287 (e (e l)) (e
  l)))))))))) (e (s 2799463 (s 3104887 (s 4194271 (s 6209773 (e (e (b 33554167 [761] (s 63926143 l l) (s
  63926143 l l)))) (e (e l))) (s 6209773 (e (e l)) (e (e l)))) (s 4194271 (e (d [907] l)) (e (d [907] l)))) (s
  3104887 (s 4194271 (s 6209773 (e (e l)) (e (e l))) (s 6209773 (e l) (e l))) (s 4194271 (e (d [907] l)) (e
  l)))))))) (s 524221 (s 524287 u (s 776221 (e (s 2799463 u (s 4194271 u (e (d [1447] (e (e l))))))) (e (s
  2799463 (s 3104887 (s 4194271 (s 6209773 (e (d [1447] (s 33554167 l l))) (e (d [1447] l))) (s 6209773 (e (d
  [1447] l)) (e (d [1447] l)))) (s 4194271 (e (d [907,1447] l)) (e (d [907,1447] l)))) (s 3104887 (s 4194271
  (s 6209773 (e (d [1447] l)) (e l)) (s 6209773 (e l) (e l))) (s 4194271 (e l) (e l))))))) (s 524287 (s 776221
  (s 1048573 u (e (s 2799463 u (s 4194271 u (e (e (s 16777183 (d [761] (s 67108351 (s 99356287 (e l) (e l)) (s
  99356287 (e l) (e l)))) (d [761] (s 67108351 (s 99356287 l l) (s 99356287 l l)))))))))) (s 1048573 (e (s
  2799463 (s 3104887 u (s 4194271 u (e (d [907] (d [761] (e (s 67108351 (e l) (e l)))))))) (s 3104887 (s
  4194271 u (s 6209773 (e (e (d [761] (s 67108351 u (e (e (d [5197] (s 716662783 (d [8941] (s 2147477503 (s
  2147483647 (e (d [9241] l)) (e (e l))) (s 2147483647 (e (d [9241] l)) (e (e l))))) (d [8941] (s 2147477503
  (s 2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (e l) (e l)))))))))))) (e (e (d [761] (s 67108351 (e l)
  (e l))))))) (s 4194271 (e (d [907] (d [761] (s 33554167 (e l) (e l))))) (e (d [907] (d [761] l))))))) (e (s
  2799463 (s 3104887 (s 4194271 (s 6209773 (e (s 16777183 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] l
  l))) (e (s 16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)))) (s 6209773 (e (s 16777183 (d [761] l)
  (d [761] l))) (e (s 16777183 l l)))) (s 4194271 (e (d [907] l)) (e (d [907] l)))) (s 3104887 (s 4194271 (s
  6209773 (e (s 16777183 l l)) (e (s 16777183 l l))) (s 6209773 (e (s 16777183 l l)) (e l))) (s 4194271 (e (d
  [907] l)) (e l))))))) (s 776221 (e (s 2799463 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (s
  2799463 (s 3104887 l l) (s 3104887 l l))))))) (s 499423 (s 524221 (s 524287 (e (s 1048573 u (e (s 2799463 u
  (s 4194271 u (e (d [1447] (s 16777183 (s 33292033 (s 63926143 (e (e (s 400504843 u (s 716662783 (e (s
  2147483647 (e (b 8182546303 [9241] (e (e (d [33773] l))) (e (e (d [33773] l))))) (e (s 8182546303 (e (e l))
  (e l))))) (e (s 2147483647 (d [10477] (b 8182546303 [9241] l l)) (d [10477] (s 8182546303 l l)))))))) (e (e
  (s 400504843 (s 716662783 (e l) (e l)) (s 716662783 (e l) (e l)))))) (s 63926143 (s 67108351 (s 99356671 (e
  (d [1699] (s 536866807 (s 716662783 (e (s 2147483647 (e l) (e l))) (e (s 2147483647 (e l) (e l)))) (s
  716662783 (e (s 2147483647 (e l) l)) (e (s 2147483647 l l)))))) (e (e (s 400504843 (s 536866807 (s 716662783
  (e l) (s 1422127711 l l)) (s 716662783 (e l) (s 1422127711 l l))) (s 536866807 (s 716662783 (e l) (s
  1422127711 l l)) (s 716662783 (e l) (s 1422127711 l l))))))) (s 99356671 (e (d [1699] (s 716662783 l l))) (e
  (e (s 400504843 l (s 716662783 l l)))))) (s 67108351 (s 99356671 (e (d [1699] (s 536866807 (s 716662783 l l)
  (s 716662783 l l)))) (e (e (s 400504843 l (s 536866807 l l))))) (s 99356671 (e (d [1699] l)) (e (e l))))))
  (s 33292033 (s 63926143 (e (e l)) (e (e l))) (s 63926143 (s 67108351 (s 99356671 (e l) (e l)) (s 99356671 (e
  l) (e l))) (s 67108351 (s 99356671 (e l) (e l)) (s 99356671 (e l) (e l))))))))))))) (e (e (s 2799463 (s
  4194271 (e (d [1447] l)) (e l)) (s 4194271 (e l) (e l)))))) (s 524287 (e (s 1048573 (e (s 2799463 (s 4194271
  (e (e (d [761] l))) (e (e (s 33292033 l l)))) (s 4194271 (e (e (d [761] l))) (e (e l))))) (e (s 2799463 (s
  4194271 (e (e l)) (e (e l))) (s 4194271 (e l) (e l)))))) (e (e (s 2799463 (s 4194271 l l) (s 4194271 l
  l)))))) (s 524221 (s 524287 (e (s 1048573 (e (s 2799463 (s 4194271 (e (d [1447] (e l))) (e (d [1447] (s
  33292033 l l)))) (s 4194271 (e (d [1447] l)) (e (d [1447] l))))) (e (s 2799463 (s 4194271 (e (d [1447] l))
  (e l)) (s 4194271 (e l) (e l)))))) (e (e (s 2799463 (s 4194271 l l) (s 4194271 l l))))) (s 524287 (e (s
  1048573 (e (s 2799463 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (s 2799463 (s 4194271 l l) (s
  4194271 l l))))) (e (e l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_6 : chk tree_6 (Frame.mk [349933,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [349933,262111,131071,15607,127,191] 6730946838219240114855321564994548956700426770621399040 3367032221776035731350982587706144235584381906918073505 0 349933) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_7 : T :=
  (s 524221 (s 524287 u (s 776221 (s 811561 u (e (s 1722751 u (e (s 4194271 (e (d [1447] (e (s 33554167 (e l)
  (e l))))) (e (d [1447] (e l)))))))) (s 811561 (e (s 1722751 (s 3104887 u (s 3445501 u (s 4194271 u (e (b
  13782007 [907] u (d [1447] (e (s 67108351 (d [1373] (s 198712831 (e (s 397425661 u (b 536866807 [1069] u (d
  [3329] (e (s 2147483647 (e (d [761,9241] (e l))) (e (d [761] l)))))))) (e (b 536866807 [1069] (s 794851327
  (d [3329] (s 2147483647 (e (d [9241] l)) (e l))) (d [3329] (s 2147483647 (e l) (e l)))) (s 794851327 (d
  [3329] (s 2147483647 (e l) l)) (d [3329] (s 2147483647 l l))))))) (d [1373] (s 198712831 (e (s 397425661 (d
  [1069] (d [3329,8941] l)) (d [1069] l))) (e (d [1069] l)))))))))))) (s 3104887 (s 4194271 (s 6209773 u (e (d
  [1447] (s 33554167 (e (d [1373] (s 164102143 (s 279176983 (e (s 1073733343 (e (s 2147483647 (e (d [9241] (e
  (e (e l))))) (e (e (e l))))) (e (s 2147483647 (e (d [9241] (e l))) (e (e l)))))) (d [1069] (b 1073733343
  [10639] (e (s 2147483647 (e l) (e l))) (e (s 2147483647 (e l) (e l)))))) (s 279176983 (e (s 1073733343 (s
  1312649383 (s 2147483647 l l) (b 2147483647 [3583] l l)) (s 1312649383 (s 2147483647 l l) (b 2147483647
  [3583] l l)))) (b 441024511 [1069] (e (s 1073733343 (e l) (e l))) (e (b 1073733343 [10639] (s 1312649383 l
  l) (s 1312649383 l l)))))))) (e (d [1373] (s 164102143 (s 279176983 (e l) (d [1069] l)) (s 279176983 l (b
  441024511 [1069] l l))))))))) (s 6209773 (e (d [1447] (d [1213] (s 67108351 (d [1373] l) (d [1373] l))))) (e
  (d [1447] (d [1213] l))))) (s 4194271 (e (d [907,1447] (e l))) (e (d [907,1447] (e l))))))) (e (s 1722751 (s
  3104887 (s 3445501 (s 4194271 (s 6209773 (e (d [1447] (s 33554167 (e l) (e l)))) (e (d [1447] (s 33554167 l
  l)))) (s 6209773 (e (d [1447] l)) (e (d [1447] l)))) (s 4194271 (s 6209773 (e (s 13782007 (d [1447] l) (d
  [1447] l))) (e (s 13782007 (d [1447] l) (d [1447] l)))) (s 6209773 (e (s 13782007 l l)) (e l)))) (s 3445501
  (s 4194271 (e (d [907,1447] l)) (e (d [907,1447] l))) (s 4194271 (e (b 13782007 [907] l l)) (e l)))) (s
  3104887 (s 4194271 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e l))) (s 4194271 (e l) (e l)))))))) (s 524287
  (s 776221 (s 811561 u (s 1048573 u (s 1722751 u (e (s 4194271 (e (e (s 16777183 (b 33554167 [761] (e l) (e
  l)) (b 33554167 [761] (e l) (e l))))) (e (e (s 16777183 (d [761] l) (d [761] l))))))))) (s 811561 (s 1048573
  u (s 1722751 (s 3104887 u (s 3445501 u (s 4194271 u (e (b 13782007 [907] u (s 16777183 u (d [761] (s
  67108351 (d [1373] (s 198712831 (e (s 397425661 u (b 536866807 [1069,5197] u (d [3329] (e (s 2147483647 (e
  (d [761,9241] (e l))) (e (d [761] l)))))))) (e (b 536866807 [1069,5197] (s 794851327 (d [3329] (s 2147483647
  (e (d [9241] l)) (e l))) (d [3329] (s 2147483647 (e l) (e l)))) (s 794851327 (d [3329] (s 2147483647 (e l)
  (e l))) (d [3329] (s 2147483647 l l))))))) (d [1373] (s 198712831 (e (s 397425661 (d [1069,5197] (d
  [3329,8941] l)) (d [1069,5197] (d [3329,8941] l)))) (e (d [1069,5197] l)))))))))))) (s 3104887 (s 4194271 (s
  6209773 u (e (s 16777183 u (b 33554167 [761] (e (s 90166183 (b 164102143 [1373] u (s 328203661 u (d [1069]
  (s 721329463 u (s 1073733343 u (d [3583] (s 2147483647 (d [15443] (b 5251258591 [9241] u (e (e (s
  21005034367 (e (s 42010068733 (e (e (e (e l)))) (e (e (e l))))) (e (s 42010148863 (d [20897] (e (e l))) (d
  [20897,92641] (e l))))))))) (d [15443] (s 5251258591 (e (e (e l))) (e (e (s 21005034367 l (e l)))))))))))))
  (b 164102143 [1373] (s 279176983 (d [5197] (s 1073733343 (e (s 2147483647 (e (d [9241] (e (e l)))) (e (e (e
  l))))) (e (s 2147483647 (e (d [9241] (e l))) (e (e l)))))) (d [1069,5197] (b 1073733343 [10639] (e (s
  2147483647 (e l) (e l))) (e (s 2147483647 (e l) (e l)))))) (s 279176983 (s 328203661 (d [5197] (s 656407321
  (s 1073733343 (s 1312814641 (s 2147483647 (e (d [9241] (e l))) (e (e l))) (s 2147483647 (e (d [9241] l)) (e
  l))) (s 1312814641 (s 2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (e l) (e l)))) (s 1073733343 (e (s
  2147483647 (d [10597] l) (d [10597] l))) (e (s 2147483647 (d [10597] l) l))))) (d [5197] (s 1073733343 (d
  [3583] (s 2147483647 l l)) (d [3583] l)))) (s 328203661 (d [1069,5197] (s 656407321 (b 1073733343 [10639] (s
  1312814641 (s 2147483647 (e l) (e l)) (s 2147483647 (e l) l)) (s 1312814641 (s 2147483647 (e l) l) (s
  2147483647 l l))) (b 1073733343 [10639] (e l) (e l)))) (b 441024511 [1069] (d [5197] (s 1073733343 (e l) (e
  l))) (d [5197] (b 1073733343 [10639] (d [3583] l) (d [3583] l))))))))) (e (s 90166183 (b 164102143 [1373] (e
  (d [1069] l)) (s 328203661 (d [1069] l) (d [1069] l))) (b 164102143 [1373] (s 279176983 (d [5197] l) (d
  [1069,5197] l)) (s 279176983 (s 328203661 l l) (s 328203661 l (b 441024511 [1069] l l)))))))))) (s 6209773
  (e (s 16777183 (d [761] (b 67108351 [1213] (s 90166183 (b 164102143 [1373] (e (b 536866807 [1069] l l)) (e
  (b 536866807 [1069] l l))) (b 164102143 [1373] (s 279176983 (b 536866807 [5197] l l) (b 536866807
  [1069,5197] l l)) (s 279176983 (b 536866807 [5197] l l) (b 441024511 [1069] l l)))) (s 90166183 (b 164102143
  [1373] (e l) (e l)) (b 164102143 [1373] (s 279176983 l l) (s 279176983 l l))))) (d [761] (b 67108351 [1213]
  (s 90166183 (b 164102143 [1373] l l) (b 164102143 [1373] l l)) (s 90166183 (b 164102143 [1373] l l) (b
  164102143 [1373] l l)))))) (e (s 16777183 (d [761] (b 67108351 [1213] l l)) (d [761] (b 67108351 [1213] l
  l)))))) (s 4194271 (e (d [907] (s 16777183 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] (e l) (e l)))))
  (e (d [907] (s 16777183 (d [761] l) (d [761] l)))))))) (s 1048573 (s 1722751 (s 3104887 u (s 3445501 (s
  4194271 u (e (d [907] (d [761] (e (s 67108351 u (e (s 198712831 (e (s 397425661 (d [5197] (s 831039487 (d
  [8941] (s 2147477503 (s 2147483647 (e (d [9241] (d [14557] (d [1361] (s 68718952447 (s 112902176767 (d
  [28627,35771] (b 425492217343 [1511] l l)) (d [28627,35771] (b 425492217343 [1511] l l))) (s 112902176767 (d
  [28627,35771] l) (d [28627,35771] l))))))) (e (e (d [14557] (d [1361] l))))) (s 2147483647 (e (d [9241] (d
  [14557] (d [1361] l)))) (e (e (d [14557] l)))))) (d [8941] (s 2147477503 (s 2147483647 (e (d [9241] (d
  [1289,14557] l))) (e (e l))) (s 2147483647 (e (d [9241] l)) (e (e l))))))) (d [5197] (s 831039487 (d [8941]
  (s 2147477503 (s 2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (e (d [9241] l)) (e l)))) (d [8941] (s
  2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (e l) (e l)))))))) (e (d [5197] (s 794851327 (s
  831039487 (d [8941] (s 2147477503 (s 2147483647 l l) (s 2147483647 l l))) (d [8941] (s 2147477503 l l))) (s
  831039487 (d [8941] (s 2147477503 l l)) (d [8941] l))))))))))))) (s 4194271 (e (b 13782007 [907] u (e (b
  33554167 [761] (e (e (s 198712831 (e (s 397425661 (d [5197] l) (d [5197] l))) (e (d [5197] l))))) (e (e (s
  198712831 (e l) (e l)))))))) (e (b 13782007 [907] (e (d [761] l)) (e (d [761] l))))))) (s 3104887 (s 4194271
  (s 6209773 (e (e (b 33554167 [761] (e (s 90166183 (s 164102143 l l) (s 139588663 l l))) (e (s 90166183 l
  l))))) (e (e (b 33554167 [761] (e l) (e l))))) (s 6209773 (e (e (d [761,1213] l))) (e (e (d [761,1213]
  l))))) (s 4194271 (e (d [907] (d [761] l))) (e (d [907] l))))) (s 1722751 (s 3104887 (s 3445501 (s 4194271
  (s 6209773 (e (s 16777183 (b 33554167 [761] (e (e l)) (e l)) (b 33554167 [761] (e l) (e l)))) (e (s 16777183
  (b 33554167 [761] (e l) (e l)) (b 33554167 [761] l l)))) (s 6209773 (e (s 16777183 (d [761] l) (d [761] l)))
  (e (s 16777183 (d [761] l) (d [761] l))))) (s 4194271 (s 6209773 (e (s 13782007 (s 16777183 (b 33554167
  [761] l l) (b 33554167 [761] l l)) (s 16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)))) (e (s
  13782007 (s 16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)) (s 16777183 (b 33554167 [761] l l) (b
  33554167 [761] l l))))) (s 6209773 (e (s 13782007 (s 16777183 l l) (s 16777183 l l))) (e (s 13782007 l
  l))))) (s 3445501 (s 4194271 (e (d [907] l)) (e (d [907] l))) (s 4194271 (e (b 13782007 [907] l l)) (e (b
  13782007 [907] l l))))) (s 3104887 (s 4194271 (s 6209773 (e (s 16777183 l l)) (e l)) (s 6209773 (e l) (e
  l))) (s 4194271 (e (d [907] l)) (e l))))))) (s 776221 (s 811561 (e (s 1722751 (e (s 3445501 (s 4194271 (e (e
  (d [761] (s 33554167 (e (s 99356287 (d [1373] l) (d [1373] l))) (e (s 99356287 l l)))))) (e (e (d [761]
  l)))) (s 4194271 (e (s 13782007 (e (b 33554167 [761] l l)) (e l))) (e (s 13782007 (e l) (e l)))))) (e (s
  4194271 (e (e l)) (e (e l)))))) (e (s 1722751 (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e
  l)))) (e (s 4194271 (e l) (e l)))))) (s 811561 (e (s 1722751 (s 3104887 (s 3445501 (s 4194271 (s 6209773 (e
  l) (e l)) (s 6209773 (e l) (e l))) (s 4194271 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e l)))) (s 3445501
  (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (s 3104887 (s 4194271 (s 6209773 l l) (s 6209773 l l)) (s
  4194271 (e l) (e l))))) (e (s 1722751 (s 3104887 l l) (s 3104887 (s 4194271 l l) (s 4194271 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_7 : chk tree_7 (Frame.mk [405781,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [405781,388111,262111,131071,313,43] 3029283145951710962446033337274685827457186310655652701143040 1515339808463068310370012829181565508833436857535222557412135 0 405781) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_8 : T :=
  (s 524287 (s 776221 u (s 1048573 u (s 1722751 u (s 3104887 (s 4194271 u (s 4579327 u (s 6209773 u (e (s
  13631383 u (b 16777183 [557,1447] (s 33333247 u (b 63926143 [1213] u (s 67108351 u (s 73269247 u (s 89583103
  u (s 109051903 u (s 164102143 (e (s 558354913 u (d [8941,10639] (b 1744827031 [829] (s 2147483647 u (s
  2748824191 u (e (e (d [5527] (e (b 56451137191 [653] l l))))))) (s 2147483647 (s 2748824191 (s 3489634303 u
  (s 4266655717 u (d [9241,32479] (e (e (b 55834148863 [33773] u (b 68718952447 [593] (s 82664511487 u (s
  87962374111 u (e (s 274842779647 u (e (e (b 1786692763621 [1423] u (d [13367,26627,203051] (s 4369055455231
  u (s 5377299021823 u (d [2207] (d [4049] (e (s 57174604617727 (s 70359751589887 (d [281927,8652781] l) (d
  [281927,8652781] l)) (s 70359751589887 (d [11497,281927,3326593] l) (d [11497,281927,3326593]
  l)))))))))))))))) (s 82664511487 (s 87962374111 u (s 165329022973 u (s 274842779647 u (e (e (b 1099503239167
  [1423] (e (b 2645264367583 [13367] (e (s 5377299021823 (d [2207] (e l)) (d [2207] l))) (e (s 5377299021823
  (d [2207] l) (d [2207] l))))) (d [6337] (b 2645264367583 [13367] (e (s 5377299021823 (d [2207] l) (d [2207]
  l))) (e (s 5377299021823 (d [2207] l) (d [2207] l))))))))))) (s 87962374111 (e (s 175924748221 u (s
  274842779647 u (e (e (b 1099503239167 [1423] (e (b 2814795971551 [13367] (b 4369055455231 [203051] (e l) (s
  5377299021823 (e l) (e l))) (b 4369055455231 [203051] (e l) (s 5377299021823 (e l) (e l))))) (d [6337] (b
  2814795971551 [13367] (b 4369055455231 [203051] (e l) (s 5377299021823 l l)) (b 4369055455231 [203051] l (s
  5377299021823 l l)))))))))) (e (s 274842779647 (e (e (s 1099503239167 (e l) (e l)))) (e (e l))))))))))))) (s
  3489634303 (d [9241] (e (e (d [653,33773] (s 56451137191 (e (e l)) (b 92341796863 [10099] (e (s 274842779647
  l l)) (e l))))))) (s 4266655717 (d [9241] (d [5527,12821] (e (d [653,33773] (b 68718952447 [10099] (s
  92341796863 (e l) (e l)) (s 92341796863 (e l) (e l))))))) (b 4689231871 [9241] (e (e (d [33773] (s
  68718952447 (e l) (e l))))) (b 8933678623 [32479] (e (d [33773] (s 68718952447 l l))) (d [1987,5527,18587]
  (d [33773] (b 55834148863 [653,27551] l l)))))))) (s 2748824191 (s 3489634303 (e (e (e (d [33773] (s
  87962374111 l l))))) (s 4266655717 (e (d [12821] (e (d [33773] l)))) (d [32479] (e (e l))))) (s 3489634303
  (e (e (e l))) (s 4266655717 (e (d [5527,12821] (e l))) (s 4689231871 (e (e (d [33773] l))) (b 8933678623
  [32479] (e l) (d [1987,5527,18587] (d [33773] l)))))))))))) (d [743] (s 441024511 (e (b 1744827031 [8941] (s
  2147483647 (e l) (e l)) (s 2147483647 (s 3489634303 l (d [9241,32479] l)) (s 3489634303 l l)))) (s 558354913
  (d [8941] (s 1312649383 (s 2147483647 (e l) (e l)) (b 2147483647 [3583] (d [15443] l) (d [15443] l)))) (d
  [8941,10639] (b 1312649383 [829,1783] (s 1744827031 (s 2147483647 (s 2748824191 l l) l) (s 2147483647 (s
  2748824191 l l) (s 2748824191 l l))) (s 1744827031 (b 2147483647 [3583] (b 2748824191 [15443] l l) l) (b
  2147483647 [3583,3691] (b 2748824191 [15443] l l) (b 2748824191 [15443] l l))))))))))))))) (s 33333247 (b
  63926143 [1213] (s 66666493 (s 67108351 u (e (e (d [3359] (d [10639] (d [8941] (s 2147483647 (e l) (e
  l)))))))) (s 67108351 (e (e (e (s 536866807 (d [10639] (e (s 2147483647 (d [1439] (b 5497648297 [9241] l l))
  (d [1439] l)))) (d [10639] (e (s 2147483647 (d [1439] l) (d [1439] l)))))))) (e (e (e (d [10639] l)))))) (s
  66666493 (s 67108351 (e (e (d [3359] (s 536866807 (d [10639] (e (s 2147483647 (s 2748824191 (d [9241] l) (d
  [9241] l)) (s 2748824191 l (e l))))) (d [10639] (e (s 2147483647 (s 2748824191 l l) l))))))) (e (e (d [3359]
  (d [10639] l))))) (s 67108351 (e (e (e (s 536866807 (d [10639] l) (d [10639] l))))) (e (e (e l)))))) (b
  63926143 [1213] (s 67108351 (s 73269247 (e (s 146538493 (s 164102143 (e (s 536866807 (e (e (s 2147483647 l
  l))) (e (e l)))) (s 328203661 (s 536866807 (s 656407321 (e (s 1312814641 (s 2147483647 l l) (s 2147483647 l
  l))) (e (s 2147483647 l l))) (s 656407321 (e (s 1312814641 (s 2147483647 l l) (s 2147483647 l l))) (e l)))
  (s 536866807 (e (s 1312649383 l l)) (e l)))) (s 164102143 (e (s 536866807 (e (e l)) (e l))) (s 328203661 (s
  536866807 (s 656407321 (e l) (e l)) (s 656407321 (e l) (e l))) (s 536866807 (e l) (e l)))))) (s 89583103 (e
  (e (s 536866807 l l))) (s 109051903 (s 164102143 (e (s 536866807 (d [547,10639] l) (d [547,10639] l))) (s
  328203661 (s 536866807 (s 656407321 (d [547,10639] l) (d [547,10639] l)) (s 656407321 l l)) (s 441024511 (s
  536866807 (d [547] l) (d [547] l)) (s 536866807 (d [547,10639] l) (d [547,10639] l))))) (s 164102143 (e (s
  536866807 (s 872413567 l l) (s 872413567 l l))) (s 328203661 (s 536866807 l l) (s 441024511 l (s 536866807 l
  l))))))) (s 73269247 (e (s 146538493 (s 164102143 (e (e l)) (s 328203661 (e l) (e l))) (s 164102143 (e (e
  l)) (s 328203661 (e l) (e l))))) (s 89583103 (e (e l)) (s 109051903 (s 164102143 (e (e l)) (s 328203661 (e
  l) (s 441024511 l l))) (s 164102143 (e (e l)) (s 328203661 l l)))))) (s 67108351 (s 73269247 (e (s 146538493
  (s 164102143 (e (s 536866807 (e l) (e l))) (b 328203661 [743] (s 536866807 l l) (s 536866807 l l))) (s
  164102143 (e (s 536866807 l l)) (b 328203661 [743] (s 536866807 l l) (s 536866807 l l))))) (s 89583103 (e (e
  l)) (s 109051903 (s 164102143 (e (s 536866807 l l)) (b 328203661 [743] (s 536866807 l l) (s 441024511 l l)))
  (s 164102143 (e (s 536866807 l l)) (b 328203661 [743] l l))))) (s 73269247 (e (s 146538493 (s 164102143 (e
  (e l)) (b 328203661 [743] l l)) (s 164102143 (e l) (b 328203661 [743] l l)))) (s 89583103 (e (e l)) (s
  109051903 (s 164102143 (e l) (b 328203661 [743] l l)) (s 164102143 (e l) (b 328203661 [743] l
  l)))))))))))))) (s 4194271 (s 4579327 u (e (b 16777183 [557,907,1447] (s 33333247 (s 33554167 (s 63926143 (s
  66666493 (e (s 198712831 u (e (d [3359] (s 794851327 u (s 1073733343 u (e (s 2147483647 u (e (s 5497648297 u
  (b 8182546303 [1871] (s 12717621247 u (s 22933273591 u (d [33773] (e (b 92341796863 [39863] (d [24407] (s
  274842779647 (e (d [561083] (e l))) (e (d [561083] (d [1423] l))))) (d [1429,24407] (s 274842779647 (s
  369366460927 (e (d [78437,561083] l)) (e (d [561083] l))) (s 369366460927 (e l) (e l))))))))) (s 12717621247
  (s 22933273591 (s 25435242493 u (d [33773] (e (s 183466188727 (s 274842779647 (e (e l)) (e (e l))) (s
  274842779647 (e (e l)) (e l)))))) (s 25435242493 (d [33773] (s 87962372767 (d [24407] (s 274842779647 (e (e
  l)) (e (e l)))) (b 92341796863 [39863] (d [24407] (s 274842779647 (e (e (e l))) (e (e l)))) (d [1429,24407]
  (s 274842779647 (s 369366460927 (e l) (e l)) (s 369366460927 (e l) (e l))))))) (d [33773] (s 87962372767 (d
  [24407] (s 274842779647 l l)) (b 92341796863 [39863] (d [24407] (s 274842779647 l l)) (d [1429,24407] (s
  274842779647 l l))))))) (s 22933273591 (d [33773] (e (e l))) (d [33773] (s 87962372767 l (b 92341796863
  [39863] (d [24407] l) (d [1429,24407] l))))))))))))))))) (e (s 198712831 (e (s 397425661 (e (s 1073733343 (e
  (s 2147483647 (d [1439] l) l)) (e (s 2147483647 l l)))) (e (s 1073733343 (e l) (e l))))) (e (e (s 794851327
  (s 1073733343 (e l) (e l)) (s 1073733343 l l))))))) (s 66666493 (e (s 198712831 (e (s 397425661 (d [3359] (s
  1073733343 (e (s 2147483647 (s 2748824191 l l) l)) (e (s 2147483647 l l)))) (d [3359] (s 1073733343 (e l) (e
  l))))) (e (d [3359] (s 794851327 (s 1073733343 l l) (s 1073733343 l l)))))) (e (s 198712831 (e (s 397425661
  (e l) (e l))) (e (e l)))))) (s 63926143 (s 66666493 (e (s 198712831 (e (s 397425661 (d [3359] l) (d [3359]
  l))) (e (d [3359] l)))) (e (s 198712831 (e l) (e l)))) (s 66666493 (e (s 198712831 (e l) (e l))) (e (s
  198712831 (e l) (e l)))))) (s 33554167 (s 63926143 (s 73269247 (e (s 146538493 (s 164102143 (s 198712831 (e
  (s 397425661 (e (s 1073733343 (e l) (e l))) (e (s 1073733343 (e l) (e l))))) (e (e (s 794851327 (s
  1073733343 l l) (s 1073733343 l l))))) (s 198712831 (e (s 397425661 (e (s 1073733343 l l)) (e l))) (e (e
  l)))) (s 164102143 (s 198712831 (e (s 397425661 (e (s 1073733343 l l)) (e l))) (e (e l))) (s 198712831 (e (s
  397425661 (e l) (e l))) (e (e l)))))) (s 89583103 (e (s 198712831 (e (s 397425661 (e l) (e l))) (e l))) (s
  109051903 (s 164102143 (s 198712831 (e (s 397425661 (e l) (e l))) (e (e l))) (s 198712831 (e (s 397425661 (s
  441024511 (d [547] l) (d [547] l)) (s 441024511 (d [547] l) (d [547] l)))) (e (s 441024511 l (s 794851327 l
  l))))) (s 164102143 (s 198712831 (e (s 397425661 (e l) (e l))) (e (e l))) (s 198712831 (e (s 397425661 (s
  441024511 l l) (s 441024511 l l))) (e l)))))) (s 73269247 (e (s 146538493 (s 164102143 (s 198712831 (e (s
  397425661 (e l) (e l))) (e (e l))) (s 198712831 (d [743] (s 397425661 (e l) (e l))) (d [743] l))) (s
  164102143 (s 198712831 (e (s 397425661 (e l) (e l))) (e l)) (s 198712831 (d [743] l) (d [743] l))))) (s
  89583103 (e (s 198712831 (e l) (e l))) (s 109051903 (s 164102143 (s 198712831 (e (s 397425661 (e l) (e l)))
  (e l)) (s 198712831 (d [743] l) (d [743] l))) (s 164102143 (s 198712831 (e l) (e l)) (s 198712831 (d [743]
  l) (d [743] l))))))) (s 63926143 (s 73269247 (e (s 146538493 (s 164102143 (s 198712831 (e l) (e l)) (s
  198712831 (e l) (e l))) (s 164102143 (s 198712831 (e l) (e l)) (s 198712831 (e l) (e l))))) (s 89583103 (e
  (s 198712831 l l)) (s 109051903 (s 164102143 (s 198712831 (e l) (e l)) (s 198712831 (e l) (e l))) (s
  164102143 (s 198712831 (e l) (e l)) (s 198712831 (e l) (e l)))))) (s 73269247 (e (s 146538493 (s 164102143
  (s 198712831 (e l) (e l)) (s 198712831 l l)) (s 164102143 (s 198712831 l l) (s 198712831 l l)))) (s 89583103
  (e l) (s 109051903 (s 164102143 (s 198712831 (e l) (e l)) (s 198712831 (d [743] l) (d [743] l))) (s
  164102143 (s 198712831 l l) (s 198712831 l l)))))))) (s 33333247 (s 33554167 (s 63926143 (s 66666493 (e (s
  198712831 (e l) (e l))) (e (s 198712831 l l))) (s 66666493 (e (s 198712831 l l)) (e (s 198712831 l l)))) (s
  63926143 (s 66666493 (e (s 198712831 l l)) (e (s 198712831 l l))) (s 66666493 (e (s 198712831 l l)) (e l))))
  (s 33554167 (s 63926143 (s 73269247 (e (s 146538493 (s 164102143 l l) (s 164102143 l l))) (s 89583103 (e l)
  (s 109051903 (s 164102143 (s 198712831 l l) (s 198712831 l l)) (s 164102143 l l)))) (s 73269247 (e l) (s
  89583103 (e l) (s 109051903 (s 164102143 l l) (s 164102143 l l))))) (s 63926143 (s 73269247 (e l) (s
  89583103 l (s 109051903 (s 164102143 l l) (s 164102143 l l)))) (s 73269247 (e l) (s 89583103 l (s 109051903
  l l))))))))) (s 4579327 (e (b 16777183 [907,1447] (e (s 63926143 (s 67108351 (e (s 164102143 (s 198712831 l
  l) (s 198712831 l l))) (e (s 164102143 l l))) (s 67108351 (e (s 164102143 l l)) (e l)))) (e (s 63926143 (s
  67108351 (e l) (e l)) (s 67108351 (e l) (e l)))))) (e (b 13631383 [907] (b 16777183 [1447] (e (s 63926143 l
  l)) (e (s 63926143 l l))) (b 16777183 [557,1447] (s 33333247 (b 63926143 [1213] l l) (b 63926143 [1213] l
  l)) (s 33333247 (b 63926143 [1213] l l) (b 63926143 [1213] l l))))))))))) (s 776221 (e (s 1722751 (e (s
  3445501 (s 4194271 u (e (s 13631383 (d [1447] (e (s 63926143 (s 99356287 (e (e l)) (e (e l))) (s 99356287 (e
  l) (e l))))) (d [1447] (e (s 63926143 (s 67108351 (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903
  l l)) (b 99356287 [1013] l l)) (s 67108351 (b 99356287 [1013] l l) (b 99356287 [1013] l l)))))))) (s 4194271
  (e (s 13782007 (d [1447] (s 33554167 (s 63926143 (b 99356287 [1013] (s 109051903 (e (e l)) (e l)) (s
  109051903 (e l) (e l))) (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l)))) (s 63926143
  (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l))) (b 99356287 [1013] (s 109051903 l l)
  (s 109051903 l l))))) (d [1447] (s 33554167 (s 63926143 (b 99356287 [1013] l l) (b 99356287 [1013] l l)) (s
  63926143 (b 99356287 [1013] l l) (b 99356287 [1013] l l)))))) (e (s 13631383 (s 13782007 (d [1447] (e l)) (d
  [1447] (e l))) (s 13782007 (d [1447] (e l)) (d [1447] (e l)))))))) (e (s 4194271 (s 4579327 (e (d [1447] (s
  33554167 l l))) (e (d [1447] l))) (s 4579327 (e (d [1447] l)) (e (s 13631383 l (d [1447] l)))))))) (e (s
  1722751 (s 3104887 (s 3445501 (s 4194271 (s 6209773 (e (d [1447] l)) (e (d [1447] l))) (s 6209773 (e (s
  13631383 l l)) (e l))) (s 4194271 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e l)))) (s 3445501 (s 4194271 (e
  (d [907,1447] l)) (e (b 13631383 [907] l l))) (s 4194271 (e l) (e l)))) (s 3104887 (s 4194271 (s 4579327 (s
  6209773 (e l) (e l)) (s 6209773 (e l) (e l))) (s 4579327 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e l))))
  (s 4194271 (s 4579327 (e l) (e l)) (s 4579327 (e l) (e l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_8 : chk tree_8 (Frame.mk [524221,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [524221,499423,388111,131071,313,43,13] 1954482300722581937422011677701920435496936765716341624982900572160 977690236048911897803627477805494588433003983840091404836131098305 0 524221) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_9 : T :=
  (b 63926143 [761,1213] (s 66666493 u (s 67108351 u (s 90166183 u (s 99356287 u (e (e (s 397425151 (d [5197]
  (d [8941] (s 2147477503 (s 2147483647 (b 3179401207 [1439] l l) (b 3179401207 [1439] l l)) (s 2147483647 (b
  3179401207 [1439] l l) (b 3179401207 [1439] l l))))) (d [5197] (d [8941] (s 2147477503 l l)))))))))) (s
  66666493 (s 67108351 u (s 90166183 u (s 99356287 u (e (e (s 397425151 (d [3359,5197] (d [8941] (s 2147477503
  (s 2147483647 (s 2748824191 l l) l) (s 2147483647 (s 2748824191 l l) l)))) (d [3359,5197] (d [8941] (s
  2147477503 l l))))))))) (s 67108351 (s 90166183 u (s 99356287 u (e (e (s 397425151 (b 536866807 [5197] (e (e
  (s 2147477503 (s 2147483647 (s 2748824191 (s 3179401207 (d [9241] l) (d [9241] l)) (b 3179401207 [1439] (d
  [9241] l) (d [9241] l))) (s 2748824191 l (b 3179401207 [1439] l l))) (s 2147483647 (s 2748824191 (s
  3179401207 l l) (b 3179401207 [1439] (d [677,9241] l) (d [677,9241] l))) (s 2748824191 l (b 3179401207
  [1439] l l)))))) (e (e (s 2147477503 (s 2147483647 (s 2748824191 l l) l) (s 2147483647 (s 2748824191 l l)
  l))))) (b 536866807 [5197] (e (e (s 2147477503 (s 2147483647 l l) (s 2147483647 l l)))) (e (e l)))))))) (s
  90166183 (s 99356287 (e (e (s 721329463 (d [8941] (s 2147477503 (s 2147483647 (e (d [9241] (e (e l)))) (e (e
  (e l)))) (s 2147483647 (e (d [9241] (e l))) (e (e l))))) (d [8941] (s 2147477503 (s 2147483647 (e (d [9241]
  l)) (e (e l))) (s 2147483647 (e (d [9241] l)) (e l))))))) (e (e (s 397425151 (s 721329463 (d [8941] (s
  2147477503 l l)) (d [8941] l)) (s 721329463 (d [8941] l) (d [8941] l)))))) (s 99356287 (e (e (d [5197] (d
  [8941] l)))) (e (e (s 397425151 (d [5197] l) (d [5197] l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_9 : chk tree_9 (Frame.mk [33333247,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [33333247,1048573,776221,499423,262111,131071,43] 53033352572543319410735252786244362411626205949195519679019106059802753779420532572160 26528801609775644179315883127565005990792326267401816057607800046725007415591365037085 0 33333247) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_10 : T :=
  (s 99356287 u (s 146538493 (s 164102143 u (e (s 397425151 (b 536866807 [5197] u (d [5279] (e (s 2147477503
  (s 2147483647 u (b 3179401207 [15443] u (e (s 8182546303 (b 12717604831 [761] (e (s 42010148863 (e (d
  [28627] (d [1511,9719] (b 549686607871 [853] (d [18583] (e l)) (d [18583] l))))) (e (s 91733096617 (d
  [28627] (d [1511] (b 549686607871 [853] l l))) (b 168039310903 [13697,28627] (d [1511,9719] (b 549686607871
  [853] l l)) (d [1511,9719] (b 549686607871 [853] l l))))))) (e (s 42010148863 (e (d [28627] l)) (e (s
  91733096617 (d [28627] l) (b 168039310903 [13697,28627] l l)))))) (b 12717604831 [761] (e (s 42010148863 (e
  (d [28627] l)) (e (s 91733096617 l l)))) (e (s 42010148863 (e l) (e l)))))))) (s 2147483647 (b 3179401207
  [15443] u (d [9241] (s 8182546303 (b 12717604831 [761] (e (s 42010148863 (e (d [28627] (d [9719] (b
  549686607871 [853] (d [18583] (e l)) (d [18583] (d [24169] l)))))) (e (s 91733096617 (d [28627] (e (b
  549686607871 [853] l l))) (b 168039310903 [13697,28627] (d [9719] (b 549686607871 [853] l l)) (d [9719] (b
  549686607871 [853] l l))))))) (e (s 42010148863 (e (d [28627] (d [9719] l))) (e (s 91733096617 (d [28627] l)
  (b 168039310903 [13697,28627] l l)))))) (b 12717604831 [761] (e (s 42010148863 (e (d [28627] l)) (e (s
  91733096617 l (b 168039310903 [13697,28627] l l))))) (e (s 42010148863 (e l) (e l))))))) (b 3179401207
  [15443] (e (s 8182546303 (d [761] (e (s 42010148863 (e l) (e l)))) (d [761] (e (s 42010148863 l l))))) (e (s
  8182546303 (b 12717604831 [761] (e (s 42010148863 l l)) (e l)) (b 12717604831 [761] (e l) (e l)))))))))) (b
  536866807 [5197] (d [5279] (e (s 2147477503 (s 2147483647 (d [15443] (b 8182546303 [1447,9241] (e (e (s
  42010148863 (e l) (e l)))) (e (e (s 42010148863 l l))))) (d [15443] (b 8182546303 [1447] (e (e l)) (e l))))
  (s 2147483647 (d [15443] (b 8182546303 [1447,9241] (e (e l)) (e (e l)))) (d [15443] (b 8182546303 [1447] (e
  l) (e l))))))) (d [5279] (e (s 2147477503 (s 2147483647 (d [15443] (b 8182546303 [1447,9241] l l)) (d
  [15443] (b 8182546303 [1447] l l))) (s 2147483647 (d [15443] (b 8182546303 [1447,9241] l l)) (d [15443] (b
  8182546303 [1447] l l)))))))))) (s 164102143 (e (s 397425151 (b 536866807 [5197] u (e (e (s 2147477503 (s
  2147483647 (s 3179401207 (d [9241] (s 8182546303 (d [761] (e (s 37513854463 (e (d [593,28627] (d [1511] (s
  549686607871 l l)))) (e (d [593,28627] (d [1511] l)))))) (d [761] (e (s 37513854463 (e (d [593,28627] l)) (e
  (d [593,28627] l))))))) (d [9241] (s 8182546303 (b 12717604831 [761] (e (s 37513854463 (e l) (e l))) (e (s
  37513854463 (e l) (e l)))) (b 12717604831 [761] (e (s 37513854463 (e l) (e l))) (e (s 37513854463 l l))))))
  (s 3179401207 (e (s 8182546303 (d [761] (e l)) (d [761] (e l)))) (e (s 8182546303 (b 12717604831 [761] (e l)
  (e l)) (b 12717604831 [761] (e l) (e l)))))) (s 2147483647 (s 3179401207 (d [9241] (s 8182546303 (d [761] (e
  l)) (d [761] (e l)))) (d [9241] (s 8182546303 (b 12717604831 [761] (e l) (e l)) (b 12717604831 [761] (e l)
  (e l))))) (s 3179401207 (e (s 8182546303 (d [761] l) (d [761] l))) (e (s 8182546303 (b 12717604831 [761] l
  l) (b 12717604831 [761] l l))))))))) (b 536866807 [5197] (e (e (s 2147477503 (s 2147483647 (e (b 8182546303
  [1447,9241] (e l) (e l))) (e (b 8182546303 [1447] (e l) (e l)))) (s 2147483647 (e (b 8182546303 [1447,9241]
  (e l) (e l))) (e (b 8182546303 [1447] l l)))))) (e (e (s 2147477503 (s 2147483647 (e (b 8182546303
  [1447,9241] l l)) (e l)) (s 2147483647 (e (b 8182546303 [1447,9241] l l)) (e l)))))))) (e (s 397425151 (b
  536866807 [5197] (d [5279] (e (s 2147477503 (s 2147483647 (b 3179401207 [15443] l l) (b 3179401207 [15443] l
  l)) (s 2147483647 (b 3179401207 [15443] l l) (b 3179401207 [15443] l l))))) (d [5279] (e (s 2147477503 (s
  2147483647 l l) (s 2147483647 l l))))) (b 536866807 [5197] (d [5279] (e (s 2147477503 (s 2147483647 l l) (s
  2147483647 l l)))) (d [5279] (e l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_10 : chk tree_10 (Frame.mk [73269247,67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [73269247,67108351,63926143,1048573,776221,262111,313] 500090109918751271900501249786729181207412051002272749397625339555189195703392208668270928813180846080 250159389916158505803121118508820448428030120671743093047205582022694782147366612379341091744290997405 0 73269247) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_11 : T :=
  (s 99356287 (e (e (b 536866807 [5197] (e (e (s 2147477503 (s 2147483647 u (e (s 8182546303 (e (e (e (e (d
  [28627] (d [1511] (s 549686607871 (e l) (e l)))))))) (e (e (e (e l))))))) (s 2147483647 (e (b 8182546303
  [9241] (e (e (e (e (d [28627] (e (s 549686607871 (e l) (e l)))))))) (e (e (e (e l)))))) (e (s 8182546303 (e
  (e l)) (e (e l)))))))) (e (e (s 2147477503 (s 2147483647 (e (b 8182546303 [9241] (d [761] l) (d [761] l)))
  (e (s 8182546303 l l))) (s 2147483647 (e (b 8182546303 [9241] l l)) (e (s 8182546303 l l))))))))) (e (e (s
  397425151 (b 536866807 [5197] (e (e l)) (e (e l))) (b 536866807 [5197] (e (e l)) (e (e l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_11 : chk tree_11 (Frame.mk [89583103,67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [89583103,67108351,63926143,1048573,776221,262111] 611438298455348234784597231184555600460624890483247541255690356565524290059225630129565627806740643840 305858942337381859399852940768599254746461505019141123341780781731167716336297333798716234846268722845 0 89583103) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_12 : T :=
  (s 99356287 (s 109051903 u (s 164102143 u (e (s 436206367 (s 536866807 u (s 721329463 u (e (s 2147483647 u
  (d [15443] (s 8182546303 (d [761] (e (s 42010148863 (e (e l)) (d [5503,92641] (s 168039310903 l l))))) (d
  [761] (e (s 42010148863 (e l) (d [5503,92641] l)))))))))) (s 536866807 (b 721329463 [5279] u (e (b
  2147477503 [3691] (s 2147483647 u (s 2583263461 u (d [15443] (s 8182546303 (s 8533311487 u (s 13958536981 (e
  (s 42010148863 u (d [5503,92641] (d [15217] (d [1511] (e (s 903104488927 l l))))))) (e (s 41332215391 (s
  42010148863 (e (e (d [617,1511] l))) (d [92641] (e (d [617,1511] l)))) (s 42010148863 (e (e (s 223336591711
  l l))) (d [5503,92641] (e l))))))) (s 8533311487 (e (s 17066622973 (e (e (e (e (d [1511] l))))) (e (e (e
  l))))) (s 13958536981 (e (s 42010148863 (e (d [15217] l)) (d [5503,92641] (d [15217] l)))) (e (s 41332215391
  (s 42010148863 (e l) (d [92641] l)) (s 42010148863 (e l) (d [5503,92641] l)))))))))) (s 2147483647 (s
  2583263461 u (d [9241,15443] (b 8182546303 [1367] (s 8533311487 u (s 13958536981 (e (s 42010148863 u (d
  [5503,92641] (d [15217] (e (e (s 903104488927 l l))))))) (e (s 41332215391 (s 42010148863 (e (e (d [617] (e
  l)))) (d [92641] (e (d [617] l)))) (s 42010148863 (e (e (s 223336591711 l (e l)))) (d [5503,92641] (e (s
  223336591711 l l)))))))) (s 8533311487 (e (s 17066622973 (e (e (e (e (e l))))) (e (e (e (e l)))))) (s
  13958536981 (e (s 42010148863 (e (d [15217] l)) (d [5503,92641] (d [15217] l)))) (e (s 41332215391 (s
  42010148863 (e (e l)) (d [92641] l)) (s 42010148863 (e (e l)) (d [5503,92641] l))))))))) (s 2583263461 (d
  [15443] (b 8182546303 [55021] (e (e (s 42010148863 (e (e l)) (d [92641] l)))) (e (e (s 42010148863 l l)))))
  (d [15443] (b 8182546303 [1367] (s 8533311487 (e (s 17066622973 (e l) (e l))) (s 13958536981 (e l) (e l)))
  (s 8533311487 (e (s 17066622973 (e l) (e l))) (s 13958536981 (e l) (e l)))))))))) (b 721329463 [5279] (e (b
  2147477503 [3691] (s 2147483647 (s 2583263461 u (d [9241,15443] (b 8182546303 [3313] (s 8533311487 u (d
  [761] (e (s 41332215391 (s 42010148863 (e (e (d [617,1511] l))) (e (s 168039310903 l (d [617,1511] l)))) (s
  42010148863 (s 75018264151 (e (d [1511] l)) (s 111668296063 (e l) (e l))) (b 75018264151 [5503] (e (s
  168039310903 l l)) (s 111668296063 (e l) (s 168039310903 l l)))))))) (s 8533311487 (d [761] (s 17066622973
  (e (e (e (e (d [1511] l))))) (e (e (e l))))) (d [761] (e (s 41332215391 (s 42010148863 (e l) (e l)) (s
  42010148863 (s 75018264151 l (s 111668296063 l l)) (b 75018264151 [5503] l l))))))))) (s 2583263461 (d
  [15443] (b 8182546303 [55021] (d [761] (e (s 42010148863 (e l) (e l)))) (d [761] (e (s 42010148863 l l)))))
  (d [15443] (b 8182546303 [3313] (s 8533311487 (d [761] (s 17066622973 (e l) (e l))) (d [761] (e l))) (s
  8533311487 (d [761] (s 17066622973 (e l) (e l))) (d [761] (e l))))))) (s 2147483647 (s 2583263461 (d
  [9241,15443] (b 8182546303 [55021] (d [761] (e (s 42010148863 (e (e l)) (e l)))) (d [761] (e (s 42010148863
  (e l) (e l)))))) (d [9241,15443] (b 8182546303 [1367,3313] (s 8533311487 (d [761] (s 17066622973 (e (e l))
  (e l))) (d [761] (e l))) (s 8533311487 (d [761] (s 17066622973 (e l) (e l))) (d [761] (e l)))))) (s
  2583263461 (d [15443] (b 8182546303 [55021] (d [761] (e l)) (d [761] l))) (d [15443] (b 8182546303
  [1367,3313] (s 8533311487 (d [761] l) (d [761] l)) (s 8533311487 (d [761] l) (d [761] l)))))))) (e (b
  2147477503 [3691] (s 2147483647 (s 2583263461 (d [9241,15443] (b 8182546303 [55021] (d [761] l) (d [761]
  l))) (d [9241,15443] (b 8182546303 [3313] (s 8533311487 (d [761] l) (d [761] l)) (s 8533311487 (d [761] l)
  (d [761] l))))) (s 2583263461 (d [15443] (b 8182546303 [55021] l l)) (d [15443] (b 8182546303 [3313] l l))))
  (s 2147483647 (s 2583263461 (d [9241,15443] (b 8182546303 [55021] (d [761] l) (d [761] l))) (d [9241,15443]
  (b 8182546303 [1367,3313] l l))) (s 2583263461 (d [15443] (b 8182546303 [55021] l l)) (d [15443] (b
  8182546303 [1367,3313] l l)))))))))))) (s 109051903 (s 164102143 u (e (s 397425151 (s 536866807 u (b
  721329463 [5279] u (d [547] (s 2147477503 (s 2147483647 u (b 3179401207 [15443] (e (s 8182546303 (d [761] (e
  (s 42010148863 u (b 68266491277 [92641] u (d [593] (s 168039310903 (d [1511] (e (e (d [13367] l)))) (d
  [1511,10253] (d [18583] (s 903104488927 l (d [26479] l)))))))))) (d [761] (e (s 42010148863 (e (d [593] l))
  (b 68266491277 [92641] (d [593] l) (d [593] l))))))) (e (s 8182546303 (b 12717604831 [761] (e (s 42010148863
  (e l) (b 68266491277 [92641] l l))) (e (s 42010148863 (e l) (b 68266491277 [92641] l l)))) (b 12717604831
  [761] (e (s 42010148863 l l)) (e (s 42010148863 l l))))))) (s 2147483647 (b 3179401207 [15443] (d [9241] (s
  8182546303 (d [761] (e (s 42010148863 u (b 68266491277 [92641] u (d [593] (s 168039310903 (e (e (e (d
  [13367] l)))) (d [10253] (d [18583] (s 903104488927 (e l) (b 1344324763021 [26479] l l)))))))))) (d [761] (e
  (s 42010148863 (e (d [593] l)) (b 68266491277 [92641] (d [593] l) (d [593] l))))))) (d [9241] (s 8182546303
  (b 12717604831 [761] (e (s 42010148863 (e l) (b 68266491277 [92641] l l))) (e (s 42010148863 (e l) (b
  68266491277 [92641] l l)))) (b 12717604831 [761] (e (s 42010148863 (e l) (b 68266491277 [92641] l l))) (e (s
  42010148863 l l)))))) (b 3179401207 [15443] (e (s 8182546303 (d [761] (e l)) (d [761] (e l)))) (e (s
  8182546303 (b 12717604831 [761] (e l) (e l)) (b 12717604831 [761] (e l) (e l)))))))))) (s 536866807 (b
  721329463 [5279] (d [547] (s 2147477503 u (s 2147483647 u (d [15443] (b 8182546303 [1447] (e (e (s
  42010148863 (e (e (e (e l)))) (s 68266491277 (e (e l)) (e (e l)))))) (e (e (s 42010148863 (e (e l)) (s
  68266491277 l (e l)))))))))) (d [547] (s 2147477503 (s 2147483647 (d [15443] (b 8182546303 [1447,9241] (e (e
  l)) (e (e l)))) (d [15443] (b 8182546303 [1447] (e l) (e l)))) (s 2147483647 (d [15443] (b 8182546303
  [1447,9241] (e l) (e l))) (d [15443] (b 8182546303 [1447] (e l) (e l))))))) (b 721329463 [5279] (d [547] (s
  2147477503 (s 2147483647 (d [15443] (b 8182546303 [1447,9241] (d [761] l) (d [761] l))) (d [15443] (b
  8182546303 [1447] (d [761] l) (d [761] l)))) (s 2147483647 (d [15443] (b 8182546303 [1447,9241] (d [761] l)
  (d [761] l))) (d [15443] (b 8182546303 [1447] l l))))) (d [547] (s 2147477503 (s 2147483647 (d [15443] (b
  8182546303 [1447,9241] l l)) (d [15443] (b 8182546303 [1447] l l))) (s 2147483647 (d [15443] (b 8182546303
  [1447,9241] l l)) (d [15443] l))))))))) (s 164102143 (e (s 397425151 (s 436206367 (s 536866807 u (s
  721329463 (e (s 2147483647 u (s 3179401207 u (e (s 8182546303 (b 12717604831 [761] (e (e (e (e l)))) (e (e
  (e l)))) (b 12717604831 [761] (e (e (e l))) (e (e l)))))))) (e (s 2147483647 (s 3179401207 (d [9241] (s
  8182546303 (d [761] (e l)) (d [761] l))) (d [9241] (s 8182546303 (b 12717604831 [761] l l) (b 12717604831
  [761] l l)))) (s 3179401207 (e (s 8182546303 (d [761] l) (d [761] l))) (e (s 8182546303 l l))))))) (s
  536866807 (s 721329463 (e (s 2147477503 (s 2147483647 u (s 3179401207 u (s 4266655717 (s 8182546303 u (b
  12717604831 [12821] u (e (e (e (e (d [1511] l))))))) (s 8182546303 (s 12717604831 (s 13958536981 (e (e (e (d
  [15217] (d [853,1511] (e (e (d [13367] l)))))))) (e (e (b 75018264151 [593] (e (d [1511] l)) (e (s
  223336591711 l l)))))) (s 13958536981 (e (e (e (d [15217] l)))) (e (d [1223] (b 75018264151 [593] (e l) (e
  l)))))) (s 12717604831 (s 13958536981 (e (e (e l))) (e (e (b 75018264151 [593] l l)))) (s 13958536981 (e (e
  (e l))) (e (d [1223] l)))))))) (s 2147483647 (s 3179401207 u (s 4266655717 (b 8182546303 [9241] u (b
  12717604831 [12821] u (e (e (e (e (e l))))))) (b 8182546303 [1367,9241] (s 12717604831 (s 13958536981 (e (e
  (e (d [15217] (d [853] (e (e (d [13367] l)))))))) (e (e (b 75018264151 [593] (e (e l)) (e (s 223336591711 l
  l)))))) (s 13958536981 (e (e (e (d [15217] l)))) (e (d [1223] (b 75018264151 [593] (e l) (e l)))))) (s
  12717604831 (s 13958536981 (e (e (e l))) (e (e (b 75018264151 [593] l (e l))))) (s 13958536981 (e (e (e l)))
  (e (d [1223] (b 75018264151 [593] l l)))))))) (s 3179401207 (s 4266655717 (s 8182546303 (d [12821] (e (e (d
  [593] (e l))))) (d [12821] (e (e l)))) (b 8182546303 [1367] (s 13958536981 (e (e l)) (e (e l))) (s
  13958536981 (e (e l)) (e (e l))))) (s 4266655717 (s 8182546303 (b 12717604831 [12821] (e (e l)) (e (e l)))
  (b 12717604831 [12821] (e (e l)) (e l))) (b 8182546303 [1367] (s 12717604831 (s 13958536981 (e l) (e l)) (s
  13958536981 (e l) (e l))) (s 12717604831 (s 13958536981 (e l) (e l)) (s 13958536981 (e l) (e l))))))))) (e
  (s 2147477503 (s 2147483647 (s 3179401207 (s 4266655717 (b 8182546303 [9241] (d [12821] (e l)) (d [12821] (e
  l))) (b 8182546303 [9241] (s 13958536981 (e l) (e l)) (s 13958536981 (e l) (e l)))) (s 4266655717 (b
  8182546303 [9241] (b 12717604831 [12821] (e l) (e l)) (b 12717604831 [12821] (e l) (e l))) (b 8182546303
  [9241] (s 12717604831 (s 13958536981 l (e l)) (s 13958536981 l (e l))) (s 12717604831 (s 13958536981 l l) (s
  13958536981 l l))))) (s 3179401207 (s 4266655717 (s 8182546303 (d [12821] l) (d [12821] l)) (s 8182546303 (s
  13958536981 l l) (s 13958536981 l l))) (s 4266655717 (s 8182546303 (b 12717604831 [12821] l l) (b
  12717604831 [12821] l l)) (s 8182546303 (s 12717604831 l l) (s 12717604831 l l))))) (s 2147483647 (s
  3179401207 (s 4266655717 (b 8182546303 [9241] (d [12821] l) (d [12821] l)) (b 8182546303 [1367,9241] (s
  13958536981 l l) (s 13958536981 l l))) (s 4266655717 (b 8182546303 [9241] (b 12717604831 [12821] l l) (b
  12717604831 [12821] l l)) (b 8182546303 [1367,9241] (s 12717604831 l l) (s 12717604831 l l)))) (s 3179401207
  (s 4266655717 (s 8182546303 l l) (b 8182546303 [1367] l l)) (s 4266655717 (s 8182546303 l l) (b 8182546303
  [1367] l l))))))) (s 721329463 (e (s 2147477503 (s 2147483647 (s 3179401207 (s 4266655717 (b 8182546303
  [9241] (d [761,12821] l) (d [761,12821] l)) (b 8182546303 [3313,9241] (d [761] l) (d [761] l))) (s
  4266655717 (b 8182546303 [9241] (b 12717604831 [761,12821] l l) (b 12717604831 [761,12821] l l)) (b
  8182546303 [3313,9241] (b 12717604831 [761] l l) (b 12717604831 [761] l l)))) (s 3179401207 (s 4266655717 (s
  8182546303 l l) (b 8182546303 [3313] l l)) (s 4266655717 (s 8182546303 l l) (b 8182546303 [3313] l l)))) (s
  2147483647 (s 3179401207 (s 4266655717 (b 8182546303 [9241] (d [761,12821] l) (d [761,12821] l)) (b
  8182546303 [1367,3313,9241] (d [761] l) (d [761] l))) (s 4266655717 (b 8182546303 [9241] l l) (b 8182546303
  [1367,3313,9241] l l))) (s 3179401207 (s 4266655717 (s 8182546303 l l) (b 8182546303 [1367,3313] l l)) (s
  4266655717 (s 8182546303 l l) (b 8182546303 [1367,3313] l l)))))) (e (s 2147477503 (s 2147483647 (s
  3179401207 (s 4266655717 (b 8182546303 [9241] l l) (b 8182546303 [3313,9241] l l)) (s 4266655717 (b
  8182546303 [9241] l l) (b 8182546303 [3313,9241] l l))) (s 3179401207 (s 4266655717 l l) (s 4266655717 l
  l))) (s 2147483647 (s 3179401207 (s 4266655717 l (b 8182546303 [1367,3313,9241] l l)) (s 4266655717 l (b
  8182546303 [1367,3313,9241] l l))) (s 3179401207 (s 4266655717 l l) (s 4266655717 l l)))))))) (s 436206367
  (s 536866807 (s 721329463 (e (s 2147483647 (e (b 8182546303 [1447,9241] (e (e (e l))) (e (e l)))) (e (b
  8182546303 [1447] (e l) (e l))))) (e (s 2147483647 (e (b 8182546303 [1447,9241] l l)) (e (b 8182546303
  [1447] l l))))) (s 721329463 (e (s 2147483647 (e (b 8182546303 [1447,9241] l l)) (e l))) (e (s 2147483647 (e
  l) (e l))))) (s 536866807 (s 721329463 (s 1291631743 (s 2147477503 (s 2147483647 (e (b 8182546303 [9241] (e
  l) (e l))) (e (s 8182546303 l l))) (s 2147483647 (e (b 8182546303 [9241] l l)) (e (s 8182546303 l l)))) (s
  2147477503 (s 2147483647 (s 4266655717 (b 8182546303 [1447,9241] l l) (b 8182546303 [1447,9241] l l)) (s
  4266655717 (b 8182546303 [1447] l l) (b 8182546303 [1447] l l))) (s 2147483647 (s 4266655717 (b 8182546303
  [1447,9241] l l) (b 8182546303 [1367,1447,9241] l l)) (s 4266655717 l (b 8182546303 [1367,1447] l l))))) (s
  1291631743 (s 2147477503 (s 2147483647 (e (b 8182546303 [9241] l l)) (e l)) (s 2147483647 (e l) (e l))) (s
  2147477503 (s 2147483647 (s 4266655717 l (b 8182546303 [1447,9241] l l)) (s 4266655717 l l)) (s 2147483647
  (s 4266655717 l l) (s 4266655717 l l))))) (s 721329463 (s 1291631743 (s 2147477503 (s 2147483647 (e l) (e
  l)) (s 2147483647 (e l) (e l))) (s 2147477503 (s 2147483647 (s 4266655717 l l) (s 4266655717 l l)) (s
  2147483647 (s 4266655717 l l) (s 4266655717 l l)))) (s 1291631743 (s 2147477503 (s 2147483647 (e l) l) (s
  2147483647 (e l) l)) (s 2147477503 (s 2147483647 (s 4266655717 l l) (s 4266655717 l l)) (s 2147483647 (s
  4266655717 l l) (s 4266655717 l l))))))))) (e (s 397425151 (s 436206367 (s 536866807 (s 721329463 (e (s
  2147483647 (b 3179401207 [15443] (d [9241] l) (d [9241] l)) (b 3179401207 [15443] l l))) (e (s 2147483647 (b
  3179401207 [15443] l l) l))) (s 721329463 (e (s 2147483647 (b 3179401207 [15443] l l) l)) (e (s 2147483647 l
  l)))) (s 536866807 (b 721329463 [5279] (e (b 2147477503 [3691] (s 2147483647 (b 3179401207 [15443] l l) l)
  (s 2147483647 (b 3179401207 [15443] l l) l))) (e (b 2147477503 [3691] (s 2147483647 l l) (s 2147483647 l
  l)))) (b 721329463 [5279] (e (b 2147477503 [3691] l l)) (e (b 2147477503 [3691] l l))))) (s 436206367 (s
  536866807 (s 721329463 (e (s 2147483647 l l)) (e (s 2147483647 l l))) (s 721329463 (e (s 2147483647 l l)) (e
  l))) (s 536866807 (b 721329463 [5279] (s 1291631743 (s 2147477503 l l) (b 2147477503 [3691] l l)) (s
  1291631743 (s 2147477503 l l) (b 2147477503 [3691] l l))) (b 721329463 [5279] (s 1291631743 l (b 2147477503
  [3691] l l)) (s 1291631743 l (b 2147477503 [3691] l l))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_12 : chk tree_12 (Frame.mk [90166183,67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [89583103,73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [90166183,67108351,63926143,1048573,776221,313,13] 615418038240468255282415692058149472353215050801235316900921045748902284006027621724051426448653680640 307849722139886363118359613312676622254679732002711460330421658998076067033206864264426442073787537045 0 90166183) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_13 : T :=
  (s 99356287 (s 109051903 (s 164102143 u (e (s 441024511 (b 536866807 [5197] (d [547] (e (s 2147477503 u (s
  2147483647 u (e (s 8182546303 (e (e (e (e l)))) (e (e (e l))))))))) (d [547] (e (s 2147477503 (s 2147483647
  (e (b 8182546303 [9241] (d [761] l) (d [761] l))) (e (s 8182546303 l l))) (s 2147483647 (e (b 8182546303
  [9241] (d [761] l) (d [761] l))) (e (s 8182546303 l l))))))) (b 536866807 [5197] (d [547,5279] (e (s
  2147477503 (s 2147483647 (d [15443] (b 5497648297 [9241] (e l) (s 7056392191 (s 8182546303 (e l) (e l)) (s
  8182546303 (b 9378463657 [2251] (e l) (e l)) (b 9378463657 [2251] (e l) (e l)))))) (d [15443] (s 5497648297
  (e l) (s 7056392191 l (s 8182546303 l l))))) (s 2147483647 (d [15443] (b 5497648297 [9241] (e l) (b
  7056392191 [677] (s 8182546303 l l) (s 8182546303 (b 9378463657 [2251] l l) (b 9378463657 [2251] l l))))) (d
  [15443] (s 5497648297 l (b 7056392191 [677] l l))))))) (d [547,5279] (e (s 2147477503 (s 2147483647 (d
  [15443] (b 5497648297 [9241] l l)) (d [15443] l)) (s 2147483647 (d [15443] (b 5497648297 [9241] l l)) (d
  [15443] l))))))))) (s 164102143 (e (s 436206367 (b 536866807 [5197] (e (e (s 2147483647 (e (b 5497648297
  [9241] l l)) (e l)))) (e (e (s 2147483647 (e l) (e l))))) (b 536866807 [5197] (e (d [829,1889] (s 2147477503
  (s 2147483647 (s 2583263461 (d [9241] l) (s 4266655717 l l)) (s 2583263461 l (s 4266655717 l l))) (s
  2147483647 (s 2583263461 (d [9241] l) (s 4266655717 l l)) (s 2583263461 l (s 4266655717 l l)))))) (e (d
  [829,1889] (s 2147477503 (s 2147483647 (s 2583263461 l l) l) (s 2147483647 (s 2583263461 l l) l))))))) (e (s
  436206367 (s 441024511 (b 536866807 [5197] (e (e (s 2147483647 l l))) (e (e l))) (b 536866807 [5197] (e (e
  l)) (e (e l)))) (s 441024511 (b 536866807 [5197] (e (e l)) (e (e l))) (b 536866807 [5197] (d [5279] (d
  [829,1889,3691] l)) (d [5279] (d [829,1889,3691] l)))))))) (s 109051903 (s 164102143 (e (s 397425151 (b
  536866807 [5197] (d [547] (e (s 2147477503 (s 2147483647 (s 3179401207 (b 5497648297 [9241] (e l) (s
  8182546303 l l)) (b 5497648297 [9241] l (s 8182546303 l l))) (s 3179401207 (s 5497648297 l l) (s 5497648297
  l l))) (s 2147483647 (s 3179401207 (b 5497648297 [9241] l l) (b 5497648297 [9241] l l)) (s 3179401207 (s
  5497648297 l l) (s 5497648297 l l)))))) (d [547] (e (s 2147477503 (s 2147483647 (s 3179401207 (b 5497648297
  [9241] l l) (b 5497648297 [9241] l l)) (s 3179401207 l l)) (s 2147483647 (s 3179401207 (b 5497648297 [9241]
  l l) (b 5497648297 [9241] l l)) (s 3179401207 l l)))))) (b 536866807 [5197] (d [547] (e (s 2147477503 (s
  2147483647 (d [1607] l) (d [1607] l)) (s 2147483647 (d [1607] l) (d [1607] l))))) (d [547] (e (s 2147477503
  (s 2147483647 l l) (s 2147483647 l l))))))) (e (s 397425151 (s 441024511 (b 536866807 [5197] (d [547] (e (s
  2147477503 (s 2147483647 l l) (s 2147483647 l l)))) (d [547] (e l))) (b 536866807 [5197] (d [547,5279] (e
  l)) (d [547,5279] (e l)))) (s 441024511 (b 536866807 [5197] (d [547] (e l)) (d [547] (e l))) (b 536866807
  [5197] (d [547,5279] (e l)) (d [547,5279] (e l))))))) (s 164102143 (e (s 397425151 (s 436206367 (b 536866807
  [5197] (e (e l)) (e (e l))) (b 536866807 [5197] (e (d [829,1889] l)) (e (d [829,1889] l)))) (s 436206367 (b
  536866807 [5197] (e (e l)) (e l)) (b 536866807 [5197] (e (b 1291631743 [829,1889] l l)) (e l))))) (e (s
  397425151 (s 436206367 (s 441024511 (b 536866807 [5197] (e l) (e l)) (b 536866807 [5197] (e l) (e l))) (s
  441024511 (b 536866807 [5197] (e l) (e l)) (b 536866807 [5197] (d [5279] l) (d [5279] l)))) (s 436206367 (s
  441024511 (b 536866807 [5197] (e l) (e l)) (b 536866807 [5197] (e l) (e l))) (s 441024511 (b 536866807
  [5197] (e l) (e l)) (b 536866807 [5197] (d [5279] l) (d [5279] l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_13 : chk tree_13 (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [90166183,89583103,73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 90166183) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_14 : T :=
  (s 73269247 (s 99356287 (s 146538493 (s 164102143 (e (d [5197] (d [8941] (s 2147477503 (s 2147483647 (e (b
  8182546303 [9241] (e (e l)) (e l))) (e (s 8182546303 (e l) (e l)))) (s 2147483647 (e (b 8182546303 [9241] (e
  l) (e l))) (e (s 8182546303 l l))))))) (e (d [5197,5279] (d [8941] (s 2147477503 (s 2147483647 l l) (s
  2147483647 l l)))))) (s 164102143 (e (d [5197] (d [8941] (s 2147477503 l l)))) (e (d [5197,5279] (d [8941]
  l))))) (s 146538493 (s 164102143 (e (s 397425151 (d [5197] (d [8941] (s 2147477503 l l))) (d [5197] (d
  [8941] l)))) (e (s 397425151 (d [5197,5279] (d [8941] l)) (d [5197,5279] (d [8941] l))))) (s 164102143 (e (s
  397425151 (d [5197] (d [8941] l)) (d [5197] (d [8941] l)))) (e (s 397425151 (d [5197,5279] l) (d [5197,5279]
  l)))))) (b 89583103 [1013] (s 99356287 (e (e (d [5197] l))) (e (e (s 397425151 (d [5197] l) (d [5197] l)))))
  (s 90166183 (s 99356287 (s 109051903 (s 164102143 (e (e (s 721329463 (d [547,8941] (s 2147477503 (s
  2147483647 u (e (s 8182546303 (e (e (e (s 68718952447 (e l) (e l))))) (e (e (e l)))))) (s 2147483647 (e (b
  8182546303 [9241] (e (e (e (s 68718952447 (e l) (e l))))) (e (e (e l))))) (e (s 8182546303 (e (e l)) (e (e
  l))))))) (d [547,8941] (s 2147477503 (s 2147483647 (e (b 8182546303 [9241] (e l) (e l))) (e (s 8182546303 (e
  l) (e l)))) (s 2147483647 (e (b 8182546303 [9241] (e l) (e l))) (e (s 8182546303 l l)))))))) (e (d [5279] (s
  721329463 (d [547,8941] (s 2147477503 (s 2147483647 (d [15443] l) l) (s 2147483647 (d [15443] l) l))) (d
  [547,8941] (s 2147477503 (s 2147483647 l l) (s 2147483647 l l))))))) (s 164102143 (e (s 436206367 (s
  721329463 (d [8941] (s 2147483647 l l)) (d [8941] (s 2147483647 l l))) (s 721329463 (d [8941] (s 2147477503
  l l)) (d [8941] (s 2147477503 l l))))) (e (s 436206367 (s 721329463 (d [8941] l) (d [8941] l)) (b 721329463
  [5279] (d [8941] l) (d [8941] l)))))) (s 109051903 (s 164102143 (e (s 397425151 (s 721329463 (d [547,8941]
  (s 2147477503 (s 2147483647 l l) (s 2147483647 l l))) (d [547,8941] (s 2147477503 l l))) (s 721329463 (d
  [547,8941] (s 2147477503 l l)) (d [547,8941] l)))) (e (s 397425151 (b 721329463 [5279] (d [547,8941] l) (d
  [547,8941] l)) (b 721329463 [5279] (d [547,8941] l) (d [547,8941] l))))) (s 164102143 (e (s 397425151 (s
  436206367 (s 721329463 (d [8941] l) (d [8941] l)) (s 721329463 (d [8941] l) (d [8941] l))) (s 436206367 (s
  721329463 l l) (s 721329463 l l)))) (e (s 397425151 (s 436206367 (s 721329463 l l) (b 721329463 [5279] l l))
  (s 436206367 (s 721329463 l l) (b 721329463 [5279] l l))))))) (s 99356287 (s 109051903 (s 164102143 (e (d
  [5197] (d [547,8941] (s 2147477503 l l)))) (e (s 441024511 (d [547,5197] (d [8941] l)) (d [547,5197,5279] (d
  [8941] l))))) (s 164102143 (e (s 436206367 (d [5197] l) (d [5197] l))) (e (s 436206367 (s 441024511 (d
  [5197] l) (d [5197] l)) (s 441024511 (d [5197] l) (d [5197,5279] l)))))) (s 109051903 (s 164102143 (e (s
  397425151 (d [5197] (d [547,8941] l)) (d [5197] l))) (e (s 397425151 (s 441024511 (d [547,5197] l) (d
  [547,5197,5279] l)) (s 441024511 (d [547,5197] l) (d [547,5197,5279] l))))) (s 164102143 (e (s 397425151 (s
  436206367 (d [5197] l) (d [5197] l)) (s 436206367 (d [5197] l) (d [5197] l)))) (e (s 397425151 (s 436206367
  l (s 441024511 l (d [5197,5279] l))) (s 436206367 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_14 : chk tree_14 (Frame.mk [63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [67108351,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [63926143,1048573,776221,262111,131071,313,43,13] 101706792370043707798551671756975447778560436585175542304062572982093537650449821204480 50876650730279832256487487912113926817967866504951789777885498634511948557701385374365 0 67108351) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_15 : T :=
  (s 67108351 (s 73269247 (s 99356287 (s 146538493 (s 164102143 (e (b 536866807 [5197] (e (e (s 2147477503 (s
  2147483647 u (e (e (e (e (e l)))))) (s 2147483647 (e (d [9241] (e (e (e l))))) (e (e (e l))))))) (e (e (s
  2147477503 (s 2147483647 (e (d [761,9241] (e l))) (e (d [761] l))) (s 2147483647 (e (d [761,9241] l)) (e (d
  [761] l)))))))) (d [743] (b 536866807 [5197] (d [5279] (d [1783] (s 2147477503 (s 2147483647 (d [15443] l)
  l) (s 2147483647 (d [15443] l) l)))) (d [5279] (d [1783] l))))) (s 164102143 (e (b 536866807 [5197] (e (e (s
  2147477503 (s 2147483647 l l) (s 2147483647 l l)))) (e (e l)))) (d [743] (b 536866807 [5197] (d [5279] (d
  [1783] l)) (d [5279] l))))) (s 146538493 (s 164102143 (e (s 397425151 (b 536866807 [5197] (e (e l)) (e (e
  l))) (b 536866807 [5197] (e (e l)) (e (e l))))) (d [743] (s 397425151 (b 536866807 [5197] (d [5279] (d
  [1783] l)) (d [5279] l)) (b 536866807 [5197] (d [5279] l) (d [5279] l))))) (s 164102143 (e (s 397425151 (b
  536866807 [5197] (e l) (e l)) (b 536866807 [5197] (e l) (e l)))) (d [743] (s 397425151 (b 536866807 [5197]
  (d [5279] l) (d [5279] l)) (b 536866807 [5197] (d [5279] l) (d [5279] l))))))) (b 89583103 [1013] (s
  99356287 (e (e (b 536866807 [5197] (e l) (e l)))) (e (e (s 397425151 (b 536866807 [5197] l l) (b 536866807
  [5197] l l))))) (s 90166183 (s 99356287 (s 109051903 (s 164102143 (e (s 536866807 (s 721329463 u (d [547] (s
  2147477503 (s 2147483647 (e (d [9241] (e (e (e (e l)))))) (e (e (e (e l))))) (s 2147483647 (e (d [9241] (e
  (e l)))) (e (e (e l))))))) (s 721329463 (d [547] (s 2147477503 (s 2147483647 (e (d [761,9241] (e (e l)))) (e
  (d [761] (e l)))) (s 2147483647 (e (d [761,9241] (e l))) (e (d [761] (e l)))))) (d [547] (s 2147477503 (s
  2147483647 (e (d [761,9241] l)) (e (d [761] l))) (s 2147483647 (e (d [761,9241] l)) (e (d [761] l)))))))) (d
  [743] (s 536866807 (b 721329463 [5279] (d [547,1783] (s 2147477503 (s 2147483647 (d [15443] l) (d [15443]
  l)) (s 2147483647 (d [15443] l) (d [15443] l)))) (d [547,1783] (s 2147477503 (s 2147483647 (d [15443] l) l)
  (s 2147483647 (d [15443] l) l)))) (b 721329463 [5279] (d [547,1783] (s 2147477503 (s 2147483647 l l) (s
  2147483647 l l))) (d [547,1783] (s 2147477503 l l)))))) (s 164102143 (e (s 436206367 (s 536866807 (s
  721329463 (e (s 2147483647 l l)) (e (s 2147483647 l l))) (s 721329463 (e (s 2147483647 l l)) (e (s
  2147483647 l l)))) (s 536866807 (s 721329463 (e (s 2147477503 l l)) (e (s 2147477503 l l))) (s 721329463 (e
  (s 2147477503 l l)) (e l))))) (d [743] (s 436206367 (s 536866807 (s 721329463 (d [1783] l) (d [1783] l)) (s
  721329463 (d [1783] l) (d [1783] l))) (s 536866807 (b 721329463 [5279] (d [1783] l) (d [1783] l)) (b
  721329463 [5279] (d [1783] l) (d [1783] l))))))) (s 109051903 (s 164102143 (e (s 397425151 (s 536866807 (s
  721329463 (d [547] (s 2147477503 (s 2147483647 (s 3179401207 l l) l) (s 2147483647 (s 3179401207 l l) l)))
  (d [547] (s 2147477503 l l))) (s 721329463 (d [547] (s 2147477503 l l)) (d [547] (s 2147477503 l l)))) (s
  536866807 (s 721329463 (d [547] (s 2147477503 l l)) (d [547] (s 2147477503 l l))) (s 721329463 (d [547] l)
  (d [547] l))))) (d [743] (s 397425151 (s 536866807 (b 721329463 [5279] (d [547,1783] l) (d [547,1783] l)) (b
  721329463 [5279] (d [547,1783] l) (d [547,1783] l))) (s 536866807 (b 721329463 [5279] (d [547,1783] l) (d
  [547,1783] l)) (b 721329463 [5279] (d [547,1783] l) (d [547,1783] l)))))) (s 164102143 (e (s 397425151 (s
  436206367 (s 536866807 (s 721329463 (e l) (e l)) (s 721329463 (e l) (e l))) (s 536866807 (s 721329463 (e l)
  (e l)) (s 721329463 (e l) (e l)))) (s 436206367 (s 536866807 (s 721329463 l l) (s 721329463 l l)) (s
  536866807 (s 721329463 (s 1291631743 l l) (s 1291631743 l l)) (s 721329463 l l))))) (d [743] (s 397425151 (s
  436206367 (s 536866807 l l) (s 536866807 (b 721329463 [5279] l l) (b 721329463 [5279] l l))) (s 436206367 (s
  536866807 l l) (s 536866807 l l))))))) (s 99356287 (s 109051903 (s 164102143 (e (b 536866807 [5197] (d [547]
  (e l)) (d [547] (e l)))) (d [743] (s 441024511 (b 536866807 [5197] (d [547] l) (d [547] l)) (b 536866807
  [5197] (d [547,5279] l) (d [547,5279] l))))) (s 164102143 (e (s 436206367 (b 536866807 [5197] (e l) (e l))
  (b 536866807 [5197] (s 558354913 (e l) (e l)) (s 558354913 (e l) (e l))))) (d [743] (s 436206367 (s
  441024511 l (b 536866807 [5197] l l)) (s 441024511 (b 536866807 [5197] l l) (b 536866807 [5197] (s 558354913
  l (d [5279] l)) (s 558354913 l (d [5279] l)))))))) (s 109051903 (s 164102143 (e (s 397425151 (b 536866807
  [5197] (d [547] l) (d [547] l)) (b 536866807 [5197] (d [547] l) (d [547] l)))) (d [743] (s 397425151 (s
  441024511 (b 536866807 [5197] l l) (b 536866807 [5197] (d [547,5279] l) (d [547,5279] l))) (s 441024511 (b
  536866807 [5197] l l) (b 536866807 [5197] (d [547,5279] l) (d [547,5279] l)))))) (s 164102143 (e (s
  397425151 (s 436206367 (b 536866807 [5197] l l) (b 536866807 [5197] l l)) (s 436206367 (b 536866807 [5197] l
  l) (b 536866807 [5197] l l)))) (d [743] (s 397425151 (s 436206367 l l) (s 436206367 l l))))))))) (s 73269247
  (s 99356287 (s 146538493 (s 164102143 (e (d [5197] (d [8941] l))) (d [743] (d [5197,5279] l))) (s 164102143
  (e (d [5197] l)) (d [743] (d [5197,5279] l)))) (s 146538493 (s 164102143 (e (s 397425151 (d [5197] l) (d
  [5197] l))) (d [743] (s 397425151 (d [5197,5279] l) (d [5197,5279] l)))) (s 164102143 (e (s 397425151 (d
  [5197] l) (d [5197] l))) (d [743] (s 397425151 l l))))) (b 89583103 [1013] (s 99356287 (e (e l)) (e (e l)))
  (s 90166183 (s 99356287 (s 109051903 (s 164102143 (e (e (s 721329463 (d [547,8941] l) (d [547,8941] l)))) (d
  [743] (d [5279] l))) (s 164102143 (e (s 436206367 (s 721329463 l l) (s 721329463 l l))) (d [743] (s
  436206367 l (b 721329463 [5279] l l))))) (s 109051903 (s 164102143 (e (s 397425151 (s 721329463 l l) (s
  721329463 l l))) (d [743] (s 397425151 (b 721329463 [5279] l l) (b 721329463 [5279] l l)))) (s 164102143 (e
  (s 397425151 (s 436206367 l l) (s 436206367 l l))) (d [743] (s 397425151 l l))))) (s 99356287 (s 109051903
  (s 164102143 (e (d [5197] l)) (d [743] (s 441024511 l (d [547,5197,5279] l)))) (s 164102143 (e (s 436206367
  l (b 558354913 [5197] l l))) (d [743] (s 436206367 l l)))) (s 109051903 (s 164102143 (e (s 397425151 (d
  [5197] l) (d [5197] l))) (d [743] (s 397425151 l l))) (s 164102143 (e (s 397425151 l l)) (d [743] l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_15 : chk tree_15 (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [63926143,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 63926143) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_16 : T :=
  (s 1722751 (e (s 3445501 (s 4194271 u (e (s 13631383 (s 16777183 (d [761] (s 63926143 u (s 99356287 u (e (e
  (s 397425151 (d [5197] (e (s 1744817023 (s 2147483647 (s 3179401207 (d [9241] (e (e (d [33773] l)))) (d
  [9241] (e (s 12717604831 (e l) (e l))))) (s 3179401207 (e (e (e l))) (e (e l)))) (s 2147483647 (s 3179401207
  (d [9241] (e (e l))) (d [9241] (e l))) (s 3179401207 (e (e l)) (e (e l))))))) (d [5197] (e (s 1744817023 (s
  2147483647 (e (d [1447,9241] l)) (e l)) (s 2147483647 (e l) (e l))))))))))) (d [761] (s 63926143 (s 99356287
  (e (e l)) (e (e l))) (s 99356287 (e (e l)) (e l))))) (b 16777183 [557] (d [761] (s 63926143 (s 67108351 (b
  99356287 [1013] (s 109051903 (e (e (b 536866807 [5197] (d [547] l) (d [547] l)))) (e (e l))) (s 109051903 (e
  (s 397425151 l l)) (e (s 397425151 l l)))) (b 99356287 [1013] (s 109051903 (e (e l)) (e (e l))) (s 109051903
  (e (s 397425151 l l)) (e (s 397425151 l l))))) (s 67108351 (b 99356287 [1013] (s 109051903 (e (e l)) (e (e
  l))) (s 109051903 (e (s 397425151 l l)) (e (s 397425151 l l)))) (b 99356287 [1013] (s 109051903 (e (e l)) (e
  l)) (s 109051903 (e l) (e l)))))) (d [761] (s 63926143 (s 67108351 (b 99356287 [1013] (s 109051903 (e l) (e
  l)) (s 109051903 (e l) (e l))) (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l)))) (s
  67108351 (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l))) (b 99356287 [1013] (s
  109051903 l l) (s 109051903 l l))))))))) (s 4194271 (e (b 13782007 [557] (s 16777183 (b 33554167 [761] (s
  63926143 (b 99356287 [1013] (s 109051903 u (e (e (s 441024223 u (d [5197] (s 1073733343 (s 1433328727 u (s
  1744827031 u (s 2147483647 u (s 2583263461 (e (b 8182546303 [55021] u (e (e (d [33773] (d [2689] (d [28627]
  (e l)))))))) (e (s 8182546303 (e (e (b 41332215391 [33773] l (e l)))) (e (e (b 41332215391 [33773] l
  l))))))))) (s 1433328727 (s 2147483647 (e (b 8182546303 [9241] (e (e (d [33773,34673] (e (d [28627] l)))))
  (e (e (d [33773,34673] (e l)))))) (e (s 8182546303 (e (e l)) (e (e l))))) (s 1744827031 (s 2147483647 (e (b
  8182546303 [9241] (e (e (e (d [2689] l)))) (e (e (e l))))) (e (s 8182546303 (e (e l)) (e l)))) (s 2147483647
  (s 2583263461 (d [9241] (b 8182546303 [55021] (e (e (d [33773] l))) (e (e l)))) (d [9241] (s 8182546303 (e
  (e l)) (e (e l))))) (s 2583263461 (e (b 8182546303 [55021] (e l) (e l))) (e (s 8182546303 (e l) (e
  l))))))))))))) (s 109051903 (e (s 397425151 u (s 441024223 u (d [547,5197] (s 1073733343 (e (s 2147483647 (e
  (b 8182546303 [1447,9241] (e (e l)) (e (e l)))) (e (b 8182546303 [1447] (e l) (e l))))) (e (s 2147483647 (e
  (b 8182546303 [1447,9241] (e l) (e l))) (e (b 8182546303 [1447] l l))))))))) (e (s 397425151 (s 441024223 (d
  [5197] (s 1073733343 (s 1744827031 (s 2147483647 (s 3179401207 l l) (s 3179401207 l l)) (s 2147483647 (s
  3179401207 l l) (s 3179401207 l l))) (s 1744827031 (s 2147483647 (s 3179401207 l l) l) (s 2147483647 (s
  3179401207 l l) l)))) (d [5197] (s 1073733343 (s 1433328727 (s 2147483647 l l) (s 1744827031 (s 2147483647 l
  l) (s 2147483647 l l))) (s 1433328727 (s 2147483647 l l) (s 1744827031 l (s 2147483647 l l)))))) (s
  441024223 (d [5197] (s 1073733343 (s 1291631743 (s 2147483647 l l) (s 1744827031 (s 2147483647 l l) (s
  2147483647 l l))) (s 1291631743 (s 2147483647 l l) (s 1744827031 l (s 2147483647 l l))))) (d [5197] (s
  1073733343 (s 1291631743 (s 2147483647 l l) (s 1433328727 l (s 1744827031 l l))) (s 1291631743 l (s
  1433328727 l (s 1744827031 l l)))))))))) (b 99356287 [1013] (s 109051903 (e (e (s 441024223 (d [547,5197] (s
  1073733343 (e (s 2147483647 (e l) (e l))) (e (s 2147483647 (e l) (e l))))) (d [547,5197] (s 1073733343 (e (s
  2147483647 (e l) l)) (e (s 2147483647 l l))))))) (e (e (s 441024223 (d [5197] (s 1073733343 (s 1744827031 l
  l) (s 1744827031 l l))) (d [5197] (s 1073733343 l l)))))) (s 109051903 (e (s 397425151 (s 441024223 (d
  [547,5197] (s 1073733343 (e l) (e l))) (d [547,5197] (s 1073733343 l l))) (s 441024223 (d [547,5197] (s
  1073733343 l l)) (d [547,5197] l)))) (e (s 397425151 (s 441024223 (d [5197] l) (d [5197] l)) (s 441024223 (d
  [5197] l) (d [5197] l))))))) (s 63926143 (b 99356287 [1013] (s 109051903 (e (e (s 441024223 (d [547,5197] l)
  (d [547,5197] l)))) (e (s 436204183 l (s 441024223 (d [5197] l) (d [5197] l))))) (s 109051903 (e (s
  397425151 (s 441024223 (d [547,5197] l) (d [547,5197] l)) (s 441024223 (d [547,5197] l) (d [547,5197] l))))
  (e (s 397425151 l l)))) (b 99356287 [1013] (s 109051903 (e (e l)) (e (s 436204183 l l))) (s 109051903 (e (s
  397425151 l l)) (e (s 397425151 l l)))))) (b 33554167 [761] (s 63926143 (b 99356287 [1013] (s 109051903 (e
  (e l)) (e (e l))) (s 109051903 (e (s 397425151 l l)) (e l))) (b 99356287 [1013] (s 109051903 (e l) (e l)) (s
  109051903 (e l) (e l)))) (s 63926143 (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l)))
  (b 99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l)))))) (s 16777183 (b 33554167 [761] (s
  63926143 (b 99356287 [1013] (s 109051903 (e (e l)) (d [4451] l)) (s 109051903 (e l) (d [4451] l))) (b
  99356287 [1013] (s 109051903 (e l) (d [4451] l)) (s 109051903 (e l) (d [4451] l)))) (s 63926143 (b 99356287
  [1013] (s 109051903 (e l) (d [4451] l)) (s 109051903 (e l) (d [4451] l))) (b 99356287 [1013] (s 109051903 (e
  l) (d [4451] l)) (s 109051903 (e l) (d [4451] l))))) (b 33554167 [761] (s 63926143 (b 99356287 [1013] l l)
  (b 99356287 [1013] l l)) (s 63926143 (b 99356287 [1013] l l) (b 99356287 [1013] l l)))))) (e (s 13631383 (s
  13782007 (s 16777183 (d [761] (s 63926143 l l)) (d [761] (s 63926143 l l))) (s 16777183 (d [761] (s 63926143
  l l)) (d [761] (s 63926143 l l)))) (b 13782007 [557] (s 16777183 (d [761] (s 63926143 l l)) (d [761] (s
  63926143 l l))) (s 16777183 (d [761] (s 63926143 l l)) (d [761] l)))))))) (e (s 4194271 (s 4579327 (e (s
  16777183 (b 33554167 [761] l l) (b 33554167 [761] l l))) (e (b 16777183 [557] (s 33333247 l l) (s 33333247 l
  l)))) (s 4579327 (e (s 16777183 (d [761] l) (d [761] l))) (e (s 13631383 (s 16777183 l l) (b 16777183 [557]
  l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_16 : chk tree_16 (Frame.mk [776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1048573,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,499423,262111,131071,313,43,13] 1517303166155372879476507711938595244969116531581599807147926425257902080 758999239525043229605136105354684896450514304542798977544898075455453535 0 1048573) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_17 : T :=
  (s 1048573 (s 1722751 (s 3104887 (s 3445501 (s 4194271 u (s 6209773 u (e (s 13631383 (e (d [761] (s 63926143
  (e (e l)) (e (e l))))) (e (d [761] (s 63926143 (s 67108351 (s 109051903 (e l) (e l)) (s 109051903 l l)) (s
  67108351 (s 109051903 l l) (s 109051903 l l))))))))) (s 4194271 (s 6209773 (e (s 13782007 u (e (b 33554167
  [761] (s 63926143 u (s 109051903 (e (e (d [5197] (b 1073733343 [547,3329] (e (s 2147477503 (s 2147483647 u
  (e (e (d [809] (e (e (d [28627] l))))))) (s 2147483647 (e (d [9241] (d [809] (e (e (d [28627] l)))))) (e (e
  (d [809] (e l))))))) (e (s 2147477503 (s 2147483647 (e (d [9241] (d [809] (e l)))) (e (e (d [809] l)))) (s
  2147483647 (e (d [9241] (d [809] l))) (e (e (d [809] l)))))))))) (d [4451] (s 436206367 (d [5197] (b
  1073733343 [3329] (e l) (e l))) (d [5197] (b 1073733343 [3329] (e l) (e l))))))) (s 63926143 (s 109051903 (e
  (e (d [5197] (d [547,3329] l)))) (d [4451] (s 436204183 (d [5197] l) (s 436206367 (d [5197] l) (d [5197]
  l))))) (s 109051903 (e (e (d [5197] l))) (d [4451] (s 436204183 l l)))))))) (e (s 13782007 (e (b 33554167
  [761] (s 63926143 (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l))) (s 63926143 (s 109051903 (e l) (e l))
  (s 109051903 (e l) (e l))))) (e (b 33554167 [761] (s 63926143 (s 109051903 l l) (s 109051903 l l)) (s
  63926143 (s 109051903 l l) (s 109051903 l l))))))) (s 6209773 (e (s 13631383 (s 13782007 (e (d [761] (s
  63926143 (e l) (e l)))) (e (d [761] (s 63926143 l l)))) (s 13782007 (e (d [761] (s 63926143 (s 67108351 (s
  109051903 l l) (s 109051903 l l)) (s 67108351 (s 109051903 l l) (s 109051903 l l))))) (e (d [761] l))))) (e
  (s 13631383 (s 13782007 (e (d [761] l)) (e (d [761] l))) (s 13782007 (e (d [761] l)) (e (d [761] l))))))))
  (s 3445501 (s 4194271 (e (d [907] (d [761] (s 33554167 (s 63926143 (s 109051903 l l) (s 109051903 l l)) (s
  63926143 l l))))) (e (b 13631383 [907] (e (d [761] l)) (e (d [761] l))))) (s 4194271 (e (b 13782007 [907] (e
  (b 33554167 [761] l l)) (e l))) (e (b 13631383 [907] (s 13782007 (e l) (e l)) (s 13782007 (e l) (e l)))))))
  (s 3104887 (s 4194271 (s 4579327 (s 6209773 (e (e (b 33554167 [761] (s 63926143 l l) (s 63926143 l l)))) (e
  (e (b 33554167 [761] l l)))) (s 6209773 (e (e (s 33333247 l l))) (e (e l)))) (s 4579327 (s 6209773 (e (e l))
  (e (e l))) (s 6209773 (e (s 13631383 (e l) (e l))) (e (s 13631383 (e l) (e l)))))) (s 4194271 (s 4579327 (e
  (d [907] l)) (e (d [907] l))) (s 4579327 (e (d [907] l)) (e (b 13631383 [907] l l)))))) (s 1722751 (s
  3104887 (s 3445501 (s 4194271 (s 6209773 (e (b 16777183 [557] (b 33554167 [761] l l) (b 33554167 [761] l
  l))) (e (b 16777183 [557] l l))) (s 6209773 (e (s 13631383 l (b 16777183 [557] l l))) (e (s 13631383 l l))))
  (s 4194271 (s 6209773 (e (b 13782007 [557] (s 16777183 l l) (s 16777183 l l))) (e l)) (s 6209773 (e l) (e
  l)))) (s 3445501 (s 4194271 (e (d [557,907] l)) (e (b 13631383 [907] l l))) (s 4194271 (e (b 13782007
  [557,907] l l)) (e l)))) (s 3104887 (s 4194271 (s 4579327 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e l)))
  (s 4579327 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e l)))) (s 4194271 (s 4579327 (e l) (e l)) (s 4579327
  (e l) (e l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_17 : chk tree_17 (Frame.mk [524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [776221,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,499423,388111,262111,131071,313,43,13] 1954728371722745399481730370871471363822613287927422576463854960640 977813328324076815243514547216172837955317241536622917371338929835 0 776221) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_18 : T :=
  (s 776221 (e (s 1722751 (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (s 4194271 (s
  4579327 l (e l)) (s 4579327 l (e l)))))) (e (s 1722751 (s 3104887 (s 3445501 l l) (s 3445501 l l)) (s
  3104887 (s 4194271 l l) (s 4194271 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_18 : chk tree_18 (Frame.mk [499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524287,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [499423,388111,262111,131071,313,43,13] 3728348487325182723010502568953459479947306228499264862945280 1865034472195718786167718343609841247170571159568371745573205 0 524287) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_19 : T :=
  (s 524221 (s 524287 (s 776221 (s 1048573 (s 1722751 u (e (s 4194271 u (s 4579327 u (s 6492511 u (e (s
  13631383 (b 21475231 [1447] (e (d [1109] (s 99356287 (s 164102143 (e (e (e l))) (e (d [5279] (s 1312649383 l
  l)))) (s 164102143 (e (s 397425151 (e l) (e l))) (e (s 397425151 (d [5279] l) (d [5279] l))))))) (s 39079927
  (e (s 99356287 (e (e l)) (e (e l)))) (e (s 99356287 (b 164102143 [653] (e l) (e l)) (b 164102143 [653] (e l)
  (e l)))))) (b 21475231 [1447] (s 33333247 (d [1109] (s 66666493 (s 67108351 (s 99356287 (e (e l)) (e (e l)))
  (s 99356287 (e (e l)) (e (e l)))) (s 67108351 (s 99356287 (e (e l)) (e (e l))) (s 99356287 (e l) (e l)))))
  (d [1109] (s 67108351 (b 99356287 [1013] (s 109051903 (s 164102143 (e l) (e l)) (s 164102143 (e l) (e l)))
  (s 109051903 (s 164102143 (e l) (e l)) (s 164102143 l l))) (b 99356287 [1013] (s 109051903 (s 164102143 l l)
  (s 164102143 l l)) (s 109051903 (s 164102143 l l) (s 164102143 l l)))))) (s 25970047 (d [1213] (s 51940093
  (s 67108351 (s 99356287 (s 164102143 (e l) (e l)) (s 164102143 (e l) (e l))) (s 99356287 (s 164102143 (e l)
  (e l)) (s 164102143 l l))) (s 67108351 (s 99356287 (s 164102143 l l) (s 164102143 l l)) (s 99356287 (s
  164102143 l l) (s 164102143 l l))))) (s 33333247 (d [1213] (s 66666493 (s 67108351 (s 99356287 (e l) (e l))
  (s 99356287 (e l) (e l))) (s 67108351 (s 99356287 (e l) (e l)) (s 99356287 (e l) (e l))))) (s 39079927 (b
  67108351 [1213] (s 73269247 (s 99356287 (s 146538493 l l) (s 146538493 l l)) (b 99356287 [1013] (s 109051903
  (e l) (e l)) (s 109051903 (e l) (e l)))) (s 73269247 (s 99356287 (s 146538493 l l) (s 146538493 l l)) (b
  99356287 [1013] (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l))))) (b 67108351 [1213] (s 73269247 (s
  99356287 (s 146538493 l l) (s 146538493 l l)) (b 89583103 [1013] l (s 99356287 (s 109051903 (b 164102143
  [653] l l) (b 164102143 [653] l l)) (s 109051903 (b 164102143 [653] l l) (b 164102143 [653] l l))))) (s
  73269247 (s 99356287 (s 146538493 l l) (s 146538493 l l)) (b 89583103 [1013] l (s 99356287 (s 109051903 (b
  164102143 [653] l l) (b 164102143 [653] l l)) (s 109051903 l l)))))))))))))))) (s 1722751 (e (s 3445501 (s
  4194271 u (s 6492511 (e (b 16777183 [1447] (e (s 67108351 (s 99356287 u (e (e (s 397425151 (s 536866807 u (e
  (e (s 2147483647 (s 3179401207 (d [9241] (d [761] (e (d [33773] (e (b 112902176767 [593] (s 212746600447 l
  l) (s 212746600447 l l))))))) (d [9241] (d [761] (s 12717604831 (e (d [33773] l)) (e (d [33773] l)))))) (s
  3179401207 (e (d [761] (e l))) (e (d [761] (s 12717604831 (e l) (e l))))))))) (s 536866807 (e (e (s
  2147483647 (e (d [1447,9241] (e l))) (e (d [1447] l))))) (e (e (s 2147483647 (e (d [761,1447,9241] l)) (e
  l))))))))) (s 99356287 (e (e (e (d [8941] (s 2147483647 l l))))) (e (e (s 397425151 (e (d [8941] l)) (e
  l))))))) (e (s 67108351 (s 99356287 (e (e l)) (e l)) (s 99356287 (e l) (e l)))))) (e (s 13631383 (b 16777183
  [1447] (e (e (s 99356287 (e l) (e l)))) (e (e (s 99356287 l l)))) (b 16777183 [557,1447] (s 25970047 (e (s
  51940093 (s 67108351 (s 99356287 (e l) (e l)) (s 99356287 (e l) (e l))) (s 67108351 (s 99356287 l l) (s
  99356287 l l)))) (e (s 67108351 (b 99356287 [1013] l l) (b 99356287 [1013] l l)))) (s 25970047 (e (s
  51940093 (s 67108351 l l) (s 67108351 l l))) (e (s 67108351 l l)))))))) (s 4194271 (s 6492511 (e (s 13782007
  (b 16777183 [1447] u (s 33554167 (e (s 99356287 (e (e (s 441024223 (e (s 1073733343 l l)) (e l)))) (e (e (s
  397425151 (s 441024223 (e l) (e l)) (s 441024223 (e l) (e l))))))) (e (s 99356287 (e (e l)) (e (e l)))))) (b
  16777183 [1447] (s 33554167 (e (s 99356287 (e (e (e l))) (e (e l)))) (e (s 99356287 (e (e l)) (e l)))) (s
  33554167 (e (s 99356287 (e l) (e l))) (e (s 99356287 l l)))))) (e (b 13782007 [557] (b 16777183 [1447] (s
  25970047 (s 33554167 (s 51940093 (s 99356287 (e (e l)) (e l)) (s 99356287 (e l) (e l))) (s 51940093 (s
  99356287 (e l) (e l)) (s 99356287 (e l) (e l)))) (s 33554167 (e (b 99356287 [1013] (s 109051903 (e l) (e l))
  (s 109051903 (e l) (e l)))) (e (b 99356287 [1013] l l)))) (s 25970047 (s 33554167 (s 51940093 (s 99356287 l
  l) (s 99356287 l l)) (s 51940093 (s 99356287 l l) (s 99356287 l l))) (s 33554167 (e (b 99356287 [1013] l l))
  (e l)))) (b 16777183 [1447] (s 25970047 (s 33554167 (s 51940093 (s 99356287 l l) (s 99356287 l l)) (s
  51940093 (s 99356287 l l) (s 99356287 l l))) (s 33554167 (e (b 99356287 [1013] l l)) (e l))) (s 25970047 (s
  33554167 (s 51940093 (s 99356287 l l) (s 99356287 l l)) (s 51940093 l l)) (s 33554167 (e l) (e l))))))) (s
  6492511 (e (s 13782007 (b 16777183 [1447] (e (s 67108351 l l)) (e (s 67108351 l l))) (b 16777183 [1447] (e
  (s 67108351 l l)) (e l)))) (e (s 13631383 (s 13782007 (b 16777183 [1447] (e (e l)) (e l)) (b 16777183 [1447]
  (e l) (e l))) (b 13782007 [557] (b 16777183 [1447] (s 25970047 (e l) (e l)) (s 25970047 (e l) (e l))) (b
  16777183 [1447] (s 25970047 l (e l)) (s 25970047 l (e l)))))))))) (e (s 4194271 (s 4579327 (e (b 16777183
  [1447] (s 33554167 l l) (s 33554167 l l))) (s 6492511 (e (b 16777183 [1447] (s 33554167 l l) (s 33554167 l
  l))) (e (b 16777183 [557,1447] (s 21475231 l l) (s 21475231 l l))))) (s 4579327 (e (b 16777183 [1447] l l))
  (s 6492511 (e (b 16777183 [1447] l l)) (e (s 13631383 l (b 16777183 [557,1447] l l))))))))) (s 1048573 (s
  1722751 (s 3104887 (s 3445501 (s 4194271 (s 6209773 u (s 6492511 u (e (d [1447] (s 25970047 u (s 33554167 u
  (e (s 109051903 u (e (s 436204183 (e (e (s 2147477503 (s 2147483647 (s 3489633463 (d [9241] l) (d [9241] l))
  (s 3489633463 (e l) (e l))) (s 2147483647 (s 3489633463 (d [9241] l) (d [9241] l)) (s 3489633463 l l))))) (s
  436206367 (e (e (s 2147483647 (e l) (e l)))) (e (e (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (e
  l) (e l)))))))))))))))) (s 6209773 (s 6492511 u (e (s 13631383 (d [1447] (e (e (e (e (e (e l))))))) (b
  25970047 [1447] (e (s 51940093 (s 67108351 (e (e (e (s 536866807 (e (e l)) (e (e l)))))) (e (e (e l)))) (s
  67108351 (e (e (e l))) (e (e (e l)))))) (e (s 67108351 (s 109051903 (e (e l)) (e l)) (s 109051903 (e l) (e
  l)))))))) (s 6492511 (e (d [1447] (e (s 67108351 (e (e l)) (e (e l)))))) (e (s 13631383 (d [1447] (e (e l)))
  (b 25970047 [1447] (e (s 51940093 (s 67108351 l l) (s 67108351 l l))) (e (s 67108351 l l)))))))) (s 4194271
  (s 6209773 (s 6492511 u (e (s 13782007 (b 25970047 [1447] (s 33554167 u (s 51940093 (e (e (e (s 441024223 (e
  (e (s 2147477503 (s 2147483647 (e (d [9241] l)) (e (e l))) (s 2147483647 (e (d [9241] l)) (e (e l)))))) (e
  (e (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (e l) (e l))))))))) (e (e (e (s 441024223 (s
  831041503 l l) (s 831041503 l l))))))) (s 33554167 (e (s 109051903 (e (e (s 441024223 (d [547] l) (d [547]
  l)))) (e (s 436206367 l (s 441024223 (e l) (e l)))))) (e (s 109051903 (e (e l)) (e (s 436204183 l l)))))) (b
  25970047 [1447] (s 33554167 (s 51940093 (e (e (e l))) (e (e l))) (s 51940093 (e (e l)) (e (e l)))) (s
  33554167 (e (s 109051903 (e l) (d [4451] l))) (e (s 109051903 l l))))))) (s 6492511 (e (s 13782007 (d [1447]
  (s 33554167 (e (e (e (s 441024223 l l)))) (e (e (e l))))) (d [1447] (s 33554167 (e (e l)) (e (e l)))))) (e
  (s 13782007 (b 25970047 [1447] (s 33554167 (s 51940093 (e l) (e l)) (s 51940093 (e l) (e l))) (s 33554167 (e
  (s 109051903 l l)) (e l))) (b 25970047 [1447] (s 33554167 (s 51940093 l l) (s 51940093 l l)) (s 33554167 (e
  l) (e l))))))) (s 6209773 (s 6492511 (e (s 13782007 (d [1447] (e (s 67108351 (e l) (e l)))) (d [1447] (e
  l)))) (e (s 13631383 (s 13782007 (d [1447] (e l)) (d [1447] (e l))) (s 13782007 (b 25970047 [1447] (e l) (e
  l)) (b 25970047 [1447] (e l) (e l)))))) (s 6492511 (e (s 13782007 (d [1447] (e l)) (d [1447] (e l)))) (e (s
  13631383 (s 13782007 (d [1447] (e l)) (d [1447] l)) (s 13782007 (b 25970047 [1447] l (e l)) (b 25970047
  [1447] l (e l))))))))) (s 3445501 (s 4194271 (s 6492511 (d [907] (d [1447] (s 33554167 (e (e l)) (e (e
  l))))) (d [907] (d [1447] (s 25970047 (s 33554167 (s 51940093 l l) (s 51940093 l l)) (s 33554167 (e l) (e
  l)))))) (s 6492511 (d [907] (d [1447] (e l))) (d [907] (s 13631383 (d [1447] l) (b 25970047 [1447] l l)))))
  (s 4194271 (s 6492511 (d [907] (s 13782007 (d [1447] (s 33554167 l l)) (d [1447] l))) (d [907] (s 13782007
  (b 25970047 [1447] l l) (b 25970047 [1447] l l)))) (s 6492511 (d [907] (s 13782007 (d [1447] l) (d [1447]
  l))) (d [907] (s 13631383 (s 13782007 (d [1447] l) (d [1447] l)) (s 13782007 (b 25970047 [1447] l l) (b
  25970047 [1447] l l)))))))) (s 3104887 (s 4194271 (s 4579327 (s 6209773 (e (d [1447] (s 33554167 l l))) (e
  (d [1447] l))) (s 6209773 (s 6492511 (e (d [1447] l)) (e (b 21475231 [1447] l (s 25970047 l l)))) (s 6492511
  (e (d [1447] l)) (e (b 21475231 [1447] l l))))) (s 4579327 (s 6209773 (e (d [1447] l)) (e (d [1447] l))) (s
  6209773 (s 6492511 (e (d [1447] l)) (e (s 13631383 (b 21475231 [1447] l l) (b 21475231 [1447] l l)))) (s
  6492511 (e (d [1447] l)) (e (s 13631383 l (b 21475231 [1447] l l))))))) (s 4194271 (s 4579327 (e (d
  [907,1447] l)) (s 6492511 (d [907] (d [1447] l)) (d [907] (b 21475231 [1447] l l)))) (s 4579327 (e (d
  [907,1447] l)) (s 6492511 (d [907] l) (d [907] l)))))) (s 1722751 (s 3104887 (s 3445501 (s 4194271 (s
  6209773 (s 6492511 (e (b 16777183 [1447] (s 33554167 l l) (s 33554167 l l))) (e (b 16777183 [557,1447] (s
  25970047 l l) (s 25970047 l l)))) (s 6492511 (e (b 16777183 [1447] l l)) (e (b 16777183 [557,1447] l l))))
  (s 6209773 (s 6492511 (e (b 16777183 [1447] l l)) (e (s 13631383 l l))) (s 6492511 (e l) (e l)))) (s 4194271
  (s 6209773 (s 6492511 (e l) (e l)) (s 6492511 (e l) (e l))) (s 6209773 (s 6492511 (e l) (e l)) (s 6492511 (e
  l) (e l))))) (s 3445501 (s 4194271 (s 6492511 (d [907] l) (d [907] l)) (s 6492511 (d [907] l) (d [907] l)))
  (s 4194271 (s 6492511 (d [907] l) (d [907] l)) (s 6492511 (d [907] l) (d [907] l))))) (s 3104887 (s 4194271
  (s 4579327 (s 6209773 (e l) (e l)) (s 6209773 (s 6492511 (e l) (e l)) (s 6492511 (e l) (e l)))) (s 4579327
  (s 6209773 (e l) (e l)) (s 6209773 (s 6492511 (e l) (e l)) (s 6492511 (e l) (e l))))) (s 4194271 (s 4579327
  (e l) (s 6492511 l (d [907] l))) (s 4579327 (e l) (s 6492511 l (d [907] l)))))))) (s 776221 (e (s 1722751 (e
  (s 3445501 (s 4194271 (s 6492511 l l) (s 6492511 l l)) (s 4194271 (s 6492511 l l) (s 6492511 l l)))) (e (s
  4194271 (s 4579327 l (s 6492511 l l)) (s 4579327 l (s 6492511 l l)))))) (e (s 1722751 (s 3104887 (s 3445501
  l l) (s 3445501 l l)) (s 3104887 (s 4194271 l l) (s 4194271 l l)))))) (s 524287 (s 776221 (s 1048573 (s
  1722751 (e (s 3445501 (s 4194271 (s 6492511 (e (e l)) (e (e l))) (s 6492511 (e l) (e l))) (s 4194271 (s
  6492511 (e l) (e l)) (s 6492511 (e l) (e l))))) (e (s 4194271 (s 4579327 (e l) (s 6492511 (e l) (e l))) (s
  4579327 (e l) (s 6492511 (e l) (e l)))))) (s 1722751 (e (s 3445501 (s 4194271 (s 6492511 l (e l)) (s 6492511
  l (e l))) (s 4194271 (s 6492511 l l) (s 6492511 l l)))) (e (s 4194271 (s 4579327 (e l) (s 6492511 l l)) (s
  4579327 (e l) (s 6492511 l l)))))) (s 1048573 (s 1722751 (s 3104887 (s 3445501 (s 4194271 (s 6209773 (s
  6492511 l (e l)) (s 6492511 l (e l))) (s 6209773 (s 6492511 l (e l)) (s 6492511 l l))) (s 4194271 (s 6209773
  l l) (s 6209773 l l))) (s 3445501 (s 4194271 (s 6492511 l l) (s 6492511 l l)) (s 4194271 (s 6492511 l l) (s
  6492511 l l)))) (s 3104887 (s 4194271 (s 4579327 l (s 6209773 l l)) (s 4579327 l (s 6209773 l l))) (s
  4194271 (s 4579327 l (s 6492511 l l)) (s 4579327 l (s 6492511 l l))))) (s 1722751 (s 3104887 (s 3445501 (s
  4194271 l l) (s 4194271 l l)) (s 3445501 (s 4194271 l l) (s 4194271 l l))) (s 3104887 (s 4194271 l l) (s
  4194271 l l))))) (s 776221 (e (s 1722751 (e l) (e l))) (e (s 1722751 (s 3104887 l l) (s 3104887 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_19 : chk tree_19 (Frame.mk [388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [499423,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,262111,131071,15607,313,43,13] 7465296996790668295897879495085257176161550563247390720 3734378417084753377733340962690627478451275090591285835 0 499423) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_20 : T :=
  (s 524221 (s 524287 (s 699007 (s 811561 u (s 1048573 (e (b 4194271 [1583] u (e (d [1447] (s 22368223 (e (s
  67108351 (e (s 164102143 (e l) (e l))) (e (s 164102143 (e l) (e l))))) (e (s 67108351 (e (s 164102143 l l))
  (e l)))))))) (e (b 4194271 [1583] (e (d [1447] (s 16777183 (s 22368223 l l) (s 22368223 l l)))) (e (d [1447]
  l)))))) (s 811561 (s 1048573 (s 1722751 u (e (b 4194271 [1583] (e (s 11184127 u (d [683,1447] (s 30369763 (s
  33554167 (e (d [1373] (s 242958103 (s 279176983 (e (s 1073733343 (s 1943664823 l l) (s 1943664823 l l))) (d
  [1069] (s 1073733343 (s 1943664823 l l) (s 1943664823 l l)))) (s 279176983 (e (s 1073733343 l l)) (d [1069]
  (s 1073733343 l l)))))) (e (d [1373] (s 242958103 (s 279176983 l (d [1069] l)) (s 279176983 l l))))) (s
  33554167 (s 33640447 (e (s 67280893 (d [1373] (s 164102143 u (b 325640191 [2099] (d [1069] (b 1073733343
  [19121] (e (s 2147477503 u (s 2147483647 u (e (e (e (e l))))))) (e (s 2147477503 (s 2147483647 (e (d [9241]
  (e (e l)))) (e (e (e l)))) (s 2147483647 (e (d [9241] (e l))) (e (e (e l)))))))) (d [1069] (b 1073733343
  [5279] (b 1312649383 [577] (s 2147477503 (s 2147483647 (s 4261412863 (d [9241] (e l)) (d [9241] l)) (s
  4261412863 (e l) (e l))) (s 2147483647 (s 4261412863 (d [9241] l) (d [9241] l)) (s 4261412863 (e l) (e l))))
  (s 2130434143 (s 2147477503 (s 2147483647 (d [15443] (d [9241] l)) (d [15443] (e l))) (s 2147483647 (d
  [15443] (d [9241] l)) (d [15443] l))) (s 2147477503 (s 2147483647 (b 4261412863 [15443] (d [9241] l) (d
  [9241] l)) (b 4261412863 [15443] (e l) (e l))) (s 2147483647 (b 4261412863 [15443] (d [9241] l) (d [9241]
  l)) (b 4261412863 [15443] l l))))) (b 1312649383 [577] (s 2147477503 (s 2147483647 (s 4261412863 (d [9241]
  l) (b 8522758417 [9241] l l)) (s 4261412863 l l)) (s 2147483647 (s 4261412863 (d [9241] l) (b 8522758417
  [9241] l l)) (s 4261412863 l l))) (s 2130434143 (s 2147477503 (s 2147483647 (d [15443] (d [9241] l)) (d
  [15443] l)) (s 2147483647 (d [15443] l) (d [15443] l))) (s 2147477503 (s 2147483647 (b 4261412863 [15443] (d
  [9241] l) (b 8522758417 [9241] l l)) (b 4261412863 [15443] l l)) (s 2147483647 (b 4261412863 [15443] l l) (b
  4261412863 [15443] l l)))))))))) (d [1373] (s 164102143 (d [2099] (d [1069] (s 1073733343 (s 2130434143 l l)
  (s 2130434143 l l)))) (b 325640191 [2099] (d [1069] (b 1073733343 [19121] l l)) (d [1069] (b 1073733343
  [5279] l l))))))) (d [2731,5651] (s 99356671 (b 164102143 [1373] (b 279176983 [1699] (e l) (d [1069] l)) (b
  279176983 [1699] (e l) (b 441024511 [1069] l l))) (b 164102143 [1373] (b 279176983 [2099] (s 400504843 l l)
  (s 400504843 l l)) (b 279176983 [2099] (s 325640191 l l) (s 325640191 l (s 400504843 l l))))))) (s 33640447
  (e (s 67280893 (d [1373] (s 164102143 (d [2099] (d [1069] l)) (b 325640191 [2099] (d [1069] l) (d [1069]
  l)))) (d [1373] (s 164102143 (d [2099] (d [1069] l)) (b 325640191 [2099] l l))))) (d [2731,5651] (s 99356671
  (b 164102143 [1373] (b 279176983 [1699] l l) (b 279176983 [1699] l l)) (b 164102143 [1373] (b 279176983
  [2099] l l) (b 279176983 [2099] l l)))))))))) (e (s 11184127 (d [1447] (s 22368253 (e (s 67108351 (d [1373]
  l) (d [1373] l))) (e (s 67108351 l l)))) (d [683,1447] (s 30369763 (d [1213] l) (s 33292033 (s 33640447 (e
  l) (e l)) (s 33640447 (s 67108351 l l) (b 67108351 [1213,2731,5651] l l)))))))))) (s 1722751 (e (s 3445501
  (s 4194271 (e (d [1447] (s 16777183 (s 33554167 (e (s 99356671 (d [1373] l) (d [1373] l))) (e (s 99356671 (d
  [1373] l) (d [1373] l)))) (s 33554167 (e (s 99356671 l (d [1373] l))) (e (s 99356671 l l)))))) (e (d [1447]
  (s 16777183 (s 33292033 (e l) (e l)) (s 33292033 l (e l)))))) (s 4194271 (e (s 13782007 (b 16777183 [1447]
  (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l))) (b 16777183 [1447] (s 33554167 (e l) (e l)) (s 33554167 l
  l)))) (e (s 13782007 (b 16777183 [1447] (s 33292033 l l) (s 33292033 l l)) (b 16777183 [1447] (s 33292033 l
  l) (s 33292033 l l))))))) (e (b 4194271 [1583] (e (s 11184127 (b 16777183 [1447] l l) (b 16777183 [683,1447]
  l l))) (e (s 11184127 l (b 16777183 [683,1447] l l))))))) (s 1048573 (s 1722751 (e (s 3445501 (s 4194271 (e
  (d [1447] (e l))) (e (d [1447] (s 33292033 l l)))) (s 4194271 (e (s 13782007 (d [1447] l) (d [1447] l))) (e
  (s 13782007 (d [1447] l) (d [1447] l)))))) (e (b 4194271 [1583] (e (s 11184127 l (d [683,1447] l))) (e (s
  11184127 l l))))) (s 1722751 (e (s 3445501 (s 4194271 (e (d [1447] l)) (e (d [1447] l))) (s 4194271 (e l) (e
  l)))) (e (b 4194271 [1583] (e l) (e l))))))) (s 699007 (s 811561 (e (e (b 4194271 [1583] (e l) (e l)))) (e
  (e (b 4194271 [1583] l l)))) (s 811561 (e (s 1722751 (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l)
  (e l)))) (e (b 4194271 [1583] (e l) (e l))))) (e (s 1722751 (e l) (e l)))))) (s 524287 (s 699007 (s 811561
  (s 1048573 (e (b 4194271 [1583] (e (e (s 22368223 (b 33554167 [761] l l) (b 33554167 [761] l l)))) (e (e (s
  22368223 l l))))) (e (b 4194271 [1583] (e (e l)) (e l)))) (s 1048573 (e (b 4194271 [1583] (e l) (e l))) (e
  (b 4194271 [1583] (e l) (e l))))) (s 811561 (s 1048573 (s 1722751 (e (s 3445501 (s 4194271 (e (e l)) (e (e
  l))) (s 4194271 (e (s 13782007 l l)) (e (s 13782007 l l))))) (e (b 4194271 [1583] (e l) (e l)))) (s 1722751
  (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (b 4194271 [1583] (e l) (e l))))) (s
  1048573 (s 1722751 (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (b 4194271 [1583] (e
  l) (e l)))) (s 1722751 (e (s 3445501 (s 4194271 l l) (s 4194271 l l))) (e (b 4194271 [1583] l l)))))) (s
  699007 (s 811561 (e (e (b 4194271 [1583] l l))) (e (e l))) (s 811561 (e (s 1722751 (e l) (e l))) (e (s
  1722751 (e l) (e l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_20 : chk tree_20 (Frame.mk [405781,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [405781,262111,131071,313,127,43,191] 7805177747536048775729772172142798541290107779856465920 3904397990428172121815699192193896871857372910160295785 0 405781) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_21 : T :=
  (s 499423 (s 524221 (s 524287 (s 567943 (s 1048573 (e (b 4194271 [1583] (s 4543543 u (e (d [1447] (s
  33554167 u (s 63926143 u (e (s 164102143 (e (s 400504843 (e (e (s 2147477503 (s 2147483647 (d [3313] (d
  [9241] l)) (d [3313] l)) (s 2147483647 (d [3313] l) (d [3313] l))))) (e (e (s 1735633807 (s 2147477503 (s
  2147483647 (e l) l) (s 2147483647 (e l) l)) (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (s
  3204439087 l l) (s 3204439087 l l)))))))) (d [743] (s 400504843 (d [5279] (d [1783] l)) (d [5279] (b
  1312649383 [1783] l (s 1735633807 l l)))))))))))) (s 4543543 (e (d [1447] (e (s 63926143 (s 67108351 (e (s
  164102143 u (e (s 400504843 u (s 536866807 u (d [5279] (s 1312649383 u (s 2147477503 u (s 2147483647 u (b
  2844257917 [15443] u (s 3204439087 u (e (s 8182546303 (b 9305176063 [761] u (s 11377031671 u (s 15671754751
  u (e (s 42010148863 u (s 45508126687 u (b 62687019007 [1181] (e (e (s 274842779647 (e (d [18583] (s
  2005984608223 (s 2199006445567 u (d [13367] (e (s 8796067856383 (e (e (d [27631] l))) (e (e l)))))) (s
  2199006445567 (d [13367] (d [4421] (s 8796067856383 (e (e l)) (e (e l))))) (d [13367] (e (s 8796067856383 (e
  l) (e l)))))))) (e (d [18583] (b 2005984608223 [1423] (s 2199006445567 (d [13367] l) (d [13367] l)) (s
  2199006445567 (d [13367] l) (d [13367] l)))))))) (s 102529240063 (s 168039310903 (e (e (e (d [13367] l))))
  (s 182032506751 (e (d [18583] (e (s 2199006445567 l l)))) (e (d [18583] (d [3079] l))))) (s 125358016171 (e
  (d [2302661] (d [18583] l))) (s 168039310903 (b 274842779647 [10789,56957] (e (d [653] l)) (e (d [653] l)))
  (s 182032506751 (b 274842779647 [56957] (e (d [18583] l)) (e (d [18583] l))) (b 274842779647 [10789,56957]
  (e (d [653,3079,18583,63103] l)) (d [14243] (d [653,3079,18583,63103] l)))))))))))))) (b 9305176063 [761] (s
  15671754751 u (e (s 42010148863 (d [1181] (s 102529240063 (e (e (d [18583] (s 1191062536063 (s 2199006445567
  (d [13367] (d [4421] (s 8796067856383 (e (d [338777] (e l))) (e (d [338777] l))))) (d [13367] (e (s
  8796067856383 (e l) (e l))))) (s 2199006445567 (d [13367] (d [4421] (s 8796067856383 (e l) (e l)))) (d
  [13367] (e l))))))) (d [852211] (b 274842779647 [56957] (e (b 781433172031 [18583] (s 1191062536063 (s
  2199006445567 l l) (s 2199006445567 l l)) (s 1191062536063 (s 2199006445567 l l) (s 2199006445567 l l)))) (e
  (b 781433172031 [18583] (b 1191062536063 [1423] l l) (b 1191062536063 [1423] (s 2199006445567 l l) (s
  2199006445567 l l)))))))) (b 62687019007 [1181] (e (e (s 274842779647 (e (d [18583] l)) (e (d [18583] l)))))
  (s 102529240063 (s 168039310903 (e (e l)) (e (d [18583] l))) (s 125358016171 (e (d [2302661] l)) (s
  168039310903 (b 274842779647 [56957,852211] (e l) (e l)) (b 274842779647 [56957,852211] (e l) (d [14243]
  l))))))))) (s 11377031671 (e (e (d [1181] (s 102529240063 (e (e l)) (d [852211] (b 274842779647 [56957] l
  l)))))) (s 15671754751 (e (e (e (s 125374038007 (e l) (e l))))) (e (s 42010148863 (d [1181] (s 102529240063
  l (d [852211] l))) (s 45508126687 (d [1181] (b 102529240063 [1093] l l)) (b 62687019007 [1181] (e l) (s
  102529240063 l l))))))))))))))))))))) (e (s 164102143 (e (s 400504843 (e (d [8941] (s 2147477503 (s
  2147483647 (d [3313] l) l) (s 2147483647 (d [3313] l) l)))) (e (d [8941] (s 2147477503 l l))))) (e (s
  400504843 (d [5279] (d [8941] l)) (d [5279] (b 1312649383 [8941] l l))))))) (s 67108351 (e (s 164102143 (e
  (s 400504843 (s 536866807 (e (e (s 2147477503 (s 2147483647 (d [3313] l) (d [3313] l)) (s 2147483647 (d
  [3313] l) (d [3313] l))))) (e (e (s 2147477503 (s 2147483647 l l) (s 2147483647 l l))))) (s 536866807 (e (e
  (s 2147477503 (s 2147483647 l l) (s 2147483647 l l)))) (e (e l))))) (d [743] (s 400504843 (s 536866807 (d
  [5279] (d [1783] l)) (d [5279] l)) (s 536866807 (d [5279] (b 1312649383 [1783] l l)) (d [5279] l)))))) (e (s
  164102143 (e (s 400504843 (e l) (e l))) (d [743] (s 400504843 (d [5279] l) (d [5279] l)))))))))) (e (d
  [1447] (e (s 63926143 l l))))))) (e (b 4194271 [1583] (s 4543543 (e (b 16777183 [1447] (s 33554167 l l) (s
  33554167 l l))) (e (b 16777183 [1447] l l))) (s 4543543 (e (b 16777183 [1447] l l)) (e (b 16777183 [1447] l
  l)))))) (s 699007 (s 1048573 (e (s 2542591 (s 4194271 u (d [587] (d [1447] (s 22368223 (e (s 63926143 (s
  67108351 (e l) (e l)) (s 67108351 (e l) (e l)))) (e (s 63926143 (s 67108351 (e l) (e l)) (s 67108351 (e l)
  (e l)))))))) (b 4194271 [1583] (e (d [1447,1667] (s 18174181 (s 33554167 (s 63926143 l l) (s 63926143 l l))
  (s 22368223 (s 33333247 (s 33554167 (s 63926143 l l) (s 63926143 l l)) (s 33554167 (s 63926143 l l) (s
  63926143 l l))) (s 33333247 (s 33554167 (s 63926143 l l) (s 63926143 l l)) (s 33554167 (s 63926143 l l) (s
  63926143 l l))))))) (e (b 13631383 [1667] (b 22368223 [1447] (e l) (e l)) (b 18174181 [1447] (e l) (s
  22368223 (s 33333247 l l) (s 33333247 l l)))))))) (e (s 2542591 (s 4194271 (d [587] (d [1447] l)) (d [587]
  (d [1447] l))) (b 4194271 [1583] (e (d [557,1447,1667] l)) (e (b 13631383 [1667] l l)))))) (b 1048573 [887]
  (s 1261363 (s 1722751 (e (s 3445501 (s 4194271 (e (d [1447] (e (s 33554167 (s 63926143 (e (e l)) (e (e l)))
  (s 63926143 (e (e l)) (e l)))))) (e (d [1447] (e (s 63926143 l l))))) (s 4194271 (e (s 13782007 (d [1447] (s
  33554167 (s 63926143 l l) (s 63926143 l l))) (d [1447] (s 33554167 l l)))) (e (s 13782007 (d [1447] l) (d
  [1447] l)))))) (e (s 4194271 (e (d [1447] l)) (e (d [1447] l))))) (s 1722751 (s 2542591 (s 3445501 (s
  4194271 (d [587] (d [1447] (e l))) (d [587] (d [1447] (s 33292033 l l)))) (s 4194271 (d [587] (s 13782007 (d
  [1447] l) (d [1447] l))) (d [587] (s 13782007 l l)))) (b 3445501 [1069] (s 4194271 (e (d [1447,1667] (s
  20181823 l l))) (e (b 13631383 [1667] l (b 20181823 [1447] l l)))) (s 4194271 (e (b 13782007 [1667] l l)) (e
  (b 13631383 [1667] l l))))) (s 2542591 (s 4194271 (d [587] (s 11184127 l (d [683,1447] l))) (d [587] (s
  11184127 l l))) (b 4194271 [1069,1373,1583] (s 4579327 (e (d [1447] l)) (s 9087103 l (b 11184127 [1667] l
  l))) (s 4579327 (e l) (s 9087103 l l)))))) (s 1261363 (s 1722751 (e (s 3445501 (s 4194271 (e (d [1447] l))
  (e (d [1447] l))) (s 4194271 (e (s 13782007 l l)) (e l)))) (e (s 4194271 (e l) (e l)))) (s 1722751 (s
  2542591 (s 3445501 (s 4194271 (d [587] (d [1447] l)) (d [587] l)) (s 4194271 (d [587] l) (d [587] l))) (b
  3445501 [1069] (s 4194271 (e (d [557,1447,1667] l)) (e l)) (s 4194271 (e l) (e l)))) (s 2542591 (s 4194271
  (d [587] l) (d [587] l)) (b 4194271 [1069,1373,1583] (s 4579327 (e l) (s 9087103 l l)) (s 4579327 (e l) (s
  9087103 l l))))))))) (s 567943 (e (e (b 4194271 [1583] l l))) (s 699007 (e (s 2542591 (s 4194271 l l) (b
  4194271 [1583] l l))) (b 1261363 [887] (s 1722751 (e l) (e l)) (s 1722751 (s 2542591 (s 3445501 l l) (b
  3445501 [1069] l l)) (s 2542591 (s 4194271 l l) (b 4194271 [1069,1373,1583] l l))))))) (s 524287 (s 567943
  (s 1048573 (e (b 4194271 [1583] (s 4543543 (e l) (e l)) (s 4543543 (e l) (e l)))) (e (b 4194271 [1583] (s
  4543543 (e l) (e l)) (s 4543543 l l)))) (s 699007 (s 1048573 (e (s 2542591 (s 4194271 (d [587] l) (d [587]
  l)) (b 4194271 [1583] (e l) (e l)))) (e (s 2542591 (s 4194271 (d [587] l) (d [587] l)) (b 4194271 [1583] (e
  l) (e l))))) (b 1048573 [887] (s 1261363 (s 1722751 (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l)
  (e l)))) (e (s 4194271 (e l) (e l)))) (s 1722751 (s 2542591 (s 3445501 (s 4194271 (d [587] l) (d [587] l))
  (s 4194271 (d [587] l) (d [587] l))) (b 3445501 [1069] (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (s
  2542591 (s 4194271 (d [587] l) (d [587] l)) (b 4194271 [1069,1373,1583] (s 4579327 l (s 9087103 l l)) (s
  4579327 l (s 9087103 l l)))))) (s 1261363 (s 1722751 (e l) (e l)) (s 1722751 (s 2542591 (s 3445501 l l) (b
  3445501 [1069] (s 4194271 l l) (s 4194271 l l))) (s 2542591 (s 4194271 l l) (b 4194271 [1069,1373,1583] l
  l))))))) (s 567943 (e (e (b 4194271 [1583] l l))) (s 699007 (e (s 2542591 l (b 4194271 [1583] l l))) (b
  1261363 [887] (s 1722751 l (e l)) (s 1722751 (s 2542591 l l) (s 2542591 l l))))))) (s 524221 (s 524287 (s
  567943 (s 1048573 (e (b 4194271 [1583] (s 4543543 (e l) (e l)) (s 4543543 (e l) (e l)))) (e (b 4194271
  [1583] (s 4543543 l l) (s 4543543 l l)))) (s 699007 (s 1048573 (e (s 2542591 (s 4194271 (d [587] l) (d [587]
  l)) (b 4194271 [1583] (s 6492511 l (d [1667] l)) (s 6492511 l l)))) (e (s 2542591 (s 4194271 (d [587] l) (d
  [587] l)) (b 4194271 [1583] (s 6492511 l l) (s 6492511 l l))))) (b 1048573 [887] (s 1261363 (s 1722751 (e (s
  3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (s 4194271 (e l) (e l)))) (s 1722751 (s 2542591
  (s 3445501 (s 4194271 (d [587] l) (d [587] l)) (s 4194271 (d [587] l) (d [587] l))) (b 3445501 [1069] (s
  4194271 (s 6492511 l l) (s 6492511 l l)) (s 4194271 (s 6492511 l l) (s 6492511 l l)))) (s 2542591 (s 4194271
  (d [587] l) (d [587] l)) (b 4194271 [1069,1373,1583] (s 4579327 l l) (s 4579327 l l))))) (s 1261363 (s
  1722751 (e l) (e l)) (s 1722751 (s 2542591 (s 3445501 l l) (b 3445501 [1069] (s 4194271 l l) (s 4194271 l
  l))) (s 2542591 (s 4194271 l l) (b 4194271 [1069,1373,1583] l l))))))) (s 567943 (e (e (b 4194271 [1583] l
  l))) (s 699007 (e (s 2542591 l (b 4194271 [1583] l l))) (b 1261363 [887] (s 1722751 l (e l)) (s 1722751 (s
  2542591 l l) (s 2542591 l l)))))) (s 524287 (s 567943 (s 1048573 (e (b 4194271 [1583] l l)) (e (b 4194271
  [1583] l l))) (s 699007 (s 1048573 (e (s 2542591 (s 4194271 l l) (b 4194271 [1583] l l))) (e (s 2542591 (s
  4194271 l l) (b 4194271 [1583] l l)))) (b 1048573 [887] (s 1261363 (s 1722751 (e l) (e l)) (s 1722751 (s
  2542591 l (b 3445501 [1069] l l)) (s 2542591 (s 4194271 l l) (b 4194271 [1069,1373,1583] l l)))) (s 1261363
  (s 1722751 (e l) (e l)) (s 1722751 (s 2542591 l l) (s 2542591 l (b 4194271 [1069,1373,1583] l l))))))) (s
  567943 (e (e l)) (s 699007 (e (s 2542591 l l)) (b 1261363 [887] (s 1722751 l l) (s 1722751 l (s 2542591 l
  l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_21 : chk tree_21 (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,388111,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 405781) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_22 : T :=
  (s 405781 (s 524287 (s 811561 (s 1048447 (s 1048573 (s 2096893 (e (s 4194271 (e (e l)) (e (e l)))) (e (s
  4194271 (e l) (e l)))) (s 2096893 (e (s 4194271 (e l) (e l))) (e (s 4194271 (e l) (e l))))) (s 1048573 (e (s
  4194271 (e l) (e l))) (e (s 4194271 l l)))) (s 1048447 (s 1048573 (s 2096893 (e (s 4194271 (e l) (e l))) (e
  (s 4194271 (e l) (e l)))) (s 2096893 (e l) (e l))) (s 1048573 (e (s 4194271 l l)) (e (s 4194271 l l))))) (s
  811561 (s 1048447 (e (s 2096893 (e l) (e l))) (e l)) (s 1048447 (e l) (e l)))) (s 499423 (s 524287 (s 851863
  (s 1048573 (e (s 4194271 l l)) (e (s 4194271 l l))) (s 1048447 (s 1048573 (s 2096893 (s 2542591 (s 4194271
  (d [587] l) (d [587] l)) (s 4194271 (s 4579327 l (d [1181] l)) (s 4579327 l (d [1181] l)))) (s 2542591 (s
  4194271 (d [587] l) (d [587] l)) (s 4194271 (s 4579327 l l) (s 4579327 l l)))) (s 2096893 (s 2542591 (s
  4194271 l l) (s 4194271 l l)) (s 2542591 (s 4194271 l l) (s 4194271 l l)))) (s 1048573 (e (s 2542591 (s
  4194271 l l) (s 4194271 l l))) (e (s 2542591 l (s 4194271 l l)))))) (s 851863 (e (e l)) (s 1048447 (e (s
  2096893 (s 2542591 l l) (s 2542591 l l))) (e l)))) (s 524287 (s 851863 (s 1048573 (e (s 4194271 l l)) (e (s
  4194271 l l))) (s 1048447 (s 1048573 (s 2096893 (s 2542591 (s 4194271 l l) (s 4194271 l l)) (s 2542591 l (s
  4194271 l l))) (s 2096893 (s 2542591 l l) (s 2542591 l l))) (s 1048573 (e (s 2542591 l l)) (e (s 2542591 l
  l))))) (s 851863 (e l) (s 1048447 (e l) (e l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_22 : chk tree_22 (Frame.mk [318007,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [318007,131071,15607,8191,43,191,13] 23336792281228958443487371790166410379649917911040 11673841836782305550607770518622601635739762138445 0 318007) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_23 : T :=
  (s 388111 (s 499423 (s 524287 (s 776221 (s 1048447 (s 1048573 (s 2096893 u (s 2799463 u (s 4194271 u (e (e
  (e (s 63926143 (s 67108351 (s 99356287 (e (e (s 536866807 (s 716662783 (e l) (e l)) (s 716662783 (e l) (e
  l))))) (e (e (s 397425151 (s 536866807 l l) (s 536866807 l l))))) (s 99356287 (e (e l)) (e (e l)))) (s
  67108351 (s 99356287 (e (e l)) (e (e l))) (s 99356287 (e (e l)) (e (e l))))))))))) (s 2096893 (s 2799463 (s
  4194271 u (e (e (s 16777183 (e (s 63926143 (s 67108351 (s 99356287 (e l) (e l)) (s 99356287 (e l) (e l))) (s
  67108351 (s 99356287 (e l) (e l)) (s 99356287 (e l) (e l))))) (e (s 63926143 (s 67108351 (s 99356287 l l) (s
  99356287 l l)) (s 67108351 (s 99356287 l l) (s 99356287 l l)))))))) (s 4194271 (e (e (s 16777183 (s 33554167
  (s 63926143 l l) (s 63926143 l l)) (s 33554167 (s 63926143 l l) (s 63926143 l l))))) (e (e (s 16777183 (e l)
  (e l)))))) (s 2799463 (s 4194271 (e (e (s 16777183 (s 33554167 (s 63926143 l l) (s 63926143 l l)) (s
  33554167 l l)))) (e (e (s 16777183 (e l) (e l))))) (s 4194271 (e (e l)) (e (e l)))))) (s 1048573 (e (s
  2799463 (s 4194271 (e (d [1531] (e l))) (e (d [1531] (e l)))) (s 4194271 (e (d [1531] l)) (e (d [1531]
  l))))) (e (s 2799463 (s 4194271 (e (d [1531] l)) (e l)) (s 4194271 (e l) (e l)))))) (s 1048447 (s 1048573 (s
  2096893 (s 2799463 (s 3104887 (s 4194271 u (s 6209773 (e (e (e (s 63926143 (s 67108351 u (e (e (e (e l)))))
  (s 67108351 (e (e (e (s 536866807 (e (e l)) (e l))))) (e (e (e l)))))))) (e (e (e (s 63926143 l l)))))) (s
  4194271 (e (d [907] (e (s 33554167 (s 63926143 l l) (s 63926143 l l))))) (e (d [907] (e l))))) (s 3104887 (s
  4194271 (s 6209773 (e (e (s 33554167 (s 63926143 (e l) (e l)) (s 63926143 (e l) (e l))))) (e (e (s 33554167
  (s 63926143 l l) (s 63926143 l l))))) (s 6209773 (e (e (e l))) (e (e l)))) (s 4194271 (e (d [907] (e l))) (e
  (d [907] l))))) (s 2799463 (s 3104887 (s 4194271 (s 6209773 (e (e (s 33554167 (s 63926143 l l) (s 63926143 l
  l)))) (e (e (s 33554167 l l)))) (s 6209773 (e (e l)) (e (e l)))) (s 4194271 (e (d [907] l)) (e (d [907]
  l)))) (s 3104887 (s 4194271 (s 6209773 (e (e l)) (e (e l))) (s 6209773 (e (e l)) (e l))) (s 4194271 (e (d
  [907] l)) (e (d [907] l)))))) (s 2096893 (s 2799463 (s 3104887 (s 4194271 (s 6209773 (e (s 16777183 l l)) (e
  (s 16777183 l l))) (s 6209773 (e l) (e l))) (s 4194271 (e (d [907] l)) (e l))) (s 3104887 (s 4194271 (s
  6209773 (e l) (e l)) (s 6209773 (e l) (e l))) (s 4194271 (e l) (e l)))) (s 2799463 (s 3104887 (s 4194271 (s
  6209773 (e l) (e l)) (s 6209773 (e l) (e l))) (s 4194271 (e l) (e l))) (s 3104887 (s 4194271 (s 6209773 (e
  l) (e l)) (s 6209773 l l)) (s 4194271 (e l) (e l)))))) (s 1048573 (e (s 2799463 (s 3104887 (s 4194271 (s
  6209773 (e l) (e l)) (s 6209773 (e l) (e l))) (s 4194271 (e l) (e l))) (s 3104887 (s 4194271 (s 6209773 (e
  l) (e l)) (s 6209773 l l)) (s 4194271 (e l) (e l))))) (e (s 2799463 (s 3104887 (s 4194271 (s 6209773 l l) (s
  6209773 l l)) (s 4194271 l l)) (s 3104887 (s 4194271 l l) (s 4194271 l l))))))) (s 776221 (s 1048447 (e (s
  2096893 (s 2799463 (s 4194271 (e l) (e l)) (s 4194271 l l)) (s 2799463 (s 4194271 l l) (s 4194271 l l)))) (e
  (s 2799463 l l))) (s 1048447 (e (s 2096893 (s 2799463 l l) (s 2799463 l l))) (e l)))) (s 524287 (s 776221 (s
  1048447 (s 1048573 (s 2096893 (s 2799463 (s 4194271 (e (e l)) (e (e l))) (s 4194271 (e (e l)) (e l))) (s
  2799463 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (s 2096893 (s 2799463 (s 4194271 (e l) (e l)) (s
  4194271 (e l) (e l))) (s 2799463 (s 4194271 (e l) (e l)) (s 4194271 l l)))) (s 1048573 (e (s 2799463 (s
  4194271 (e l) (e l)) (s 4194271 l l))) (e (s 2799463 (s 4194271 l l) (s 4194271 l l))))) (s 1048447 (s
  1048573 (s 2096893 (s 2799463 (s 3104887 (s 4194271 (s 6209773 l l) (s 6209773 l l)) (s 4194271 (e l) (e
  l))) (s 3104887 (s 4194271 (s 6209773 l l) (s 6209773 l l)) (s 4194271 l l))) (s 2799463 (s 3104887 (s
  4194271 l l) (s 4194271 l l)) (s 3104887 (s 4194271 l l) (s 4194271 l l)))) (s 2096893 (s 2799463 (s 3104887
  l l) (s 3104887 l l)) (s 2799463 l l))) (s 1048573 (e (s 2799463 l l)) (e (s 2799463 l l))))) (s 776221 (s
  1048447 (e l) (e l)) (s 1048447 (e l) (e l))))) (s 499423 (s 524287 (s 1048447 (s 1048573 (s 2096893 (s
  2799463 (s 4194271 (e l) (e l)) (s 4194271 l l)) (s 2799463 (s 4194271 l l) (s 4194271 l l))) (s 2096893 (s
  2799463 (s 4194271 l l) (s 4194271 l l)) (s 2799463 (s 4194271 l l) (s 4194271 l l)))) (s 1048573 (e (s
  2799463 (s 4194271 l l) (s 4194271 l l))) (e (s 2799463 l l)))) (s 1048447 (e l) (e l))) (s 524287 (s
  1048447 (s 1048573 (s 2096893 (s 2799463 l l) (s 2799463 l l)) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s
  1048447 (e l) (e l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_23 : chk tree_23 (Frame.mk [349933,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [349933,131071,15607,8191,127,191] 25679659222848401121868978013194927957134456913920 12845825706574831774900643573547635297963007683455 0 349933) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_24 : T :=
  (s 405781 (s 524287 (s 776221 (s 811561 (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s 3445501 u (s 4194271
  u (e (s 13782007 (e (e (s 67108351 (s 99356287 (d [1373] l) (d [1373] l)) (s 99356287 (d [1373] l) (d [1373]
  l))))) (e (e (s 67108351 (s 99356287 l l) (s 99356287 l l)))))))) (s 3445501 (s 4194271 (e (e (e (s 33554167
  (e (s 99356287 (d [1373] l) (d [1373] l))) (e (s 99356287 (d [1373] l) (d [1373] l))))))) (e (e (e (e l)))))
  (s 4194271 (e (s 13782007 (e (s 33554167 (e l) (e l))) (e (s 33554167 l l)))) (e (s 13782007 (e l) (e
  l)))))) (s 2096893 (e (s 4194271 (e (e (e l))) (e (e (e l))))) (e (s 4194271 (e (e l)) (e (e l)))))) (s
  1722751 (s 2096893 (s 3445501 (s 4194271 (e (e (s 16777183 (s 33554167 l l) (s 33554167 l l)))) (e (e l)))
  (s 4194271 (e (s 13782007 l l)) (e (s 13782007 l l)))) (s 3445501 (s 4194271 (e (e l)) (e (e l))) (s 4194271
  (e (s 13782007 l l)) (e l)))) (s 2096893 (e (s 4194271 (e (e l)) (e l))) (e (s 4194271 (e l) (e l)))))) (s
  1048573 (s 1722751 (e (s 3445501 (s 4194271 (e (d [1531] l)) (e (d [1531] l))) (s 4194271 (e (s 13782007 l
  l)) (e l)))) (e (s 4194271 (e l) (e l)))) (s 1722751 (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l)
  (e l)))) (e (s 4194271 (e l) (e l)))))) (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s 3445501 (s 4194271 (e
  (e l)) (e (e l))) (s 4194271 (e (s 13782007 l l)) (e (s 13782007 l l)))) (s 3445501 (s 4194271 (e (e l)) (e
  l)) (s 4194271 (e l) (e l)))) (s 2096893 (e (s 4194271 (e l) (e l))) (e (s 4194271 (e l) (e l))))) (s
  1722751 (s 2096893 (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))) (s 3445501 (s 4194271 (e l)
  (e l)) (s 4194271 (e l) (e l)))) (s 2096893 (e (s 4194271 (e l) (e l))) (e l)))) (s 1048573 (s 1722751 (e (s
  3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (s 4194271 l l))) (s 1722751 (e l) (e l))))) (s
  811561 (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s 3104887 (s 3445501 (s 4194271 (s 6209773 (e (e (s
  33554167 l l))) (e (e l))) (s 6209773 (e (e l)) (e (e l)))) (s 4194271 (s 6209773 (e (s 13782007 (e l) (e
  l))) (e (s 13782007 l l))) (s 6209773 (e l) (e l)))) (s 3445501 (s 4194271 (e (d [907] l)) (e (d [907] l)))
  (s 4194271 (e (b 13782007 [907] l l)) (e l)))) (s 3104887 (s 3445501 (s 4194271 (s 6209773 (e (e l)) (e l))
  (s 6209773 (e l) (e l))) (s 4194271 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e l)))) (s 3445501 (s 4194271
  (e (d [907] l)) (e l)) (s 4194271 (e l) (e l))))) (s 2096893 (s 3104887 (s 4194271 (s 6209773 (e l) (e l))
  (s 6209773 (e l) (e l))) (s 4194271 (e l) (e l))) (s 3104887 (s 4194271 (s 6209773 (e l) (e l)) (s 6209773
  (e l) (e l))) (s 4194271 (e l) (e l))))) (s 1722751 (s 2096893 (s 3104887 (s 3445501 (s 4194271 (s 6209773
  (e l) (e l)) (s 6209773 (e l) (e l))) (s 4194271 (s 6209773 (e l) (e l)) (s 6209773 l l))) (s 3445501 (s
  4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (s 3104887 (s 3445501 (s 4194271 (s 6209773 l l) (s 6209773 l
  l)) (s 4194271 (s 6209773 l l) (s 6209773 l l))) (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 l l)))) (s
  2096893 (s 3104887 (s 4194271 (s 6209773 l l) (s 6209773 l l)) (s 4194271 (e l) (e l))) (s 3104887 (s
  4194271 (s 6209773 l l) (s 6209773 l l)) (s 4194271 l l))))) (s 1048573 (s 1722751 (s 3104887 (s 3445501 (s
  4194271 (s 6209773 l l) (s 6209773 l l)) (s 4194271 (s 6209773 l l) (s 6209773 l l))) (s 3445501 (s 4194271
  (e l) (e l)) (s 4194271 l l))) (s 3104887 (s 4194271 (s 6209773 l l) (s 6209773 l l)) (s 4194271 l l))) (s
  1722751 (s 3104887 l l) (s 3104887 (s 4194271 l l) (s 4194271 l l))))) (s 1048447 (s 1048573 (s 1722751 (s
  2096893 (s 3104887 (s 3445501 (s 4194271 (s 6209773 l l) (s 6209773 l l)) (s 4194271 (s 6209773 l l) (s
  6209773 l l))) (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (s 3104887 (s 3445501 (s 4194271
  l l) (s 4194271 l l)) (s 3445501 (s 4194271 l l) (s 4194271 l l)))) (s 2096893 (s 3104887 (s 4194271 (s
  6209773 l l) (s 6209773 l l)) (s 4194271 (e l) (e l))) (s 3104887 (s 4194271 l l) (s 4194271 l l)))) (s
  1722751 (s 2096893 (s 3104887 l l) (s 3104887 l l)) (s 2096893 (s 3104887 (s 4194271 l l) (s 4194271 l l))
  (s 3104887 l l)))) (s 1048573 (s 1722751 (s 3104887 l l) (s 3104887 l l)) (s 1722751 (s 3104887 l l) (s
  3104887 l l)))))) (s 776221 (s 811561 (s 1048447 (s 1722751 (s 2096893 (s 3445501 l l) (s 3445501 l l)) (s
  2096893 (e l) (e l))) (s 1722751 (e l) (e l))) (s 1048447 (s 1722751 (s 2096893 l l) (s 2096893 (e l) (e
  l))) (s 1722751 l (e l)))) (s 811561 (s 1048447 (s 1722751 (s 2096893 l l) (s 2096893 (s 3104887 l l) (s
  3104887 l l))) (s 1722751 l (s 3104887 l l))) (s 1048447 (s 1722751 l (s 2096893 l l)) (s 1722751 l l)))))
  (s 499423 (s 524287 (s 776221 (s 851863 (s 1048573 (s 1722751 (e (s 3445501 (s 4194271 (d [953] l) (d [953]
  l)) (s 4194271 (d [953] l) (d [953] l)))) (e (s 4194271 (d [953] l) (d [953] l)))) (s 1722751 (e (s 3445501
  (s 4194271 l l) (s 4194271 l l))) (e (s 4194271 l l)))) (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s
  3445501 (s 4194271 (e (e l)) (e (s 13631383 l l))) (s 4194271 (e (s 13782007 l l)) (e l))) (s 3445501 (s
  4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (s 2096893 (e (s 4194271 (s 4579327 (e l) (e l)) (s 4579327
  (e l) (e l)))) (e (s 4194271 (s 4579327 (e l) (e l)) (s 4579327 (e l) (e l)))))) (s 1722751 (s 2096893 (s
  3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))) (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l)
  (e l)))) (s 2096893 (e (s 4194271 (s 4579327 l (e l)) (s 4579327 l (e l)))) (e l)))) (s 1048573 (s 1722751
  (e (s 3445501 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (s 4194271 l l))) (s 1722751 (e l) (e
  l))))) (s 851863 (s 1048573 (s 1722751 (s 3104887 (s 3445501 (s 4194271 l l) (s 4194271 l l)) (s 3445501 (s
  4194271 l l) (s 4194271 l l))) (s 3104887 (s 4194271 l l) (s 4194271 l l))) (s 1722751 (s 3104887 l l) (s
  3104887 l l))) (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s 3104887 (s 3445501 (s 4194271 (s 6209773 l l)
  (s 6209773 l l)) (s 4194271 (s 6209773 l l) (s 6209773 l l))) (s 3445501 (s 4194271 (e l) (e l)) (s 4194271
  (e l) (e l)))) (s 3104887 (s 3445501 (s 4194271 l l) (s 4194271 l l)) (s 3445501 (s 4194271 l l) (s 4194271
  l l)))) (s 2096893 (s 3104887 (s 4194271 (s 4579327 l (s 6209773 l l)) (s 4579327 l l)) (s 4194271 (s
  4579327 l l) (s 4579327 l l))) (s 3104887 (s 4194271 l l) (s 4194271 l l)))) (s 1722751 (s 2096893 (s
  3104887 (s 3445501 l l) (s 3445501 l l)) (s 3104887 l l)) (s 2096893 (s 3104887 (s 4194271 l l) (s 4194271 l
  l)) (s 3104887 l l)))) (s 1048573 (s 1722751 (s 3104887 l l) (s 3104887 l l)) (s 1722751 (s 3104887 l l) (s
  3104887 l l)))))) (s 776221 (s 851863 (e (s 1722751 (e l) (e l))) (s 1048447 (s 1722751 (s 2096893 (s
  3445501 l l) (s 3445501 l l)) (s 2096893 (e l) (e l))) (s 1722751 (e l) (e l)))) (s 851863 (e (s 1722751 l
  (s 3104887 l l))) (s 1048447 (s 1722751 l (s 2096893 l l)) (s 1722751 l (s 3104887 l l)))))) (s 524287 (s
  776221 (s 851863 (s 1048573 (s 1722751 (e l) (e l)) (s 1722751 (e l) (e l))) (s 1048447 (s 1048573 (s
  1722751 (s 2096893 (s 3445501 (s 4194271 l l) (s 4194271 l l)) (s 3445501 l l)) (s 2096893 (e l) (e l))) (s
  1722751 (s 2096893 (s 3445501 l l) (s 3445501 l l)) (s 2096893 (e l) (e l)))) (s 1048573 (s 1722751 (e l) (e
  l)) (s 1722751 (e l) (e l))))) (s 851863 (s 1048573 (s 1722751 (s 3104887 l l) (s 3104887 l l)) (s 1722751
  (s 3104887 l l) (s 3104887 l l))) (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s 3104887 l l) (s 3104887 l
  l)) (s 2096893 (s 3104887 l l) (s 3104887 l l))) (s 1722751 (s 2096893 l l) (s 2096893 (s 3104887 l l) (s
  3104887 l l)))) (s 1048573 (s 1722751 (s 3104887 l l) (s 3104887 l l)) (s 1722751 (s 3104887 l l) (s 3104887
  l l)))))) (s 776221 (s 851863 (e l) (s 1048447 (s 1722751 l (s 2096893 l l)) (s 1722751 l l))) (s 851863 (e
  l) (s 1048447 (s 1722751 l l) (s 1722751 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_24 : chk tree_24 (Frame.mk [388111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,15607,8191,313,43,13] 28481324764950358228153917009084884233310762434560 14247316660059109986735928529098845445064400542485 0 388111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_25 : T :=
  (s 405781 (s 524287 (s 699007 (s 811561 (s 1048447 (s 1048573 (s 2096893 (d [1583] (s 4194271 (e l) (e l)))
  (d [1583] l)) (s 2096893 (d [1583] l) (d [1583] l))) (s 1048573 (e (b 4194271 [1583] l l)) (e (b 4194271
  [1583] l l)))) (s 1048447 (s 1048573 (s 2096893 (d [1583] l) (d [1583] l)) (s 2096893 (d [1583] l) (d [1583]
  l))) (s 1048573 (e (b 4194271 [1583] l l)) (e l)))) (s 811561 (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s
  3445501 l l) (s 3445501 l l)) (s 2096893 (d [1583] l) (d [1583] l))) (s 1722751 (s 2096893 (s 3445501 l l)
  (s 3445501 l l)) (s 2096893 (d [1583] l) (d [1583] l)))) (s 1048573 (s 1722751 (e l) (e l)) (s 1722751 (e l)
  (e l)))) (s 1048447 (s 1048573 (s 1722751 (s 2096893 (s 3445501 l l) (s 3445501 l l)) (s 2096893 (d [1583]
  l) (d [1583] l))) (s 1722751 (s 2096893 l l) (s 2096893 (d [1583] l) (d [1583] l)))) (s 1048573 (s 1722751
  (e l) (e l)) (s 1722751 l (e l)))))) (s 699007 (s 811561 (s 1048447 (e l) (e l)) (s 1048447 (e l) (e l))) (s
  811561 (s 1048447 (s 1722751 l l) (s 1722751 l l)) (s 1048447 (s 1722751 l l) (s 1722751 l l))))) (s 499423
  (s 524287 (s 567943 (s 1048447 (s 1048573 (s 2096893 (d [1583] l) (d [1583] l)) (s 2096893 (d [1583] l) (d
  [1583] l))) (s 1048573 (e (b 4194271 [1583] l l)) (e l))) (s 699007 (s 851863 (s 1048573 (e (b 4194271
  [1583] l l)) (e (b 4194271 [1583] l l))) (s 1048447 (s 1048573 (s 2096893 (s 2542591 (s 4194271 l l) (b
  4194271 [1583] l l)) (s 2542591 (s 4194271 l l) (b 4194271 [1583] l l))) (s 2096893 (s 2542591 l (b 4194271
  [1583] l l)) (s 2542591 l l))) (s 1048573 (e (s 2542591 l l)) (e (s 2542591 l l))))) (b 851863 [887] (s
  1048573 (s 1722751 (e l) (e l)) (s 1722751 (e l) (e l))) (s 1048447 (s 1048573 (s 1261363 (s 1722751 (s
  2096893 l l) (s 2096893 (e l) (e l))) (s 1722751 (s 2096893 (s 2542591 l (b 3445501 [1069] l l)) (s 2542591
  l l)) (s 2096893 (s 2542591 l (b 4194271 [1069,1373,1583] l l)) (s 2542591 l (b 4194271 [1069,1373,1583] l
  l))))) (s 1261363 (s 1722751 l (s 2096893 l l)) (s 1722751 (s 2096893 (s 2542591 l l) (s 2542591 l l)) (s
  2096893 (s 2542591 l l) (s 2542591 l l))))) (s 1048573 (s 1261363 (s 1722751 l (e l)) (s 1722751 (s 2542591
  l l) (s 2542591 l l))) (s 1261363 (s 1722751 l l) (s 1722751 (s 2542591 l l) (s 2542591 l l)))))))) (s
  567943 (s 1048447 (e l) (e l)) (s 699007 (s 851863 (e l) (s 1048447 (e l) (e l))) (b 851863 [887] (e l) (s
  1048447 (s 1261363 l (s 1722751 l l)) (s 1261363 l (s 1722751 l l))))))) (s 524287 (s 567943 (s 1048447 (s
  1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 699007 (s 851863 (s 1048573 (e l) (e
  l)) (s 1048447 (s 1048573 (s 2096893 (s 2542591 l l) (s 2542591 l l)) (s 2096893 l l)) (s 1048573 (e l) (e
  l)))) (b 851863 [887] (s 1048573 (s 1722751 l (e l)) (s 1722751 l l)) (s 1048447 (s 1048573 (s 1261363 (s
  1722751 l l) (s 1722751 (s 2096893 l l) (s 2096893 l l))) (s 1261363 (s 1722751 l l) (s 1722751 l (s 2096893
  l l)))) (s 1048573 (s 1261363 (s 1722751 l l) (s 1722751 l (s 2542591 l l))) (s 1261363 (s 1722751 l l) (s
  1722751 l l))))))) (s 567943 (s 1048447 (e l) (e l)) (s 699007 (s 851863 (e l) (s 1048447 (e l) (e l))) (b
  851863 [887] (e l) (s 1048447 (s 1261363 l (s 1722751 l l)) (s 1261363 l (s 1722751 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_25 : chk tree_25 (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,349933,318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 388111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_26 : T :=
  (s 262111 (b 318007 [503] (s 405781 (s 524221 (s 524287 (s 811561 (s 1048573 (e (e l)) (e l)) (s 1048573 (e
  l) (e l))) (s 811561 (e l) (e l))) (s 524287 (s 811561 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s
  811561 (e l) (e l)))) (s 499423 (s 524221 (s 524287 (e (s 1048573 (e (s 2542591 l l)) (e l))) (e (e l))) (s
  524287 (e (s 1048573 (e l) (e l))) (e (e l)))) (s 524221 (s 524287 (e (s 1048573 (e l) (e l))) (e (e l))) (s
  524287 (e (s 1048573 (e l) (e l))) (e l))))) (s 349933 (s 388111 (s 499423 (s 524221 (s 524287 (s 776221 (s
  1048573 (e (s 2799463 (e l) (e l))) (e (s 2799463 l l))) (s 1048573 (e (s 2799463 l l)) (e l))) (s 776221 (e
  l) (e l))) (s 524287 (s 776221 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 776221 (e l) (e l)))) (s
  524221 (s 524287 (s 776221 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 776221 (e l) (e l))) (s
  524287 (s 776221 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 776221 l l)))) (s 499423 (s 524221 (s
  524287 (e (s 1048573 (e l) (e l))) (e l)) (s 524287 (e (s 1048573 (e l) (e l))) (e l))) (s 524221 (s 524287
  (e (s 1048573 (e l) (e l))) (e l)) (s 524287 (e l) (e l))))) (s 388111 (s 405781 (s 524221 (s 524287 (s
  776221 (s 811561 (s 1048573 (s 1722751 (e l) (e l)) (s 1722751 (e l) (e l))) (s 1048573 (s 1722751 (e l) (e
  l)) (s 1722751 l (e l)))) (s 811561 (s 1048573 (s 1722751 (s 3104887 l l) (s 3104887 l l)) (s 1722751 l (s
  3104887 l l))) (s 1048573 (s 1722751 l (s 3104887 l l)) (s 1722751 l l)))) (s 776221 (s 811561 (e l) (e l))
  (s 811561 (e l) (e l)))) (s 524287 (s 776221 (s 811561 (s 1048573 (s 1722751 l (e l)) (s 1722751 l (e l)))
  (s 1048573 (s 1722751 l l) (s 1722751 l l))) (s 811561 (s 1048573 (s 1722751 l l) (s 1722751 l l)) (s
  1048573 (s 1722751 l l) (s 1722751 l l)))) (s 776221 (s 811561 (e l) (e l)) (s 811561 (e l) (e l))))) (s
  499423 (s 524221 (s 524287 (s 776221 (s 1048573 (s 1722751 (e l) (e l)) (s 1722751 (e l) (e l))) (s 1048573
  (s 1722751 l (s 3104887 l l)) (s 1722751 l (s 3104887 l l)))) (s 776221 (e l) (e l))) (s 524287 (s 776221 (s
  1048573 (s 1722751 l (e l)) (s 1722751 l l)) (s 1048573 (s 1722751 l l) (s 1722751 l l))) (s 776221 (e l) (e
  l)))) (s 524221 (s 524287 (s 776221 (s 1048573 (s 1722751 l (e l)) (s 1722751 l l)) (s 1048573 (s 1722751 l
  l) (s 1722751 l l))) (s 776221 (e l) (e l))) (s 524287 (s 776221 (s 1048573 (s 1722751 l l) (s 1722751 l l))
  (s 1048573 (s 1722751 l l) (s 1722751 l l))) (s 776221 (e l) (e l)))))) (s 405781 (s 524221 (s 524287 (s
  699007 (s 811561 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 811561 (s 1048573 (s 1722751 l l) (s
  1722751 l l)) (s 1048573 (s 1722751 l l) (s 1722751 l l)))) (s 699007 (s 811561 (e l) (e l)) (s 811561 (e l)
  (e l)))) (s 524287 (s 699007 (s 811561 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 811561 (s 1048573
  (s 1722751 l l) (s 1722751 l l)) (s 1048573 (s 1722751 l l) (s 1722751 l l)))) (s 699007 l (s 811561 (e l)
  (e l))))) (s 499423 (s 524221 (s 524287 (s 567943 (s 1048573 (e l) (e l)) (s 699007 (s 1048573 (e l) (e l))
  (b 1048573 [887] (s 1261363 l (s 1722751 l l)) (s 1261363 l (s 1722751 l l))))) (s 567943 (e l) (s 699007 (e
  l) (b 1261363 [887] l l)))) (s 524287 (s 567943 (s 1048573 (e l) (e l)) (s 699007 (s 1048573 (e l) (e l)) (b
  1048573 [887] (s 1261363 l (s 1722751 l l)) (s 1261363 l (s 1722751 l l))))) (s 567943 (e l) (s 699007 (e l)
  (b 1261363 [887] l l))))) (s 524221 (s 524287 (s 567943 (s 1048573 (e l) (e l)) (s 699007 (s 1048573 (e l)
  (e l)) (b 1048573 [887] (s 1261363 l (s 1722751 l l)) (s 1261363 l (s 1722751 l l))))) (s 567943 (e l) (s
  699007 (e l) (b 1261363 [887] l l)))) (s 524287 (s 567943 (s 1048573 l l) (s 699007 (s 1048573 l l) (b
  1048573 [887] (s 1261363 l l) (s 1261363 l l)))) (s 567943 (e l) (s 699007 (e l) (b 1261363 [887] l
  l)))))))))) (b 318007 [503] (s 405781 (s 524287 (s 811561 (s 1048447 l l) (s 1048447 l l)) (s 811561 l l))
  (s 499423 (s 524287 (s 851863 (s 1048573 l l) (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s
  1048573 (e l) (e l)))) (s 851863 l l)) (s 524287 (s 851863 l (s 1048447 l l)) (s 851863 l l)))) (s 349933 (s
  388111 (s 499423 (s 524287 (s 776221 (s 1048447 l l) (s 1048447 l l)) l) (s 524287 (s 776221 l l) l)) (s
  499423 (s 524287 (s 1048447 l l) (s 1048447 l l)) (s 524287 (s 1048447 l l) (s 1048447 l l)))) (s 388111 (s
  405781 (s 524287 (s 776221 (s 811561 (s 1048447 l l) (s 1048447 l l)) (s 811561 (s 1048447 l l) (s 1048447 l
  l))) (s 776221 l l)) (s 499423 (s 524287 (s 776221 (s 851863 l (s 1048447 (s 1048573 (s 1722751 l l) (s
  1722751 l l)) (s 1048573 (s 1722751 l l) (s 1722751 l l)))) (s 851863 l (s 1048447 l l))) (s 776221 l l)) (s
  524287 (s 776221 (s 851863 l (s 1048447 l l)) (s 851863 l (s 1048447 l l))) (s 776221 l l)))) (s 405781 (s
  524287 (s 699007 l (s 811561 (s 1048447 l l) (s 1048447 l l))) (s 699007 l l)) (s 499423 (s 524287 (s 567943
  (s 1048447 l l) (s 699007 (s 851863 l l) (b 851863 [887] l (s 1048447 l l)))) (s 567943 l (s 699007 l (b
  851863 [887] l l)))) (s 524287 (s 567943 (s 1048447 l l) (s 699007 (s 851863 l l) (b 851863 [887] l (s
  1048447 l l)))) (s 567943 l (s 699007 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_26 : chk tree_26 (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [131071,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_27 : T :=
  (s 131071 (s 249727 u (s 318007 u (s 388111 u (s 524287 u (d [967] (d [739] (b 3995647 [839,1583] (s 4194271
  (d [2647] (e l)) (d [2647] (e l))) (s 4194271 (s 7928863 (e l) (e l)) (s 7928863 l (e l)))))))))) (s 249727
  (s 318007 (s 524287 (e (s 1048573 u (e (d [839] (e (e (s 16777183 (s 33548287 (d [1367] (s 127860223 l l))
  (d [1367] (s 127860223 l l))) (s 33548287 (d [1367] l) (d [1367] l))))))))) (e (e (d [839] (e l))))) (s
  388111 (s 524287 (s 776221 u (s 1048573 u (e (b 3104887 [839] (e (s 6209773 (e (s 16777183 (s 33548287 (e l)
  (s 41018023 l (e l))) (s 33548287 (e l) (s 41018023 l l)))) (e (s 16777183 (s 33548287 l l) (s 33548287 l
  l))))) (e (e (b 16777183 [907] l l))))))) (s 776221 (e (d [839] (e (e l)))) (e (d [839] (s 3104887 (e l) (e
  l)))))) (s 524287 (e (s 1048573 (e (d [839,1583] (e l))) (e (d [839,1583] l)))) (e (e (d [839,1583] l))))))
  (s 318007 (s 524287 (d [967] (s 1048573 (d [739] (b 3995647 [839] l l)) (d [739] (b 3995647 [839] l l)))) (d
  [967] (d [739] l))) (s 388111 (s 524287 (s 776221 (b 1048573 [967] (e (b 3995647 [839] (e l) (e l))) (e (b
  3995647 [839] l l))) (b 1048573 [967] (e (b 3104887 [839] (s 3995647 l l) (s 3995647 l l))) (e (b 3104887
  [839] l l)))) (s 776221 (d [967] (d [839] l)) (d [967] l))) (s 524287 (d [967] (s 1048573 (d [739] (b
  3995647 [839,1583] l l)) (d [739] l))) (d [967] (d [739] l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_27 : chk tree_27 (Frame.mk [71551,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [71551,16381,313,127,1951,191] 42046962889223965608533521953130943946424320 21033289530183584587694201799142865659684105 0 71551) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_28 : T :=
  (s 388111 u (s 524287 (d [887] (s 1048573 u (s 1261363 u (d [509] (s 2542591 (s 3445471 u (s 4194271 u (d
  [587] (e (s 16777183 u (s 33292033 (s 33548287 u (e (s 127860223 u (b 220510207 [1381] u (e (e (e (s
  2045763583 (b 2147483647 [7247] (e (d [9241] (d [3109] l))) (e (e l))) (b 2147483647 [7247] (e (d [9241] l))
  (e (e l))))))))))) (s 33548287 (d [2143] (s 67108351 u (s 127860223 u (s 220510207 u (e (e (d [1483,8941] (s
  2045763583 (s 2147483647 (s 4261412863 (d [9241] (d [3109] l)) (b 8522760703 [3079,9241] (d [3109] l) (d
  [3109] l))) (s 4261412863 (e l) (b 8522760703 [3079] l l))) (s 2147483647 (s 4261412863 (d [9241] (e l)) (b
  8522760703 [3079,9241] l l)) (s 4261412863 (e l) (b 8522760703 [3079] l l))))))))))) (b 66572383 [2143] (s
  67108351 (s 127860223 u (s 220510207 u (e (s 536866807 (e (s 2045763583 (s 2147483647 u (e (e (d [3109] (e
  (d [20897] (d [34883] l))))))) (s 2147483647 (e (d [9241] (e (e (d [20897] (d [34883] l)))))) (e (e (e (e
  l))))))) (e (s 2045763583 (s 2147483647 (e (d [761,9241] (d [3109] l))) (e (d [761] l))) (s 2147483647 (e (d
  [761,9241] l)) (e (d [761] l))))))))) (s 127860223 (s 220510207 (e (d [631] (d [8941] (s 2147483647 (e l) (e
  l))))) (e (e (d [8941] l)))) (s 220510207 (e (d [631] (d [8941] l))) (e (e l))))) (s 67108351 (s 127860223
  (b 220510207 [1381] (e (b 536866807 [631] (e (d [7247] (s 2147483647 (s 4261412863 (d [9241] l) (d [9241]
  l)) (s 4261412863 (e l) (e l))))) (e (d [7247] (s 2147483647 (s 4261412863 l l) (s 4261412863 l l)))))) (e
  (s 536866807 (e (d [7247] (s 2147483647 l l))) (e (d [7247] l))))) (b 220510207 [1381] (e (b 536866807 [631]
  (e (s 2045763583 l l)) (e (s 2045763583 l l)))) (e (s 536866807 (e l) (e l))))) (s 127860223 (b 220510207
  [1381] (e (d [631] l)) (e (e l))) (b 220510207 [1381] (e (d [631] l)) (e (e l))))))))))))) (b 3445471 [1069]
  (s 4194271 u (e (b 13631383 [1667] (s 16777183 (s 33548287 u (b 66572383 [2143] u (s 99356671 u (s 127860223
  u (d [1381] (e (e (s 1744817023 (s 2045763583 (b 2147483647 [7247] (b 4261412863 [3931] (d [9241] (d [3109]
  (e l))) (b 6357662671 [9241] (e (d [641,3109] l)) (e (b 17042530303 [3109,5903] l l)))) (b 4261412863 [3931]
  (e (d [3109] l)) (s 6357662671 (e l) (e l)))) (b 2147483647 [7247] (b 4261412863 [3931] (d [9241] (e l)) (b
  6357662671 [9241] (e l) (e l))) (b 4261412863 [3931] (e l) (s 6357662671 l (e l))))) (s 2045763583 (b
  2147483647 [7247] (b 4261412863 [3931] (d [9241] (d [3109] l)) (b 6357662671 [9241] (e l) (e l))) (b
  4261412863 [3931] (e l) (s 6357662671 l (e l)))) (b 2147483647 [7247] (b 4261412863 [3931] (d [9241] (e l))
  (b 6357662671 [9241] l (e l))) (b 4261412863 [3931] (e l) (s 6357662671 l l)))))))))))) (s 33548287 (d
  [2143] (s 99356671 (s 127860223 (d [1699] (e (e l))) (d [1699] (e (e l)))) (s 127860223 (e (e (e l))) (e (e
  l))))) (b 66572383 [2143] (s 127860223 (e (e l)) (e (e l))) (s 99356671 (s 127860223 (d [1381,1699] (e l))
  (d [1381,1699] l)) (s 127860223 (d [1381] (e l)) (d [1381] l)))))) (b 16777183 [557] (s 20181823 (s 33548287
  u (e (s 67108351 (s 127860223 (b 161454583 [1381] u (e (s 536866807 (e (d [7247] (s 2147483647 (e (d [9241]
  (s 16366108543 l l))) (e (e l))))) (e (d [7247] (s 2147483647 (e (d [761,9241] l)) (e l))))))) (b 161454583
  [1381] (e (s 536866807 (e (s 2045763583 (b 2147483647 [7247] (e (d [9241] l)) (e l)) (b 2147483647 [7247] (e
  (d [9241] l)) (e l)))) (e (s 2045763583 (b 2147483647 [7247] (e l) (e l)) (b 2147483647 [7247] (e l) (e
  l)))))) (e (s 536866807 (e (s 2045763583 l l)) (e (s 2045763583 l l)))))) (s 127860223 (b 161454583 [1381]
  (e (e (d [8941] l))) (e (e (d [8941] l)))) (b 161454583 [1381] (e (e (d [8941] l))) (e (e l))))))) (s
  27257983 (s 33292033 (e (s 127860223 (d [2503] (e (e (e (s 2147483647 (e (d [9241] (s 16366108543 (e l) (e
  l)))) (e (e (s 16366108543 l l)))))))) (d [2503] (e (e (e l)))))) (d [2143] (s 67108351 (s 99356671 (s
  127860223 (d [1699,2503] (e (s 536866807 (e (e (s 2147483647 (e l) (e l)))) (e (e (s 2147483647 (e l)
  l)))))) (d [1699,2503] (e (s 536866807 (e (s 2045763583 l l)) (e l))))) (s 127860223 (d [2503] (e (s
  536866807 (e (e l)) (e l)))) (d [2503] (e (s 536866807 (e l) (e l)))))) (s 99356671 (s 127860223 (d
  [1699,2503] (e (e l))) (d [1699,2503] (e l))) (s 127860223 (d [2503] (e l)) (d [2503] (e l))))))) (s
  33292033 (s 33548287 (e (s 109051903 (s 127860223 u (e (e (d [547] (d [1483] (s 2045763583 (s 2147483647 (e
  l) l) (s 2147483647 (e l) l))))))) (s 127860223 (e (e (s 865592857 (d [1483] (b 2147483647 [13729] l l)) (d
  [1483] (s 1744827031 (s 2147483647 l l) (s 2147483647 l l)))))) (e (e (s 865592857 l (d [1483] l))))))) (e
  (s 109051903 (s 127860223 (d [1381] (e (d [547] l))) (d [1381] (e l))) (s 127860223 (d [1381] (e l)) (d
  [1381] (e l)))))) (s 33548287 (d [2143] (s 67108351 (s 99356671 (s 109051903 (s 127860223 (d [1699] (e (s
  536866807 (d [547,1483] (e (s 2147483647 (e (d [9241] (s 12717653887 l l))) (e (e l))))) (d [547,1483] (e (s
  2147483647 (e (d [761,9241] l)) (e l))))))) (d [1699] (e (s 536866807 (d [547,1483] (s 2045763583 l l)) (d
  [547,1483] (s 2045763583 l l)))))) (s 127860223 (d [1699] (e (s 536866807 (d [1483] (s 1744827031 l l)) (d
  [1483] (s 1744827031 l l))))) (d [1699] (e (s 536866807 (d [1483] l) (d [1483] l)))))) (s 109051903 (s
  127860223 (e (e (s 536866807 (d [547,1483] (e l)) (d [547,1483] (e l))))) (e (e (s 536866807 (d [547,1483]
  l) (d [547,1483] l))))) (s 127860223 (e (e (s 536866807 (s 865599487 l l) (s 865599487 l l)))) (e (e (s
  536866807 (s 865599487 l l) (s 865599487 l l))))))) (s 99356671 (s 109051903 (s 127860223 (d [1699] (e (d
  [547] l))) (d [1699] (e (d [547] l)))) (s 127860223 (d [1699] (e (e l))) (d [1699] (e l)))) (s 109051903 (s
  127860223 (e (e (d [547] l))) (e (e l))) (s 127860223 (e (e l)) (e (e l))))))) (b 66572383 [2143] (s
  67108351 (s 109051903 (s 127860223 (e (e (s 536866807 l l))) (e (e l))) (s 127860223 (e (e l)) (e (e l))))
  (s 109051903 (s 127860223 (e (e l)) (e (e l))) (s 127860223 (e (e l)) (e l)))) (s 67108351 (s 99356671 (s
  109051903 (s 127860223 (d [1381,1699] (e l)) (d [1381,1699] (e l))) (s 127860223 (d [1381,1699] (e l)) (d
  [1381,1699] (e l)))) (s 109051903 (s 127860223 (d [1381] (e l)) (d [1381] (e l))) (s 127860223 (d [1381] (e
  l)) (d [1381] (e l))))) (s 99356671 (s 109051903 (s 127860223 (d [1381,1699] (e l)) (d [1381,1699] (e l)))
  (s 127860223 (d [1381,1699] l) (d [1381,1699] l))) (s 109051903 (s 127860223 (d [1381] (e l)) (d [1381] l))
  (s 127860223 (d [1381] l) (d [1381] l)))))))))) (s 20181823 (s 33548287 (e (s 67108351 (s 127860223 (s
  161454583 (e (s 536866807 l l)) (e (s 536866807 l l))) (s 161454583 (e (s 536866807 l l)) (e l))) (s
  127860223 (s 161454583 (e l) (e l)) (s 161454583 (e l) (e l))))) (e (s 67108351 (s 127860223 (b 161454583
  [1381] (e l) (e l)) (b 161454583 [1381] (e l) (e l))) (s 127860223 (b 161454583 [1381] l l) (b 161454583
  [1381] l l))))) (s 27257983 (s 33292033 (e (s 127860223 (d [2503] l) (d [2503] l))) (d [2143] (s 67108351 (s
  99356671 (s 127860223 (d [1699,2503] l) (d [1699,2503] l)) (s 127860223 (d [2503] l) (d [2503] l))) (s
  99356671 (s 127860223 (d [1699,2503] l) (d [1699,2503] l)) (s 127860223 (d [2503] l) (d [2503] l)))))) (s
  33292033 (s 33548287 (e (s 109051903 (s 127860223 (e l) (e l)) (s 127860223 (e l) (e l)))) (e (s 109051903
  (s 127860223 (d [1381] l) (d [1381] l)) (s 127860223 (d [1381] l) (d [1381] l))))) (s 33548287 (d [2143] (s
  67108351 (s 99356671 (s 109051903 (s 127860223 (d [1699] l) (d [1699] l)) (s 127860223 (d [1699] l) (d
  [1699] l))) (s 109051903 (s 127860223 (e l) (e l)) (s 127860223 (e l) (e l)))) (s 99356671 (s 109051903 (s
  127860223 (d [1699] l) (d [1699] l)) (s 127860223 (d [1699] l) (d [1699] l))) (s 109051903 (s 127860223 (e
  l) (e l)) (s 127860223 (e l) (e l)))))) (b 66572383 [2143] (s 67108351 (s 109051903 (s 127860223 (e l) (e
  l)) (s 127860223 (e l) (e l))) (s 109051903 (s 127860223 l l) (s 127860223 l l))) (s 67108351 (s 99356671 (s
  109051903 (s 127860223 l l) (s 127860223 l l)) (s 109051903 (s 127860223 (d [1381] l) (d [1381] l)) (s
  127860223 (d [1381] l) (d [1381] l)))) (s 99356671 (s 109051903 l l) (s 109051903 (s 127860223 l l) (s
  127860223 l l))))))))))))) (s 4194271 (e (d [557,1667] (s 16777183 (s 20181823 (s 33548287 (s 33554167 (e (s
  127860223 (s 161454583 (s 220510207 u (e (e (b 1073733343 [1483] (e (s 2147483647 (e (d [9241] l)) (e l)))
  (e (s 2147483647 (e l) (e l))))))) (s 220510207 (e (d [631] (b 1073733343 [1483] (e (s 2147483647 (e l) (e
  l))) (e (s 2147483647 (e l) l))))) (e (e (b 1073733343 [1483] (e l) (e l)))))) (s 161454583 (s 220510207 (e
  (d [631] (b 1073733343 [1483] (s 2045763583 (s 2147483647 l l) (s 2147483647 l l)) (s 2045763583 l l)))) (e
  (e (b 1073733343 [1483] (s 2045763583 l l) (s 2045763583 l l))))) (s 220510207 (e (d [631] (b 1073733343
  [1483] l l))) (e (e l)))))) (e (s 127860223 (s 161454583 (s 220510207 (e l) (e l)) (s 220510207 (e l) (e
  l))) (s 161454583 (s 220510207 (e l) (e l)) (s 220510207 (e l) (e l)))))) (s 33554167 (e (s 127860223 (b
  161454583 [1381] (s 220510207 (e l) (e l)) (s 220510207 (e l) (e l))) (b 161454583 [1381] (s 220510207 (e l)
  (e l)) (s 220510207 (e l) (e l))))) (e (s 127860223 (b 161454583 [1381] (s 220510207 l l) (s 220510207 l l))
  (b 161454583 [1381] l l))))) (s 27257983 (s 33554167 (d [2143] (b 99356671 [4441] (s 127860223 (b 220510207
  [1699,2503] (e l) (e l)) (b 220510207 [1699,2503] (e l) (e l))) (s 127860223 (b 220510207 [2503] (e l) (e
  l)) (b 220510207 [2503] (e l) (e l))))) (d [2143] (b 99356671 [4441] (s 127860223 (b 220510207 [1699,2503] l
  l) (b 220510207 [1699,2503] l l)) (s 127860223 (b 220510207 [2503] l l) (b 220510207 [2503] l l))))) (s
  33548287 (s 33554167 (d [2143] (b 99356671 [4441] (s 109051903 (s 127860223 (b 220510207 [1699] (e l) (e l))
  (b 220510207 [1699] (e l) (e l))) (s 127860223 (b 220510207 [1123,1699] (e l) (e l)) (b 220510207
  [1123,1699] (e l) (e l)))) (s 109051903 (s 127860223 (s 220510207 (e l) (e l)) (s 220510207 (e l) (e l))) (s
  127860223 (b 220510207 [1123] (e l) (s 355529641 l l)) (b 220510207 [1123] (e l) (s 355529641 l l)))))) (d
  [2143] (b 99356671 [4441] (s 109051903 (s 127860223 (b 220510207 [1699] l l) (b 220510207 [1699] l l)) (s
  127860223 (b 220510207 [1123,1699] l l) (b 220510207 [1123,1699] l l))) (s 109051903 (s 127860223 (s
  220510207 l l) (s 220510207 l l)) (s 127860223 (b 220510207 [1123] l l) (b 220510207 [1123] l l)))))) (s
  33554167 (b 66572383 [2143] (b 109051903 [4441] (s 127860223 (s 220510207 l l) (s 220510207 l l)) (s
  127860223 (b 220510207 [1123] l l) (b 220510207 [1123] l l))) (b 99356671 [4441] (s 109051903 (s 127860223
  (b 220510207 [1381,1699] l l) (b 220510207 [1381,1699] l l)) (s 127860223 (b 220510207 [1123,1381,1699] l l)
  (b 220510207 [1123,1381,1699] l l))) (s 109051903 (s 127860223 (b 220510207 [1381] l l) (b 220510207 [1381]
  l l)) (s 127860223 (b 220510207 [1123,1381] l l) (b 220510207 [1123,1381] l l))))) (b 66572383 [2143] (b
  109051903 [4441] (s 127860223 (s 220510207 l l) (s 220510207 l l)) (s 127860223 l l)) (b 99356671 [4441] (s
  109051903 (s 127860223 l l) (s 127860223 l l)) (s 109051903 (s 127860223 (b 220510207 [1381] l l) (b
  220510207 [1381] l l)) (s 127860223 l l)))))))) (s 20181823 (s 33548287 (s 33554167 (e (s 127860223 (s
  161454583 (s 220510207 l l) (s 220510207 l l)) (s 161454583 l l))) (e (s 127860223 l l))) (s 33554167 (e (s
  127860223 l l)) (e (s 127860223 l l)))) (s 27257983 (s 33554167 (d [2143] (b 99356671 [4441] (s 127860223 l
  l) (s 127860223 l l))) (d [2143] (b 99356671 [4441] l l))) (s 33548287 (s 33554167 (d [2143] (b 99356671
  [4441] (s 109051903 (s 127860223 l l) (s 127860223 l l)) (s 109051903 (s 127860223 (s 220510207 l l) (s
  220510207 l l)) (s 127860223 l l)))) (d [2143] (b 99356671 [4441] l (s 109051903 l l)))) (s 33554167 (b
  66572383 [2143] (b 109051903 [4441] l l) (b 99356671 [4441] l (s 109051903 l l))) (b 66572383 [2143] (b
  109051903 [4441] l l) (b 99356671 [4441] l l))))))))) (e (b 13631383 [1667] (s 16777183 (s 33548287 (d
  [2143] l) (b 66572383 [2143] l l)) (s 33548287 (d [2143] l) (b 66572383 [2143] l l))) (b 16777183 [557] (s
  20181823 (s 33548287 (e l) (e l)) (s 27257983 (s 33292033 (e l) (d [2143] l)) (s 33292033 (s 33548287 (e l)
  (e l)) (s 33548287 (d [2143] l) (b 66572383 [2143] l l))))) (s 20181823 (s 33548287 l l) (s 27257983 (s
  33292033 l (d [2143] l)) (s 33292033 l (s 33548287 (d [2143] l) (b 66572383 [2143] l l))))))))))))))) (d
  [887] (s 1261363 (e (s 3445471 (s 4194271 (e (e l)) (e l)) (s 4194271 (e l) (e l)))) (d [509] (s 2542591 (s
  3445471 (s 4194271 (d [587] (e l)) (d [587] l)) (s 4194271 (d [587] l) (d [587] l))) (b 3445471 [1069] (s
  4194271 (e l) (e l)) (s 4194271 (e l) (e l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_28 : chk tree_28 (Frame.mk [249727,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [249727,131071,107671,16381,127,191,13] 2071060565605920035340098943075245832830900544806584320 1036006193333526064122207627920508180315236384490711985 0 249727) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_29 : T :=
  (s 3995647 (s 4194271 u (d [2647] (s 13631383 u (b 16777183 [557] u (s 27257983 u (s 33548287 u (e (s
  67108351 (b 99356287 [1013] u (s 103886821 (d [1381] (b 397425151 [4919] u (s 536866807 u (e (d [7247] (s
  2147483647 u (e (d [761,1447] (s 13297513087 (e (s 26595026173 (e (d [14639,20897] (d [70627] (e (d
  [18583,18719,727061] l))))) (e (d [14639,20897] (d [70627] l))))) (e (e (d [14639,20897] l)))))))))))) (s
  109051903 (d [1381] (s 397425151 u (s 536866807 u (d [547] (d [659,7247] (s 2147483647 (e (d [761,1447,9241]
  (e (e (d [20897] (b 130905387013 [14639,70627] l l)))))) (e (d [761,1447] (e (e l)))))))))) (d [1381] (s
  397425151 (s 415547287 (s 536866807 (e (d [7247] (s 2147483647 (s 3179401207 (d [9241] (e l)) (d [9241] l))
  (s 3179401207 (e l) (e l))))) (e (d [7247] (s 2147483647 (s 3179401207 l l) (s 3179401207 l l))))) (s
  536866807 (s 872413567 (e (b 2147483647 [659,7247] (s 3179401207 (d [9241] l) (d [9241] l)) (s 3179401207 l
  l))) (e (b 2147483647 [659,7247] (s 3179401207 l l) (s 3179401207 l l)))) (s 872413567 (e (b 2147483647
  [659,7247] (s 3179401207 l l) l)) (e (b 2147483647 [659,7247] (s 3179401207 l l) l))))) (s 415547287 (s
  536866807 (e (d [7247] (s 2147483647 (e l) (e l)))) (e (d [7247] (s 2147483647 l l)))) (s 536866807 (s
  872413567 (e (b 2147483647 [659,7247] l l)) (s 1291631743 (b 2147483647 [659,7247] l l) (b 2147483647
  [659,7247] l l))) (s 872413567 (e (b 2147483647 [659,7247] l l)) (s 1291631743 (b 2147483647 [659,7247] l l)
  (b 2147483647 [659,7247] l l)))))))))) (b 99356287 [1013] (s 103886821 (d [1381] (d [4919] (e (d [8941] (b
  2147483647 [7247] (s 4294148101 l l) (s 4294148101 l l)))))) (s 109051903 (d [1381] (e (e (d [547,8941] (b
  2147483647 [659,7247] (s 4294148101 l l) (s 4294148101 l l)))))) (d [1381] (s 415547287 (e (d [8941] l)) (e
  (s 872413567 (d [8941] l) (d [8941] l))))))) (s 103886821 (d [1381] (b 397425151 [4919] (e (d [8941] l)) (e
  (d [8941] l)))) (s 109051903 (d [1381] (s 397425151 (e (d [547,8941] l)) (e (d [547,8941] l)))) (d [1381] (s
  397425151 (s 415547287 (e l) (e l)) (s 415547287 (e l) (e l))))))))))))))) (s 4194271 (e (d [557] (s
  16777183 u (s 27257983 u (s 33548287 (s 33554167 u (d [3109] (b 99356287 [1013] u (s 109051903 u (e (s
  255721471 (s 397425151 (s 436204183 u (s 511442941 u (s 872413567 u (d [1483] (s 2147483647 u (s 3179401207
  u (b 3489654271 [4261] u (e (s 12717604831 (d [4519] (s 26595032983 (e (d [20897] l)) (e (d [20897,170827]
  l)))) (d [4519] (s 26595032983 (e l) (d [1223] l)))))))))))) (s 436204183 (s 511442941 u (e (d [1483] (s
  2147483647 (s 3489633463 u (d [1447,9241] (e (e (e (d [20897] (e (d [677] l)))))))) (s 3489633463 (d [1447]
  (e (e (e l)))) (d [1447] (e (e l)))))))) (s 511442941 (s 872413567 u (b 1291631743 [1483] (s 2147483647 u (e
  (e (e (e (d [20897,23039] (s 137437872127 (d [677] l) (d [677] l)))))))) (s 2147483647 (b 3489654271 [4261]
  (d [1447,9241] (d [50647] (e (d [33479] (d [23039] (s 111668936671 (s 137437872127 (d [677] l) (d [677] l))
  (s 137437872127 (d [677] l) (d [677] l)))))))) (d [1447,9241] (e (d [4519] (e l))))) (b 3489654271 [4261] (d
  [1447] (d [50647] (e l))) (d [1447] (e (d [4519] l))))))) (s 872413567 (d [1483] (s 2147483647 (e (d
  [1447,9241] (e l))) (e (d [1447] l)))) (b 1291631743 [1483] (s 2147483647 (e (d [9241] (e l))) (e (e l))) (s
  2147483647 (b 3489654271 [4261] (d [1447,9241] l) (d [1447,9241] l)) (b 3489654271 [4261] (d [1447] l) (d
  [1447] l)))))))) (s 397425151 (s 436204183 (e (d [1483,7417] (s 2147483647 (s 3179401207 (s 3489633463 (s
  4091543551 (d [9241] (e (e l))) (d [9241] (e (s 16366174207 (e l) (e l))))) (s 4091543551 (d [9241] (e l))
  (d [9241] (e l)))) (s 3489633463 (s 4091543551 (d [9241] (s 12717604831 (e l) (e l))) (d [9241] (s
  12717604831 l l))) (s 4091543551 (d [9241] (s 12717604831 l l)) (d [9241] (s 12717604831 l l))))) (s
  3179401207 (s 3489633463 (s 4091543551 (e (e l)) (e (e l))) (s 4091543551 (e (e l)) (e l))) (s 3489633463 (s
  4091543551 (e (s 12717604831 l l)) (e l)) (s 4091543551 (e l) (e l))))))) (e (s 872413567 (d [1483,7417] (s
  2147483647 (s 3179401207 (s 4091543551 (d [9241] l) (d [9241] l)) (s 4091543551 (d [9241] l) (d [9241] l)))
  (s 3179401207 (s 4091543551 (e l) (e l)) (s 4091543551 l l)))) (d [1483,7417] (s 2147483647 (s 3179401207 (b
  3489654271 [4261] (s 4091543551 l l) (s 4091543551 (d [9241] l) (d [9241] l))) (b 3489654271 [4261] (s
  4091543551 l l) (s 4091543551 (d [9241] l) (d [9241] l)))) (s 3179401207 (b 3489654271 [4261] l l) (b
  3489654271 [4261] l l))))))) (s 436204183 (e (d [1483,7417] (s 2147483647 (s 3489633463 l l) (s 3489633463 l
  l)))) (e (s 872413567 (d [1483,7417] (s 2147483647 (s 4091543551 l l) (s 4091543551 l l))) (b 1291631743
  [1483,7417] (s 2147483647 (s 4091543551 l l) l) (s 2147483647 (b 3489654271 [4261] l l) l)))))))))))) (s
  33554167 (s 63918661 u (b 99356287 [1013,3109] u (s 109051903 u (d [1381] (s 255721471 (s 397425151 (s
  511442941 u (s 872413567 u (s 1073733343 u (d [7247] (s 2147483647 u (s 3179401207 u (s 3489654271 (e (b
  12717604831 [50647] u (e (d [33479] (e (s 111668936671 u (d [70627] (e (b 813926709247 [1879,18719] (d
  [577007] (s 1806088334431 u (d [13367,604529] (s 7146811947007 (d [11909] (d [51263] (d [559201] (d [73523]
  (s 115610822377471 (d [2351] (d [1709,6197] l)) (d [2351] (d [2659,6197] l))))))) (d [11909] (e (d
  [1777,559201] (b 114328053226501 [73523] l l)))))))) (d [577007] (s 1806088334431 (d [13367] (s
  7146811947007 (d [186481] l) (d [186481] l))) (d [13367,604529] (s 7146811947007 (d [11909,186481] l) (d
  [11909,186481] l)))))))))))))) (e (s 12717604831 (d [4519] (s 26595032983 (e (d [20897] l)) (e (d
  [20897,170827] l)))) (d [4519] (s 26595032983 (e l) (d [1223] l)))))))))))) (s 511442941 (s 872413567 u (s
  1073733343 u (s 1291631743 (b 2147483647 [7247] u (e (e (e (e (d [20897,23039] (d [70627] (e l)))))))) (b
  2147483647 [7247] (s 3489654271 (d [1447,9241] (d [50647] (e (d [33479] (d [14639,23039] (s 111668936671 (d
  [70627] l) (d [70627] l))))))) (d [1447,9241] (e (d [4519] (e l))))) (s 3489654271 (d [1447] (d [50647] (e
  l))) (d [1447] (e (d [4519] l)))))))) (s 872413567 (s 1073733343 (d [7247] (s 2147483647 (e (d [1447,9241]
  (e (s 27917234143 (e (d [14639] l)) (e l))))) (e (d [1447] (e l))))) (d [7247] (s 2147483647 (e (d
  [1447,9241] (e l))) (e (d [1447] l))))) (s 1073733343 (s 1291631743 (b 2147483647 [7247] (e (d [9241] (e (e
  l)))) (e (e (e l)))) (b 2147483647 [7247] (s 3489654271 (d [1447,9241] (d [50647] l)) (d [1447,9241] (e l)))
  (s 3489654271 (d [1447] (d [50647] l)) (d [1447] (e l))))) (s 1291631743 (b 2147483647 [7247] (e (d [9241]
  (e l))) (e (e l))) (b 2147483647 [7247] (s 3489654271 (d [1447,9241] l) (d [1447,9241] l)) (s 3489654271 (d
  [1447] l) (d [1447] l)))))))) (s 397425151 (e (s 872413567 (s 1022698591 (s 1073733343 (e (s 2147483647 (s
  3179401207 (d [9241] (e (e (s 27917234143 (e l) (e l))))) (d [9241] (e (s 12717604831 (e l) (e l))))) (s
  3179401207 (e (e l)) (e (e l))))) (e (s 2147483647 (s 3179401207 (d [9241] (e l)) (d [9241] (e l))) (s
  3179401207 (e l) (e l))))) (b 1073733343 [7417] (d [7247] (s 2147483647 (s 3179401207 (s 4091543551 (d
  [9241] (e l)) (d [9241] (e l))) (s 4091543551 (d [9241] (s 12717604831 l l)) (d [9241] (s 12717604831 l
  l)))) (s 3179401207 (s 4091543551 (e l) (e l)) (s 4091543551 (e l) (e l))))) (d [7247] (s 2147483647 (s
  3179401207 (s 4091543551 (d [9241] l) (d [9241] l)) (s 4091543551 (d [9241] l) (d [9241] l))) (s 3179401207
  (s 4091543551 (e l) (e l)) (s 4091543551 l l)))))) (s 1022698591 (s 1073733343 (e (s 2147483647 (s
  3179401207 (s 3489654271 (d [9241] (d [50647] l)) (d [9241] (e l))) (s 3489654271 (d [9241] (b 12717604831
  [50647] l l)) (d [9241] (s 12717604831 l l)))) (s 3179401207 (s 3489654271 (e l) (e l)) (s 3489654271 (e l)
  (e l))))) (e (s 2147483647 (s 3179401207 (s 3489654271 (d [9241] l) (d [9241] l)) (s 3489654271 (d [9241] l)
  (d [9241] l))) (s 3179401207 (s 3489654271 l (e l)) (s 3489654271 l (e l)))))) (b 1073733343 [7417] (d
  [7247] (s 2147483647 (s 3179401207 (s 3323770423 (d [9241] l) (s 3489654271 (s 4091543551 (d [9241,50647] l)
  (d [9241,50647] l)) (s 4091543551 (d [9241] l) (d [9241] l)))) (s 3323770423 (d [9241] l) (s 3489654271 (s
  4091543551 (d [9241,50647] l) (d [9241,50647] l)) (s 4091543551 (d [9241] l) (d [9241] l))))) (s 3179401207
  (s 3323770423 l (s 3489654271 (s 4091543551 l l) (s 4091543551 (e l) (e l)))) (s 3323770423 l (s 3489654271
  (s 4091543551 l l) (s 4091543551 (e l) (e l))))))) (d [7247] (s 2147483647 (s 3179401207 (s 3323770423 l (s
  3489654271 (s 4091543551 l l) (s 4091543551 (d [9241] l) (d [9241] l)))) (s 3323770423 l (s 3489654271 (s
  4091543551 l l) (s 4091543551 (d [9241] l) (d [9241] l))))) (s 3179401207 (s 3323770423 l (s 3489654271 l
  l)) (s 3323770423 l (s 3489654271 l l))))))))) (e (s 872413567 (s 1022698591 (s 1073733343 (e (s 2147483647
  (e l) (e l))) (e (s 2147483647 (e l) (e l)))) (b 1073733343 [7417] (d [7247] (s 2147483647 (s 4091543551 l
  l) (s 4091543551 l l))) (d [7247] (s 2147483647 (s 4091543551 l l) (s 4091543551 l l))))) (s 1022698591 (s
  1073733343 (s 1291631743 (s 2147483647 (e l) (e l)) (s 2147483647 (s 3489654271 l l) (s 3489654271 l l))) (s
  1291631743 (s 2147483647 (e l) l) (s 2147483647 (s 3489654271 l l) l))) (b 1073733343 [7417] (s 1291631743
  (b 2147483647 [7247] (s 4091543551 l l) (s 4091543551 l l)) (b 2147483647 [7247] (s 3323770423 l l) (s
  3323770423 l l))) (s 1291631743 (b 2147483647 [7247] (s 4091543551 l l) l) (b 2147483647 [7247] (s
  3323770423 l l) l)))))))))))) (s 63918661 (b 99356287 [1013] (s 109051903 (e (e (e (d [547] (s 2147483647 (e
  (d [9241] (e l))) (e (e l))))))) (e (s 436204183 (e (e l)) (e (s 872413567 (e l) (e l)))))) (s 109051903 (e
  (s 397425151 (e (d [547] (s 2147483647 l l))) (e (d [547] l)))) (e (s 397425151 (s 436204183 (e l) (e l)) (s
  436204183 (e l) (e l)))))) (b 99356287 [1013,3109] (s 109051903 (d [1381] (s 255721471 (e (s 511442941 (d
  [547] (e l)) (d [547] (e l)))) (e (b 1022698591 [547] l l)))) (d [1381] (s 255721471 (s 436204183 (s
  511442941 (e l) (e l)) (s 511442941 (s 872413567 l l) (s 872413567 l l))) (s 436204183 (e l) (e l))))) (s
  109051903 (d [1381] (s 255721471 (s 397425151 (s 511442941 (d [547] l) (d [547] l)) (s 511442941 (d [547] l)
  (d [547] l))) (s 397425151 (e l) (e l)))) (d [1381] (s 255721471 (s 397425151 (s 436204183 l (s 511442941 l
  l)) (s 436204183 l (s 511442941 l l))) (s 397425151 (s 436204183 l l) (s 436204183 l l))))))))))))) (e (s
  13631383 (s 16777183 (s 33548287 (d [3109] (s 99356287 (e l) (e l))) (s 63918661 (s 99356287 l l) (b
  99356287 [3109] l l))) (s 33548287 (d [3109] (s 99356287 l l)) (s 63918661 l l))) (b 16777183 [557] (s
  27257983 (e (b 67108351 [3109] (s 99356287 l l) (s 99356287 l l))) (s 33548287 (d [3109] (s 67108351 (b
  99356287 [1013] l l) (b 99356287 [1013] l l))) (s 63918661 l (b 67108351 [3109] l l)))) (s 27257983 (e l) (s
  33548287 (d [3109] l) (s 63918661 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_29 : chk tree_29 (Frame.mk [3445471,776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1048573,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [3445471,776221,524287,131071,16381,1951,13] 4513227454787991313603733043198637893592480993013236791648103295625461760 2257646178799687758885226407204159679069829278316394015963038975310856285 0 3445471) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_30 : T :=
  (s 3995647 (s 4194271 (d [2647] (d [557] (s 16777183 (s 27257983 u (s 33548287 u (s 33554167 u (e (b
  99356287 [1013] (s 103886821 u (s 109051903 u (d [1123,1381] (s 220510207 (s 415547287 u (s 436204183 u (d
  [631] (e (s 1744827031 (b 2147483647 [659,7247] (e (d [9241] (e l))) (e (e l))) (b 2147483647 [659,7247] (s
  2583263461 (d [9241] (d [55021] l)) (d [9241] (d [76963] l))) (s 2583263461 (e (d [55021] l)) (e (d [76963]
  l))))))))) (s 415547287 (e (e (b 2147483647 [7247] (e l) (e l)))) (s 436204183 (e (e (b 2147483647
  [659,7247] (s 3489633463 l l) (s 3489633463 l l)))) (e (e (s 1744827031 (b 2147483647 [659,7247] l l) (b
  2147483647 [659,7247] (s 2583263461 l l) l)))))))))) (s 103886821 (d [1381] (b 220510207 [4919] (s 397425151
  (d [631] (e (b 2147483647 [7247] u (s 3179401207 u (e (e (s 12717604831 (s 13297513087 (e (s 26595026173 (d
  [33773] (e (s 137437872127 (e (d [853,18719] (e (d [977] (d [13367] (e (e (d [473867,559201] l)))))))) (e (d
  [853,18719] (e (d [977,443867] l))))))) (d [33773] (e (s 137437872127 (e (d [853,18719] l)) (e l)))))) (e (d
  [33773] (e l)))) (s 13297513087 (e (s 26595026173 (d [33773] (e (s 137437872127 (e l) (e l)))) (d [33773] (e
  l)))) (e (d [33773] (e l))))))))))) (d [631] (e (b 2147483647 [7247] (e (d [1447,9241] l)) (e (d [1447]
  l)))))) (s 397425151 (e (e (b 2147483647 [7247] (s 3179401207 l l) (s 3179401207 l l)))) (e (e (b 2147483647
  [7247] l l)))))) (s 109051903 (d [1381] (s 220510207 (s 397425151 (d [631] (d [547] (b 2147483647 [659,7247]
  (s 3179401207 u (d [9241] (e (s 12717604831 (e (d [33773] (e (s 130905387013 l (s 137437872127 (e l) (e
  l)))))) (e (d [33773] (e l))))))) (s 3179401207 (e (e (e (d [33773] l)))) (e (e (s 12717604831 (e l) (e
  l)))))))) (d [631] (d [547] (b 2147483647 [659,7247] (e (d [1447,9241] l)) (e (d [1447] l)))))) (s 397425151
  (e (d [547] (b 2147483647 [659,7247] (s 3179401207 (d [9241] l) (d [9241] l)) (s 3179401207 l l)))) (e (d
  [547] (b 2147483647 [659,7247] l l)))))) (d [1123,1381] (s 220510207 (s 397425151 (s 415547287 (d [631] (e
  (b 2147483647 [7247] l l))) (s 436204183 (d [631] (e (b 2147483647 [659,7247] l l))) (d [631] (e (s
  1744827031 l (b 2147483647 [659,7247] l l)))))) (s 415547287 (d [631] (e l)) (s 436204183 (d [631] (e l)) (d
  [631] (s 1291631743 l (s 1744827031 l l)))))) (s 397425151 (s 415547287 (e (e l)) (s 436204183 (e (e l)) (e
  (e l)))) (s 415547287 (e (e l)) (s 436204183 (e (e l)) (e (s 1291631743 l l)))))))))))))) (s 27257983 (s
  33554167 (e (s 99356287 u (e (b 220510207 [2503] (s 397425151 (d [631] (s 1073733343 (d [659] (s 2147483647
  (s 3179401207 (d [9241] (e l)) (d [9241] (e l))) (s 3179401207 (e (e l)) (e l)))) (d [659] (s 2147483647 (s
  3179401207 (d [9241] (e l)) (d [9241] l)) (s 3179401207 (e l) (e l)))))) (d [631] (s 1073733343 (d [659] (s
  2147483647 (e l) (e l))) (d [659] (s 2147483647 (e l) (e l)))))) (s 397425151 (e (s 1073733343 (d [659] (s
  2147483647 l l)) (d [659] l))) (e (s 1073733343 (d [659] l) (d [659] l)))))))) (e (s 99356287 (e (b
  220510207 [2503] (e (d [631] l)) (e l))) (e (b 220510207 [2503] (s 397425151 l l) (s 397425151 l l)))))) (s
  33548287 (s 33554167 (e (b 99356287 [1013] (s 103886821 u (s 109051903 u (d [1123] (s 220510207 (s 415547287
  u (d [631] (s 872413567 (b 1073733343 [1483] (d [659] (s 2147483647 u (e (e (e (s 27917234143 (e (e l)) (e
  (e l)))))))) (d [659] (s 2147483647 (e (d [9241] (e (s 27917234143 l l)))) (e (e (e l)))))) (b 1073733343
  [1483] (d [659] (s 2147483647 (s 2583263461 (d [9241] (d [55021] (e (e l)))) (b 3489654271 [4261] (d [9241]
  (d [50647] (e l))) (d [9241,76963] (e (d [4519] l))))) (s 2583263461 (e (d [55021] (e l))) (b 3489654271
  [4261] (e (d [50647] l)) (d [76963] (e l)))))) (d [659] (s 2147483647 (s 2583263461 (d [9241] (d [55021] l))
  (b 3489654271 [4261] (d [9241] (d [50647] l)) (d [9241,76963] (e l)))) (s 2583263461 (e (d [55021] l)) (b
  3489654271 [4261] (e l) (d [76963] l))))))))) (s 415547287 (e (b 1073733343 [1483] (e (s 2147483647 (e (d
  [9241] l)) (e l))) (e (s 2147483647 (e l) (e l))))) (e (s 872413567 (b 1073733343 [1483] (d [659] (s
  2147483647 (e l) (e l))) (d [659] (s 2147483647 (e l) l))) (b 1073733343 [1483] (d [659] (s 2147483647 (s
  2583263461 l (b 3489654271 [4261] l l)) (s 2583263461 l l))) (d [659] (s 2147483647 (s 2583263461 l l)
  l)))))))))) (s 103886821 (e (b 220510207 [4919] (s 397425151 (d [631] (b 1073733343 [1483] u (e (s
  2147483647 u (s 3179401207 u (e (e (s 12717604831 (s 13297513087 (e (s 26595026173 (e (d [20897] (e (d
  [677,853] (e (e (d [977,13367] (e l)))))))) (e (d [20897] (e (d [677,853] l)))))) (e (e (d [20897] l)))) (s
  13297513087 (e (s 26595026173 (e (d [20897] (e l))) (e (d [20897] l)))) (e (e (d [20897] l)))))))))))) (d
  [631] (b 1073733343 [1483] (e (s 2147483647 (e (d [1447,9241] (s 13297513087 l l))) (e (d [1447] l)))) (e (s
  2147483647 (e (d [1447,9241] l)) (e (d [1447] l))))))) (s 397425151 (e (b 1073733343 [1483] (e (s 2147483647
  (s 3179401207 (d [9241] l) (d [9241] l)) (s 3179401207 l l))) (e (s 2147483647 (s 3179401207 l l) (s
  3179401207 l l))))) (e (b 1073733343 [1483] (e (s 2147483647 (e l) l)) (e (s 2147483647 l l))))))) (s
  109051903 (e (s 220510207 (s 397425151 (d [631] (b 1073733343 [547,1483] u (d [659] (s 2147483647 (s
  3179401207 u (d [9241] (e (s 12717604831 (e (e (d [20897] (e l)))) (e (e (d [20897] l))))))) (s 3179401207
  (e (e (e (e l)))) (e (e (s 12717604831 (e l) (e l))))))))) (d [631] (b 1073733343 [547,1483] (d [659] (s
  2147483647 (e (d [1447,9241] (e l))) (e (d [1447] l)))) (d [659] (s 2147483647 (e (d [1447,9241] l)) (e (d
  [1447] l))))))) (s 397425151 (e (b 1073733343 [547,1483] (d [659] (s 2147483647 (s 3179401207 (d [9241] l)
  (d [9241] l)) (s 3179401207 (e l) (e l)))) (d [659] (s 2147483647 (s 3179401207 (d [9241] l) (d [9241] l))
  (s 3179401207 l l))))) (e (b 1073733343 [547,1483] (d [659] (s 2147483647 (e l) l)) (d [659] (s 2147483647 l
  l))))))) (d [1123] (s 220510207 (s 397425151 (s 415547287 (d [631] (b 1073733343 [1483] (e (s 2147483647 (s
  3179401207 l l) l)) (e (s 2147483647 l l)))) (d [631] (s 872413567 (b 1073733343 [1483] (d [659] l) (d [659]
  l)) (b 1073733343 [1483] (d [659] l) (d [659] l))))) (s 415547287 (d [631] (b 1073733343 [1483] (e l) (e
  l))) (d [631] (s 872413567 (b 1073733343 [1483] (d [659] l) (d [659] l)) (b 1073733343 [1483] (s 1291631743
  l (b 2147483647 [659] l l)) (s 1291631743 l (b 2147483647 [659] l l))))))) (s 397425151 (s 415547287 (e (b
  1073733343 [1483] (e l) (e l))) (e (s 872413567 (b 1073733343 [1483] l l) (b 1073733343 [1483] (d [659] l)
  (d [659] l))))) (s 415547287 (e (b 1073733343 [1483] l l)) (e (s 872413567 l (b 1073733343 [1483] l
  l))))))))))) (e (b 99356287 [1013] (s 103886821 (e (b 220510207 [4919] (e (d [631] l)) (e (e l)))) (s
  109051903 (e (s 220510207 (e (d [547,631] l)) (e (d [547] l)))) (d [1123] (s 220510207 (s 415547287 l (s
  436204183 l (d [631] l))) (s 415547287 l l))))) (s 103886821 (e (b 220510207 [4919] (s 397425151 l l) (s
  397425151 l l))) (s 109051903 (e (s 220510207 (s 397425151 (d [631] l) (d [631] l)) (s 397425151 l l))) (d
  [1123] (s 220510207 (s 397425151 l l) (s 397425151 l l)))))))) (s 33554167 (e (b 99356287 [1013] (s
  103886821 (d [1381] (b 220510207 [4919] (e (d [631] l)) (e (e l)))) (s 109051903 (d [1381] (s 220510207 (e
  (d [547,631] l)) (e (d [547] l)))) (d [1123,1381] (s 220510207 (s 415547287 l (d [631] l)) (s 415547287 l
  l))))) (s 103886821 (d [1381] (b 220510207 [4919] (s 397425151 l l) (s 397425151 l l))) (s 109051903 (d
  [1381] (s 220510207 (s 397425151 (d [631] l) (d [631] l)) (s 397425151 l l))) (d [1123,1381] (s 220510207 (s
  397425151 l l) (s 397425151 l l))))))) (e (b 99356287 [1013] (s 103886821 (d [1381] (b 220510207 [4919] l
  l)) (s 109051903 (d [1381] (s 220510207 (e l) (e l))) (d [1123,1381] l))) (s 103886821 (d [1381] l) (s
  109051903 (d [1381] l) (d [1123,1381] l))))))))))) (d [2647] (s 13631383 (s 16777183 (s 33548287 (e (s
  99356287 l l)) (e l)) (s 33548287 (e l) (e l))) (b 16777183 [557] (s 27257983 (e (s 67108351 l l)) (s
  33548287 (e l) (e l))) (s 27257983 (e l) (s 33548287 (e l) (e l))))))) (s 4194271 (e (d [557] (s 16777183 (s
  27257983 (s 33554167 (d [3109] l) (d [3109] l)) (s 33548287 (s 33554167 (d [3109] (b 99356287 [1013] l l))
  (d [3109] l)) (s 33554167 (s 63918661 l l) (s 63918661 l l)))) (s 27257983 (s 33554167 (d [3109] l) (d
  [3109] l)) (s 33548287 (s 33554167 (d [3109] l) (d [3109] l)) (s 33554167 (s 63918661 l l) (s 63918661 l
  l))))))) (e (s 13631383 (s 16777183 (s 33548287 l l) (s 33548287 l l)) (b 16777183 [557] (s 27257983 l l) (s
  27257983 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_30 : chk tree_30 (Frame.mk [776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3445471,1048573,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,131071,107671,16381,1951,13] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 0 3445471) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_31 : T :=
  (b 1048573 [967] (d [509] (s 3104887 (s 3445471 (s 3995647 (s 4194271 u (s 6209773 u (d [2647] (s 13631383 u
  (s 27257983 (e (s 67108351 u (e (d [2503] (e (e (d [659,8941] (s 2147477503 (s 2147483647 u (e (e (e (e (s
  55824349183 (s 68718952447 (e (e (d [643,1511] l))) (e (e (d [643,1511] l)))) (s 68718952447 (e (e (d
  [643,1511] l))) (e (e l))))))))) (s 2147483647 (e (d [9241] (e (e (s 55824349183 (s 68718952447 (e (e (d
  [643] (e l)))) (e (e (d [643] l)))) (s 68718952447 (e (e (d [643] l))) (e (e l)))))))) (e (e (e (e
  l))))))))))))) (s 33548287 (e (s 67108351 u (s 103886821 u (s 109051903 u (e (s 415547287 (e (d [1483,8941]
  (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (e l) (e l))))) (s 436206367 (e (d [1483,8941] (b
  2147483647 [659] (e l) (e l)))) (e (d [1483,8941] (b 2147477503 [659] (s 2147483647 (b 3489634303 [4261] l
  l) l) (s 2147483647 (b 3489634303 [4261] l l) l))))))))))) (e (s 67108351 (s 103886821 (d [1381] (d [4919]
  (s 536866807 (e (d [7247] l)) (e (d [7247] l))))) (s 109051903 (d [1381] (e (s 536866807 (d [547] (d
  [659,7247] l)) (d [547] (d [659,7247] l))))) (d [1381] (s 415547287 (s 536866807 (e l) (e l)) (s 436206367
  (s 536866807 (e l) (e l)) (s 536866807 (e l) (e l))))))) (s 103886821 (d [1381] (d [4919] (e l))) (s
  109051903 (d [1381] (e (e l))) (d [1381] (s 415547287 l l)))))))))))) (s 4194271 (s 6209773 u (e (e (s
  27257983 (s 33554167 u (d [3109] (e (b 255721471 [2503] (e (s 511442941 (e (e (s 2147477503 (s 2147483647 (e
  l) l) (s 2147483647 (e l) l)))) (e (e l)))) (e (e (d [7417] l))))))) (s 33548287 (s 33554167 u (d [3109] (s
  109051903 (e (s 255721471 (e (s 511442941 (d [547] (d [1483] (s 2147477503 (s 2147483647 (e (d [9241] l)) (e
  l)) (s 2147483647 (e l) (e l))))) (d [547] (d [1483] (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647
  (e l) (e l))))))) (e (d [547] (d [1483,7417] l))))) (e (s 255721471 (s 436204183 (s 511442941 (e (d [1483]
  l)) (e (d [1483] l))) (s 436206367 (s 511442941 (e (d [1483] l)) (e (d [1483] l))) (s 511442941 (e (d [1483]
  l)) (e (d [1483] l))))) (s 436204183 (e l) (s 436206367 (e l) (e l)))))))) (s 33554167 (s 63918661 (s
  109051903 u (e (s 436206367 (e (s 1073733343 (e (s 2147483647 u (e (e (e (s 32726354431 l l)))))) (e (s
  2147483647 (e (d [9241] (e l))) (e (e l)))))) (e (s 1073733343 (e (s 2147477503 (s 2147483647 (e (d
  [9241,32479] l)) (e (d [32479] l))) (s 2147483647 (e (d [1367,9241,32479] l)) (e (d [1367,32479] l))))) (e
  (s 2147477503 (s 2147483647 (e (d [9241,32479] l)) (e l)) (s 2147483647 (e (d [1367,9241,32479] l)) (e
  l))))))))) (b 109051903 [3109] (d [1381] (s 255721471 (e (s 511442941 (d [547] (s 1073733343 (d [7247] (s
  2147477503 (s 2147483647 (e (d [9241] l)) (e (e l))) (s 2147483647 (e (d [9241] l)) (e l)))) (d [7247] (s
  2147477503 (s 2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (e l) (e l)))))) (d [547] (s 1073733343 (d
  [7247] (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (e l) (e l)))) (d [7247] (s 2147477503 (s
  2147483647 (e l) (e l)) (s 2147483647 (e l) (e l)))))))) (e (b 1022698591 [547] (s 1073733343 (e l) (e l))
  (b 1073733343 [7417] (d [7247] l) (d [7247] l)))))) (d [1381] (s 255721471 (s 436206367 (s 511442941 (e (s
  1073733343 (d [7247] l) (d [7247] l))) (e (s 1073733343 l l))) (s 511442941 (e (s 1073733343 (d [7247] l) (d
  [7247] l))) (e (s 1073733343 l l)))) (s 436206367 (e l) (e l)))))) (s 63918661 (s 109051903 (e (e (e l))) (e
  (s 436204183 l l))) (b 109051903 [3109] (d [1381] (s 255721471 (e l) (e l))) (d [1381] (s 255721471 (s
  436204183 l l) (s 436204183 l l))))))))))) (s 6209773 (e (s 13631383 (e (s 33548287 (d [3109] (e (s
  255721471 (e (s 511442941 (e l) (e l))) (e (e l))))) (s 63918661 (e (e (e l))) (d [3109] (d [1381] l))))) (s
  27257983 (e (b 67108351 [3109] (e (b 255721471 [2503] l l)) (e (b 255721471 [2503] l l)))) (s 33548287 (d
  [3109] (s 67108351 (s 109051903 (e l) (e l)) (s 109051903 (e l) (e l)))) (s 63918661 (s 67108351 (s
  109051903 (e l) (e l)) (s 109051903 l l)) (b 67108351 [3109] (s 109051903 (d [1381] l) (d [1381] l)) (s
  109051903 (d [1381] l) (d [1381] l)))))))) (e (s 13631383 (e (s 33548287 (d [3109] l) (s 63918661 l l))) (s
  27257983 (e l) (s 33548287 (d [3109] l) (s 63918661 l l)))))))) (s 3995647 (s 4194271 (s 6209773 u (d [2647]
  (e (s 27257983 (s 33554167 (e (e (b 220510207 [2503] (e (d [631] l)) (e (e l))))) (e (e (b 220510207 [2503]
  (e l) (e l))))) (s 33548287 (s 33554167 (e (s 103886821 (e (b 220510207 [4919] (e (d [631] (b 1073733343
  [1483] l l))) (e (e l)))) (s 109051903 (e (s 220510207 (e (d [547,631] (b 1073733343 [1483] l l))) (e (d
  [547] l)))) (d [1123] (s 220510207 (s 415547287 (d [631] l) (s 436206367 (d [631] l) (d [631] l))) (s
  415547287 (e l) (s 436206367 l (e l)))))))) (e (s 103886821 (e (b 220510207 [4919] (e l) (e l))) (s
  109051903 (e (s 220510207 (e l) (e l))) (d [1123] (s 220510207 (s 415547287 l l) (s 415547287 l l))))))) (s
  33554167 (e (s 103886821 (d [1381] (b 220510207 [4919] (e l) (e l))) (s 109051903 (d [1381] (s 220510207 (e
  l) (e l))) (d [1123,1381] (s 220510207 (s 415547287 l l) (s 415547287 l l)))))) (e (s 103886821 (d [1381] l)
  (s 109051903 (d [1381] l) (d [1123,1381] l)))))))))) (s 6209773 (d [2647] (s 13631383 (e (s 33548287 (e (e
  (s 220510207 l l))) (e (e l)))) (s 27257983 (e (s 67108351 (e l) (e l))) (s 33548287 (e (s 67108351 (s
  103886821 l (s 109051903 (e l) (d [1123] l))) (s 103886821 l (s 109051903 l l)))) (e (s 67108351 (s
  103886821 l l) (s 103886821 l l))))))) (d [2647] (s 13631383 (e (s 33548287 (e l) (e l))) (s 27257983 (e l)
  (s 33548287 (e l) (e l))))))) (s 4194271 (s 6209773 (e (e (s 27257983 (s 33554167 (d [3109] (e l)) (d [3109]
  (e l))) (s 33548287 (s 33554167 (d [3109] (s 109051903 (e l) (d [1123] l))) (d [3109] (s 109051903 l l))) (s
  33554167 (s 63918661 (s 109051903 l l) (b 109051903 [3109] l l)) (s 63918661 (s 109051903 l l) (b 109051903
  [3109] l l))))))) (e (e (s 27257983 (s 33554167 (d [3109] l) (d [3109] l)) (s 33548287 (s 33554167 (d [3109]
  l) (d [3109] l)) (s 33554167 (s 63918661 l l) (s 63918661 l l))))))) (s 6209773 (e (s 13631383 (e (s
  33548287 (d [3109] l) (s 63918661 l l))) (s 27257983 (e l) (s 33548287 (d [3109] l) (s 63918661 l l))))) (e
  (s 13631383 (e l) (s 27257983 l l))))))) (s 3445471 (s 3995647 (s 4194271 (d [2647] (d [907] (s 27257983 (s
  33554167 (e (e (s 198712831 (d [2503] l) (d [2503] l)))) (e (e (s 198712831 l l)))) (s 33548287 (s 33554167
  (e (s 103886821 (s 198712831 (d [4919] l) (d [4919] l)) (s 109051903 (s 198712831 (e l) (e l)) (s 198712831
  (e l) (e l))))) (e (s 103886821 (s 198712831 l l) (s 109051903 (s 198712831 l l) (s 198712831 l l))))) (s
  33554167 (e (s 103886821 (b 198712831 [1381] l l) (s 109051903 (b 198712831 [1381] l l) (b 198712831 [1381]
  l l)))) (e (s 103886821 l (s 109051903 (b 198712831 [1381] l l) (b 198712831 [1381] l l))))))))) (d [2647]
  (b 13631383 [907] (e (s 33548287 (e l) (e l))) (s 27257983 (e l) (s 33548287 (e l) (e l)))))) (s 4194271 (e
  (d [907] (s 27257983 (s 33554167 (d [3109] l) (d [3109] l)) (s 33548287 (s 33554167 (d [3109] l) (d [3109]
  l)) (s 33554167 (s 63918661 l l) (s 63918661 l l)))))) (e (b 13631383 [907] (e l) (s 27257983 l l))))) (s
  3995647 (s 4194271 (d [2647] (d [907] (s 27257983 (s 33554167 l l) (s 33548287 (s 33554167 (e l) (e l)) (s
  33554167 (e l) (e l)))))) (d [2647] (b 13631383 [907] (e l) (s 27257983 l l)))) (s 4194271 (e (d [907] (s
  27257983 l l))) (e (b 13631383 [907] l (s 27257983 l l)))))))) (d [509] (s 3104887 (s 3445471 (s 3995647 (s
  4194271 (s 6209773 (d [2647] (b 16777183 [557] (s 27257983 l l) (s 27257983 l l))) (d [2647] (b 16777183
  [557] (s 27257983 l l) (s 27257983 l l)))) (s 6209773 (d [2647] (s 13631383 (s 16777183 l l) (b 16777183
  [557] (s 27257983 l l) (s 27257983 l l)))) (d [2647] (s 13631383 l (b 16777183 [557] l l))))) (s 4194271 (s
  6209773 (e (b 16777183 [557] l l)) (e (b 16777183 [557] l l))) (s 6209773 (e (s 13631383 l l)) (e l)))) (s
  3995647 (s 4194271 (s 6209773 (d [2647] (b 16777183 [557] l l)) (d [2647] (b 16777183 [557] l l))) (s
  6209773 (d [2647] (s 13631383 l l)) (d [2647] l))) (s 4194271 (s 6209773 (e l) (e l)) (s 6209773 (e l) (e
  l))))) (s 3445471 (s 3995647 (s 4194271 (d [2647] (d [557,907] l)) (d [2647] (b 13631383 [907] l l))) (s
  4194271 (e (d [557,907] l)) (e (b 13631383 [907] l l)))) (s 3995647 (s 4194271 (d [2647] (d [557,907] l)) (d
  [2647] (b 13631383 [907] l l))) (s 4194271 (e (d [557,907] l)) (e l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_31 : chk tree_31 (Frame.mk [524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [776221,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,388111,131071,107671,16381,1951,13] 1687534067116694029396326963687740617381417668026399604080640 844154408425877264025692450660232359202679241643714941959135 0 776221) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_32 : T :=
  (s 776221 (d [967] (d [509] (s 3445471 (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271 (e l) (e
  l))) (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271 (e l) (e l)))))) (d [967] (d [509] (s
  3104887 (s 3445471 l l) (s 3445471 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_32 : chk tree_32 (Frame.mk [388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524287,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,107671,16381,1951,13] 3218715795739543970863965918899041399729571662953185280 1610099827815447005219836560243210987880071872168707105 0 524287) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_33 : T :=
  (s 524287 (d [887,967] (s 1048573 (s 1261363 (e (s 3445471 (s 3995647 (s 4194271 (d [2647] l) (d [2647] l))
  (s 4194271 (e l) (e l))) (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271 (e l) (e l))))) (d
  [509,739] (s 2542591 (s 3445471 (s 3995647 (s 4194271 (d [587,2647] l) (d [587,2647] l)) (s 4194271 (b
  7928863 [587] l l) (b 7928863 [587] l l))) (s 3995647 (s 4194271 (d [587,2647] l) (d [587,2647] l)) (s
  4194271 (b 7928863 [587] l l) (b 7928863 [587] l l)))) (b 3445471 [1069] (s 3995647 (s 4194271 (d [2647] l)
  (d [2647] l)) (s 4194271 (s 7928863 l l) (s 7928863 l l))) (s 3995647 (s 4194271 (d [2647] l) (d [2647] l))
  (s 4194271 (s 7928863 l l) (s 7928863 l l))))))) (s 1261363 (e (s 3445471 l l)) (d [509,739] (s 2542591 (s
  3445471 l l) (b 3445471 [1069] (s 3995647 l l) (s 3995647 l l))))))) (d [887,967] (s 1261363 (e l) (d
  [509,739] l))))

set_option maxHeartbeats 40000000 in
private theorem ok_33 : chk tree_33 (Frame.mk [131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,16381,127,1951,191,13] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055 0 388111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_34 : T :=
  (s 249727 (s 388111 (s 524287 (s 776221 (s 1048573 (d [509] (s 3445471 (e l) (e l))) (d [509] (s 3445471 l
  l))) (s 1048573 (d [509] (s 3104887 l l)) (d [509] (s 3104887 l l)))) (s 776221 (e (d [509] l)) (e l))) (s
  524287 (d [887] (s 1048573 (s 1261363 (e l) (d [509] l)) (s 1261363 l (d [509] l)))) (d [887] (s 1261363 l
  l)))) (s 388111 (s 524287 (s 776221 (b 1048573 [967] (d [509] l) (d [509] l)) (b 1048573 [967] (d [509] l)
  (d [509] l))) (s 776221 (d [967] l) (d [967] l))) (s 524287 (d [887,967] (s 1048573 (s 1261363 l l) (s
  1261363 l l))) (d [887,967] l))))

set_option maxHeartbeats 40000000 in
private theorem ok_34 : chk tree_34 (Frame.mk [107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [131071,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,16381,127,1951,191,13] 63272593193880294401302847939086468534763520 31651204273936027954069438609041264111526705 0 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_35 : T :=
  (s 131071 (s 249727 (b 318007 [503] (s 524287 (e (s 1048573 (d [509] (s 2542591 l (s 4194271 l l))) (d [509]
  (s 2542591 l l)))) (e (d [509] l))) (s 349933 (s 388111 (s 524287 (s 776221 (s 1048573 (e (s 2799463 (s
  4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (e (s 2799463 (s 4194271 (e l) (e l)) (s 4194271 l l)))) (s
  1048573 (e (s 2799463 (s 3104887 (s 4194271 l l) (s 4194271 l l)) (s 3104887 (s 4194271 l l) (s 4194271 l
  l)))) (e (s 2799463 (s 3104887 l l) (s 3104887 l l))))) (s 776221 (e (s 2799463 l l)) (e (s 2799463 l l))))
  (s 524287 (e (s 1048573 (e (s 2799463 l l)) (e l))) (e (e l)))) (s 388111 (s 524287 (s 776221 (s 1048573 (b
  1722751 [509] (e l) (e l)) (b 1722751 [509] (e l) (e l))) (s 1048573 (b 1722751 [509] (s 3104887 l l) (s
  3104887 l l)) (b 1722751 [509] (s 3104887 l l) (s 3104887 l l)))) (s 776221 (e (b 1722751 [509] l (e l))) (e
  l))) (s 524287 (s 567943 (s 1048573 (e l) (e l)) (s 699007 (s 1048573 (d [509] (s 2542591 l l)) (d [509] l))
  (b 1048573 [887] (s 1261363 (s 1722751 l l) (b 1722751 [509] (s 2542591 l l) (s 2542591 l l))) (s 1261363 (s
  1722751 l l) (b 1722751 [509] l (s 2542591 l l)))))) (s 567943 (e (e l)) (s 699007 (e l) (b 1261363 [887] l
  (b 1722751 [509] l l)))))))) (b 318007 [503] (s 524287 (d [967] (s 1048573 (d [509,739] l) (d [509,739] l)))
  (d [967] (d [509,739] l))) (s 349933 (s 388111 (s 524287 (s 776221 (b 1048573 [967] (e l) (e l)) (b 1048573
  [967] (e l) (e l))) (s 776221 (d [967] l) (d [967] l))) (s 524287 (d [967] (s 1048573 (d [739] l) (d [739]
  l))) (d [967] l))) (s 388111 (s 524287 (s 776221 (b 1048573 [967] (b 1722751 [509] l (s 2181217 l l)) (b
  1722751 [509] l l)) (b 1048573 [967] (b 1722751 [509] l l) (b 1722751 [509] l l))) (s 776221 (d [967] l) (d
  [967] l))) (s 524287 (s 567943 (b 1048573 [967] (d [739] l) (d [739] l)) (s 699007 (b 1048573 [967] (d
  [509,739] l) (d [509,739] l)) (b 1048573 [887,967] (s 1261363 l (b 1722751 [509,739] l l)) (s 1261363 l (b
  1722751 [509,739] l l))))) (s 567943 (d [967] l) (s 699007 (d [967] l) (b 1261363 [887,967] l l)))))))) (s
  249727 (b 318007 [503] (s 524287 (e l) (e l)) (s 349933 (s 388111 (s 524287 (s 776221 (s 1048573 l l) (s
  1048573 l l)) l) (s 524287 (e l) (e l))) (s 388111 (s 524287 (s 776221 (s 1048573 l l) (s 1048573 l l)) (s
  776221 l l)) (s 524287 (s 567943 (s 1048573 l l) (s 699007 (s 1048573 l l) (b 1048573 [887] l l))) (s 567943
  l (s 699007 l (b 1261363 [887] l l))))))) (b 318007 [503] (s 524287 (d [967] l) (d [967] l)) (s 349933 (s
  388111 (s 524287 l l) (s 524287 (d [967] l) l)) (s 388111 (s 524287 (s 776221 l l) (s 776221 l l)) (s 524287
  (s 567943 l (s 699007 l (b 1048573 [887,967] l l))) (s 567943 l (s 699007 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_35 : chk tree_35 (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 107671) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_36 : T :=
  (e (s 39727 (s 40063 (e (s 131071 (s 249727 (s 262111 (e (s 524221 (s 524287 (s 699007 (s 1048573 l l) (s
  1048573 (e l) (e l))) (s 699007 l (e l))) (s 524287 (s 699007 (s 1048573 l l) (s 1048573 l l)) (s 699007 l
  (e l))))) (e (s 524287 (s 699007 l (s 1048447 l l)) (s 699007 l l)))) (s 262111 (e (s 524221 (s 524287 (s
  699007 l (b 1048573 [967] l l)) (s 699007 l l)) (s 524287 (s 699007 l (b 1048573 [967] l l)) (s 699007 l
  l)))) (e (s 524287 (s 699007 l l) (s 699007 l l))))) (s 249727 (s 262111 (e (s 524221 (s 524287 (s 699007 l
  l) l) (s 524287 (s 699007 l l) l))) (e (s 524287 l l))) (s 262111 (e (s 524221 (s 524287 l l) (s 524287 l
  l))) (e l))))) (e (s 107671 (s 131071 (s 249727 (s 262111 (e l) (e l)) (s 262111 (e l) (e l))) (s 249727 l
  l)) (s 131071 (s 249727 (s 262111 (s 318007 l (s 524221 l l)) (s 318007 l (s 524287 l l))) (s 262111 (s
  318007 l (s 524221 l l)) (s 318007 l (s 524287 l l)))) (s 249727 l l))))) (s 40063 (s 71551 (s 131071 (s
  249727 (s 262111 (s 388111 (s 524221 (s 524287 l l) (s 524287 l l)) (s 524221 (s 524287 (e l) l) (s 524287
  (e l) l))) (s 388111 (s 524287 l l) (s 524287 l l))) (s 262111 (s 388111 (s 524221 l l) (s 524221 (s 524287
  l l) (s 524287 l l))) (s 388111 (s 524287 l l) (s 524287 l l)))) (s 249727 (s 262111 (s 388111 l l) (s
  388111 l l)) (s 262111 (s 388111 l l) (s 388111 l l)))) (s 131071 (s 249727 (s 262111 (b 388111 [503] l (s
  524221 l l)) (b 388111 [503] l (s 524287 l l))) (s 262111 (b 388111 [503] l l) (b 388111 [503] l l))) (s
  249727 (s 262111 (b 388111 [503] l l) (b 388111 [503] l l)) (s 262111 (b 388111 [503] l l) (b 388111 [503] l
  l))))) (s 71551 (s 131071 (s 249727 (s 262111 l l) (s 262111 l l)) (s 249727 l l)) (s 107671 (s 131071 (s
  249727 l l) (s 249727 l l)) (s 131071 (s 249727 l l) (s 249727 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_36 : chk tree_36 (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [16381,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 16381) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_37 : T :=
  (s 9931 (s 15607 (s 19861 u (e (s 40063 (e (s 131071 (e (s 499423 (s 524287 (s 699007 (s 1048573 (s 1271167
  (e (s 4194271 (s 5128063 (e l) (e l)) (s 5128063 (e l) (e l)))) (e (s 4194271 (s 5084671 l l) (s 5084671 l
  l)))) (s 1271167 (e (s 4194271 l l)) (e (s 4194271 l l)))) (s 1048573 (s 1271167 (e (s 4194271 l l)) (s
  2522473 (s 4194271 l l) (s 4194271 l l))) (s 1271167 (e (s 4194271 l l)) (s 2522473 l (s 4194271 l l))))) (s
  699007 (s 1271167 (e l) (e l)) (s 1271167 (e l) (s 2522473 l l)))) (s 524287 (s 699007 (s 1048573 (s 1271167
  (e (s 4194271 l l)) (e l)) (s 1271167 (e l) (e l))) (s 1048573 (s 1271167 (e (s 4194271 l l)) (s 2522473 l
  l)) (s 1271167 (e l) (s 2522473 l l)))) (s 699007 (s 1271167 (e l) (e l)) (s 1271167 (e l) (s 2522473 l
  l)))))) (e (s 499423 (s 524287 (s 699007 l (s 1048573 l l)) (s 699007 l l)) (s 524287 (s 699007 l (s 1048573
  l l)) (s 699007 l l)))))) (e (s 107671 (s 131071 (e (s 499423 (s 524287 l l) (s 524287 l l))) (e (s 499423 l
  l))) (s 131071 (e (s 318007 (s 499423 l l) (s 499423 l l))) (e (s 318007 l l)))))))) (s 19861 (e (s 40063 (e
  (s 131071 (s 249727 (e (s 524287 (s 699007 l (s 1048573 l l)) (s 699007 l l))) (e (s 524287 (s 699007 l l)
  (s 699007 l l)))) (s 249727 (e (s 524287 l l)) (e l)))) (e (s 107671 (s 131071 (s 249727 (e l) (e l)) (s
  249727 l l)) (s 131071 (s 249727 (s 318007 l l) (s 318007 l l)) (s 249727 l l)))))) (e (s 40063 (e (s 131071
  (s 249727 l l) (s 249727 l l))) (e (s 107671 l (s 131071 l l))))))) (s 15607 (e (s 39727 (s 40063 (e (s
  131071 (e l) l)) (e (s 107671 l (s 131071 l l)))) (s 40063 (s 71551 (s 131071 l l) (s 131071 l l)) (s 71551
  (s 131071 l l) (s 107671 l l))))) (e (s 39727 (s 40063 (e l) (e l)) (s 40063 (s 71551 l (s 131071 l l)) (s
  71551 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_37 : chk tree_37 (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [8191,5503,3301,2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 8191) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_38 : T :=
  (e (s 1117 (e (e (s 5023 l l))) (s 1663 (e (s 5023 (s 5503 l l) (s 5503 l l))) (s 3301 (s 5023 l l) (s 5023
  l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_38 : chk tree_38 (Frame.mk [157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [313,3,19,47,103] [157,127,43,1951,191,13] 13945251167416182216861941760 6999545136480765661554646885 0 313) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_39 : T :=
  (e (e (s 631 (s 1117 l (s 1663 l l)) (s 1117 l (s 1663 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_39 : chk tree_39 (Frame.mk [127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [157,3,19,47,103] [127,79,43,1951,191,13] 88261083338077102638366720 44583090041278762175507305 0 157) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_40 : T :=
  (s 157 (e (s 313 (e (s 1117 l (s 1663 l l))) (e (s 1117 l l)))) (e (e l)))

set_option maxHeartbeats 40000000 in
private theorem ok_40 : chk tree_40 (Frame.mk [79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [127,3,19,47,103] [79,43,1951,191,13] 689539713578727364362240 351047953080935135240215 0 127) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_41 : T :=
  (s 127 (e (e l)) (e l))

set_option maxHeartbeats 40000000 in
private theorem ok_41 : chk tree_41 (Frame.mk [43,11,1951,547,191,137,61,31,23,17,13,7,5] [79,3,19,47,103] [43,1951,191,13,5] 8619246419734092054528 4443644975708039686585 0 79) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_42 : T :=
  (s 79 (s 127 (s 157 (e (s 313 (s 571 l l) (s 571 l l))) (e l)) (s 157 (e l) (e l))) (s 109 (s 127 (e l) l)
  (s 127 (e l) (e l))))

set_option maxHeartbeats 40000000 in
private theorem ok_42 : chk tree_42 (Frame.mk [11,1951,547,191,137,61,31,23,17,13,7,5] [43,3,19,47,103] [11,1951,191,13,5] 195891964084865728512 103340580830419527595 0 43) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_43 : T :=
  (e (s 29 (e (e l)) (e (s 59 l l))))

set_option maxHeartbeats 40000000 in
private theorem ok_43 : chk tree_43 (Frame.mk [1951,547,191,137,61,31,23,17,13,7,5] [11,3,19,47,103] [1951,191,13,5] 16324330340405477376 9394598257310866145 1 11) = true := by
  decide +kernel

end Trees

-- Section 8. Main theorem.

private theorem kill_v3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    {X : List ℕ} (hXn : X.Nodup) (hXP : ∀ x ∈ X, x ∈ P)
    (hX3 : 3 ^ 6 ∣ succProd X) :
    ∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ X) → ¬ 3 ^ 2 ∣ ∏ q ∈ T, (q + 1) := by
  intro T hTP hTX hdvd
  have hsum := sum_v3_le_seven hP h3P E
  have hdisj : Disjoint T X.toFinset := Finset.disjoint_left.mpr fun q hq hqX =>
    hTX q hq (List.mem_toFinset.mp hqX)
  have hsub : T ∪ X.toFinset ⊆ P := Finset.union_subset hTP (fun x hx => hXP x (List.mem_toFinset.mp hx))
  have hprodX : ∏ x ∈ X.toFinset, (x + 1) = succProd X := by
    rw [List.prod_toFinset _ hXn]
    rfl
  have h8 : 3 ^ 8 ∣ ∏ p ∈ T ∪ X.toFinset, (p + 1) := by
    rw [Finset.prod_union hdisj, hprodX, show (3 : ℕ) ^ 8 = 3 ^ 2 * 3 ^ 6 by norm_num]
    exact Nat.mul_dvd_mul hdvd hX3
  have h8P : 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) :=
    h8.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hsub)
  have hne : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hle : 8 ≤ (∏ p ∈ P, (p + 1)).factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mp h8P
  rw [fprod3 P (fun p => p + 1) (fun p _ => by omega)] at hle
  omega

set_option maxHeartbeats 4000000 in
theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1.H1 := by
  refine ⟨127, fun n hn hiff he hmod h5 h7 h13 h19n h47n h103n h191 h1951 => ?_⟩
  by_contra hgt
  have hm128 : 128 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [he]; decide), hn0⟩
  obtain ⟨hP, E0⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E0
  set m := padicValNat 2 n
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hP_def
  have hP_eq : P = (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp [hP_def, Finset.mem_erase, and_comm]
  have h3P : 3 ∉ P := by
    rw [hP_eq]
    exact fun h => (Finset.mem_erase.mp h).1 rfl
  have memP : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (p ∈ P ↔ p ∣ n) := by
    intro p hpp hp2 hp3
    rw [hP_eq, Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun ⟨_, _, _, hdn, _⟩ => hdn, fun hdn => ⟨hp3, hp2, hpp, hdn, hn0⟩⟩
  obtain ⟨S1, S2, S3, S4, _, S6, S7, S8⟩ := facts hP hK37 E0
  have hE : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p := by
    simpa [show 1 + 3 ^ 7 = 2188 by norm_num, show 3 ^ 7 = 2187 by norm_num] using E0
  have C : Ctx P m := ⟨hP, hE,
    fun c hc hc2 hc3 p hp hd => S1 c hc hc2 (by simpa using hc3) p hp hd,
    fun c hc hc2 hc3 p hp p' hp' h1 h2 => S3 c hc hc2 (by simpa using hc3) p hp p' hp' h1 h2,
    fun c hc hc2 hc3 p hp => S6 c hc hc2 (by simpa using hc3) p hp,
    hm128⟩
  have h547P : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h137P : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (by simp) 547 h547P (by norm_num)
  have h23P : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (by simp) 137 h137P (by norm_num)
  have h17P : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (by simp) (seventeen_dvd hmod)
  have h5P : 5 ∈ P := (memP 5 (by norm_num) (by norm_num) (by norm_num)).mpr h5
  have h7P : 7 ∈ P := (memP 7 (by norm_num) (by norm_num) (by norm_num)).mpr h7
  have h13P : 13 ∈ P := (memP 13 (by norm_num) (by norm_num) (by norm_num)).mpr h13
  have h19nP : 19 ∉ P := fun hm => h19n ((memP 19 (by norm_num) (by norm_num) (by norm_num)).mp hm)
  have h47nP : 47 ∉ P := fun hm => h47n ((memP 47 (by norm_num) (by norm_num) (by norm_num)).mp hm)
  have h103nP : 103 ∉ P := fun hm => h103n ((memP 103 (by norm_num) (by norm_num) (by norm_num)).mp hm)
  have h191P : 191 ∈ P := (memP 191 (by norm_num) (by norm_num) (by norm_num)).mpr h191
  have h1951P : 1951 ∈ P := (memP 1951 (by norm_num) (by norm_num) (by norm_num)).mpr h1951
  have h61P : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (by norm_num) 1951 h1951P (by norm_num)
  have h31P : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by norm_num) 61 h61P (by norm_num)
  have hf : (Frame.mk [1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [1951,191,13,5] 16324330340405477376 9394598257310866145 1 5).Holds P := by
    dsimp only [Frame.Holds]
    refine ⟨?_, by decide, ?_, ?_, by decide, by decide, ?_, by norm_num [succProd], by norm_num, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1951P
      · exact h547P
      · exact h191P
      · exact h137P
      · exact h61P
      · exact h31P
      · exact h23P
      · exact h17P
      · exact h13P
      · exact h7P
      · exact h5P
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact h3P
      · exact h19nP
      · exact h47nP
      · exact h103nP
    · intro p hp hp5
      have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      have hp3 : p ≠ 3 := fun h => h3P (h ▸ hp)
      interval_cases p
      · exact absurd hpp (by norm_num)
      · exact absurd hpp (by norm_num)
      · exact absurd rfl hp2
      · exact absurd rfl hp3
      · exact absurd hpp (by norm_num)
    · intro c hc hno hex
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      rcases List.mem_cons.mp hc with rfl | hc
      · obtain ⟨p, hp, hdp⟩ := hex
        exact absurd hdp (S8 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num) p hp)
      rcases List.mem_cons.mp hc with rfl | hc
      · exact by decide
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd (by norm_num : 137 ∣ 547 + 1) (hno 547 (by decide))
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd (by norm_num : 61 ∣ 1951 + 1) (hno 1951 (by decide))
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd (by norm_num : 31 ∣ 61 + 1) (hno 61 (by decide))
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd (by norm_num : 23 ∣ 137 + 1) (hno 137 (by decide))
      rcases List.mem_cons.mp hc with rfl | hc
      · obtain ⟨p, hp, hdp⟩ := hex
        exact absurd hdp (S4 17 (by norm_num) (by norm_num) (by norm_num) (seventeen_dvd hmod) p hp)
      rcases List.mem_cons.mp hc with rfl | hc
      · exact by decide
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd (by norm_num : 7 ∣ 13 + 1) (hno 13 (by decide))
      rcases List.mem_cons.mp hc with rfl | hc
      · exact by decide
      cases hc
    · refine kill_v3 hP h3P E0 (by decide) ?_ (by norm_num [succProd])
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1951P
      · exact h547P
      · exact h191P
      · exact h137P
      · exact h61P
      · exact h31P
      · exact h23P
      · exact h17P
      · exact h13P
      · exact h7P
      · exact h5P
  have hf : (Frame.mk [1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [1951,191,13,5] 16324330340405477376 9394598257310866145 1 9).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 9 (by decide +kernel))
  have hf : (Frame.mk [1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [1951,191,13,5] 16324330340405477376 9394598257310866145 1 11).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 11 (by decide +kernel))
  by_cases h_11 : 11 ∈ P
  · have hf : (Frame.mk [11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [11,1951,191,13,5] 195891964084865728512 103340580830419527595 0 11).Holds P := holds_cast (by decide +kernel) (incl_holds hf 11 h_11 (by decide +kernel) (by decide +kernel))
    have hf : (Frame.mk [11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [11,1951,191,13,5] 195891964084865728512 103340580830419527595 0 21).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 21 (by decide +kernel))
    have hf : (Frame.mk [11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [11,1951,191,13,5] 195891964084865728512 103340580830419527595 0 41).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 41 (by decide +kernel))
    have hf : (Frame.mk [11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [11,1951,191,13,5] 195891964084865728512 103340580830419527595 0 43).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 43 (by decide +kernel))
    by_cases h_43 : 43 ∈ P
    · have hf : (Frame.mk [43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [43,1951,191,13,5] 8619246419734092054528 4443644975708039686585 0 43).Holds P := holds_cast (by decide +kernel) (incl_holds hf 43 h_43 (by decide +kernel) (by decide +kernel))
      have hf : (Frame.mk [43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [43,1951,191,13,5] 8619246419734092054528 4443644975708039686585 0 79).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 79 (by decide +kernel))
      by_cases h_79 : 79 ∈ P
      · have hf : (Frame.mk [79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [79,43,1951,191,13] 689539713578727364362240 351047953080935135240215 0 79).Holds P := holds_cast (by decide +kernel) (incl_holds hf 79 h_79 (by decide +kernel) (by decide +kernel))
        have hf : (Frame.mk [79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [79,43,1951,191,13] 689539713578727364362240 351047953080935135240215 0 127).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 127 (by decide +kernel))
        by_cases h_127 : 127 ∈ P
        · have hf : (Frame.mk [127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [127,79,43,1951,191,13] 88261083338077102638366720 44583090041278762175507305 0 127).Holds P := holds_cast (by decide +kernel) (incl_holds hf 127 h_127 (by decide +kernel) (by decide +kernel))
          have hf : (Frame.mk [127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [127,79,43,1951,191,13] 88261083338077102638366720 44583090041278762175507305 0 157).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 157 (by decide +kernel))
          by_cases h_157 : 157 ∈ P
          · have hf : (Frame.mk [157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [157,127,43,1951,191,13] 13945251167416182216861941760 6999545136480765661554646885 0 157).Holds P := holds_cast (by decide +kernel) (incl_holds hf 157 h_157 (by decide +kernel) (by decide +kernel))
            have hf : (Frame.mk [157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [157,127,43,1951,191,13] 13945251167416182216861941760 6999545136480765661554646885 0 313).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 313 (by decide +kernel))
            by_cases h_313 : 313 ∈ P
            · have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 313).Holds P := holds_cast (by decide +kernel) (incl_holds hf 313 h_313 (by decide +kernel) (by decide +kernel))
              have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 625).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 625 (by decide +kernel))
              have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 1117).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 1117 (by decide +kernel))
              by_cases h_1117 : 1117 ∈ P
              · have hf : (Frame.mk [1117,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3,19,47,103] [1117,313,127,1951,191] 4895508312823785599593818378731520 2447187970161541771358397198580585 0 1117).Holds P := holds_cast (by decide +kernel) (incl_holds hf 1117 h_1117 (by decide +kernel) (by decide +kernel))
                exact up_kill C hf (by decide +kernel)
              · have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 1117).Holds P := holds_cast (by decide +kernel) (excl_holds hf 1117 h_1117)
                have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 1663).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 1663 (by decide +kernel))
                by_cases h_1663 : 1663 ∈ P
                · have hf : (Frame.mk [1663,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1117,3,19,47,103] [1663,313,127,43,1951,191] 7286337953970285543581497121832960 3643396234895831661386763241933315 0 1663).Holds P := holds_cast (by decide +kernel) (incl_holds hf 1663 h_1663 (by decide +kernel) (by decide +kernel))
                  exact up_kill C hf (by decide +kernel)
                · have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 1663).Holds P := holds_cast (by decide +kernel) (excl_holds hf 1663 h_1663)
                  have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 2503).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 2503 (by decide +kernel))
                  by_cases h_2503 : 2503 ∈ P
                  · have hf : (Frame.mk [2503,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1663,1117,3,19,47,103] [2503,127,43,1951,191,13] 10964537401887977765101002880450560 5483716642179354569122711000937515 0 2503).Holds P := holds_cast (by decide +kernel) (incl_holds hf 2503 h_2503 (by decide +kernel) (by decide +kernel))
                    exact up_kill C hf (by decide +kernel)
                  · have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 2503).Holds P := holds_cast (by decide +kernel) (excl_holds hf 2503 h_2503)
                    have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 3301).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 3301 (by decide +kernel))
                    by_cases h_3301 : 3301 ∈ P
                    · have hf : (Frame.mk [3301,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [2503,1663,1117,3,19,47,103] [3301,313,43,1951,191] 14458826877409785375544533351137280 7232021029098701331471861371991505 0 3301).Holds P := holds_cast (by decide +kernel) (incl_holds hf 3301 h_3301 (by decide +kernel) (by decide +kernel))
                      exact up_kill C hf (by decide +kernel)
                    · have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3301,2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 3301).Holds P := holds_cast (by decide +kernel) (excl_holds hf 3301 h_3301)
                      have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3301,2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 5503).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 5503 (by decide +kernel))
                      by_cases h_5503 : 5503 ∈ P
                      · have hf : (Frame.mk [5503,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3301,2503,1663,1117,3,19,47,103] [5503,313,127,1951,191,13] 24100964001594021413384952018370560 12056289525334793525322524425952515 0 5503).Holds P := holds_cast (by decide +kernel) (incl_holds hf 5503 h_5503 (by decide +kernel) (by decide +kernel))
                        exact chk_sound C tree_0 _ ok_0 hf
                      · have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [5503,3301,2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 5503).Holds P := holds_cast (by decide +kernel) (excl_holds hf 5503 h_5503)
                        have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [5503,3301,2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 8191).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 8191 (by decide +kernel))
                        by_cases h_8191 : 8191 ∈ P
                        · have hf : (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 8191).Holds P := holds_cast (by decide +kernel) (incl_holds hf 8191 h_8191 (by decide +kernel) (by decide +kernel))
                          have hf : (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 9931).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 9931 (by decide +kernel))
                          by_cases h_9931 : 9931 ∈ P
                          · have hf : (Frame.mk [9931,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [5503,3301,2503,1663,1117,3,19,47,103] [9931,8191,313,127,43,1951] 356272780597331081938960883269144412160 178214921563244365689500221097080699105 0 9931).Holds P := holds_cast (by decide +kernel) (incl_holds hf 9931 h_9931 (by decide +kernel) (by decide +kernel))
                            exact up_kill C hf (by decide +kernel)
                          · have hf : (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [9931,5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 9931).Holds P := holds_cast (by decide +kernel) (excl_holds hf 9931 h_9931)
                            have hf : (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [9931,5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 15607).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 15607 (by decide +kernel))
                            by_cases h_15607 : 15607 ∈ P
                            · have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 15607).Holds P := holds_cast (by decide +kernel) (incl_holds hf 15607 h_15607 (by decide +kernel) (by decide +kernel))
                              have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 16381).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 16381 (by decide +kernel))
                              by_cases h_16381 : 16381 ∈ P
                              · have hf : (Frame.mk [16381,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,15607,313,127,43,191,13] 9171916882477186594616379844650991909601280 4587868089860032769075811763346741545899985 0 16381).Holds P := holds_cast (by decide +kernel) (incl_holds hf 16381 h_16381 (by decide +kernel) (by decide +kernel))
                                exact up_kill C hf (by decide +kernel)
                              · have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 16381).Holds P := holds_cast (by decide +kernel) (excl_holds hf 16381 h_16381)
                                have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 32761).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 32761 (by decide +kernel))
                                have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 39727).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 39727 (by decide +kernel))
                                by_cases h_39727 : 39727 ∈ P
                                · have hf : (Frame.mk [39727,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [39727,15607,8191,313,127,43] 22242822238252574107613205864259223939973120 11126441340935811111475170863956779280505995 0 39727).Holds P := holds_cast (by decide +kernel) (incl_holds hf 39727 h_39727 (by decide +kernel) (by decide +kernel))
                                  exact up_kill C hf (by decide +kernel)
                                · have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 39727).Holds P := holds_cast (by decide +kernel) (excl_holds hf 39727 h_39727)
                                  have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 40063).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 40063 (by decide +kernel))
                                  by_cases h_40063 : 40063 ∈ P
                                  · have hf : (Frame.mk [40063,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [40063,15607,8191,127,43,191,13] 22430941153678794025559189482120457811394560 11220545710522098335112889730478023719760155 0 40063).Holds P := holds_cast (by decide +kernel) (incl_holds hf 40063 h_40063 (by decide +kernel) (by decide +kernel))
                                    exact up_kill C hf (by decide +kernel)
                                  · have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 40063).Holds P := holds_cast (by decide +kernel) (excl_holds hf 40063 h_40063)
                                    have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 71551).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 71551 (by decide +kernel))
                                    by_cases h_71551 : 71551 ∈ P
                                    · have hf : (Frame.mk [71551,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [71551,15607,8191,313,127,191] 40060370942193117764497082813116089190318080 20039469488894158150304829221611788312721435 0 71551).Holds P := holds_cast (by decide +kernel) (incl_holds hf 71551 h_71551 (by decide +kernel) (by decide +kernel))
                                      exact chk_sound C tree_1 _ ok_1 hf
                                    · have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 71551).Holds P := holds_cast (by decide +kernel) (excl_holds hf 71551 h_71551)
                                      have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 107671).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 107671 (by decide +kernel))
                                      by_cases h_107671 : 107671 ∈ P
                                      · have hf : (Frame.mk [107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,15607,8191,127,191,13] 60283154350511758943690321733198730368122880 30155689219420034691359607372645565532543635 0 107671).Holds P := holds_cast (by decide +kernel) (incl_holds hf 107671 h_107671 (by decide +kernel) (by decide +kernel))
                                        have hf : (Frame.mk [107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,15607,8191,127,191,13] 60283154350511758943690321733198730368122880 30155689219420034691359607372645565532543635 0 131071).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 131071 (by decide +kernel))
                                        by_cases h_131071 : 131071 ∈ P
                                        · have hf : (Frame.mk [131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,15607,8191,127,191,13] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 0 131071).Holds P := holds_cast (by decide +kernel) (incl_holds hf 131071 h_131071 (by decide +kernel) (by decide +kernel))
                                          have hf : (Frame.mk [131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,15607,8191,127,191,13] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 0 262111).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 262111 (by decide +kernel))
                                          by_cases h_262111 : 262111 ∈ P
                                          · have hf : (Frame.mk [262111,131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,107671,15607,127,191,13] 2071060565605920035340098943075245832830900544806584320 1036003253053720407135913578316158396006109696141192435 0 262111).Holds P := holds_cast (by decide +kernel) (incl_holds hf 262111 h_262111 (by decide +kernel) (by decide +kernel))
                                            exact up_kill C hf (by decide +kernel)
                                          · have hf : (Frame.mk [131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,15607,8191,127,191,13] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 0 262111).Holds P := holds_cast (by decide +kernel) (excl_holds hf 262111 h_262111)
                                            have hf : (Frame.mk [131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,15607,8191,127,191,13] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 0 388111).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 388111 (by decide +kernel))
                                            by_cases h_388111 : 388111 ∈ P
                                            · have hf : (Frame.mk [388111,131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,107671,15607,8191,13] 3066641200091734971141788552202187655169036412853944320 1534022832105224431381844160656601787915529070809902435 0 388111).Holds P := holds_cast (by decide +kernel) (incl_holds hf 388111 h_388111 (by decide +kernel) (by decide +kernel))
                                              exact chk_sound C tree_2 _ ok_2 hf
                                            · have hf : (Frame.mk [131071,107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,262111,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,15607,8191,127,191,13] 7901433607030277268267377850213823986810602127360 3952536341678603367031195097940026919916026783085 0 388111).Holds P := holds_cast (by decide +kernel) (excl_holds hf 388111 h_388111)
                                              exact chk_sound C tree_3 _ ok_3 hf
                                        · have hf : (Frame.mk [107671,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [131071,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,15607,8191,127,191,13] 60283154350511758943690321733198730368122880 30155689219420034691359607372645565532543635 0 131071).Holds P := holds_cast (by decide +kernel) (excl_holds hf 131071 h_131071)
                                          exact chk_sound C tree_4 _ ok_4 hf
                                      · have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 107671).Holds P := holds_cast (by decide +kernel) (excl_holds hf 107671 h_107671)
                                        have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 131071).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 131071 (by decide +kernel))
                                        by_cases h_131071 : 131071 ∈ P
                                        · have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 131071).Holds P := holds_cast (by decide +kernel) (incl_holds hf 131071 h_131071 (by decide +kernel) (by decide +kernel))
                                          have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 262111).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 262111 (by decide +kernel))
                                          by_cases h_262111 : 262111 ∈ P
                                          · have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 262111).Holds P := holds_cast (by decide +kernel) (incl_holds hf 262111 h_262111 (by decide +kernel) (by decide +kernel))
                                            have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 318007).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [503] 318007 (by decide +kernel))
                                            by_cases h_318007 : 318007 ∈ P
                                            · have hf : (Frame.mk [318007,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [318007,262111,131071,15607,43,191,13] 6116853298417484755539361994664098157430799283498516480 3059842357680846890175353338406688737345384793869957395 0 318007).Holds P := holds_cast (by decide +kernel) (incl_holds hf 318007 h_318007 (by decide +kernel) (by decide +kernel))
                                              exact chk_sound C tree_5 _ ok_5 hf
                                            · have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 318007).Holds P := holds_cast (by decide +kernel) (excl_holds hf 318007 h_318007)
                                              have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 349933).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 349933 (by decide +kernel))
                                              by_cases h_349933 : 349933 ∈ P
                                              · have hf : (Frame.mk [349933,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [349933,262111,131071,15607,127,191] 6730946838219240114855321564994548956700426770621399040 3367032221776035731350982587706144235584381906918073505 0 349933).Holds P := holds_cast (by decide +kernel) (incl_holds hf 349933 h_349933 (by decide +kernel) (by decide +kernel))
                                                exact chk_sound C tree_6 _ ok_6 hf
                                              · have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 349933).Holds P := holds_cast (by decide +kernel) (excl_holds hf 349933 h_349933)
                                                have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 388111).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 388111 (by decide +kernel))
                                                by_cases h_388111 : 388111 ∈ P
                                                · have hf : (Frame.mk [388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,262111,131071,15607,313,43,13] 7465296996790668295897879495085257176161550563247390720 3734378417084753377733340962690627478451275090591285835 0 388111).Holds P := holds_cast (by decide +kernel) (incl_holds hf 388111 h_388111 (by decide +kernel) (by decide +kernel))
                                                  have hf : (Frame.mk [388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,262111,131071,15607,313,43,13] 7465296996790668295897879495085257176161550563247390720 3734378417084753377733340962690627478451275090591285835 0 405781).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 405781 (by decide +kernel))
                                                  by_cases h_405781 : 405781 ∈ P
                                                  · have hf : (Frame.mk [405781,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [405781,388111,262111,131071,313,43] 3029283145951710962446033337274685827457186310655652701143040 1515339808463068310370012829181565508833436857535222557412135 0 405781).Holds P := holds_cast (by decide +kernel) (incl_holds hf 405781 h_405781 (by decide +kernel) (by decide +kernel))
                                                    exact chk_sound C tree_7 _ ok_7 hf
                                                  · have hf : (Frame.mk [388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,262111,131071,15607,313,43,13] 7465296996790668295897879495085257176161550563247390720 3734378417084753377733340962690627478451275090591285835 0 405781).Holds P := holds_cast (by decide +kernel) (excl_holds hf 405781 h_405781)
                                                    have hf : (Frame.mk [388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,262111,131071,15607,313,43,13] 7465296996790668295897879495085257176161550563247390720 3734378417084753377733340962690627478451275090591285835 0 499423).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 499423 (by decide +kernel))
                                                    by_cases h_499423 : 499423 ∈ P
                                                    · have hf : (Frame.mk [499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [499423,388111,262111,131071,313,43,13] 3728348487325182723010502568953459479947306228499264862945280 1865034472195718786167718343609841247170571159568371745573205 0 499423).Holds P := holds_cast (by decide +kernel) (incl_holds hf 499423 h_499423 (by decide +kernel) (by decide +kernel))
                                                      have hf : (Frame.mk [499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [499423,388111,262111,131071,313,43,13] 3728348487325182723010502568953459479947306228499264862945280 1865034472195718786167718343609841247170571159568371745573205 0 524221).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 524221 (by decide +kernel))
                                                      by_cases h_524221 : 524221 ∈ P
                                                      · have hf : (Frame.mk [524221,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [524221,499423,388111,131071,313,43,13] 1954482300722581937422011677701920435496936765716341624982900572160 977690236048911897803627477805494588433003983840091404836131098305 0 524221).Holds P := holds_cast (by decide +kernel) (incl_holds hf 524221 h_524221 (by decide +kernel) (by decide +kernel))
                                                        exact chk_sound C tree_8 _ ok_8 hf
                                                      · have hf : (Frame.mk [499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [499423,388111,262111,131071,313,43,13] 3728348487325182723010502568953459479947306228499264862945280 1865034472195718786167718343609841247170571159568371745573205 0 524221).Holds P := holds_cast (by decide +kernel) (excl_holds hf 524221 h_524221)
                                                        have hf : (Frame.mk [499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [499423,388111,262111,131071,313,43,13] 3728348487325182723010502568953459479947306228499264862945280 1865034472195718786167718343609841247170571159568371745573205 0 524287).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 524287 (by decide +kernel))
                                                        by_cases h_524287 : 524287 ∈ P
                                                        · have hf : (Frame.mk [524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,499423,388111,262111,131071,313,43,13] 1954728371722745399481730370871471363822613287927422576463854960640 977813328324076815243514547216172837955317241536622917371338929835 0 524287).Holds P := holds_cast (by decide +kernel) (incl_holds hf 524287 h_524287 (by decide +kernel) (by decide +kernel))
                                                          have hf : (Frame.mk [524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,499423,388111,262111,131071,313,43,13] 1954728371722745399481730370871471363822613287927422576463854960640 977813328324076815243514547216172837955317241536622917371338929835 0 776221).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 776221 (by decide +kernel))
                                                          by_cases h_776221 : 776221 ∈ P
                                                          · have hf : (Frame.mk [776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,499423,262111,131071,313,43,13] 1517303166155372879476507711938595244969116531581599807147926425257902080 758999239525043229605136105354684896450514304542798977544898075455453535 0 776221).Holds P := holds_cast (by decide +kernel) (incl_holds hf 776221 h_776221 (by decide +kernel) (by decide +kernel))
                                                            have hf : (Frame.mk [776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,499423,262111,131071,313,43,13] 1517303166155372879476507711938595244969116531581599807147926425257902080 758999239525043229605136105354684896450514304542798977544898075455453535 0 1048573).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 1048573 (by decide +kernel))
                                                            by_cases h_1048573 : 1048573 ∈ P
                                                            · have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 1048573).Holds P := holds_cast (by decide +kernel) (incl_holds hf 1048573 h_1048573 (by decide +kernel) (by decide +kernel))
                                                              have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 1722751).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 1722751 (by decide +kernel))
                                                              by_cases h_1722751 : 1722751 ∈ P
                                                              · have hf : (Frame.mk [1722751,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1722751,1048573,776221,499423,262111,131071,13] 2740906443052118671468288305058302384254719778624287675718535529533075015042166947840 1371079136156240668230149225303365784786686723603396513248766168453242891405611931805 0 1722751).Holds P := holds_cast (by decide +kernel) (incl_holds hf 1722751 h_1722751 (by decide +kernel) (by decide +kernel))
                                                                exact up_kill C hf (by decide +kernel)
                                                              · have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 1722751).Holds P := holds_cast (by decide +kernel) (excl_holds hf 1722751 h_1722751)
                                                                have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 3445501).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 3445501 (by decide +kernel))
                                                                have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 4194271).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 4194271 (by decide +kernel))
                                                                by_cases h_4194271 : 4194271 ∈ P
                                                                · have hf : (Frame.mk [4194271,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [4194271,1048573,776221,499423,262111,313,43,13] 6673106255986407726948882094366163010005393716176239132626944245327098508369712906240 3338078143321450229184795841861286577992432632977569885038764003692089869852757225405 0 4194271).Holds P := holds_cast (by decide +kernel) (incl_holds hf 4194271 h_4194271 (by decide +kernel) (by decide +kernel))
                                                                  exact up_kill C hf (by decide +kernel)
                                                                · have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 4194271).Holds P := holds_cast (by decide +kernel) (excl_holds hf 4194271 h_4194271)
                                                                  have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 4579327).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 4579327 (by decide +kernel))
                                                                  by_cases h_4579327 : 4579327 ∈ P
                                                                  · have hf : (Frame.mk [4579327,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [4579327,1048573,776221,499423,262111,131071,313] 7285732142553874551634555494595870874440660881199384492644797318119867132636047605760 3644531164014386937244189416497675014642199455370260092622748517855733887353301011485 0 4579327).Holds P := holds_cast (by decide +kernel) (incl_holds hf 4579327 h_4579327 (by decide +kernel) (by decide +kernel))
                                                                    exact up_kill C hf (by decide +kernel)
                                                                  · have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 4579327).Holds P := holds_cast (by decide +kernel) (excl_holds hf 4579327 h_4579327)
                                                                    have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 9158653).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 9158653 (by decide +kernel))
                                                                    have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 13631383).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 13631383 (by decide +kernel))
                                                                    by_cases h_13631383 : 13631383 ∈ P
                                                                    · have hf : (Frame.mk [13631383,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [13631383,1048573,776221,499423,262111,313,43] 21687595331955825112583866806690029782517529577572777181037568797313070152201566945280 10848755756493459814460183878728539528650919390238657805427775644668713844761839982565 0 13631383).Holds P := holds_cast (by decide +kernel) (incl_holds hf 13631383 h_13631383 (by decide +kernel) (by decide +kernel))
                                                                      exact up_kill C hf (by decide +kernel)
                                                                    · have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 13631383).Holds P := holds_cast (by decide +kernel) (excl_holds hf 13631383 h_13631383)
                                                                      have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 27262765).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 27262765 (by decide +kernel))
                                                                      have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 33333247).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 33333247 (by decide +kernel))
                                                                      by_cases h_33333247 : 33333247 ∈ P
                                                                      · have hf : (Frame.mk [33333247,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [33333247,1048573,776221,499423,262111,131071,43] 53033352572543319410735252786244362411626205949195519679019106059802753779420532572160 26528801609775644179315883127565005990792326267401816057607800046725007415591365037085 0 33333247).Holds P := holds_cast (by decide +kernel) (incl_holds hf 33333247 h_33333247 (by decide +kernel) (by decide +kernel))
                                                                        exact chk_sound C tree_9 _ ok_9 hf
                                                                      · have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 33333247).Holds P := holds_cast (by decide +kernel) (excl_holds hf 33333247 h_33333247)
                                                                        have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 63926143).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [761,1213] 63926143 (by decide +kernel))
                                                                        by_cases h_63926143 : 63926143 ∈ P
                                                                        · have hf : (Frame.mk [63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [63926143,1048573,776221,262111,131071,313,43,13] 101706792370043707798551671756975447778560436585175542304062572982093537650449821204480 50876650730279832256487487912113926817967866504951789777885498634511948557701385374365 0 63926143).Holds P := holds_cast (by decide +kernel) (incl_holds hf 63926143 h_63926143 (by decide +kernel) (by decide +kernel))
                                                                          have hf : (Frame.mk [63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [63926143,1048573,776221,262111,131071,313,43,13] 101706792370043707798551671756975447778560436585175542304062572982093537650449821204480 50876650730279832256487487912113926817967866504951789777885498634511948557701385374365 0 67108351).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 67108351 (by decide +kernel))
                                                                          by_cases h_67108351 : 67108351 ∈ P
                                                                          · have hf : (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 67108351).Holds P := holds_cast (by decide +kernel) (incl_holds hf 67108351 h_67108351 (by decide +kernel) (by decide +kernel))
                                                                            have hf : (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 73269247).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 73269247 (by decide +kernel))
                                                                            by_cases h_73269247 : 73269247 ∈ P
                                                                            · have hf : (Frame.mk [73269247,67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [73269247,67108351,63926143,1048573,776221,262111,313] 500090109918751271900501249786729181207412051002272749397625339555189195703392208668270928813180846080 250159389916158505803121118508820448428030120671743093047205582022694782147366612379341091744290997405 0 73269247).Holds P := holds_cast (by decide +kernel) (incl_holds hf 73269247 h_73269247 (by decide +kernel) (by decide +kernel))
                                                                              exact chk_sound C tree_10 _ ok_10 hf
                                                                            · have hf : (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 73269247).Holds P := holds_cast (by decide +kernel) (excl_holds hf 73269247 h_73269247)
                                                                              have hf : (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 89583103).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [1013] 89583103 (by decide +kernel))
                                                                              by_cases h_89583103 : 89583103 ∈ P
                                                                              · have hf : (Frame.mk [89583103,67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [89583103,67108351,63926143,1048573,776221,262111] 611438298455348234784597231184555600460624890483247541255690356565524290059225630129565627806740643840 305858942337381859399852940768599254746461505019141123341780781731167716336297333798716234846268722845 0 89583103).Holds P := holds_cast (by decide +kernel) (incl_holds hf 89583103 h_89583103 (by decide +kernel) (by decide +kernel))
                                                                                exact chk_sound C tree_11 _ ok_11 hf
                                                                              · have hf : (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [89583103,73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 89583103).Holds P := holds_cast (by decide +kernel) (excl_holds hf 89583103 h_89583103)
                                                                                have hf : (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [89583103,73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 90166183).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 90166183 (by decide +kernel))
                                                                                by_cases h_90166183 : 90166183 ∈ P
                                                                                · have hf : (Frame.mk [90166183,67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [89583103,73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [90166183,67108351,63926143,1048573,776221,313,13] 615418038240468255282415692058149472353215050801235316900921045748902284006027621724051426448653680640 307849722139886363118359613312676622254679732002711460330421658998076067033206864264426442073787537045 0 90166183).Holds P := holds_cast (by decide +kernel) (incl_holds hf 90166183 h_90166183 (by decide +kernel) (by decide +kernel))
                                                                                  exact chk_sound C tree_12 _ ok_12 hf
                                                                                · have hf : (Frame.mk [67108351,63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [90166183,89583103,73269247,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [67108351,63926143,1048573,776221,262111,313,43,13] 6825375223159807398330350678455566804881251831631638274731922177708022821571639559727307816960 3414248134912025311289484365914398552888500692135447946492552080174848557504168322889152822115 0 90166183).Holds P := holds_cast (by decide +kernel) (excl_holds hf 90166183 h_90166183)
                                                                                  exact chk_sound C tree_13 _ ok_13 hf
                                                                          · have hf : (Frame.mk [63926143,1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [67108351,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [63926143,1048573,776221,262111,131071,313,43,13] 101706792370043707798551671756975447778560436585175542304062572982093537650449821204480 50876650730279832256487487912113926817967866504951789777885498634511948557701385374365 0 67108351).Holds P := holds_cast (by decide +kernel) (excl_holds hf 67108351 h_67108351)
                                                                            exact chk_sound C tree_14 _ ok_14 hf
                                                                        · have hf : (Frame.mk [1048573,776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [63926143,33333247,13631383,4579327,4194271,1722751,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,499423,262111,131071,313,43,13] 1591004650148203961724199597538300570398246397986644436180329803438379415633920 795866109586493154396746381400078005925805135857356352281186409674551279555555 0 63926143).Holds P := holds_cast (by decide +kernel) (excl_holds hf 63926143 h_63926143)
                                                                          exact chk_sound C tree_15 _ ok_15 hf
                                                            · have hf : (Frame.mk [776221,524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1048573,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,499423,262111,131071,313,43,13] 1517303166155372879476507711938595244969116531581599807147926425257902080 758999239525043229605136105354684896450514304542798977544898075455453535 0 1048573).Holds P := holds_cast (by decide +kernel) (excl_holds hf 1048573 h_1048573)
                                                              exact chk_sound C tree_16 _ ok_16 hf
                                                          · have hf : (Frame.mk [524287,499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [776221,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,499423,388111,262111,131071,313,43,13] 1954728371722745399481730370871471363822613287927422576463854960640 977813328324076815243514547216172837955317241536622917371338929835 0 776221).Holds P := holds_cast (by decide +kernel) (excl_holds hf 776221 h_776221)
                                                            exact chk_sound C tree_17 _ ok_17 hf
                                                        · have hf : (Frame.mk [499423,388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524287,524221,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [499423,388111,262111,131071,313,43,13] 3728348487325182723010502568953459479947306228499264862945280 1865034472195718786167718343609841247170571159568371745573205 0 524287).Holds P := holds_cast (by decide +kernel) (excl_holds hf 524287 h_524287)
                                                          exact chk_sound C tree_18 _ ok_18 hf
                                                    · have hf : (Frame.mk [388111,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [499423,405781,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,262111,131071,15607,313,43,13] 7465296996790668295897879495085257176161550563247390720 3734378417084753377733340962690627478451275090591285835 0 499423).Holds P := holds_cast (by decide +kernel) (excl_holds hf 499423 h_499423)
                                                      exact chk_sound C tree_19 _ ok_19 hf
                                                · have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 388111).Holds P := holds_cast (by decide +kernel) (excl_holds hf 388111 h_388111)
                                                  have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 405781).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 405781 (by decide +kernel))
                                                  by_cases h_405781 : 405781 ∈ P
                                                  · have hf : (Frame.mk [405781,262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [405781,262111,131071,313,127,43,191] 7805177747536048775729772172142798541290107779856465920 3904397990428172121815699192193896871857372910160295785 0 405781).Holds P := holds_cast (by decide +kernel) (incl_holds hf 405781 h_405781 (by decide +kernel) (by decide +kernel))
                                                    exact chk_sound C tree_20 _ ok_20 hf
                                                  · have hf : (Frame.mk [262111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [405781,388111,349933,318007,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [262111,131071,15607,313,127,43,191,13] 19234903833920796821272930223969516985204143554560 9621933975292515228203634946421584233508648532485 0 405781).Holds P := holds_cast (by decide +kernel) (excl_holds hf 405781 h_405781)
                                                    exact chk_sound C tree_21 _ ok_21 hf
                                          · have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 262111).Holds P := holds_cast (by decide +kernel) (excl_holds hf 262111 h_262111)
                                            have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 318007).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [503] 318007 (by decide +kernel))
                                            by_cases h_318007 : 318007 ∈ P
                                            · have hf : (Frame.mk [318007,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [318007,131071,15607,8191,43,191,13] 23336792281228958443487371790166410379649917911040 11673841836782305550607770518622601635739762138445 0 318007).Holds P := holds_cast (by decide +kernel) (incl_holds hf 318007 h_318007 (by decide +kernel) (by decide +kernel))
                                              exact chk_sound C tree_22 _ ok_22 hf
                                            · have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 318007).Holds P := holds_cast (by decide +kernel) (excl_holds hf 318007 h_318007)
                                              have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 349933).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 349933 (by decide +kernel))
                                              by_cases h_349933 : 349933 ∈ P
                                              · have hf : (Frame.mk [349933,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [349933,131071,15607,8191,127,191] 25679659222848401121868978013194927957134456913920 12845825706574831774900643573547635297963007683455 0 349933).Holds P := holds_cast (by decide +kernel) (incl_holds hf 349933 h_349933 (by decide +kernel) (by decide +kernel))
                                                exact chk_sound C tree_23 _ ok_23 hf
                                              · have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 349933).Holds P := holds_cast (by decide +kernel) (excl_holds hf 349933 h_349933)
                                                have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 388111).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 388111 (by decide +kernel))
                                                by_cases h_388111 : 388111 ∈ P
                                                · have hf : (Frame.mk [388111,131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [349933,318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,15607,8191,313,43,13] 28481324764950358228153917009084884233310762434560 14247316660059109986735928529098845445064400542485 0 388111).Holds P := holds_cast (by decide +kernel) (incl_holds hf 388111 h_388111 (by decide +kernel) (by decide +kernel))
                                                  exact chk_sound C tree_24 _ ok_24 hf
                                                · have hf : (Frame.mk [131071,15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,349933,318007,262111,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,15607,8191,313,127,43,191,13] 73384293103409217514928466548534660699258880 36709386387036466337557885576803660409172635 0 388111).Holds P := holds_cast (by decide +kernel) (excl_holds hf 388111 h_388111)
                                                  exact chk_sound C tree_25 _ ok_25 hf
                                        · have hf : (Frame.mk [15607,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [131071,107671,71551,40063,39727,16381,9931,5503,3301,2503,1663,1117,3,19,47,103] [15607,8191,313,127,43,191,13] 559877724482797374839236957920338903040 280072528530616737017020436075132259685 0 131071).Holds P := holds_cast (by decide +kernel) (excl_holds hf 131071 h_131071)
                                          exact chk_sound C tree_26 _ ok_26 hf
                            · have hf : (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 15607).Holds P := holds_cast (by decide +kernel) (excl_holds hf 15607 h_15607)
                              have hf : (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 16381).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 16381 (by decide +kernel))
                              by_cases h_16381 : 16381 ∈ P
                              · have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 16381).Holds P := holds_cast (by decide +kernel) (incl_holds hf 16381 h_16381 (by decide +kernel) (by decide +kernel))
                                have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 32761).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 32761 (by decide +kernel))
                                have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 39727).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 39727 (by decide +kernel))
                                by_cases h_39727 : 39727 ∈ P
                                · have hf : (Frame.mk [39727,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [39727,16381,313,127,43,1951] 23345842766981911137296228758860495040020480 11678236407116647774529042988561286691482585 0 39727).Holds P := holds_cast (by decide +kernel) (incl_holds hf 39727 h_39727 (by decide +kernel) (by decide +kernel))
                                  exact up_kill C hf (by decide +kernel)
                                · have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 39727).Holds P := holds_cast (by decide +kernel) (excl_holds hf 39727 h_39727)
                                  have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 40063).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 40063 (by decide +kernel))
                                  by_cases h_40063 : 40063 ∈ P
                                  · have hf : (Frame.mk [40063,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [40063,16381,127,43,1951,191,13] 23543290490746156056298734116869383640842240 11777007707058530968634859144932434584057865 0 40063).Holds P := holds_cast (by decide +kernel) (incl_holds hf 40063 h_40063 (by decide +kernel) (by decide +kernel))
                                    exact up_kill C hf (by decide +kernel)
                                  · have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 40063).Holds P := holds_cast (by decide +kernel) (excl_holds hf 40063 h_40063)
                                    have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 71551).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 71551 (by decide +kernel))
                                    by_cases h_71551 : 71551 ∈ P
                                    · have hf : (Frame.mk [71551,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [71551,16381,313,127,1951,191] 42046962889223965608533521953130943946424320 21033289530183584587694201799142865659684105 0 71551).Holds P := holds_cast (by decide +kernel) (incl_holds hf 71551 h_71551 (by decide +kernel) (by decide +kernel))
                                      exact chk_sound C tree_27 _ ok_27 hf
                                    · have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 71551).Holds P := holds_cast (by decide +kernel) (excl_holds hf 71551 h_71551)
                                      have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 107671).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 107671 (by decide +kernel))
                                      by_cases h_107671 : 107671 ∈ P
                                      · have hf : (Frame.mk [107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,16381,127,1951,191,13] 63272593193880294401302847939086468534763520 31651204273936027954069438609041264111526705 0 107671).Holds P := holds_cast (by decide +kernel) (incl_holds hf 107671 h_107671 (by decide +kernel) (by decide +kernel))
                                        have hf : (Frame.mk [107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,16381,127,1951,191,13] 63272593193880294401302847939086468534763520 31651204273936027954069438609041264111526705 0 131071).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 131071 (by decide +kernel))
                                        by_cases h_131071 : 131071 ∈ P
                                        · have hf : (Frame.mk [131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,16381,127,1951,191,13] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055 0 131071).Holds P := holds_cast (by decide +kernel) (incl_holds hf 131071 h_131071 (by decide +kernel) (by decide +kernel))
                                          have hf : (Frame.mk [131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,16381,127,1951,191,13] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055 0 249727).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 249727 (by decide +kernel))
                                          by_cases h_249727 : 249727 ∈ P
                                          · have hf : (Frame.mk [249727,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [249727,131071,107671,16381,127,191,13] 2071060565605920035340098943075245832830900544806584320 1036006193333526064122207627920508180315236384490711985 0 249727).Holds P := holds_cast (by decide +kernel) (incl_holds hf 249727 h_249727 (by decide +kernel) (by decide +kernel))
                                            exact chk_sound C tree_28 _ ok_28 hf
                                          · have hf : (Frame.mk [131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,16381,127,1951,191,13] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055 0 249727).Holds P := holds_cast (by decide +kernel) (excl_holds hf 249727 h_249727)
                                            have hf : (Frame.mk [131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,16381,127,1951,191,13] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055 0 388111).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 388111 (by decide +kernel))
                                            by_cases h_388111 : 388111 ∈ P
                                            · have hf : (Frame.mk [388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,107671,16381,1951,13] 3218715795739543970863965918899041399729571662953185280 1610099827815447005219836560243210987880071872168707105 0 388111).Holds P := holds_cast (by decide +kernel) (incl_holds hf 388111 h_388111 (by decide +kernel) (by decide +kernel))
                                              have hf : (Frame.mk [388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,107671,16381,1951,13] 3218715795739543970863965918899041399729571662953185280 1610099827815447005219836560243210987880071872168707105 0 524287).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 524287 (by decide +kernel))
                                              by_cases h_524287 : 524287 ∈ P
                                              · have hf : (Frame.mk [524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,388111,131071,107671,16381,1951,13] 1687534067116694029396326963687740617381417668026399604080640 844154408425877264025692450660232359202679241643714941959135 0 524287).Holds P := holds_cast (by decide +kernel) (incl_holds hf 524287 h_524287 (by decide +kernel) (by decide +kernel))
                                                have hf : (Frame.mk [524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,388111,131071,107671,16381,1951,13] 1687534067116694029396326963687740617381417668026399604080640 844154408425877264025692450660232359202679241643714941959135 0 776221).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 776221 (by decide +kernel))
                                                by_cases h_776221 : 776221 ∈ P
                                                · have hf : (Frame.mk [776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,131071,107671,16381,1951,13] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 0 776221).Holds P := holds_cast (by decide +kernel) (incl_holds hf 776221 h_776221 (by decide +kernel) (by decide +kernel))
                                                  have hf : (Frame.mk [776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,131071,107671,16381,1951,13] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 0 1048573).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [967] 1048573 (by decide +kernel))
                                                  by_cases h_1048573 : 1048573 ∈ P
                                                  · have hf : (Frame.mk [1048573,776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [1048573,776221,131071,107671,16381,1951,13] 1373528203153838778452043949867817393563448539058759367530956067878993920 687077855724957485463542868153958436208369797874385308278726382389702455 0 1048573).Holds P := holds_cast (by decide +kernel) (incl_holds hf 1048573 h_1048573 (by decide +kernel) (by decide +kernel))
                                                    exact up_kill C hf (by decide +kernel)
                                                  · have hf : (Frame.mk [776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1048573,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,131071,107671,16381,1951,13] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 0 1048573).Holds P := holds_cast (by decide +kernel) (excl_holds hf 1048573 h_1048573)
                                                    have hf : (Frame.mk [776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1048573,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,131071,107671,16381,1951,13] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 0 2097145).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [509] 2097145 (by decide +kernel))
                                                    have hf : (Frame.mk [776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1048573,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,131071,107671,16381,1951,13] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 0 3445471).Holds P := holds_cast (by decide +kernel) (extend_holds C hf [] 3445471 (by decide +kernel))
                                                    by_cases h_3445471 : 3445471 ∈ P
                                                    · have hf : (Frame.mk [3445471,776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [1048573,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [3445471,776221,524287,131071,16381,1951,13] 4513227454787991313603733043198637893592480993013236791648103295625461760 2257646178799687758885226407204159679069829278316394015963038975310856285 0 3445471).Holds P := holds_cast (by decide +kernel) (incl_holds hf 3445471 h_3445471 (by decide +kernel) (by decide +kernel))
                                                      exact chk_sound C tree_29 _ ok_29 hf
                                                    · have hf : (Frame.mk [776221,524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [3445471,1048573,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [776221,524287,131071,107671,16381,1951,13] 1309901068645454472886075708407625397505038785110787953478682542080 655250379062742875759287019743936222092662883627926055962461728835 0 3445471).Holds P := holds_cast (by decide +kernel) (excl_holds hf 3445471 h_3445471)
                                                      exact chk_sound C tree_30 _ ok_30 hf
                                                · have hf : (Frame.mk [524287,388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [776221,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [524287,388111,131071,107671,16381,1951,13] 1687534067116694029396326963687740617381417668026399604080640 844154408425877264025692450660232359202679241643714941959135 0 776221).Holds P := holds_cast (by decide +kernel) (excl_holds hf 776221 h_776221)
                                                  exact chk_sound C tree_31 _ ok_31 hf
                                              · have hf : (Frame.mk [388111,131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [524287,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [388111,131071,107671,16381,1951,13] 3218715795739543970863965918899041399729571662953185280 1610099827815447005219836560243210987880071872168707105 0 524287).Holds P := holds_cast (by decide +kernel) (excl_holds hf 524287 h_524287)
                                                exact chk_sound C tree_32 _ ok_32 hf
                                            · have hf : (Frame.mk [131071,107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [388111,249727,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [131071,107671,16381,127,1951,191,13] 8293265335108277947767566885071941603788524093440 4148554995389069119967835387925647528361916751055 0 388111).Holds P := holds_cast (by decide +kernel) (excl_holds hf 388111 h_388111)
                                              exact chk_sound C tree_33 _ ok_33 hf
                                        · have hf : (Frame.mk [107671,16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [131071,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [107671,16381,127,1951,191,13] 63272593193880294401302847939086468534763520 31651204273936027954069438609041264111526705 0 131071).Holds P := holds_cast (by decide +kernel) (excl_holds hf 131071 h_131071)
                                          exact chk_sound C tree_34 _ ok_34 hf
                                      · have hf : (Frame.mk [16381,8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [107671,71551,40063,39727,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [16381,313,127,43,1951,191,13] 587642035012633687507456422645501788160 293962202207985696743500465390321108855 0 107671).Holds P := holds_cast (by decide +kernel) (excl_holds hf 107671 h_107671)
                                        exact chk_sound C tree_35 _ ok_35 hf
                              · have hf : (Frame.mk [8191,313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [16381,15607,9931,5503,3301,2503,1663,1117,3,19,47,103] [8191,313,127,43,1951,191,13] 35871202234930636522247370445946880 17945314828642066830077557254765955 0 16381).Holds P := holds_cast (by decide +kernel) (excl_holds hf 16381 h_16381)
                                exact chk_sound C tree_36 _ ok_36 hf
                        · have hf : (Frame.mk [313,157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [8191,5503,3301,2503,1663,1117,3,19,47,103] [313,127,43,1951,191,13] 4378808866568681216094649712640 2190857627718479652066604475005 0 8191).Holds P := holds_cast (by decide +kernel) (excl_holds hf 8191 h_8191)
                          exact chk_sound C tree_37 _ ok_37 hf
            · have hf : (Frame.mk [157,127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [313,3,19,47,103] [157,127,43,1951,191,13] 13945251167416182216861941760 6999545136480765661554646885 0 313).Holds P := holds_cast (by decide +kernel) (excl_holds hf 313 h_313)
              exact chk_sound C tree_38 _ ok_38 hf
          · have hf : (Frame.mk [127,79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [157,3,19,47,103] [127,79,43,1951,191,13] 88261083338077102638366720 44583090041278762175507305 0 157).Holds P := holds_cast (by decide +kernel) (excl_holds hf 157 h_157)
            exact chk_sound C tree_39 _ ok_39 hf
        · have hf : (Frame.mk [79,43,11,1951,547,191,137,61,31,23,17,13,7,5] [127,3,19,47,103] [79,43,1951,191,13] 689539713578727364362240 351047953080935135240215 0 127).Holds P := holds_cast (by decide +kernel) (excl_holds hf 127 h_127)
          exact chk_sound C tree_40 _ ok_40 hf
      · have hf : (Frame.mk [43,11,1951,547,191,137,61,31,23,17,13,7,5] [79,3,19,47,103] [43,1951,191,13,5] 8619246419734092054528 4443644975708039686585 0 79).Holds P := holds_cast (by decide +kernel) (excl_holds hf 79 h_79)
        exact chk_sound C tree_41 _ ok_41 hf
    · have hf : (Frame.mk [11,1951,547,191,137,61,31,23,17,13,7,5] [43,3,19,47,103] [11,1951,191,13,5] 195891964084865728512 103340580830419527595 0 43).Holds P := holds_cast (by decide +kernel) (excl_holds hf 43 h_43)
      exact chk_sound C tree_42 _ ok_42 hf
  · have hf : (Frame.mk [1951,547,191,137,61,31,23,17,13,7,5] [11,3,19,47,103] [1951,191,13,5] 16324330340405477376 9394598257310866145 1 11).Holds P := holds_cast (by decide +kernel) (excl_holds hf 11 h_11)
    exact chk_sound C tree_43 _ ok_43 hf

end OMA.P_Erdos1052_z3_e7_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Erdos1052_z3_e7_H4_R1_H1.step_proof
