import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1

Proves hypothesis H1 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1`:
no unitary perfect number `n = 2 ^ m * 5 ^ 4 * (simple odd primes)` exists with `m = 2 mod 4`,
`128 <= m`, and `3 ∣ m ∨ 5 ∣ m` (giving `A = 127`).

Both cases (`5 ∣ m` forcing `2 ^ 10 + 1 = 25 * 41 ∣ 2 ^ m + 1`, and `3 ∣ m` forcing
`2 ^ 6 + 1 = 5 * 13 ∣ 2 ^ m + 1`) are closed by a certified frontier search with incremental
open-prime/ledger tracking and a Mersenne-tight tail bound, checked by the Lean kernel.
-/

namespace OMA.P_Erdos1052_z5_e4_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four kill_v5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- Section 1. Zero-allocation kernel-primitive checker.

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

def v5 (n : ℕ) : ℕ :=
  if Nat.beq (n % 125) 0 then 3
  else if Nat.beq (n % 25) 0 then 2
  else if Nat.beq (n % 5) 0 then 1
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

def Frame.setN (f : Frame) (N' : ℕ) : Frame :=
  { f with N := N' }

def Frame.incl (f : Frame) (y : ℕ) : Frame :=
  {
    X := y :: f.X
    Y := f.Y
    O := y :: filterO (y + 1) f.O
    sp := f.sp * (y + 1)
    xp := f.xp * y
    ll := f.ll - v5 (y + 1)
    N := f.N
  }

def Frame.excl (f : Frame) (y : ℕ) : Frame :=
  { f with Y := y :: f.Y }

def checkJ (f : Frame) (F : List ℕ) (N' d : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
      let w := 5 ^ j * d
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
  Nat.ble (1250 * f.xp) (626 * f.sp)

def lowOk (f : Frame) : Bool :=
  Nat.ble 5 f.N &&
    let M := nextMersenne f.X f.Y f.N
    let mz := if Nat.ble 9 f.N then f.N else 9
    Nat.blt (213016761692507478128072504252286900372082 * f.sp * (M + 1) * openNum f.N f.O * (mz + 1) ^ f.ll)
      (425352958651173079329218259289710264320000 * f.xp * (M - 3) * openDen f.N f.O * (mz - 1) ^ f.ll)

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
        !(memL p f'.X) && Nat.ble (v5 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)
  | T.b p F t1 t2, f =>
      (Nat.beq p f.N || winOk f F p) &&
        let f' := f.setN p
        !(memL p f'.X) && Nat.ble (v5 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)

-- Section 2. Context and frame invariant.

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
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
  (∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ f.X) → ¬ 5 ^ (f.ll + 1) ∣ ∏ q ∈ T, (q + 1))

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

private theorem v5_dvd (n : ℕ) : 5 ^ v5 n ∣ n := by
  unfold v5
  split_ifs with h1 h2 h3
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h3)
  · simp

private theorem incl_holds {P : Finset ℕ} {f : Frame} (h : f.Holds P) (y : ℕ)
    (hyP : y ∈ P) (hyX : y ∉ f.X) (hyll : v5 (y + 1) ≤ f.ll) : (f.incl y).Holds P := by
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
    have hmul := Nat.mul_dvd_mul (v5_dvd (y + 1)) hdvd
    rw [← pow_add, show v5 (y + 1) + (f.ll - v5 (y + 1) + 1) = f.ll + 1 by omega,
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
      f.N < 5 ^ j * d ∨ candOk f.X f.Y F N' (2 ^ (Nat.log2 (f.N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1) = true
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
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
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
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < f.ll + 1 := by
    by_contra hj
    have h1 : 5 ^ (f.ll + 1) ∣ ∏ q ∈ ({p} : Finset ℕ), (q + 1) := by
      rw [Finset.prod_singleton]
      exact (pow_dvd_pow 5 (by omega)).trans hjdvd
    exact hled {p} (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX) h1
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ f.N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  rcases hchkJ with hNd | hchkJ
  · have hd_le : d ≤ 5 ^ j * d := Nat.le_mul_of_pos_left d (by positivity)
    omega
  rcases checkJ_spec f F N' d (f.ll + 1) j hchkJ hjL with hlt | h1
  · omega
  · have hv : 2 ^ (Nat.log2 (f.N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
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

private theorem findMersenne_le_mem (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q) (hqX : q ∉ X) (hqY : q ∉ Y) :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → q ∈ l → findMersenne X Y N l ≤ q
  | [], _, hq => by simp at hq
  | m :: t, hs, hq => by
    unfold findMersenne
    split_ifs with h
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 q hqt
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exfalso
        apply h
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
        refine ⟨⟨hqN, ?_⟩, ?_⟩
        · cases hm : memL q X
          · rfl
          · exact absurd ((memL_eq_true q X).mp hm) hqX
        · cases hm : memL q Y
          · rfl
          · exact absurd ((memL_eq_true q Y).mp hm) hqY
      · exact findMersenne_le_mem X Y N q hqN hqX hqY t (List.pairwise_cons.mp hs).2 hqt

private theorem findMersenne_le_big (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q) (hqbig : 2305843009213693952 ≤ q) :
    ∀ l : List ℕ, (∀ m ∈ l, m ≤ 2305843009213693951) → findMersenne X Y N l ≤ q
  | [], _ => by
    unfold findMersenne
    split_ifs <;> omega
  | m :: t, hle => by
    unfold findMersenne
    split_ifs
    · exact (hle m List.mem_cons_self).trans (by omega)
    · exact findMersenne_le_big X Y N q hqN hqbig t (fun x hx => hle x (List.mem_cons_of_mem _ hx))

private theorem nextMersenne_le {X Y : List ℕ} {N q : ℕ} (hq : q.Prime) (hqN : N ≤ q)
    (hqX : q ∉ X) (hqY : q ∉ Y) (hpow : ∃ k, q + 1 = 2 ^ k) : nextMersenne X Y N ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have hqeq : q = 2 ^ k - 1 := by omega
  by_cases hk62 : k < 62
  · have hmem : q ∈ mersennes := hqeq ▸ mersenne_mem_of_lt_62 hk62 (hqeq ▸ hq)
    have hsort : mersennes.Pairwise (· ≤ ·) := by decide
    exact findMersenne_le_mem X Y N q hqN hqX hqY mersennes hsort hmem
  · have hbig : 2305843009213693952 ≤ q := by
      have h1 : 2 ^ 62 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      omega
    have hle : ∀ m ∈ mersennes, m ≤ 2305843009213693951 := by decide
    exact findMersenne_le_big X Y N q hqN hbig mersennes hle

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

private theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (hchk : upOk f = true) : False := by
  obtain ⟨hXP, hXn, -, -, -, -, -, hsp, hxp, -⟩ := h
  simp only [upOk, Nat.ble_eq] at hchk
  rw [hsp, hxp] at hchk
  have hF : f.X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ f.X.toFinset, p ≤ ∏ p ∈ P \ f.X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ f.X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd f.X := by
    unfold succProd
    exact List.prod_pos fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod)
        = 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, p) * (1250 * f.X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (626 * succProd f.X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (626 * succProd f.X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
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
    (h : 213016761692507478128072504252286900372082 * S * (M + 1) * ON * (mz + 1) ^ ll <
      425352958651173079329218259289710264320000 * Pi * (M - 3) * OD * (mz - 1) ^ ll) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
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
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((ON : ℚ) / OD) * (((mz : ℚ) + 1) / ((mz : ℚ) - 1)) ^ ll *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) =
      (213016761692507478128072504252286900372082 * S * (M + 1) * ON * ((mz : ℚ) + 1) ^ ll) /
        ((425352958651173079329218259289710264320000 / 2 : ℚ) * Pi * ((M : ℚ) - 3) * OD * ((mz : ℚ) - 1) ^ ll) := by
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
  have hmz_eq : (if 9 ≤ f.N then f.N else 9) = max f.N 9 := by split_ifs <;> omega
  rw [hmz_eq] at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hn5 : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∉ f.X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ f.X), f.N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hn5 hcN, C.s1 _ hc hc2 (hn5 hcN) p hp (hg p).1,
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
  set Bset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)
  have hBsub : Bset ⊆ P := fun q hq => hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ Bset, q ∉ f.X := fun q hq => hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hcardB : Bset.card ≤ f.ll := by
    by_contra hgt
    have hpow : 5 ^ Bset.card ∣ ∏ q ∈ Bset, (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact hled Bset hBsub hBX ((pow_dvd_pow 5 (by omega : f.ll + 1 ≤ Bset.card)).trans hpow)
  have hmz5 : 5 ≤ max f.N 9 := by omega
  have hBmz : (1 : ℚ) ≤ ((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ) := by
    have : (5 : ℚ) ≤ (max f.N 9 : ℕ) := by exact_mod_cast hmz5
    rw [le_div_iff₀ (by linarith)]; linarith
  have hprodB : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll := by
    have h1 : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ _q ∈ Bset, (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) fun q hq => ?_
      have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq5 := (Finset.mem_filter.mp hq).2
      have hqN := hQN q (hRQ q hqR)
      have hq2 := two_mul_le (by norm_num) (by norm_num) (C.hP q (hRP q hqR)).1 (C.hP q (hRP q hqR)).2 hq5
      exact B_anti (by omega) (max_le hqN (by omega))
    rw [Finset.prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ hBmz hcardB)
  set Cset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1)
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
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
      (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
      (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    have hAB0 : (0 : ℚ) ≤ (openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hB0 : (0 : ℚ) ≤ (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll :=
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
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd f.X : ℚ) / (f.X.prod : ℚ)) *
        ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
        (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
        (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)) ≤
        (succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3))) :=
      mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Recursive tree soundness (no stack copying).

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

-- Section 7. Certified search tree chunks.

open T in
private def tree_case5 : T :=
  (e (e (s 19 (s 31 l l) (s 31 l l))))

set_option maxHeartbeats 10000000 in
private theorem ok_case5 : chk tree_case5 (Frame.mk [313,157,79,41,3,7] [5] [] 5334282240 3342521679 1 5) = true := by
  decide +kernel

open T in
private def tree_case3_out : T :=
  (e (e l))

set_option maxHeartbeats 10000000 in
private theorem ok_case3_out : chk tree_case3_out (Frame.mk [313,157,79,13,7] [3,5] [] 444523520 353274649 2 5) = true := by
  decide +kernel

section Chunks
open T
set_option maxRecDepth 200000 in
private def tree_0 : T :=
  (e (s 757 (s 991 u (e (e (s 3967 u (e (s 8191 u (e (s 24223 (e (s 63487 (e (s 131071 (e (e l)) (e l))) (e (s
  131071 (s 253951 l l) l)))) (s 46933 (e l) (s 63487 (e l) (e l))))))))))) (s 991 (e (e (e (s 7927 (s 8191 (e
  (s 16381 (e (e (e l))) (e (e l)))) (e (e l))) (s 8191 (e (s 16381 (e (e l)) (e l))) (e l)))))) (e (e (s 3967
  (e (s 7933 (s 8191 l l) (s 8191 l l))) (e l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_0 : chk tree_0 (Frame.mk [379,31,19,11,3,313,157,79,13,7] [151,127,109,61,43,37,5] [379,31,11] 5189189763072000 2602441154640327 0 379) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_1 : T :=
  (s 607 (s 877 u (s 991 u (s 1213 u (e (s 3511 u (s 3967 u (e (s 8191 (e (s 16381 u (s 19423 u (s 37633 u (s
  63487 u (e (s 131071 (s 253951 (s 262111 u (s 507901 u (s 524287 u (s 1048447 u (d [587] (s 3596287 (s
  4194271 (s 7192573 (s 8126431 (s 9943873 u (s 16252861 u (d [1531] (s 33554167 u (s 57540583 (s 65011447 u
  (e (e (s 260045791 u (e (e (b 1272971263 [2063] (s 2147483647 (d [33601] (d [9241] (e (e (e (b 137437872127
  [3067] l l)))))) (d [33601] (e (e l)))) (s 2147483647 (d [33601] (b 5091844993 [9241] (e (e l)) (e (e l))))
  (d [33601] (s 5091844993 (e l) (e l))))))))))) (s 65011447 (e (e (e (d [1451] (s 1272971263 (s 2080366303 (s
  2147483647 (d [33601] (d [9241] l)) (d [33601] (e l))) (s 2147483647 (d [33601] (d [9241] l)) (d [33601]
  l))) (s 2080366303 (s 2147483647 (d [33601] (b 5091844993 [9241] l l)) (d [33601] l)) (s 2147483647 (d
  [33601] l) (d [33601] l)))))))) (e (e (s 260045791 (e (d [1451] l)) (e (d [1451] l))))))))))) (s 9943873 (e
  (s 32505727 (s 33554167 u (s 57540583 u (e (e (e (e (b 1272815743 [1451] l l))))))) (s 33554167 (s 57540583
  u (e (d [577] (e (e l))))) (s 57540583 (e (d [577] (e l))) (e (d [577] l)))))) (d [1531] (s 32505727 (s
  33554167 (s 57540583 (e (e l)) (e (e l))) (s 57540583 (e l) (e l))) (s 33554167 (s 57540583 (e l) (e l)) (s
  57540583 (e l) (e l))))))) (s 8126431 (s 9943873 (s 16252861 u (e (s 33554167 (s 65011447 (e (e (e (e l))))
  (e (e (s 260045791 (e l) (e l))))) (s 65011447 (e (e l)) (e (e l)))))) (s 16252861 (d [1531] (s 33554167 (e
  (e (e l))) (e (e l)))) (d [1531] (s 33554167 (s 65011447 (e l) (e l)) (s 65011447 l l))))) (s 9943873 (e (s
  32505727 (s 33554167 (e (e l)) (e l)) (s 33554167 (e l) (e l)))) (d [1531] (s 32505727 (s 33554167 (e l) (e
  l)) (s 33554167 (e l) (e l))))))) (s 7192573 (s 8126431 (s 9943873 (s 16252861 (e (s 57540583 (s 67108351 (e
  l) (e l)) (s 67108351 (e l) (e l)))) (e (s 57540583 l l))) (s 16252861 (d [1531] (s 57540583 l l)) (d [1531]
  (s 57540583 l l)))) (s 9943873 (e (s 32505727 l l)) (d [1531] (s 32505727 l l)))) (s 8126431 (s 9943873 (s
  16252861 (e (e l)) (e l)) (s 16252861 (d [1531] l) (d [1531] l))) (s 9943873 (e l) (d [1531] l))))) (s
  4194271 (s 8126431 (s 9943873 (s 16252861 (e l) (e l)) (s 16252861 (d [1531] l) (d [1531] l))) (s 9943873 (e
  l) (d [1531] l))) (s 8126431 (s 9943873 (s 16252861 l l) (s 16252861 l l)) (s 9943873 (e l) (d [1531]
  l)))))))))) (s 262111 (e (s 524221 u (s 524287 u (s 602143 u (e (e (s 3596287 (b 4194271 [1567] (s 7192573
  (e (e (b 33554167 [761] (s 57540583 l l) (s 57540583 l l)))) (e (e l))) (s 7192573 (s 8126401 (e (s 16252801
  (e l) (e l))) (e (e l))) (s 8126401 (e l) (e l)))) (b 4194271 [1567] (e (e l)) (s 8126401 (e l) (e
  l)))))))))) (e (s 524287 (s 602143 (s 1048447 (s 1048573 u (s 2096893 u (s 3596287 u (s 4194271 u (e (e (s
  16777183 (e (s 67108351 l l)) (e (s 67108351 l l))))))))) (s 1048573 (e (s 3596287 u (s 4194271 u (e (d
  [1531] (e (e l))))))) (e (s 3596287 (s 4194271 (s 7192573 (e (b 16777183 [1531] (s 33554167 l l) (s 33554167
  l l))) (e (b 16777183 [1531] l l))) (s 7192573 (e l) (e l))) (s 4194271 (e (d [1531] l)) (e (d [1531]
  l))))))) (s 1048447 (s 1048573 (s 2096893 (s 3596287 (b 4194271 [1567] u (s 7192573 (s 8126401 u (e (e (s
  57540583 (s 67108351 u (e (s 260046847 (e (e (b 1272971263 [8941] (s 2147477503 (s 2147483647 (d [21407] l)
  (d [21407] l)) (s 2147483647 (d [21407] l) (d [21407] l))) (s 2147477503 (s 2147483647 (s 2545923103 l (d
  [9241,21407] l)) (s 2545923103 l l)) (s 2147483647 (s 2545923103 l (d [9241,21407] l)) (s 2545923103 l
  l)))))) (s 520029463 (e (b 1272971263 [8941] (s 2147477503 (s 2147483647 l l) (s 2147483647 l l)) (s
  2147477503 l l))) (e (b 1272971263 [8941] (s 2147477503 l l) (s 2147477503 l l))))))) (s 67108351 (e (s
  260046847 (e (s 536866807 (d [1451] (s 1272971263 (s 2147477503 (s 2147483647 (d [21407] l) (d [21407] l))
  (s 2147483647 (d [21407] l) (d [21407] l))) (s 2147477503 (s 2147483647 (d [21407] l) l) (s 2147483647 (d
  [21407] l) l)))) (d [1451] (s 1272971263 (s 2147477503 (s 2147483647 l l) (s 2147483647 l l)) (s 2147477503
  l l))))) (s 520029463 (s 536866807 (d [1451] (s 1272971263 (s 2147477503 l l) (s 2147477503 l l))) (d [1451]
  (s 1272971263 (s 2147477503 l l) (s 2147477503 l l)))) (s 536866807 (d [1451] (s 1272971263 (s 1783758103 l
  l) (s 1783758103 l l))) (d [1451] (s 1272971263 l l)))))) (e (s 260046847 (e (d [1451] l)) (s 520029463 l
  l)))))))) (s 8126401 (e (s 16252801 u (e (e (e (e l)))))) (e (e (e (s 67108351 (e l) (e l)))))))) (b 4194271
  [1567] (e (e (s 27871231 (s 33554167 (e (e l)) (e l)) (s 33554167 (s 66085303 l (d [7417] l)) (s 66085303 l
  l))))) (s 8126401 (e (s 16252801 (e (e l)) (e l))) (e (s 27871231 l l))))) (s 3596287 (b 4194271 [1567] (s
  7192573 (e (e (s 33554167 (s 57540583 l l) (s 57540583 l l)))) (e (e (s 33554167 l l)))) (s 7192573 (s
  8126401 (e (s 16252801 (e l) (e l))) (e (e l))) (s 8126401 (e (s 16252801 (e l) (e l))) (e (e l))))) (b
  4194271 [1567] (e (e (s 27871231 l l))) (s 8126401 (e l) (e l))))) (s 2096893 (s 3596287 (b 4194271 [1567]
  (s 7192573 (e (s 16777183 l l)) (e l)) (s 7192573 (s 8126401 (e l) (e l)) (s 8126401 (e l) (e l)))) (b
  4194271 [1567] (e (e l)) (s 8126401 l (e l)))) (s 3596287 (b 4194271 [1567] (s 7192573 (e l) (e l)) (s
  7192573 (s 8126401 l l) (s 8126401 l l))) (b 4194271 [1567] (e l) (s 8126401 l l))))) (s 1048573 (e (s
  3596287 (b 4194271 [1567] (s 7192573 (b 9943873 [1321] l l) (b 9943873 [1321] l l)) (s 7192573 (b 8126401
  [1321] l l) (b 8126401 [1321] l l))) (b 4194271 [1567] (d [1321] l) (b 8126401 [1321] l l)))) (e (s 3596287
  (b 4194271 [1567] (s 7192573 l l) (s 7192573 l l)) (b 4194271 [1567] (d [1321] l) (b 8126401 [1321] l
  l))))))) (s 602143 (s 1048447 (e (s 2096893 (s 3596287 (s 4194271 (s 7192573 l l) (s 7192573 l l)) (s
  4194271 (e l) (e l))) (s 3596287 (s 4194271 l l) (s 4194271 l l)))) (e (s 3596287 l l))) (s 1048447 (e (s
  2096893 (s 3596287 l l) (s 3596287 l l))) (e (s 3596287 l l)))))))) (s 253951 (s 262111 (s 507901 (s 524221
  (s 524287 u (e (e (s 3596287 (e (s 7192573 (e (d [1447] l)) (e (d [1447] l)))) (e (e l)))))) (s 524287 (e (s
  1048573 u (e (s 3596287 (e (s 7192573 (e (s 16777183 (d [761] (s 57540583 l l)) (d [761] l))) (e (s 16777183
  (d [761] l) (d [761] l))))) (e (e l)))))) (e (e (s 3596287 l l))))) (s 524221 (s 524287 (e (s 1048573 u (d
  [587] (s 3596287 (e (s 7192573 (s 8126431 (e (s 16252861 (b 16777183 [1447] (e (s 57540583 (e l) (e l))) (e
  (s 57540583 l l))) (b 16777183 [1447] (e (s 57540583 l l)) (e (s 57540583 l l))))) (e (b 16777183 [1447] (s
  32505727 l l) (s 32505727 l l)))) (s 8126431 (e (s 16252861 (b 16777183 [1447] (e (e l)) (e l)) (b 16777183
  [1447] (e l) (e l)))) (e (b 16777183 [1447] (s 32505727 l l) (s 32505727 l l)))))) (e (s 8126431 (e l) (e
  l))))))) (e (d [587] (s 3596287 l l)))) (s 524287 (e (s 1048573 (d [587] (s 3596287 (e l) (e l))) (d [587]
  (s 3596287 (e l) (e l))))) (e (d [587] l))))) (s 507901 (s 524287 (s 1048447 (s 1048573 (s 2096893 (s
  3596287 (e l) (e l)) (s 3596287 (e l) (e l))) (s 2096893 (s 3596287 l l) (s 3596287 l l))) (s 1048573 (e (s
  3596287 l l)) (e (s 3596287 l l)))) (s 1048447 (e l) (e l))) (s 524287 (s 1048447 (s 1048573 (b 2096893
  [587] (s 3596287 l l) (s 3596287 l l)) (b 2096893 [587] l l)) (s 1048573 (d [587] l) (d [587] l))) (s
  1048447 l l)))) (s 262111 (e (s 524221 (s 524287 (s 602143 (s 1048573 (e (s 3596287 (e l) (e l))) (e (s
  3596287 l l))) (s 1048573 (e (s 3596287 l l)) (e (s 3596287 l l)))) (s 602143 (e (e l)) (e (e l)))) (s
  524287 (s 602143 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 602143 (e l) (e l))))) (e (s 524287 (s
  602143 (s 1048447 l l) (s 1048447 l l)) (s 602143 l (s 1048447 l l))))))))))))) (e (s 19423 (e (s 63487 (e
  (s 131071 (s 155383 l l) l)) (e l))) (s 37633 (e l) (s 63487 l l)))))))))))) (s 877 (s 991 u (s 1753 (e (s
  3967 u (e (s 8191 u (e (e (s 63487 (e (s 131071 (e l) l)) (s 75391 (s 131071 l l) (s 131071 l l))))))))) (e
  (s 3967 (e (s 7933 (s 8191 (e (s 16381 (e (s 63463 (e (s 131071 (s 133303 (e l) (e l)) (s 133303 l (e l))))
  (e (s 131071 (s 133303 l (e l)) l)))) (e (s 63463 (e l) (e l))))) (e (e l))) (s 8191 (e (s 16381 (e (e l))
  (e (e l)))) (e (e l))))) (e (s 8191 (e (s 16381 (e l) (e l))) (e l))))))) (s 991 (e (s 3511 (e (s 7927 (s
  8191 (e (s 16381 (s 28087 (e (e l)) (e l)) (s 28087 (e l) (e l)))) (e (s 28087 l l))) (s 8191 (e (s 16381 (s
  28087 (s 37657 l l) (s 37657 l l)) (s 28087 l l))) (e l)))) (e (s 7927 (s 8191 (e l) l) (s 8191 (e l) l)))))
  (e (s 3511 (s 3967 (e (s 7933 (s 8191 l l) (s 8191 l l))) (e l)) (s 3967 (e l) (e l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_1 : chk tree_1 (Frame.mk [439,31,19,11,3,313,157,79,13,7] [379,151,127,109,61,43,37,5] [439,31,19] 6008535515136000 3014437115797107 0 439) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_2 : T :=
  (s 1213 u (s 1237 u (e (e (s 4951 (s 8191 (s 9901 (s 16381 (s 19423 (s 19801 (e (e l)) (e l)) (s 19801 (e l)
  (e l))) (s 19423 (s 19801 (e l) (e l)) (s 19801 (e l) (e l)))) (s 16381 (s 19423 l l) (s 19423 l l))) (s
  9901 (s 19423 l l) (s 19423 l l))) (s 8191 (e l) l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_2 : chk tree_2 (Frame.mk [619,607,31,19,11,3,313,157,79,13,7] [439,379,151,127,109,61,43,37,5] [619,607,11] 5147676244967424000 2580007974555340329 0 619) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_3 : T :=
  (s 991 (s 1213 (s 1279 u (s 1759 (e (s 3517 u (e (s 7927 u (s 8191 u (s 14071 u (e (e (e (s 131071 (e (e (s
  524287 u (s 900607 (e (s 1801213 u (s 2029567 u (e (s 4194271 u (e (e (s 28819423 (e (s 67108351 u (e (s
  153866623 u (e (e (s 635961343 (d [5879,8941] (s 2147483647 (d [1783] (d [9241] (d [9851] l))) (d [1783] (e
  l)))) (d [5879,8941] (s 2147483647 (d [1783,4159] (d [9241] l)) (d [1783,4159] l)))))))))) (e (s 67108351 (e
  (s 153866623 (e (s 536866807 l l)) (e (s 536866807 l l)))) (e (s 153866623 (e l) (e l))))))))))))) (e (s
  2029567 (e (s 4194271 (e (e (e l))) (e (e l)))) (s 3486337 (s 4194271 (e (e l)) (e l)) (s 4194271 (e (e l))
  (e l))))))))) (e (e (s 524287 (s 900607 (s 1048573 (s 1801213 l l) (s 1801213 l l)) (s 1048573 (s 2029567 l
  l) (s 2029567 l l))) (s 900607 l l)))))))))))))) (e (s 5119 (s 7927 (s 8191 (e (s 16381 (e (e (e (s 131071
  (e l) (e l))))) (e (e (e l))))) (e (e (e l)))) (s 8191 (e (s 16381 (e (e l)) (e (e l)))) (e (e l)))) (s 7039
  (s 7927 (s 8191 (e (s 16381 (e (s 56311 (e l) (e l))) (e (s 56311 l l)))) (e (e l))) (s 8191 (e (s 16381 (e
  (s 56311 l l)) (e l))) (e l))) (s 7927 (s 8191 (e (s 16381 (s 20479 (e (e l)) (e (e l))) (s 20479 (e l) (e
  l)))) (e (s 20479 l l))) (s 8191 (e (s 16381 (s 19819 (e l) (s 20479 (e l) (e l))) (s 19819 l (s 20479 (e l)
  (e l))))) (e l)))))))) (s 1279 (e (s 2557 (e (s 5113 (s 7927 u (s 8191 u (e (s 19423 u (e (s 40903 (e (s
  131071 (e (s 427327 u (s 524287 u (e (s 1799731 (s 2029567 u (e (s 4194271 (e (e (e (s 33554167 (e l) (e
  l))))) (e (e (e l)))))) (s 2029567 (d [743] (s 4194271 (d [743] (e (s 27348991 (s 33554167 (s 64946143 l l)
  (s 64946143 l l)) (s 33554167 (s 64946143 l l) (s 64946143 l l))))) (d [743] (e (s 27348991 l l))))) (d
  [743] (s 4194271 (d [743] (e l)) (d [743] (e l)))))))))) (e (s 427327 (s 524287 (d [757] (s 1048573 (s
  2029567 (e l) (e l)) (s 2029567 l l))) (d [757] l)) (s 524287 (e (s 1048573 (s 1799731 l l) (s 1799731 l
  l))) (e l)))))) (e (s 131071 (e (s 427327 (s 524287 l l) (s 524287 l l))) (e (s 427327 l l)))))))))) (s 7927
  (s 8191 u (e (s 19423 (e (e (s 112507 (s 131071 (s 155383 (e (s 524287 l l)) (e l)) (s 155383 (e l) (e l)))
  (s 131071 (s 155383 (e (s 524287 l l)) (e l)) (s 155383 (e l) (e l)))))) (e (e (s 112507 l l)))))) (s 8191
  (e (s 16381 (s 19423 u (e (e (s 112507 (s 131071 (e (e l)) (e (e l))) (s 131071 (e (s 427327 l l)) (e (s
  427327 l l))))))) (s 19423 (e (e (s 112507 (s 131071 (s 155383 (s 262111 (e l) (e l)) (s 262111 (e l) (e
  l))) (s 155383 (s 262111 l l) (s 262111 l l))) (s 131071 (s 155383 (s 262111 (e l) (e l)) (s 262111 (e l) (e
  l))) (s 155383 (s 262111 l l) (s 262111 l l)))))) (e (e (s 112507 l (s 131071 l l))))))) (e (s 19423 (e (e
  l)) (e (e l)))))))) (e (s 7927 (s 8191 (e (s 16381 (s 19423 (e (s 40927 (e l) (e l))) (e l)) (s 19423 (e l)
  (e l)))) (e (s 19423 l l))) (s 8191 (e (s 16381 (s 19423 (e l) (e l)) (s 19423 (e l) (e l)))) (e l)))))) (s
  1759 (e (s 3517 (e (s 7927 (s 8191 (e (s 16381 (s 19423 (e (e l)) (e l)) (s 19423 (e l) (e l)))) (e l)) (s
  8191 (e (s 16381 (s 19423 (e l) (e l)) (s 19423 (e l) (e l)))) (e l)))) (e (s 7927 (s 8191 (s 14071 l l) l)
  (s 8191 (s 14071 l l) l))))) (e (s 5119 (s 7927 (s 8191 (e l) l) (s 8191 l l)) (s 7039 l (s 7927 (s 8191 l
  l) (s 8191 l l)))))))) (s 1213 (s 1279 (e (s 2557 (s 3967 (s 5113 u (s 7933 (s 8191 u (e (e (s 63463 (s
  112507 (s 131071 (e (e (s 524287 (e (s 1048573 u (e (s 4194271 (e (e l)) (e (e l)))))) (e (e (s 4194271 l
  l)))))) (e (e (s 524287 (e l) (e l))))) (s 131071 (e (e (s 524287 (e (s 1048573 (e l) (e l))) (e l)))) (e (e
  (s 524287 l l))))) (s 112507 (s 131071 (e (e (s 524287 (s 1015423 l l) l))) (e (e l))) (s 131071 (e (s
  349051 (s 524287 l l) (s 524287 l l))) (e (s 349051 l l)))))))) (s 8191 (e (s 16381 u (e (e (s 112507 (s
  126943 (s 131071 (s 262111 (e (s 524221 (s 524287 (e (s 1048573 (e l) (e l))) (e (e l))) (s 524287 (e (s
  1048573 (e l) (e l))) (e l)))) (e (s 524287 (s 1048447 l l) (s 1048447 l l)))) (s 262111 (e (s 524221 (s
  524287 (e l) l) (s 524287 (e l) l))) (e (s 524287 l l)))) (s 131071 (s 262111 (e (s 524221 (s 524287 (e l)
  (e l)) (s 524287 (e l) (e l)))) (e (s 524287 (s 1048447 l l) l))) (s 262111 (e l) (e l)))) (s 126943 (s
  131071 (s 262111 (e (s 524221 (s 524287 (e l) (e l)) (s 524287 (e l) (e l)))) (e (s 524287 (s 1048447 l l)
  l))) (s 262111 (e l) (e l))) (s 131071 (s 262111 (e (s 524221 (s 524287 l l) (s 524287 l l))) (e l)) (s
  262111 (e l) (e l))))))))) (e (e (e l)))))) (s 5113 (s 8191 (e (s 16381 (e (s 40903 (s 63487 u (e (s 131071
  (s 253951 u (s 300823 u (s 349183 u (s 524287 (s 720763 u (b 1048573 [683] u (s 1654531 u (s 1799731 u (d
  [743,1171] (b 4194271 [1567] (s 4813183 (d [743] (s 16777183 u (s 33548287 u (s 33554167 u (s 38505463 u (e
  (d [1381] (e (e (s 738197503 (e l) (s 1476392191 l l))))))))))) (s 5586943 (e (s 16777183 u (s 33548287 (s
  33554167 u (e (e (e (e (s 635961343 (d [1483] l) (d [1483,4787] l))))))) (s 33554167 (e (d [1381] (e (e (s
  635961343 (s 1073733343 l l) (s 1073733343 l l)))))) (e (d [1381] (e (e l)))))))) (s 6618127 (e (s 16777183
  (s 33548287 u (s 33554167 u (e (d [1381] (e (e (e l))))))) (s 33548287 (s 33554167 (e (e (e (e (d [1483]
  l))))) (e (e (e l)))) (s 33554167 (e (d [1381] (e l))) (e (d [1381] (e l))))))) (d [743] (s 13663231 (s
  16249951 (s 16777183 (s 33554167 (e (e (e (e (e (s 1073733343 (d [9689] (s 2147483647 u (e (s 8319974911 (e
  (d [3209] (d [33773] (e l)))) (e (d [3209] (s 33279899647 (d [33773] l) (d [33773] l)))))))) (d [9689] (s
  2147483647 (e (b 8319974911 [9241] (e (d [3209] l)) (e (d [3209] l)))) (e (s 8319974911 (e l) (e
  l))))))))))) (e (e (e (e l))))) (s 33554167 (e (e (e l))) (e (e l)))) (s 16777183 (s 33548287 (s 33554167 (e
  (e (s 162303103 (e (e l)) (s 260046847 (e l) (e l))))) (e (e (s 162303103 (e l) (s 260046847 l l))))) (s
  33554167 (d [4027] (d [1381] (s 162303103 (e l) (s 260046847 l l)))) (d [4027] (d [1381] l)))) (s 32505793
  (s 33548287 (s 33554167 (e (e (e l))) (e (e l))) (s 33554167 (e (d [1381] l)) (e (d [1381] l)))) (s 33548287
  (s 33554167 (e (e l)) (e (e l))) (s 33554167 (d [4027] (d [1381] l)) (d [4027] (d [1381] l))))))) (s
  16249951 (s 16777183 (s 33554167 (e (e (e l))) (e (e l))) (s 33554167 (e (e l)) (e (e l)))) (s 16777183 (s
  33548287 (s 33554167 (s 55791691 (e (e l)) (s 89391103 (e l) (s 105890047 l (s 162303103 l l)))) (s 55791691
  (e l) (s 89391103 (e l) (s 105890047 l l)))) (s 33554167 (s 55791691 (e l) (b 89391103 [4027] (d [1381] l)
  (s 105890047 l l))) (s 55791691 (e l) (b 89391103 [4027] l l)))) (s 32505793 (s 33548287 (s 33554167 (e (e
  l)) (e (e l))) (s 33554167 (e (d [1381] l)) (e l))) (s 33548287 (s 33554167 (s 55791691 (e l) (s 89391103 l
  l)) (s 55791691 l (s 89391103 l l))) (s 33554167 (s 55791691 l (b 89391103 [4027] l l)) (s 55791691 l (b
  89391103 [4027] l l)))))))))))) (s 4813183 (d [743] (s 16777183 (s 33548287 (s 38505463 (s 67108351 (e l) (d
  [683] l)) (s 67108351 (e l) (d [683] l))) (s 38505463 (s 67108351 (d [1381] l) (d [683,1381] l)) (s 67108351
  l l))) (s 33548287 (s 38505463 (s 67108351 l l) (s 67108351 l l)) (s 38505463 (s 67108351 l l) (s 67108351 l
  l))))) (s 5586943 (e (s 16777183 (s 33548287 (e l) (e l)) (s 33548287 (e l) (e l)))) (s 6618127 (e (s
  16777183 (s 33548287 (e l) (e l)) (s 33548287 l l))) (b 8126401 [743] (s 13663231 (s 16252801 (s 16777183 (s
  33548287 (e (e l)) (e (e l))) (s 33548287 (e l) (e l))) (s 16777183 (s 33548287 (e l) (e l)) (s 33548287 (e
  l) (e l)))) (s 16252801 (s 16777183 (s 33548287 (e l) (e l)) (s 33548287 (e l) (e l))) (s 16777183 (s
  33548287 (e l) (e l)) (s 33548287 (e l) (e l))))) (s 13663231 (s 16249951 (s 16777183 (e (s 67108351 l l))
  (e l)) (s 16777183 (s 33548287 (e l) (d [4027] l)) (s 32505793 l l))) (s 16249951 (s 16777183 (e (s 67108351
  l l)) (e l)) (s 16777183 (s 33548287 (s 55791691 l l) (s 55791691 l l)) (s 32505793 l l)))))))))))))) (s
  720763 (e (e (b 4194271 [1567] (s 4813183 (e (e l)) (e (e l))) (s 4813183 (e (e l)) (s 8126401 (e l) (e
  l)))))) (d [683] (s 1654531 (e (s 4194271 (e l) (e l))) (s 1799731 (e (b 4194271 [1567] (s 4813183 l (e l))
  (s 4813183 l (s 8126401 l l)))) (d [743,1171] (b 4194271 [1567] (s 4813183 l (s 5586943 l l)) (s 4813183 l
  (s 5586943 l l)))))))))))) (s 253951 (e (s 507901 (s 524287 (s 720763 (s 1048573 u (e (e (e (e l))))) (s
  1048573 (s 1799731 (e (e (e (e l)))) (d [743,1171] (e (b 13663231 [743] l l)))) (s 1799731 (e (e l)) (d
  [743,1171] (e l))))) (s 720763 (e (e (e l))) (e (s 1799731 (e l) (d [743,1171] l))))) (s 524287 (s 720763 (s
  1048573 (d [587] (e (s 8126431 l l))) (d [587] (e l))) (s 1048573 (s 1799731 (d [587] (e l)) (d
  [587,743,1171] (e l))) (s 1799731 (d [587] l) (d [587,743,1171] l)))) (s 720763 (e (d [587] l)) (e (s
  1799731 l l)))))) (s 300823 (s 524287 (s 720763 (s 1048573 (e (s 2406583 (e l) (e l))) (e (s 2406583 l l)))
  (s 1048573 (s 1799731 (s 2406583 l l) (s 2406583 (d [743] l) (d [743] l))) (s 1799731 l (s 2406583 l l))))
  (s 720763 (e l) (e l))) (s 349183 (s 524287 (e (s 1048573 (e (e l)) (e l))) (e (e l))) (s 524287 (s 720763
  (s 1048573 (e l) (e l)) (b 1048573 [683] (s 1654531 l l) (s 1654531 l l))) (s 720763 (e l) (d [683]
  l))))))))) (s 63487 (e (s 131071 (e (e (s 524287 (s 720763 (s 1048573 (d [1051] l) (d [1051] l)) (s 1048573
  (d [1051] l) (d [1051] l))) (s 720763 (e l) (e l))))) (e (e (s 524287 (s 720763 l l) (s 720763 l l)))))) (e
  (s 131071 (s 253951 (e (s 507901 (s 524287 (s 720763 l l) (s 720763 l l)) (s 524287 (s 720763 l l) (s 720763
  l l)))) (s 300823 (s 524287 l l) (s 349183 (s 524287 l l) (s 524287 l l)))) (s 253951 (e l) (s 300823 l (s
  349183 l (s 524287 l l))))))))) (e (s 40903 (s 63487 (e (s 131071 (s 262111 (e l) (e l)) (s 262111 l l))) (e
  (s 131071 (s 253951 l l) (s 253951 l l)))) (s 63487 (e (s 131071 (s 262111 l l) (s 262111 l l))) (e (s
  131071 (s 253951 l l) l))))))) (e (e (s 40903 (s 63487 l l) (s 63487 l l))))) (s 8191 (e (s 16381 (e (s
  63487 l l)) (e (s 63487 l l)))) (e (e l))))) (s 3967 (e (s 7933 (s 8191 (e (s 16381 (e (s 40927 (s 63463 l
  l) (s 63463 l l))) (e (s 40927 l l)))) (e (e l))) (s 8191 (e (s 16381 (e l) (e l))) (e l)))) (e (s 8191 (e
  l) (e l)))))) (s 1759 (e (s 3517 (s 3967 (e (s 7933 (s 8191 (e (s 16381 (e (s 63463 l l)) (e (s 63463 l
  l)))) (e (e l))) (s 8191 (e (s 16381 (e l) (e l))) (e l)))) (e (s 8191 (e l) (e l)))) (s 3967 (e (s 7933 (s
  8191 (s 14071 (s 16381 (e l) (e l)) (s 16381 (e l) (e l))) (s 14071 l l)) (s 8191 (s 14071 l l) l))) (e (s
  8191 l l))))) (e (s 3967 (s 5119 (s 7933 (s 8191 (e l) l) (s 8191 (e l) l)) (s 7039 l (s 7933 (s 8191 l l)
  (s 8191 l l)))) (s 5119 (s 8191 l l) (s 7039 l (s 8191 l l))))))) (s 1279 (e (s 2557 (s 3967 (s 5113 (s 7933
  (s 8191 (e (s 16381 (s 19423 (e l) (e l)) (s 19423 (e l) (e l)))) (e l)) (s 8191 (e l) (e l))) (s 7933 (s
  8191 (e l) (e l)) (s 8191 (e l) (e l)))) (s 5113 (s 8191 (e l) l) (s 8191 (e l) l))) (s 3967 (e (s 7933 (s
  8191 l l) (s 8191 l l))) (e l)))) (s 1759 (e (s 3517 (s 3967 (e l) (e l)) (s 3967 (e l) (e l)))) (e (s 3967
  (s 5119 l l) (s 5119 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_3 : chk tree_3 (Frame.mk [607,31,19,11,3,313,157,79,13,7] [619,439,379,151,127,109,61,43,37,5] [607,31,11] 8302703620915200 4168025807036091 1 619) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_4 : T :=
  (s 619 (e (s 1237 (e (s 2473 (s 3343 (e (s 8191 l l)) (e (s 8191 l l))) (s 3343 (e l) (e l)))) (e (s 3343 l
  l)))) (s 991 (s 1279 (e (s 2557 (s 3343 (s 5113 l l) (s 5113 (s 7927 l l) (s 7927 l l))) (s 3343 (e l) (e
  l)))) (s 1759 (e l) (s 2089 l (s 3343 l l)))) (s 1279 (e (s 2557 (s 3343 l l) (s 3343 l l))) (s 1759 l (s
  2089 l (s 3343 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_4 : chk tree_4 (Frame.mk [31,19,11,3,313,157,79,13,7] [607,439,379,151,127,109,61,43,37,5] [31,19,11] 13655762534400 6866599352613 1 607) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_5 : T :=
  (s 37 (s 43 u (s 73 u (s 109 (s 127 u (e (e (e (e (e (e (s 8191 u (e (e (s 55807 u (e (s 131071 u (e (s
  516223 (s 524287 u (e (e l))) (s 524287 (e (s 1048573 (e (e (e l))) (e (e l)))) (e (e l)))))))))))))))))) (s
  127 (e (s 439 u (s 739 u (s 1279 (s 1627 u (s 2557 (e (s 5113 u (s 8191 u (s 9397 (e (s 18793 u (e (e (s
  112507 (s 131071 u (e (e (s 524287 (e (s 1048573 (e (e l)) (e l))) (e l))))) (s 131071 (e (e (s 524287 (e (s
  1048573 (e (b 4194271 [743] l l)) (e (b 4194271 [743] l l)))) (e (e l))))) (e (e (s 524287 (e l) l)))))))))
  (e (e (s 37591 (e (s 75181 (s 112507 l l) (s 112507 l l))) (e (s 112507 l l))))))))) (e (s 8191 (s 9397 (s
  16381 (s 18793 (e (s 40927 (e l) (e l))) (e (s 40927 (e l) (e l)))) (s 18793 (e (s 40927 l l)) (e l))) (s
  16381 (e (s 37591 l l)) (e l))) (s 9397 (e l) (e l)))))) (s 1627 (s 2539 (s 3253 u (s 5077 (s 8191 u (e (e
  (e (e l))))) (s 8191 (e (s 16381 (e (e (e l))) (e (e l)))) (e l)))) (s 3253 (s 5119 (s 8191 (e (s 16381 u (e
  (e (e (s 131071 (s 262111 l l) (s 262111 l l))))))) (e (e (e l)))) (s 8191 (s 10159 (s 16381 (e (e (e l)))
  (e (e l))) (s 16381 (s 20479 (e (e l)) (s 40639 l (e l))) (s 20479 (e (e l)) (s 40639 l l)))) (s 10159 (e l)
  (e l)))) (s 5119 (s 8191 (e (s 16381 (e l) (e l))) (e l)) (s 8191 (s 10159 l (s 16381 l l)) (s 10159 l
  l))))) (s 1759 (e (s 3517 (e (s 8191 (s 9397 (s 16381 (s 18793 (e (e (s 112543 l l))) (e (e l))) (s 18793 (e
  (e l)) (e l))) (s 16381 (e (s 37591 l l)) (e l))) (s 9397 (e l) (e l)))) (e (s 8191 (s 9397 l (s 14071 l l))
  (s 9397 l l))))) (s 2539 (e (s 5077 (s 8191 (e l) (e l)) (s 8191 (e l) l))) (e (s 5119 (s 8191 (s 9397 l (s
  16381 l l)) l) (s 7039 (s 8191 l l) (s 8191 l l))))))))))) (e (s 439 (e l) (s 739 l l))))))) (s 43 (e (s 127
  (s 151 u (e (s 379 (e (s 757 (e (e (s 5503 (s 8191 (e l) l) (s 8191 l l)))) (e (e (s 5503 l l))))) (s 607 (s
  859 (s 1213 (e (e (s 6871 (s 8191 l l) (s 8191 l l)))) (e (e l))) (s 1213 (s 1279 (e (s 2557 (e (s 5113 (s
  5503 (s 8191 (e l) l) (s 8191 (e l) l)) (s 5503 (s 8191 (e l) l) (s 8191 l l)))) (e (s 5503 (s 8191 l l) (s
  8191 l l))))) (s 2539 (e l) (e l))) (s 1279 (e (s 2557 (e l) (e l))) (s 2539 l (e l))))) (s 859 (e (e l)) (s
  1279 (e l) (s 2539 l l))))))) (s 151 (e (e (s 859 l (s 1279 l l)))) (e (s 379 l (s 607 l l)))))) (e (s 109
  (s 127 (s 151 (e (e l)) (e (e l))) l) (s 127 (s 151 (e (s 439 l l)) (e l)) (s 151 (e l) (e l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_5 : chk tree_5 (Frame.mk [19,11,3,313,157,79,13,7] [31,5] [19,11] 426742579200 221503204923 1 31) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_6 : T :=
  (s 31 (s 43 (s 61 (e (s 127 (s 199 (e (s 397 (s 487 u (e (e (s 1951 (e (s 5503 (s 8191 u (s 12703 u (s 15607
  u (e (e (e (s 131071 (s 249727 (e (s 524287 (e l) l)) (e (s 524287 l l))) (s 249727 (e l) (e l))))))))) (s
  8191 (s 12703 (s 15607 u (s 16381 u (e (e (e (s 131071 (s 249727 (s 262111 u (e (s 524287 (s 699007 u (s
  1048447 u (s 1048573 u (d [643] (s 4194271 (e (s 11184127 (b 16777183 [1531] (s 22368253 (s 33554167 l l) (s
  33554167 l l)) (s 22368253 l l)) (b 16777183 [1531] (s 17479327 (b 33554167 [887] l l) (b 33554167 [887] l
  l)) (s 17479327 (b 33554167 [887] l l) (b 33554167 [887] l l))))) (e (s 11184127 (b 16777183 [1531] l l) (b
  16777183 [1531] l l)))))))) (s 699007 (s 1048447 (e (s 2096893 u (e (s 4194271 (e (e (s 22368223 (s 33554167
  (e (s 127860223 l l)) (e (s 127860223 l l))) (s 33554167 (e (s 127860223 l l)) (e l))))) (e (e (s 22368223
  (e l) (e l)))))))) (e (e (s 4194271 (e (d [1531] l)) (e l))))) (s 1048447 (d [643] (s 2096893 (e (s 4194271
  (e (s 11184127 l l)) (e (s 11184127 l l)))) (e (s 4194271 (e l) (e l))))) (d [643] (e (s 4194271 (e l) (e
  l))))))))) (s 262111 (e (s 524221 (s 524287 u (s 699007 u (d [643,967] (e (s 3995647 (s 4194271 (d [2647] (s
  11184127 (d [1447] l) (b 17479327 [1447] l (s 33554167 l l)))) (d [2647] (s 11184127 (d [1447] l) (b
  17479327 [1447] l l)))) (s 4194271 (s 7928863 (e l) (s 10738303 (d [1447] l) (s 11184127 (d [1447] l) (b
  17479327 [1447] l l)))) (s 7928863 (e l) (s 10738303 l (s 11184127 l l))))))))) (s 524287 (s 699007 u (b
  1048573 [967] (d [643] (s 3995647 u (s 4194271 u (s 7928863 (e (s 17479327 u (d [761] (b 67108351 [1213] u
  (s 90166183 u (e (e (d [5197] (d [8941] (s 2147477503 (s 2147483647 (s 2727528871 (d [9241] l) (d [9241] l))
  (s 2727528871 l (e l))) (s 2147483647 (s 2727528871 (d [9241] l) (d [9241] l)) (s 2727528871 l (e
  l))))))))))))) (s 10738303 (e (s 33292033 (d [761] (e (e (e (d [5197] (e l)))))) (d [761] (s 67108351 (e (s
  206499967 (e (b 536866807 [5197] (e l) (e l))) (e (b 536866807 [5197] (e l) (e l))))) (e (s 206499967 (e l)
  (e l))))))) (s 11184127 (e (s 22368253 u (d [761] (b 67108351 [3109] (e (s 255721471 (e (s 511442941 (b
  536866807 [5197] (e l) (e l)) (b 536866807 [5197] (e l) (e l)))) (e l))) (e (s 255721471 (e l) (e l)))))))
  (s 17479327 (s 33292033 (d [761,1259,3109] (e (s 255721471 l l))) (d [761,1259,3109] (s 67108351 (e (s
  255721471 l l)) (e (s 255721471 l l))))) (b 33292033 [2819] (d [761,3109] (s 90166183 (e l) (e l))) (d
  [761,1213,2731,3109] (s 67108351 (s 90166183 (e l) (e l)) (s 90166183 (e l) (e l)))))))))))) (d [643] (s
  3995647 (s 4194271 (d [2647] (s 11184127 (s 16777183 (s 22368253 (b 33554167 [761] l l) (b 33554167 [761] l
  l)) (s 22368253 (b 33554167 [761] l l) (b 33554167 [761] l l))) (s 16777183 (s 17479327 (b 33554167 [761] l
  l) (b 33554167 [761] l l)) (s 17479327 (b 33554167 [761] l l) (b 33554167 [761] l l))))) (d [2647] (s
  11184127 (s 16777183 l l) (s 16777183 (s 17479327 l l) (s 17479327 l l))))) (s 4194271 (s 7928863 (e (s
  16777183 l l)) (s 10738303 (s 16777183 l l) (s 11184127 (s 16777183 l l) (s 16777183 l l)))) (s 7928863 (e
  l) (s 10738303 (s 16777183 l l) (s 11184127 l (s 16777183 l l))))))))) (s 699007 (d [967] (e (s 3995647 (s
  4194271 (d [2647] (e l)) (d [2647] l)) (s 4194271 (e l) (e l))))) (d [643,967] (e (s 3995647 (s 4194271 l l)
  (s 4194271 l l)))))))) (e (s 524287 (s 699007 (b 1048447 [967] (s 1048573 (s 2096893 (s 3995647 (s 4194271
  (d [2647] (e (s 22368223 l l))) (d [2647] (e l))) (s 4194271 (e (e l)) (e (e l)))) (s 3995647 (s 4194271 (d
  [2647] (e l)) (d [2647] (e l))) (s 4194271 (e (e l)) (e l)))) (s 2096893 (s 3995647 (s 4194271 (d [2647] l)
  (d [2647] l)) (s 4194271 (e l) (e l))) (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271 (e l) (e
  l))))) (s 1048573 (e (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271 (e l) (e l)))) (e (s
  3995647 l l)))) (b 1048447 [967] (s 1048573 (b 2096893 [643] (s 3995647 (s 4194271 (d [2647] l) (d [2647]
  l)) (s 4194271 (s 7928863 l l) (s 7928863 l l))) (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271
  (s 7928863 l l) (s 7928863 l l)))) (b 2096893 [643] (s 3995647 (s 4194271 l l) (s 4194271 l l)) (s 3995647 l
  l))) (s 1048573 (d [643] (s 3995647 l l)) (d [643] (s 3995647 l l))))) (s 699007 (b 1048447 [967] (e (s
  2096893 (s 3995647 l l) (s 3995647 l l))) (e l)) (b 1048447 [967] (d [643] l) (d [643] l))))))) (s 249727 (s
  262111 (e (s 524221 (s 524287 (s 699007 (s 1048573 (e (e (e (d [1447] (s 22368223 (e l) (e l)))))) (e (e (e
  l)))) (s 1048573 (d [643] (e (e l))) (d [643] (e (e l))))) (s 699007 (e (e l)) (d [643] (e l)))) (s 524287
  (s 699007 (s 1048573 (e (e (e l))) (e (e l))) (s 1048573 (d [643] (e l)) (d [643] (e l)))) (s 699007 (e (e
  l)) (d [643] (e l)))))) (e (s 524287 (s 699007 (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s
  1048573 (e l) (e l))) (s 1048447 (s 1048573 (b 2096893 [643] l l) (b 2096893 [643] l l)) (s 1048573 (d [643]
  l) (d [643] l)))) (s 699007 (s 1048447 l l) (s 1048447 l l))))) (s 262111 (e (s 524221 (s 524287 (s 699007
  (b 1048573 [967] (e (s 3995647 l l)) (e l)) (b 1048573 [967] (d [643] l) (d [643] l))) (s 699007 (d [967] l)
  (d [643,967] l))) (s 524287 (s 699007 (b 1048573 [967] (e l) (e l)) (b 1048573 [967] (d [643] l) (d [643]
  l))) (s 699007 (d [967] l) (d [643,967] l))))) (e (s 524287 (s 699007 (b 1048447 [967] l l) (b 1048447 [967]
  l l)) (s 699007 l l))))))))))) (s 15607 (s 16381 u (e (s 34141 u (e (s 131071 (s 262111 (s 499423 (s 524221
  (s 524287 (s 699007 (s 1048573 (e l) (e l)) (s 1048573 (s 1613407 l l) (s 1613407 l l))) (s 699007 l (e l)))
  (s 524287 (s 699007 (s 1048573 l l) (s 1048573 l l)) (s 699007 l (e l)))) (s 524221 (s 524287 (s 699007 (s
  1048573 l l) (s 1048573 l l)) (s 699007 l (e l))) (s 524287 (s 699007 (s 1048573 l l) (s 1048573 l l)) (s
  699007 l l)))) (s 499423 (s 524287 (s 699007 l (s 1048447 l l)) (s 699007 l l)) (s 524287 (s 699007 l l) (s
  699007 l l)))) (s 262111 (s 499423 (s 524221 (s 524287 l l) (s 524287 l l)) (s 524221 (s 524287 l l) (s
  524287 l l))) (s 499423 l l))))))) (s 16381 (e (s 34141 (e (s 68281 u (s 131071 u (s 249727 u (s 273127 u (s
  524287 (d [967] (s 1048573 u (e (s 3995647 (e (d [2647,2833] l)) (s 7928863 (e l) (d [2833] l)))))) (d [967]
  (e (s 3995647 l l))))))))) (e (s 131071 (s 249727 (e (s 524287 (s 699007 l (s 1048573 l l)) (s 699007 l l)))
  (e (s 524287 (s 699007 l l) l))) (s 249727 (e l) (e l)))))) (e (s 34141 (e (s 68281 (s 131071 (s 249727 (s
  262111 (e l) (e l)) (s 262111 (e l) (e l))) (s 249727 l l)) (s 131071 (s 249727 l l) (s 249727 l l)))) (e (s
  131071 (s 249727 l l) l))))))) (s 12703 (s 15607 (e (e (e (s 131071 (e l) l)))) (e (e (e l)))) (s 15607 (e
  (s 34141 (e l) (e l))) (e (s 34141 l (e l)))))))) (e (s 5503 (s 8191 (s 12703 (s 15493 (s 16381 (e (e l)) (e
  l)) (s 16381 (s 31231 (e l) (e l)) (s 31231 (e l) (e l)))) (s 15493 (s 16381 (e l) (e l)) (s 16381 (s 31231
  l l) (s 31231 l l)))) (s 12703 (s 15493 l (e l)) (s 15493 l (e l)))) (s 8191 (s 12703 (s 15493 l (s 16381 (s
  20983 l l) (s 20983 l l))) (s 15493 l (s 16381 (s 20983 l l) (s 20983 l l)))) (s 12703 l l)))))))) (s 487 (e
  (e (e (s 5503 (s 6367 (s 8191 (s 15583 l l) (s 15583 l l)) (s 8191 (s 15583 l l) l)) (s 6367 (s 8191 (s
  15583 l l) l) (s 8191 (s 15583 l l) l)))))) (e (e (s 1951 (e l) (e l))))))) (e (s 487 (s 859 (s 1279 (e l)
  (s 2539 l l)) (s 1279 (s 2539 l l) (s 2539 l l))) (s 859 (s 1279 l l) (s 1279 (s 1951 l l) (s 1951 l l))))))
  (s 199 (e (s 397 (s 487 (e (e l)) (e l)) (s 487 (e l) (e l)))) (e (s 487 (s 859 l l) (s 859 l l)))))) (e (s
  127 (s 199 (e (s 397 (e l) (e l))) (e (s 619 l l))) (s 199 l (e l))))) (s 61 (s 109 (s 127 (e (s 487 l l))
  (e l)) (s 127 (s 199 (e l) (e l)) (s 199 l (e l)))) (s 109 (s 127 (e l) l) (s 127 (s 199 l (e l)) (s 199 l
  l))))) (s 43 (e (s 127 l l)) (e (s 109 l l))))

set_option maxHeartbeats 40000000 in
private theorem ok_6 : chk tree_6 (Frame.mk [11,3,313,157,79,13,7] [19,5] [11] 21337128960 11658063417 2 19) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_7 : T :=
  (e (s 457 u (s 487 u (e (s 1831 (s 1951 (e (e (s 8191 (s 15607 u (s 16381 u (e (e (e (s 131071 (s 249727 (s
  262111 (e (s 524221 (s 524287 l l) (s 524287 l l))) (e l)) (s 262111 (e l) (e l))) (s 249727 l l))))))) (s
  15607 (e (e (e l))) (e (e l)))))) (e (s 4513 (s 8191 (e (s 16381 (e l) (e l))) (e l)) (s 8191 (e l) (e
  l))))) (s 1951 (e (e (s 8191 (s 15607 l l) (s 15607 l l)))) (e (s 4513 (s 8191 l l) (s 8191 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_7 : chk tree_7 (Frame.mk [229,61,37,31,23,19,3,313,157,79,13,7] [127,73,11,5] [229,61,37] 14799569204281344000 7420683357228181677 0 229) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_8 : T :=
  (s 733 u (s 739 u (s 1279 (e (s 2557 u (e (s 8191 u (s 11743 u (s 15583 u (e (s 36037 u (s 40927 (e (s 81853
  u (s 108631 u (s 131071 u (e (e (s 524287 u (e (e (e (e (e l)))))))))))) (e (s 108631 (s 131071 (e (e (s
  524287 (e (s 1048573 (e l) (e l))) (e l)))) (e (e (s 524287 l l)))) (s 131071 (e (s 378583 (s 524287 (e l)
  l) (s 524287 (e l) (e l)))) (e (s 378583 l (s 524287 l l))))))))))))))) (e (e (s 5119 (s 8191 (s 11743 (s
  15583 (s 16381 (e (e l)) (e l)) (s 16381 (e l) (e l))) (s 15583 (s 16381 (e l) (e l)) (s 16381 (e l) (e
  l)))) (s 11743 (s 15583 l l) (s 15583 l l))) (s 8191 (s 9739 (s 11743 (s 16381 l l) (s 16381 l l)) (s 11743
  (s 11839 l (s 15583 (s 16381 (s 20479 l l) (s 20479 l l)) (s 16381 (s 20479 l l) (s 20479 l l)))) (s 11839 l
  (s 15583 l l)))) (s 9739 l (s 11743 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_8 : chk tree_8 (Frame.mk [487,367,61,37,31,23,19,3,313,157,79,13,7] [229,127,73,11,5] [487,367,37] 11555503634702873395200 5791665134297099052177 1 487) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_9 : T :=
  (e (s 1951 u (e (e (s 8191 (e (s 16381 u (s 31231 u (e (e (s 131071 (s 262111 (s 357703 (s 524221 (s 524287
  (e (s 1048573 (e (s 2861623 (s 4194271 (e (d [1447] (s 22892983 l l))) (e (d [1447] l))) (s 4194271 (e (d
  [1447] l)) (e (d [1447] l))))) (e (s 2861623 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))))) (e (e l)))
  (s 524287 (e (s 1048573 (e (s 2861623 (s 4194271 l l) (s 4194271 l l))) (e (s 2861623 l l)))) (e (e l)))) (s
  499711 (s 524221 (s 524287 (e (s 1048573 (d [1103] (s 4194271 (e l) (e l))) (d [1103] (s 4194271 (e l) (e
  l))))) (e (d [1103] (s 4194271 l l)))) (s 524287 (e (s 1048573 (d [1103] (s 4194271 l l)) (d [1103] (s
  4194271 l l)))) (e (d [1103] l)))) (s 524221 (s 524287 (e (s 1048573 (s 1442527 (d [1103] (s 4194271 l l))
  (d [991,1103] (s 4194271 l l))) (s 1442527 (d [1103] l) (d [991,1103] l)))) (e (s 1442527 l (d [991,1103]
  l)))) (s 524287 (e (s 1048573 (s 1442527 (d [1103] l) (d [991,1103] l)) (s 1442527 (d [1103] l) (d
  [991,1103] l)))) (e (s 1442527 l l)))))) (s 357703 (s 524287 (s 1048447 (s 1048573 (s 2096893 l l) (s
  2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)) (s 499711 (s 524287 (s 1048447 (s 1048573 (b 2096893
  [1103] l l) (b 2096893 [1103] l l)) (s 1048573 (d [1103] l) (d [1103] l))) (s 1048447 l l)) (s 524287 (s
  1048447 (s 1048573 (s 1442527 l l) (s 1442527 l l)) (s 1048573 (s 1442527 l l) (s 1442527 l l))) (s 1048447
  l l))))) (s 262111 (s 357703 (s 524221 (s 524287 (e l) l) (s 524287 (e l) l)) (s 499711 (s 524221 (s 524287
  (e l) l) (s 524287 (e l) l)) (s 524221 (s 524287 (e l) l) (s 524287 (e l) l)))) (s 357703 (s 524287 l l) (s
  499711 (s 524287 l l) (s 524287 l l)))))))))) (e (s 31231 (e (e l)) (e l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_9 : chk tree_9 (Frame.mk [739,733,367,61,37,31,23,19,3,313,157,79,13,7] [487,229,127,73,11,5] [739,733,61] 12861654414395927691264000 6442032262016412103237377 0 739) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_10 : T :=
  (s 262111 u (s 499423 (s 524287 u (s 1048447 u (e (s 2619391 u (s 4194271 u (e (s 10477567 u (b 20952577
  [1531] (e (s 63926143 u (s 67108351 u (e (e (e (e (b 1777393663 [8941] (s 2147483647 l l) (s 2147483647 l
  l))))))))) (e (s 63926143 (s 67108351 (e (e (e l))) (e (e (s 335279617 l l)))) (s 67108351 (e (e (e l))) (e
  (e l))))))))))))) (s 524287 (s 1048447 u (s 1048573 u (e (s 2619391 u (s 4194271 u (e (s 10477567 (b
  16777183 [1531] u (s 20955133 (e (s 67108351 u (e (e (e (e (b 1777393663 [8941] (s 2147205121 (s 2147483647
  (e l) (e l)) (s 2147483647 (d [33601] l) (d [33601] l))) (s 2147205121 (s 2147483647 (e l) l) (s 2147483647
  (d [3259,33601] l) (d [3259,33601] l)))))))))) (e (s 67108351 (e (e (e l))) (e (e l)))))) (b 16777183 [1531]
  (s 20952577 (e (s 67108351 (e (e (e l))) (e (e l)))) (e (s 67108351 (e (e l)) (e (e l))))) (s 20952577 (e (s
  67108351 (e l) (e l))) (e (s 67108351 (e l) (e l)))))))))))) (s 1048447 (e (s 2096893 (s 2619391 (s 4194271
  (d [1873] (e (e (s 33554167 u (e (s 83820511 u (e (e (e (e (s 1777393663 (s 2147483647 (d [21407] l) (d
  [21407] l)) (s 2147483647 (d [21407] l) (d [21407] l))))))))))))) (d [1873] (e (e (e l))))) (s 4194271 (e (s
  10477567 (e (s 20955133 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))) (e (s 33554167 l l)))) (e (s
  10477567 (e l) (e l))))) (s 2619391 (s 4194271 (d [1873] (e (e l))) (d [1873] (e l))) (s 4194271 (e (s
  10477567 (e l) (e l))) (e (s 10477567 l l)))))) (e (s 2619391 (s 4194271 (d [1873] l) (d [1873] l)) (s
  4194271 (e l) (e l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_10 : chk tree_10 (Frame.mk [216967,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [40927,16381,2557,739,487,229,127,73,11,5] [216967,131071,15607,8191,1279] 157905665156623634289122418032555480680759296000 79079319632334750267619502774104358501186122923 0 216967) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_11 : T :=
  (s 378583 (s 499423 u (s 524221 u (s 524287 u (e (d [1103] (s 4194271 u (e (e (d [647,761] (e l)))))))))) (s
  499423 (s 524221 u (s 524287 u (s 867871 u (d [1103] (s 2619391 (s 3471487 (s 4194271 u (d [1873] (e (d
  [761] (s 63926143 l l))))) (s 4194271 (d [1873] (e (s 19396213 (s 33554167 (s 63926143 (s 83820511 l l) (s
  83820511 l l)) (s 63926143 l l)) (b 33554167 [761] (s 63926143 l l) (s 63926143 l l))))) (d [1873] (e (s
  19396213 (e l) (d [761] l)))))) (s 3471487 (s 4194271 (e (s 10477567 (e (s 20955133 (b 33554167 [761] (s
  63926143 (s 111087583 l l) (s 111087583 l l)) (s 63926143 l l)) (b 33554167 [761] (s 63926143 l l) (s
  63926143 l l)))) (e (b 33554167 [761] l l)))) (e (s 10477567 (e (s 20955133 (d [761] l) (d [761] l))) (e
  l)))) (s 4194271 (s 6057343 (e (e l)) (s 10477567 (s 19396213 l (s 20955133 (b 33554167 [761] l l) (b
  33554167 [761] l l))) (s 19396213 l (b 33554167 [761] l l)))) (s 6057343 (e (e l)) (s 10477567 (s 19396213 l
  l) (s 19396213 l l)))))))))) (s 524221 (s 524287 u (s 867871 u (d [1103] (s 2619391 (s 3471487 (s 4194271 (d
  [1873] (d [1447] (e (s 33554167 (e (s 83820511 u (s 111087583 u (e (e (e (s 1073733343 (s 1777401343 (s
  2147483647 (e (d [9241] (d [3583] l))) (e (e l))) (s 2147483647 (e (d [9241] l)) (e l))) (s 1777401343 (s
  2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (e l) (e l)))))))))) (e (s 83820511 (s 111087583 (d [4271]
  (e (e (e l)))) (d [4271] (e (e l)))) (s 111087583 (e (e (e l))) (e (e l))))))))) (d [1873] (d [1447] (e (e
  l))))) (s 4194271 (d [1873] (d [1447] (d [647] (s 33554167 (e l) (e l))))) (d [1873] (d [1447] (d [647]
  l))))) (s 3471487 (s 4194271 (e (s 10477567 (d [1447] (s 20955133 (s 33554167 (e l) (e l)) (s 33554167 l
  l))) (d [1447] (s 33554167 l l)))) (e (s 10477567 (d [1447] l) (d [1447] l)))) (s 4194271 (s 6057343 (e (d
  [647,1447] l)) (s 10477567 (d [1447] l) (d [1447] l))) (s 6057343 (e (d [647,1447] l)) (s 10477567 (d [1447]
  l) (d [1447] l))))))))) (s 524287 (s 867871 u (s 1048573 u (d [1103] (s 2619391 (s 3471487 (s 4194271 (d
  [1873] (e (s 16777183 u (b 33554167 [761] (e (s 83820511 u (s 111087583 u (e (e (d [5197] (s 1073733343 (s
  1777401343 (s 2147483647 (e (d [9241] l)) (e (e l))) (s 2147483647 (e (d [9241] l)) (e (e l)))) (s
  1777401343 (s 2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (e (d [9241] l)) (e l)))))))))) (e (s
  83820511 (s 111087583 (d [4271] (e (d [5197] (e l)))) (d [4271] (e (d [5197] l)))) (s 111087583 (e (e (d
  [5197] l))) (e (e l))))))))) (d [1873] (e (s 16777183 (d [761] (s 67108351 l l)) (d [761] (s 67108351 l
  l)))))) (s 4194271 (d [1873] (e (s 16777183 (s 19396213 (b 33554167 [647] (e (s 83820511 l l)) (e l)) (b
  33554167 [647,761] (e l) (e l))) (s 19396213 (b 33554167 [647] (e l) (e l)) (b 33554167 [647,761] (e l) (e
  l)))))) (d [1873] (e (s 16777183 (s 19396213 (d [647] l) (d [647,761] l)) (s 19396213 (d [647] l) (d
  [647,761] l))))))) (s 3471487 (s 4194271 (e (s 10477567 (s 16777183 (s 20955133 (b 33554167 [761] (e l) (e
  l)) (b 33554167 [761] (e l) (e l))) (s 20955133 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] (e l) (e
  l)))) (s 16777183 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] l l)))) (e (s 10477567 (s 16777183 (s
  20955133 (d [761] l) (d [761] l)) (s 20955133 (d [761] l) (d [761] l))) (s 16777183 (d [761] l) (d [761]
  l))))) (s 4194271 (s 6057343 (e (s 16777183 (b 33554167 [647,761] l l) (b 33554167 [647,761] l l))) (s
  10477567 (s 16777183 (s 19396213 (s 20955133 l l) (s 20955133 (b 33554167 [647,761] l l) (b 33554167
  [647,761] l l))) (s 19396213 (s 20955133 l l) (s 20955133 (b 33554167 [647,761] l l) (b 33554167 [647,761] l
  l)))) (s 16777183 (s 19396213 l (b 33554167 [647,761] l l)) (s 19396213 l (b 33554167 [647,761] l l))))) (s
  6057343 (e (s 16777183 l l)) (s 10477567 (s 16777183 l l) (s 16777183 l l))))))))) (s 867871 (e (s 2619391
  (s 4194271 (b 6942967 [1873] (e l) (e l)) (b 6942967 [1873] (e l) (e l))) (s 4194271 (s 6942967 l l) (s
  6942967 l l)))) (d [1103] (s 2619391 (s 3471487 (s 4194271 l l) (s 4194271 (d [1873] l) (d [1873] l))) (s
  3471487 (s 4194271 l l) (s 4194271 (s 6057343 l l) (s 6057343 l l))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_11 : chk tree_11 (Frame.mk [262111,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [216967,40927,16381,2557,739,487,229,127,73,11,5] [262111,131071,15607,1279,733,37] 190760709899768325424903466111819172192190464000 95533235690915640292745051052110539902862628259 0 262111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_12 : T :=
  (s 499423 (s 524287 (s 1048447 u (s 1048573 u (d [1103] (s 4194271 u (e (d [1531] (s 16777183 (e (s 63926143
  (s 67108351 (e (e (s 384303103 (s 536866807 (e l) (e l)) (s 536866807 (e l) (e l))))) (e (e (s 384303103 l
  l)))) (s 67108351 (e (e (s 384303103 l l))) (e (e l))))) (e (s 63926143 (s 67108351 (e (e l)) (e l)) (s
  67108351 (e l) (e l))))))))))) (s 1048447 (d [1103] (s 2096893 (e (s 4194271 (e (e (e l))) (e (e (e l)))))
  (e (s 4194271 (e (e l)) (e (e l)))))) (d [1103] (e (s 4194271 (e l) (e l)))))) (s 524287 (s 1048447 (s
  1048573 (b 2096893 [1103] u (e (s 4194271 u (e (e (d [647] (e l))))))) (b 2096893 [1103] (e (s 4194271 (e (e
  (s 16777183 (b 33554167 [647] l l) (b 33554167 [647] l l)))) (e (e (s 16777183 (d [647] l) (d [647] l))))))
  (e (s 4194271 (e (e l)) (e (e l)))))) (s 1048573 (d [1103] (s 4194271 (e (d [1531] l)) (e (d [1531] l)))) (d
  [1103] (s 4194271 (e l) (e l))))) (s 1048447 (d [1103] (s 2096893 (e l) (e l))) (d [1103] (e l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_12 : chk tree_12 (Frame.mk [378583,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [262111,216967,40927,16381,2557,739,487,229,127,73,11,5] [378583,131071,15607,8191,733] 275527074673017228179792050018606357149646848000 137984514070656766976389009474845254598416100027 0 378583) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_13 : T :=
  (s 524287 (s 867871 (s 1048447 (s 1048573 u (s 2096893 (s 2619391 u (s 4194271 u (s 6942967 (s 10477567 u (b
  16777183 [2719] u (e (s 63926143 (s 67108351 u (e (e (s 335279617 (e (e (s 2147483647 l l))) (e (d [8941]
  l)))))) (s 67108351 (e (e (e (s 536866807 (e (e l)) (e (e l)))))) (e (e (s 335279617 (e l) (e l))))))))) (s
  10477567 (s 16777183 (s 20955133 u (d [3779] (s 63926143 (s 67108351 u (e (e (d [601] (e (b 1777399807
  [8941] (s 2147483647 u (d [21407] (s 8182546303 (e (e (d [33773] l))) (e (e (d [33773] l)))))) (s 2147483647
  (d [21407] (b 8182546303 [9241] (e (e (d [33773] l))) (e (e (d [33773] l))))) (d [21407] (s 8182546303 (e l)
  (e l)))))))))) (s 67108351 (e (e (d [601] (s 536866807 u (e (s 1777399807 (s 2147483647 (d [21407] (d
  [761,9241] (e (d [33773] l)))) (d [21407] (d [761] (e l)))) (s 2147483647 (d [21407] (d [761,9241] (e l)))
  (d [21407] (d [761] l))))))))) (e (e (d [601] (e l)))))))) (s 20955133 (d [3779] (s 63926143 (s 67108351 u
  (e (e (d [601] (e (b 1777399807 [8941] l l)))))) (s 67108351 (e (e (d [601] (s 536866807 (e (s 1777399807 l
  l)) (e l))))) (e (e (d [601] l)))))) (d [3779] (s 63926143 (s 67108351 (e (e (d [601] l))) (e (e l))) (s
  67108351 (e (e l)) (e (e l))))))) (s 16777183 (d [3779] (s 63926143 (s 67108351 (e (e l)) (e l)) (s 67108351
  (e l) (e l)))) (d [3779] (s 63926143 (s 67108351 (e l) (e l)) (s 67108351 (e l) (e l))))))))) (s 2619391 (s
  4194271 (b 6942967 [1873] u (e (s 16777183 u (b 33554167 [3779] u (s 63926143 (s 83820511 (e (d [4271] (d
  [601] (e (s 1777399807 (s 2147483647 u (s 2682256351 u (e (s 8182546303 (s 8588877823 u (s 10729025407 u (e
  (e (d [20897] (s 137422045183 (s 137437872127 (e (e (s 686657626111 (s 1099376361463 (e (d [13367] l)) (e
  l)) (s 1099376361463 (e l) (e l))))) (e (e (s 686657626111 (s 1099376361463 l l) (s 1099376361463 l l)))))
  (s 137437872127 (e (e (s 686657626111 (s 1099374264577 l l) (s 1099374264577 l l)))) (e (e (s 686657626111 l
  l)))))))))) (s 8588877823 (s 10729025407 u (e (e (d [20897] (s 137437872127 (e (e (s 686657626111 l l))) (e
  (e l))))))) (s 10729025407 (e (e (d [20897] (s 137422045183 (s 137437872127 (e (e l)) (e (e l))) (s
  137437872127 (e (e l)) (e l)))))) (e (e (d [20897] l))))))))) (s 2147483647 (s 2682256351 u (d [9241] (s
  8182546303 (s 8588877823 (s 10729025407 u (e (e (d [20897] (s 137437872127 u (e (e (s 686657626111 (e (d
  [857,13367] (e (d [20333,500777] (s 14560431455263 l (d [6947] l)))))) (e (d [857,13367] (e (d
  [20333,500777] l)))))))))))) (s 10729025407 (e (e (d [20897] (s 137422045183 (s 137437872127 (e (e (s
  1099376361463 (d [857] l) (d [857] l)))) (e (e (s 1099376361463 l l)))) (s 137437872127 (e (e (s
  1099374264577 l l))) (e (e l))))))) (e (e (d [20897] (s 137422045183 l l)))))) (s 8588877823 (s 10729025407
  (e (e (d [20897] (s 137437872127 (e (e (e l))) (e (e l)))))) (e (e (d [20897] (s 137437872127 l l))))) (s
  10729025407 (e (e (d [20897] (s 137422045183 l l)))) (e (e (d [20897] l)))))))) (s 2682256351 (e (s
  8182546303 (s 8588877823 (e (s 21458050807 (e (d [20897] (s 137437872127 (e (e l)) (e l)))) (e (d [20897] (b
  137437872127 [758617] l l))))) (e (s 21458050807 (e (d [20897] l)) (e (d [20897] l))))) (s 8588877823 (e (s
  21458050807 (e (d [20897] l)) (e (d [20897] l)))) (e (s 21458050807 (e l) (e l)))))) (e (s 8182546303 (s
  8588877823 (s 10729025407 (e (e l)) (e (e l))) (s 10729025407 (e (e l)) (e l))) (s 8588877823 (s 10729025407
  (e (e l)) (e l)) (s 10729025407 (e l) (e l)))))))))))) (e (e (d [601] (e l))))) (s 83820511 (e (d [4271] (d
  [601] (e l)))) (e (e (d [601] l))))))))) (b 6942967 [1873] (e (b 16777183 [2719] (e (s 63926143 (s 67108351
  (s 83820511 (e (d [4271] (s 536866807 (e l) (e l)))) (e (e (s 536866807 l l)))) (s 83820511 (e (d [4271] (e
  l))) (e (e l)))) (s 67108351 (s 83820511 (e (d [4271] (s 536866807 l l))) (e (e l))) (s 83820511 (e (d
  [4271] l)) (e (e l)))))) (e (s 63926143 (s 67108351 (s 83820511 (e l) (e l)) (s 83820511 (e l) (e l))) (s
  67108351 (s 83820511 (e l) (e l)) (s 83820511 (e l) (e l))))))) (e (s 16777183 (d [3779] (s 63926143 l l))
  (d [3779] (s 63926143 l l)))))) (s 4194271 (s 6942967 (s 10477567 (b 16777183 [2719] (s 20955133 (s 33554167
  (s 63926143 (e (e (e (e l)))) (e (e (e l)))) (s 63926143 (e (e (e l))) (e (e l)))) (s 33554167 (s 63926143
  (e (e l)) (e (e l))) (s 63926143 (e (e l)) (e l)))) (s 20955133 (s 33554167 (s 63926143 (e (e l)) (e (e l)))
  (s 63926143 (e l) (e l))) (s 33554167 (s 63926143 (e l) (e l)) (s 63926143 (e l) (e l))))) (b 16777183
  [2719] (s 33554167 (s 63926143 (e l) (e l)) (s 63926143 l l)) (s 33554167 (s 63926143 l l) (s 63926143 l
  l)))) (s 10477567 (s 16777183 (s 20955133 (b 33554167 [3779] (s 63926143 (e l) (e l)) (s 63926143 l l)) (b
  33554167 [3779] (s 63926143 l l) (s 63926143 l l))) (s 20955133 (b 33554167 [3779] (s 63926143 l l) (s
  63926143 l l)) (b 33554167 [3779] (s 63926143 l l) (s 63926143 l l)))) (s 16777183 (b 33554167 [3779] (s
  63926143 l l) (s 63926143 l l)) (b 33554167 [3779] l l)))) (s 6942967 (s 10477567 (b 16777183 [2719] (s
  20955133 (e l) (e l)) (s 20955133 (e l) (e l))) (b 16777183 [2719] (e l) (e l))) (s 10477567 (s 16777183 (s
  20955133 (d [3779] l) (d [3779] l)) (s 20955133 (d [3779] l) (d [3779] l))) (s 16777183 (d [3779] l) (d
  [3779] l)))))))) (s 1048573 (e (s 2619391 (s 4194271 (b 6942967 [1873] u (e (d [1531] (b 33554167 [3779] u
  (s 63926143 (s 83820511 (e (d [4271] (d [601] (e (s 1777399807 (s 2147477503 u (s 2147483647 u (s 2682256351
  u (d [33601] (s 8182546303 (s 10729025407 (e (e (e (s 137437872127 (e (e l)) (e (e l)))))) (e (e (e (s
  137437872127 l l))))) (s 10729025407 (e (e (e l))) (e (e (e l))))))))) (s 2147477503 (s 2147483647 u (s
  2682256351 u (d [33601] (s 8182546303 (s 10729025407 (e (e (d [683] l))) (e (e (d [683] l)))) (s 10729025407
  (e (e (d [683] l))) (e (e l))))))) (s 2147483647 (s 2682256351 u (d [9241,33601] (s 8182546303 (s
  10729025407 (e (e (d [683] (s 137437872127 l l)))) (e (e (d [683] l)))) (s 10729025407 (e (e (d [683] l)))
  (e (e l)))))) (s 2682256351 (d [33601] (s 8182546303 (e (s 21458050807 (e (d [683] l)) (e l))) (e (s
  21458050807 (e l) (e l))))) (d [33601] (s 8182546303 (s 10729025407 (e l) (e l)) (s 10729025407 (e l) (e
  l)))))))))))) (e (e (d [601] (e l))))) (s 83820511 (e (d [4271] (d [601] (e l)))) (e (e (d [601] l)))))))))
  (b 6942967 [1873] (e (d [1531,2719] (e (s 63926143 (s 67108351 (s 83820511 (e l) (e l)) (s 83820511 (e l) (e
  l))) (s 67108351 (s 83820511 (e l) (e l)) (s 83820511 (e l) (e l))))))) (e (d [1531] (d [3779] l))))) (s
  4194271 (s 6942967 (s 10477567 (d [1531,2719] (s 20955133 (s 33554167 (s 63926143 (e (e l)) (e (e l))) (s
  63926143 (e l) (e l))) (s 33554167 (s 63926143 (e l) (e l)) (s 63926143 (e l) (e l))))) (b 20952577
  [1531,2719] (s 33554167 (s 63926143 l l) (s 63926143 l l)) (s 33554167 (s 63926143 l l) (s 63926143 l l))))
  (s 10477567 (d [1531] (s 20955133 (b 33554167 [3779] (s 63926143 l l) (s 63926143 l l)) (b 33554167 [3779]
  (s 63926143 l l) (s 63926143 l l)))) (b 20952577 [1531] (b 33554167 [3779] l l) (b 33554167 [3779] l l))))
  (s 6942967 (s 10477567 (d [1531,2719] (s 20955133 (e l) (e l))) (b 20952577 [1531,2719] l (e l))) (s
  10477567 (d [1531] (s 20955133 (d [3779] l) (d [3779] l))) (b 20952577 [1531] l l)))))) (e (s 2619391 (s
  4194271 (b 6942967 [1873] (e (b 16777183 [1531,2719] l l)) (e l)) (b 6942967 [1873] (e l) (e l))) (s 4194271
  (s 6942967 (s 10477567 l l) (s 10477567 l l)) (s 6942967 (s 10477567 l l) (s 10477567 l l))))))) (s 1048447
  (s 1048573 (b 2096893 [1103] (s 2619391 u (s 3471487 (s 4194271 u (e (s 10477567 u (e (e (s 63926143 (s
  67108351 (s 111087583 (e (e l)) (e (e l))) (s 111087583 (e l) (e l))) (s 67108351 (s 111087583 (e l) (e l))
  (s 111087583 (e l) (e l))))))))) (s 4194271 (s 6057343 u (s 10477567 (e (s 20955133 u (s 33554167 (s
  63926143 u (e (s 147829207 u (e (s 310377607 (s 384303103 (e (s 1073733343 u (e (s 2147483647 (d [21407] (d
  [9241] (e (e (e (e l)))))) (d [21407] (e (e (e l)))))))) (s 732154117 (s 1073733343 (e (s 2147483647 (d
  [21407] (d [9241] (e (e l)))) (d [21407] (e (e l))))) (e (s 2147483647 (d [21407] (d [9241] l)) (d [21407]
  (e l))))) (s 1073733343 (e (s 2147483647 (d [21407] (d [9241] l)) (d [21407] (e l)))) (e (s 2147483647 (d
  [21407] (d [9241] l)) (d [21407] l)))))) (s 384303103 (e (s 1073733343 (e (s 2147477503 (s 2147483647 (d
  [21407] (d [9241] l)) (d [21407] (e l))) (s 2147483647 (d [21407] (b 4966041727 [9241] (e l) (s 9461069311 l
  l))) (d [21407] (s 4966041727 l l))))) (e (s 2147477503 (s 2147483647 (d [15601,21407] (d [9241] l)) (d
  [15601,21407] l)) (s 2147483647 (d [15601,21407] (b 4966041727 [9241] l l)) (d [15601,21407] l)))))) (s
  732154117 (s 1073733343 (e (s 2147477503 (s 2147483647 (d [21407] (d [9241] l)) (d [21407] l)) (s 2147483647
  (d [21407] l) (d [21407] l)))) (e (s 2147477503 (s 2147483647 (d [15601,21407] l) (d [15601,21407] l)) (s
  2147483647 (d [15601,21407] l) (d [15601,21407] l))))) (s 1073733343 (e (s 2147477503 (s 2147483647 (s
  3554803711 l l) (s 3554803711 l l)) (s 2147483647 (s 3554803711 l l) (s 3554803711 l l)))) (e (s 2147477503
  (s 2147483647 (b 3554803711 [15601] l l) (b 3554803711 [15601] l l)) (s 2147483647 (b 3554803711 [15601] l
  l) (b 3554803711 [15601] l l)))))))))))) (s 63926143 (e (e (s 310377607 (s 384303103 (e (e l)) (e (e l))) (s
  384303103 (e (e l)) (e l))))) (e (s 147829207 (e (s 384303103 (e l) (e l))) (e (s 310377607 (s 384303103 l
  l) (s 384303103 (e l) (s 732154117 l l)))))))))) (e (s 33554167 (s 63926143 (d [7151] (e l)) (d [7151] (s
  147829207 l l))) (s 63926143 (d [7151] l) (d [7151] l)))))) (s 6057343 (e (e (e (b 63926143 [2333] l l))))
  (s 10477567 (e (s 20955133 (e (s 63926143 l l)) (e (s 63926143 l l)))) (e (e l))))))) (s 2619391 (s 3471487
  (s 4194271 u (d [1873] (e (e (s 63926143 (s 67108351 (s 83820511 l l) (s 83820511 l l)) (s 67108351 (s
  83820511 l l) (s 83820511 l l))))))) (s 4194271 (d [1873] (e (e (s 33554167 (s 63926143 (s 77585077 l l) (s
  77585077 l l)) (s 63926143 l l))))) (d [1873] (e (e l))))) (s 3471487 (s 4194271 (e (s 10477567 (e (s
  20955133 (s 33554167 (s 63926143 (s 111087583 l l) (s 111087583 l l)) (s 63926143 (s 111087583 l l) (s
  111087583 l l))) (s 33554167 (s 63926143 l l) (s 63926143 l l)))) (e (s 33554167 (s 63926143 l l) (s
  63926143 l l))))) (e (s 10477567 (e (s 20955133 (e l) (e l))) (e (e l))))) (s 4194271 (s 6057343 (e (e (s
  33554167 l l))) (s 10477567 (e (s 20955133 (s 33554167 l l) (s 33554167 l l))) (e (s 33554167 l l)))) (s
  6057343 (e (e l)) (s 10477567 (e l) (e l))))))) (b 2096893 [1103] (s 2619391 (s 3471487 (s 4194271 (d [1873]
  (e (s 16777183 (s 33554167 (s 63926143 l l) (s 63926143 l l)) (s 33554167 l l)))) (d [1873] (e (s 16777183
  (e l) (e l))))) (s 4194271 (d [1873] (e (s 16777183 (s 33554167 l l) (s 33554167 l l)))) (d [1873] (e l))))
  (s 3471487 (s 4194271 (e (s 10477567 (s 16777183 l l) (s 16777183 l l))) (e (s 10477567 (s 16777183 l l) (s
  16777183 l l)))) (s 4194271 (s 6057343 (e (s 16777183 l l)) (s 10477567 (s 16777183 l l) (s 16777183 l l)))
  (s 6057343 (e l) (s 10477567 (s 16777183 l l) (s 16777183 l l)))))) (s 2619391 (s 3471487 (s 4194271 (d
  [1873] (e l)) (d [1873] (e l))) (s 4194271 (d [1873] (e l)) (d [1873] (e l)))) (s 3471487 (s 4194271 (e (s
  10477567 l l)) (e l)) (s 4194271 (s 6057343 (e l) (s 10477567 l l)) (s 6057343 (e l) (s 10477567 l l)))))))
  (s 1048573 (d [1103] (s 2619391 (s 3471487 (s 4194271 (d [1873] (d [1531] l)) (d [1873] (d [1531] l))) (s
  4194271 (d [1873] (d [1531] l)) (d [1873] (d [1531] l)))) (s 3471487 (s 4194271 (e (s 10477567 l l)) (e l))
  (s 4194271 (s 6057343 (e l) (s 10477567 l l)) (s 6057343 (e l) (s 10477567 l l)))))) (d [1103] (s 2619391 (s
  3471487 (s 4194271 (d [1873] l) (d [1873] l)) (s 4194271 (d [1873] l) (d [1873] l))) (s 3471487 (s 4194271
  (e l) (e l)) (s 4194271 (s 6057343 l l) (s 6057343 l l)))))))) (s 867871 (s 1048447 (e (s 2096893 (s 2619391
  (s 4194271 (b 6942967 [1873] l l) (b 6942967 [1873] l l)) (s 4194271 (s 6942967 l l) (s 6942967 l l))) (s
  2619391 (s 4194271 (b 6942967 [1873] l l) (b 6942967 [1873] l l)) (s 4194271 l l)))) (e (s 2619391 (s
  4194271 l l) (s 4194271 l l)))) (s 1048447 (d [1103] (s 2096893 (s 2619391 (s 3471487 l (s 4194271 l l)) (s
  3471487 l (s 4194271 l l))) (s 2619391 (s 3471487 l l) (s 3471487 l l)))) (d [1103] (s 2619391 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_13 : chk tree_13 (Frame.mk [499423,131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5] [499423,131071,8191,1279,733,37] 363472396460222714553347380735827349579235328000 182027824732514704922432143754356750269570381987 0 499423) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_14 : T :=
  (s 524287 (s 867871 (s 1048447 (s 1048573 (s 2096893 (s 2619391 (s 4194271 (b 6942967 [1873] (e (d [2719]
  l)) (e (e l))) (b 6942967 [1873] (e (d [2719] l)) (e (e l)))) (s 4194271 (s 6942967 (s 10477567 (d [2719] l)
  (d [2719] l)) (s 10477567 (e l) (e l))) (s 6942967 (s 10477567 (d [2719] l) (d [2719] l)) (s 10477567 l
  l)))) (s 2619391 (s 4194271 (b 6942967 [1873] (e l) (e l)) (b 6942967 [1873] (e l) (e l))) (s 4194271 (s
  6942967 (s 10477567 l l) (s 10477567 l l)) (s 6942967 (s 10477567 l l) (s 10477567 l l))))) (s 2096893 (s
  2619391 (s 4194271 (b 6942967 [1873] (e l) (e l)) (b 6942967 [1873] l l)) (s 4194271 (s 6942967 l l) (s
  6942967 l l))) (s 2619391 (s 4194271 (b 6942967 [1873] l l) (b 6942967 [1873] l l)) (s 4194271 (s 6942967 l
  l) (s 6942967 l l))))) (s 1048573 (e (s 2619391 (s 4194271 (b 6942967 [1873] l l) (b 6942967 [1873] l l)) (s
  4194271 (s 6942967 l l) (s 6942967 l l)))) (e (s 2619391 (s 4194271 l l) (s 4194271 l l))))) (s 1048447 (s
  1048573 (b 2096893 [1103] (s 2619391 (s 3471487 (s 4194271 (d [1873] l) (d [1873] l)) (s 4194271 (d [1873]
  l) (d [1873] l))) (s 3471487 (s 4194271 (e l) (e l)) (s 4194271 (s 6057343 l (s 10477567 l l)) (s 6057343 l
  l)))) (s 2619391 (s 3471487 (s 4194271 (d [1873] l) (d [1873] l)) (s 4194271 (d [1873] l) (d [1873] l))) (s
  3471487 (s 4194271 (e l) (e l)) (s 4194271 (s 6057343 l l) (s 6057343 l l))))) (b 2096893 [1103] (s 2619391
  (s 3471487 (s 4194271 l l) (s 4194271 (d [1873] l) (d [1873] l))) (s 3471487 (s 4194271 l l) (s 4194271 (s
  6057343 l l) (s 6057343 l l)))) (s 2619391 (s 3471487 l (s 4194271 l l)) (s 3471487 l (s 4194271 l l))))) (s
  1048573 (d [1103] (s 2619391 (s 3471487 l (s 4194271 l l)) (s 3471487 l (s 4194271 l l)))) (d [1103] (s
  2619391 (s 3471487 l l) (s 3471487 l l)))))) (s 867871 (s 1048447 (e (s 2096893 (s 2619391 l l) (s 2619391 l
  l))) (e l)) (s 1048447 (d [1103] (s 2096893 (s 2619391 l l) (s 2619391 l l))) (d [1103] l))))

set_option maxHeartbeats 40000000 in
private theorem ok_14 : chk tree_14 (Frame.mk [131071,15607,8191,1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [499423,378583,262111,216967,40927,16381,2557,739,487,229,127,73,11,5] [131071,15607,8191,1279,733,37] 727783199165884528083046430960120758272000 364476255063372541758053080763915058516669 0 499423) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_15 : T :=
  (s 216967 (s 262111 (s 499423 (s 524221 (s 524287 (e (s 1048573 u (e (s 2619391 u (e (e (s 10477567 u (b
  16777183 [1447] u (e (s 63926143 (e (e (e l))) (e (e l)))))))))))) (e (e (s 2619391 (e l) (e l))))) (s
  524287 (e (s 1048573 (e (s 2619391 (e (d [1873] (e l))) (e (e l)))) (e (s 2619391 (e (d [1873] l)) (e l)))))
  (e (e l)))) (s 524221 (s 524287 (e (s 1048573 (e (s 2619391 (e (d [1873] (d [1447] l))) (e (e l)))) (e (s
  2619391 (e (d [1873] l)) (e l))))) (e (e l))) (s 524287 (e (s 1048573 (e (s 2619391 (e l) (e l))) (e (s
  2619391 l l)))) (e (e l))))) (s 499423 (s 524287 (s 1048447 (s 1048573 (s 2096893 (s 2619391 (e l) (e l)) (s
  2619391 l l)) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)) (s 524287 (s 1048447 (s 1048573 (s
  2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)))) (s 262111 (s 378583 (s 499423 (s
  524221 (s 524287 (e (s 1048573 (d [1103] (e (e (d [1447] l)))) (d [1103] (e (e l))))) (e (d [1103] l))) (s
  524287 (e (s 1048573 (d [1103] (e l)) (d [1103] (e l)))) (e (d [1103] l)))) (s 524221 (s 524287 (e (s
  1048573 (d [1103] (e l)) (d [1103] (e l)))) (e (d [1103] l))) (s 524287 (e (s 1048573 (d [1103] l) (d [1103]
  l))) (e l)))) (s 499423 (s 524221 (s 524287 (s 867871 (s 1048573 (e (s 2619391 (e l) (e l))) (e (s 2619391
  (e l) (e l)))) (s 1048573 (d [1103] (s 2619391 (s 3471487 l l) (s 3471487 l l))) (d [1103] (s 2619391 l
  l)))) (s 867871 (e l) (d [1103] l))) (s 524287 (s 867871 (s 1048573 (e (s 2619391 l l)) (e l)) (s 1048573 (d
  [1103] (s 2619391 l l)) (d [1103] l))) (s 867871 (e l) (d [1103] l)))) (s 524221 (s 524287 (s 867871 (s
  1048573 (e (s 2619391 l l)) (e l)) (s 1048573 (d [1103] (s 2619391 l l)) (d [1103] l))) (s 867871 (e l) (d
  [1103] l))) (s 524287 (s 867871 (s 1048573 (e l) (e l)) (s 1048573 (d [1103] l) (d [1103] l))) (s 867871 l
  (d [1103] l)))))) (s 378583 (s 499423 (s 524287 (s 1048447 (s 1048573 (b 2096893 [1103] l l) (b 2096893
  [1103] l l)) (s 1048573 (d [1103] l) (d [1103] l))) (s 1048447 l l)) (s 524287 (s 1048447 l l) (s 1048447 l
  l))) (s 499423 (s 524287 (s 867871 (s 1048447 l l) (s 1048447 (s 1048573 (b 2096893 [1103] l l) (b 2096893
  [1103] l l)) (s 1048573 (d [1103] l) (d [1103] l)))) (s 867871 l l)) (s 524287 (s 867871 l (s 1048447 l l))
  (s 867871 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_15 : chk tree_15 (Frame.mk [15607,8191,1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [131071,40927,16381,2557,739,487,229,127,73,11,5] [15607,8191,1279,733,37] 5552545159651828980125781486206976000 2780754362623101538540585490031471939 0 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_16 : T :=
  (s 16381 (e (s 40927 u (e (s 131071 (s 216967 (s 249727 (e (s 524287 u (e (e (s 2619391 (s 4194271 (d [1873]
  (e (s 33548287 l l))) (d [1873] (e l))) (s 4194271 (e (s 10477567 (e l) (e l))) (e (s 10477567 l l))))))))
  (e (s 524287 (d [967] (s 1048573 (e (s 2619391 (s 3995647 (s 4194271 (d [1873,2647] (e l)) (d [1873,2647]
  l)) (s 4194271 (d [1873] l) (d [1873] l))) (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271 (e l)
  (e l))))) (e (s 2619391 (s 3995647 (s 4194271 l l) (s 4194271 l l)) (s 3995647 l l))))) (d [967] (e l)))))
  (s 249727 (s 378583 (s 524287 (e (s 1048573 (d [1103] (s 4194271 u (e (e (s 33548287 (e (s 67108351 (s
  127860223 l l) (s 127860223 l l))) (e l)))))) (d [1103] (s 4194271 (e (e l)) (e (e l)))))) (e (d [1103] (s
  4194271 l l)))) (s 524287 (s 867871 (s 1048573 (e (s 2619391 (s 4194271 (b 6942967 [1873] (e l) (e l)) (b
  6942967 [1873] (e l) (e l))) (s 4194271 (s 6942967 (s 10477567 l l) (s 10477567 l l)) (s 6942967 (s 10477567
  l l) (s 10477567 l l))))) (e (s 2619391 (s 4194271 (b 6942967 [1873] l l) (b 6942967 [1873] l l)) (s 4194271
  (s 6942967 l l) (s 6942967 l l))))) (s 1048573 (d [1103] (s 2619391 (s 3471487 (s 4194271 (d [1873] l) (d
  [1873] l)) (s 4194271 (d [1873] l) (d [1873] l))) (s 3471487 (s 4194271 (e l) (e l)) (s 4194271 (s 6057343 l
  l) (s 6057343 l l))))) (d [1103] (s 2619391 (s 3471487 l (s 4194271 l l)) (s 3471487 l (s 4194271 l l))))))
  (s 867871 (e (s 2619391 l l)) (d [1103] (s 2619391 l l))))) (s 378583 (s 524287 (d [967] (s 1048573 (d
  [1103] (s 3995647 l l)) (d [1103] (s 3995647 l l)))) (d [967] (d [1103] l))) (s 524287 (s 867871 (b 1048573
  [967] (e (s 2619391 l l)) (e l)) (b 1048573 [967] (d [1103] l) (d [1103] l))) (s 867871 (d [967] l) (d
  [967,1103] l)))))) (s 216967 (s 249727 (e (s 524287 (e (s 1048573 (e l) (e l))) (e l))) (e (s 524287 (d
  [967] l) (d [967] l)))) (s 249727 (s 378583 (s 524287 (e (s 1048573 (d [1103] l) (d [1103] l))) (e l)) (s
  524287 (s 867871 l (s 1048573 (d [1103] l) (d [1103] l))) (s 867871 l l))) (s 378583 (s 524287 (d [967] l)
  l) (s 524287 (s 867871 l l) (s 867871 l l))))))))) (e (s 40927 (e (s 81853 (s 131071 (s 216967 (s 249727 (s
  262111 (e (s 524221 (s 524287 (e l) l) (s 524287 (e l) l))) (e (s 524287 l l))) (s 262111 (e (s 524221 (s
  524287 l l) (s 524287 l l))) (e l))) (s 249727 (s 262111 (e (s 524221 (s 524287 (s 867871 l l) l) (s 524287
  (s 867871 l l) l))) (e (s 524287 l l))) (s 262111 (e (s 524221 (s 524287 l l) (s 524287 l l))) (e l)))) (s
  216967 (s 249727 l l) (s 249727 (s 262111 (e l) (e l)) (s 262111 (e l) (e l))))) (s 131071 (s 216967 (s
  249727 (s 262111 (e l) (e l)) (s 262111 (e l) (e l))) (s 249727 (s 262111 (e l) (e l)) (s 262111 (e l) (e
  l)))) (s 216967 l l)))) (e (s 131071 (s 216967 l l) (s 216967 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_16 : chk tree_16 (Frame.mk [8191,1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [15607,2557,739,487,229,127,73,11,5] [8191,1951,1279,733,37] 355749946159138197086480105472000 178173535120337126836713365158677 0 15607) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_17 : T :=
  (s 15607 (e (s 40927 (e (s 81853 (s 131071 l l) (s 131071 l l))) (e l))) (e (s 40927 (e l) (e l))))

set_option maxHeartbeats 40000000 in
private theorem ok_17 : chk tree_17 (Frame.mk [1951,1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [8191,2557,739,487,229,127,73,11,5] [1951,1279,733,37] 43426507099504174449033216000 21752354428071923676805440747 0 8191) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_18 : T :=
  (s 2557 (s 4513 (s 5113 u (s 8191 u (e (e (e (e l)))))) (s 5113 (s 8191 (e (s 16381 u (s 31231 u (s 40903 u
  (s 72223 u (s 131071 u (s 216967 u (s 262111 (s 357703 u (s 378361 u (s 499711 u (s 524221 u (s 524287 u (s
  867871 u (d [1103] (d [991] (s 3471487 (e (s 7995391 u (s 10471423 (e (s 31981567 u (d [761] (s 83771383 (s
  111087583 (e (e (d [5197] (e (s 2046820351 (s 2147483647 (e l) l) (s 2147483647 (e l) l)))))) (e (e (d
  [5197] l)))) (s 111087583 (e (e (d [5197] l))) (e (e l))))))) (e (s 31981567 (d [761] (s 111087583 l l)) (d
  [761] (s 111087583 l l))))))) (d [2039] (s 7995391 (s 10471423 (s 15990781 (s 19396213 (e (e (s 83771383 (e
  l) (e l)))) (d [761] (e (s 83771383 l l)))) (s 19396213 (e (d [619] l)) (d [761] (d [619] l)))) (s 15990781
  (s 19396213 (e (e l)) (d [761] (e l))) (s 19396213 (e l) (d [761] l)))) (s 10471423 (s 19396213 (s 31981567
  l l) (s 31981567 (d [761] l) (d [761] l))) (s 19396213 (s 31981567 l l) (s 31981567 l l)))))))))))))) (s
  357703 (s 378361 u (s 524287 u (s 1048447 (e (s 2096893 u (s 2861623 (e (b 10471423 [2039] (e (s 22892983 u
  (e (s 77585077 (s 83771383 (e (e (e (e (s 2147483647 l l))))) (e (e (e l)))) (s 83771383 (e (e (e l))) (e (e
  l))))))) (e (s 22892983 (e (s 77585077 l (s 96860671 l (e l)))) (e (s 77585077 l l)))))) (e (b 10471423
  [2039] (e (e l)) (e l)))))) (e (s 2861623 (e (b 10471423 [2039] l l)) (e l)))))) (s 378361 (s 499711 u (s
  524287 u (s 1048447 (d [991,1103] (s 2096893 (d [1327] (s 7995391 (s 12107551 u (s 15990781 u (e (e (d [619]
  (e (s 255852511 (s 384303103 l l) (s 384303103 l l)))))))) (s 12107551 (e (s 31981567 (e (e (e l))) (e (e
  l)))) (e (s 31981567 (e (e l)) (e l)))))) (d [1327] (s 7995391 (s 12107551 (s 15990781 (e l) (e l)) (s
  15990781 l l)) (s 12107551 (e l) (e l)))))) (d [991,1103] (d [1327] (s 7995391 l l)))))) (s 499711 (s 524287
  (s 867871 u (s 1048447 u (s 1048573 u (d [1103] (s 3471487 (e (s 10471423 u (b 16777183 [1531] u (e (s
  63963007 (s 111087583 (s 127926013 u (e (d [9497] (e (e (s 2046816223 (s 2147483647 (d [33601] (d
  [1447,9241] l)) (d [33601] l)) (s 2147483647 (d [33601] (d [1447,9241] l)) (d [33601] l)))))))) (s 127926013
  (e (d [9497] (e (s 1777401343 (s 2147483647 (d [33601] l) (d [33601] l)) (s 2147483647 (d [33601] l) (d
  [33601] l)))))) (e (d [9497] (e l))))) (s 111087583 (e (d [9013,9497] (e l))) (e (d [9013,9497] l)))))))) (d
  [2039] (s 10471423 (b 16777183 [1531] (e (s 63963007 (s 83771383 l l) (s 83771383 l l))) (e (s 63963007 l
  l))) (b 16777183 [1531] (e (s 63963007 l l)) (e (s 63963007 l l)))))))))) (s 867871 (s 1048447 (e (s 2096893
  u (e (s 6942967 u (s 10471423 (e (d [3779] (s 63963007 (s 83771383 u (s 127926013 u (e (d [601] (e (s
  1777399807 (s 2046816223 (s 2147483647 l l) (s 2147483647 l l)) (s 2046816223 (s 2147483647 l l) (s
  2147483647 l l)))))))) (s 83771383 (e (d [9013] (d [601] (e l)))) (e (d [9013] (d [601] l))))))) (e (d
  [3779] (s 63963007 (e l) (e l))))))))) (e (e (s 6942967 (s 10471423 l l) (s 10471423 l l))))) (s 1048447 (d
  [1103] (s 2096893 (s 3471487 (e (s 10471423 (e l) (e l))) (d [2039] (s 10471423 (e l) (e l)))) (s 3471487 (e
  (s 10471423 l l)) (d [2039] (s 10471423 l l))))) (d [1103] (s 3471487 (e l) (d [2039] l)))))) (s 524287 (s
  867871 (s 1048447 (s 1048573 u (b 2096893 [991] u (e (s 6942967 (s 7995391 u (s 10471423 u (b 16777183
  [2719] (s 31981567 u (e (e (e (e (d [17909] (e l))))))) (s 31981567 (e (e (e (e l)))) (e (e (e l))))))) (s
  7995391 (s 10471423 u (s 15990781 (s 16777183 u (d [3779] (e (e (e (d [601] l)))))) (s 16777183 (d [3779] (d
  [619] (e (s 255852511 (d [601] l) (d [601] l))))) (d [3779] (d [619] (e l)))))) (s 10471423 (s 16777183 (b
  31981567 [3779] (e (s 83771383 (e (e (d [601] (e l)))) (e (e (d [601] l))))) (e (s 83771383 (e (e l)) (e (e
  l))))) (b 31981567 [3779] (e (s 83771383 (e l) (e l))) (e (s 83771383 (e l) (e l))))) (s 16777183 (b
  31981567 [3779] (e (e l)) (e (e l))) (b 31981567 [3779] (e l) (e l))))))))) (s 1048573 (d [991] (e (s
  6942967 (s 7995391 u (s 10471423 u (d [1531,2719] (s 31981567 (e (e (e (d [9497] l)))) (d [5821] (e (e
  l))))))) (s 7995391 (s 10471423 u (s 15990781 (d [1531,3779] (e (e (e (d [601,9497] l))))) (d [1531,3779] (e
  (d [619] l))))) (s 10471423 (d [1531] (b 31981567 [3779] (e (s 83771383 (e l) (e l))) (d [5821] (s 83771383
  (e l) (e l))))) (d [1531] (b 31981567 [3779] (e l) (d [5821] l)))))))) (d [991] (e (s 6942967 (s 7995391 (s
  10471423 l l) (s 10471423 l l)) (s 7995391 (s 10471423 l l) (s 10471423 l l))))))) (s 1048447 (s 1048573 (b
  2096893 [991,1103] u (s 3471487 (e (s 7995391 u (s 10471423 (e (s 31981567 u (e (s 83771383 (s 111087583 (e
  (e (s 511703623 (e (e (s 2147483647 (e l) (e l)))) (e (e (s 2046820351 (s 2147477503 (s 2147483647 (e l) l)
  (s 2147483647 (e l) l)) (s 2147477503 (s 2147483647 (e l) l) (s 2147483647 (e l) l)))))))) (e (e (s
  511703623 (e l) (e l))))) (s 111087583 (e (e (s 511703623 (e l) (e l)))) (e (e l))))))) (e (s 31981567 (e (s
  111087583 (e l) (e l))) (e (s 111087583 l l))))))) (d [2039] (s 7995391 (s 10471423 (s 15990781 (e (e (s
  77585077 (s 83771383 l l) (s 83771383 (e l) (e l))))) (e (e (b 77585077 [619] l l)))) (s 15990781 (e (e l))
  (e (e l)))) (s 10471423 (e (s 31981567 (e l) (e l))) (e (s 31981567 l l))))))) (b 2096893 [991,1103] (s
  3471487 (e (s 7995391 (s 10471423 (s 15990781 (s 16777183 (e (e l)) (e l)) (s 16777183 (e l) (e l))) (s
  15990781 (s 16777183 (e l) (e l)) (s 16777183 (e l) (e l)))) (s 10471423 (s 16777183 (s 31981567 l l) (s
  31981567 l l)) (s 16777183 l l)))) (d [2039] (s 7995391 (s 10471423 (s 15990781 (s 16777183 (e l) (e l)) (s
  16777183 (e l) (e l))) (s 15990781 l l)) (s 10471423 (s 16777183 l l) (s 16777183 l l))))) (s 3471487 (e (s
  7995391 (s 10471423 l l) (s 10471423 l l))) (d [2039] (s 7995391 (s 10471423 l l) (s 10471423 l l)))))) (s
  1048573 (d [991,1103] (s 3471487 (e (s 7995391 (s 10471423 l l) (s 10471423 l l))) (d [2039] (s 7995391 (s
  10471423 l l) (s 10471423 l l))))) (d [991,1103] (s 3471487 (e l) (d [2039] l)))))) (s 867871 (s 1048447 (d
  [991] (s 2096893 (e (s 6942967 l l)) (e l))) (d [991] (e l))) (s 1048447 (d [991,1103] (s 2096893 (s 3471487
  l l) (s 3471487 l l))) (d [991,1103] (s 3471487 l l)))))))))))))))) (e (s 31231 (s 40903 (e (s 131071 (s
  216967 l l) l)) (e (s 131071 l l))) (s 40903 (s 72223 (s 131071 l l) (s 131071 l l)) (s 72223 l (s 131071 l
  l)))))) (s 8191 (e (s 16381 (s 31231 (e (e (s 131071 l l))) (e (s 72223 (s 131071 l l) (s 131071 l l)))) (s
  31231 (e (e l)) (e l)))) (e (s 31231 l l))))) (s 4513 (s 8191 (e (s 16381 (e l) (e l))) (e l)) (s 8191 (e (s
  16381 (s 31231 l l) (s 31231 l l))) (e l))))

set_option maxHeartbeats 40000000 in
private theorem ok_18 : chk tree_18 (Frame.mk [1279,733,367,61,37,31,23,19,3,313,157,79,13,7] [1951,739,487,229,127,73,11,5] [1279,733,61,37] 22247186014090253303808000 11149335944680637456076597 0 1951) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_19 : T :=
  (s 1951 (e (s 5119 (s 8191 (s 15607 (s 16381 l l) (s 16381 l l)) (s 15607 l l)) (s 8191 (s 11839 l l) (s
  11839 l l)))) (e (s 4513 (s 5119 (s 8191 l l) (s 8191 l l)) (s 5119 (s 8191 l l) (s 8191 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_19 : chk tree_19 (Frame.mk [733,367,61,37,31,23,19,3,313,157,79,13,7] [1279,739,487,229,127,73,11,5] [733,61,37] 17380614073508010393600 8717229041970787690443 1 1279) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_20 : T :=
  (s 739 (e (s 1951 (e (e (s 8191 (s 11743 l l) l))) (e (e l)))) (s 1279 (s 1951 (s 2557 (e (s 5113 (s 8191 (s
  11743 l l) l) (s 8191 (s 11743 l l) l))) (e (s 8191 l l))) (s 2557 (s 4513 (s 5113 (s 8191 l l) (s 8191 l
  l)) (s 5113 (s 8191 l l) (s 8191 l l))) (s 4513 l (s 8191 l l)))) (s 1951 (e (s 5119 l l)) (e l))))

set_option maxHeartbeats 40000000 in
private theorem ok_20 : chk tree_20 (Frame.mk [367,61,37,31,23,19,3,313,157,79,13,7] [733,487,229,127,73,11,5] [367,61,37] 23679310726850150400 11892536210055644871 1 733) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_21 : T :=
  (s 487 (s 739 (s 1471 (e (e (s 8191 l l))) (e (e l))) (s 919 (e (e l)) (s 1279 (s 1471 (s 2557 (e (s 5113 (s
  8191 l l) (s 8191 l l))) (e l)) (s 2557 (e l) (e l))) (s 1471 (e (s 5119 l l)) (e l))))) (s 739 (s 1471 (s
  1951 l l) (s 1951 l l)) (s 919 (e l) (s 1279 (s 1471 (s 1951 l l) (s 1951 l l)) (s 1471 (s 1951 l l) (s 1951
  l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_21 : chk tree_21 (Frame.mk [61,37,31,23,19,3,313,157,79,13,7] [367,229,127,73,11,5] [61,37,23] 64345953062092800 32404730817590313 1 367) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_22 : T :=
  (s 5119 u (s 5701 u (s 5839 u (s 8191 u (s 9343 u (s 10159 u (s 18541 u (s 20479 u (s 22807 u (s 40639 (e (s
  131071 (s 149503 (e (s 524287 u (e (e (s 4194271 (e (e l)) (e (e l))))))) (e (s 524287 (e (s 1048573 (d
  [811] (s 4194271 l l)) (d [811] l))) (e (d [811] l))))) (s 149503 (e (s 524287 (e (s 1048573 (e l) (e l)))
  (e l))) (e (s 524287 (e l) l))))) (s 74167 (s 81919 (s 131071 (e (e (s 524287 (s 655351 (s 1048573 (e (s
  4194271 (s 5242807 l l) (s 5242807 l l))) (e (s 4194271 l l))) (s 1048573 (e (s 4194271 l l)) (e (s 4194271
  l l)))) (s 655351 (e (e l)) (e l))))) (e (e (s 524287 (s 655351 l l) l)))) (s 131071 (e (e (s 524287 (e l)
  l))) (e (e l)))) (s 81919 (s 131071 (s 149503 (e (s 524287 (s 655351 (s 724153 (s 1048573 (e l) (e l)) (s
  1048573 (e l) (e l))) (s 724153 (s 1048573 l l) (s 1048573 (e l) (e l)))) (s 655351 (s 724153 l (e l)) (s
  724153 l (e l))))) (e (s 524287 (s 655351 l l) l))) (s 149503 (e (s 524287 l l)) (e (s 524287 l l)))) (s
  131071 (s 149503 (e (s 524287 l l)) (e (s 524287 l l))) (s 149503 (e (s 524287 l l)) (e l)))))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_22 : chk tree_22 (Frame.mk [2851,127,73,37,31,23,19,3,313,157,79,13,7] [2539,1471,1459,1279,991,919,619,367,229,61,11,5] [2851,127,73] 28036303900590578073600 14041140386517496499793 1 2851) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_23 : T :=
  (s 94207 u (s 131071 u (s 149503 u (e (s 429823 u (s 524287 u (s 655351 u (b 1015423 [569] u (s 1158217 u (d
  [523] (s 2991103 u (s 4632871 (e (s 9265741 u (e (s 30146191 u (s 37062967 u (e (d [677] (s 167770111 (e (d
  [1031] (e l))) (e (s 482339071 l (d [1031] l))))))))))) (e (s 11960173 (e (e (e l))) (e (s 30146191 (s
  38273023 l l) (s 38273023 (e l) (e l))))))))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_23 : chk tree_23 (Frame.mk [81919,7933,3967,127,73,37,31,23,19,3,313,157,79,13,7] [74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [81919,7933,127,73,23] 25352748075500021086653775872000 12696659159288894227473520735887 0 81919) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_24 : T :=
  (s 131071 u (s 149503 u (e (s 524287 u (s 741679 (s 1015423 u (s 1483357 u (e (d [641] (e (e l)))))) (s
  1015423 (b 1310719 [523] (e (d [641] (s 8123383 u (s 10485751 u (e (s 23928577 (s 38273023 (s 47857153 u (e
  (e (e (d [2131] (e (s 2147483647 l l))))))) (s 47857153 (e (d [1289] (e (s 593007031 l (d [2131] l))))) (e
  (d [1289] (e l))))) (s 38273023 (e (e (s 257917441 l l))) (s 55016887 (e (d [4271] l)) (e (d [1289]
  l)))))))))) (d [613,1171] (d [641] (b 8123383 [619] (s 10403839 l (e l)) (s 10403839 l (d [739] l)))))) (s
  1158217 (s 1310719 (e (d [641] (e (s 10485751 (e (s 23928577 (e (s 47857153 (e (e l)) (e (e l)))) (e (e
  l)))) (e (s 23928577 (e l) (e l))))))) (d [613,1171] (d [641] (s 10403839 l l)))) (b 1310719 [523] (e (b
  4632871 [641] (e (s 9265741 (s 10485751 l l) (s 10485751 l l))) (e (s 10485751 l l)))) (d [613,1171] (b
  4632871 [641] l (d [619] l)))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_24 : chk tree_24 (Frame.mk [94207,7933,3967,127,73,37,31,23,19,3,313,157,79,13,7] [81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [94207,7933,127,73] 29155660286825024249651842252800 14601181281743293478772909434511 1 94207) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_25 : T :=
  (e (s 524287 u (s 1015423 u (s 1158217 u (d [523] (s 4194271 (s 4632871 (e (s 9265741 u (e (s 33554167 (s
  37062967 (e (d [3467] (e l))) (e (d [3467] l))) (s 37062967 (e (d [3467] l)) (e (d [3467] l))))))) (e (e (s
  33554167 l l)))) (s 4632871 (e (s 9265741 (e (b 33292033 [2683] l (e l))) (e (s 33292033 l l)))) (e (e
  l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_25 : chk tree_25 (Frame.mk [235519,131071,7933,3967,127,73,37,31,23,19,3,313,157,79,13,7] [149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [235519,131071,7933,127,73] 9553726762786823946125915669397504000 4784509051569911708627459037840273777 0 235519) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_26 : T :=
  (s 429823 (s 524287 (s 1015423 u (s 1048573 u (s 1310719 u (d [613] (s 3438583 (s 4194271 (e (b 10403839
  [859] u (s 16777183 u (b 33554167 [1879] (s 40616959 u (e (s 128958847 (s 167771839 (e (e (s 1073733343 (d
  [10259] (s 2147483647 u (s 4126683103 (d [3079] (e (e (e (e l))))) (d [3079] (e (e l)))))) (d [10259] (s
  2147483647 (s 4126683103 (d [3079,9241] (e (e l))) (d [3079,9241] (e l))) (s 4126683103 (d [3079] l) (d
  [3079] l))))))) (e (s 671083339 (e (s 2147483647 l l)) (s 1073733343 (d [17989] (s 2147483647 l l)) (d
  [17989] l))))) (s 167771839 (e (e (s 1073733343 (d [10259] l) (d [10259] l)))) (e (s 665845759 (s 1073733343
  l l) (s 671083339 (e l) (s 1073733343 l l)))))))) (s 40616959 (e (e (e (e l)))) (e (s 128958847 (s 167771839
  (e l) (e l)) (s 167771839 (e l) (e l))))))))) (e (b 10403839 [859] (s 16777183 (e (s 67108351 (s 83230711 (e
  l) (e l)) (s 83230711 l l))) (e (s 67108351 l l))) (s 16777183 (b 33292033 [1879] (s 40616959 l (e l)) (s
  40616959 (s 67108351 l l) (s 67108351 l l))) (b 33292033 [1879] (s 40616959 l l) (s 40616959 l (s 67108351 l
  l))))))) (s 4194271 (e (s 8596459 (s 16777183 (s 33554167 (e (s 128958847 l l)) (e l)) (s 33554167 (e l) (e
  l))) (b 10403839 [859] (s 16777183 (s 33554167 (e (s 83230711 l l)) (e l)) (s 33554167 (e l) (e l))) (s
  16777183 (b 33554167 [1879] (s 40616959 l (e l)) (s 40616959 l (e l))) (b 33554167 [1879] (s 40616959 l l)
  (s 40616959 l l)))))) (e (s 8596459 (s 16777183 (s 33292033 l l) (s 33292033 l l)) (b 10403839 [859] (s
  16777183 (e l) (e l)) (s 16777183 (b 33292033 [1879] l l) (b 33292033 [1879] l l))))))))))) (s 1015423 (s
  1310719 (e (s 3438583 (s 4194271 (s 8123383 (s 10485751 u (e (s 33554167 (e (e (e l))) (e (e l))))) (s
  10485751 (e (s 33554167 (e (e l)) (e (e l)))) (e (s 33554167 (e l) (e l))))) (s 8123383 (s 10485751 (e (s
  33292033 (e l) (e l))) (e (s 33292033 l l))) (s 10485751 (e (s 33292033 l l)) (e (s 33292033 l l))))) (s
  4194271 (s 8123383 (s 10485751 (e (s 33554167 (e l) (e l))) (e (s 33554167 l l))) (s 10485751 (e (s 33554167
  l l)) (e l))) (s 8123383 (s 10485751 (e l) (e l)) (s 10485751 (e l) (e l)))))) (d [613] (s 3438583 (s
  4194271 (s 8123383 (s 10403839 l (e l)) (s 10403839 l l)) (s 8123383 (s 10403839 l l) (s 10403839 l l))) (s
  4194271 (s 8123383 l l) (s 8123383 l l))))) (s 1310719 (e (s 3438583 (s 4194271 (e (s 10485751 l l)) (e l))
  (s 4194271 (e l) (e l)))) (d [613] (s 3438583 (s 4194271 (e l) (e l)) (s 4194271 l l)))))) (s 524287 (s
  741679 (s 1015423 (s 1048573 u (s 1483357 u (e (s 4194271 (s 8123383 (e (s 16777183 (s 33554167 (e (d [599]
  l)) (e (d [599] l))) (s 33554167 (e l) (e l)))) (e (s 16777183 (s 33554167 (e l) (e l)) (s 33554167 l l))))
  (s 8123383 (s 12058531 (s 16777183 (e l) (e l)) (s 16777183 (e l) (e l))) (s 12058531 (s 16777183 l l) (s
  16777183 (e l) (e l)))))))) (s 1048573 (s 1483357 u (e (s 4194271 (e (e (e l))) (e (s 12058531 (e l) (e
  l)))))) (s 1483357 (e (s 2966713 (s 4194271 (e (e (s 16777183 (s 33554167 (e l) (e l)) (s 33554167 l l))))
  (e (s 12058531 (s 16777183 l l) (s 16777183 (e l) (e l))))) (s 4194271 (e (e l)) (e (s 12058531 l l))))) (e
  (s 4194271 (e l) (e l)))))) (b 942079 [569] (s 1015423 (s 1048573 u (d [523] (s 4194271 (s 8123383 (e (s
  16777183 (s 33554167 l l) (s 33554167 l l))) (e (s 16777183 (s 33554167 l l) (s 33554167 l l)))) (s 8123383
  (e (s 16777183 l l)) (e l))))) (s 1048573 (s 1158217 (e (s 4194271 u (e (e (s 33292033 u (e (s 67108351 (e
  (e (e (s 536866807 (d [1637] (e (s 2147477503 (s 2147483647 (s 4261412863 l l) l) (s 2147483647 (s
  4261412863 l l) l)))) (d [1637] (e l)))))) (e (e (e l)))))))))) (d [523] (s 4194271 (s 4632871 (e (s 9265741
  (e (b 33554167 [2683] l l)) (e (s 33554167 l l)))) (e (e (s 33554167 l l)))) (s 4632871 (e (s 9265741 (e l)
  (e l))) (e (e l)))))) (s 1158217 (e (s 4194271 (e (e l)) (e (e l)))) (d [523] (s 4194271 (s 4632871 (e l) (e
  l)) (s 4632871 (e l) (e l))))))) (s 1015423 (s 1048573 (s 1074559 (e (s 2149117 u (s 4194271 u (s 8123383 u
  (e (e (s 33292033 (s 34385887 u (e (e (s 137543551 u (e (e (e (s 2147477503 (s 2147483647 (e (d [9241] (e (d
  [69383] l)))) (e (e l))) (s 2147483647 (e (d [9241] (e l))) (e (e l))))))))))) (s 34385887 (s 67108351 u (e
  (s 257917441 u (e (e (d [8753,8941,24337] (s 2147477503 (s 2147483647 (s 4126679071 (d [9241] (e l)) (s
  4261412863 (d [9241] (e l)) (b 8522760703 [9241] l l))) (s 4126679071 (e l) (s 4261412863 (e l) (s
  8522760703 l l)))) (s 2147483647 (s 4126679071 (d [9241] l) (s 4261412863 (d [9241] l) (b 8522760703 [9241]
  l l))) (s 4126679071 l (s 4261412863 l l)))))))))) (s 67108351 (e (s 137543551 (s 257917441 (d [2207] (s
  536866807 (e (e (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (e l) (e l))))) (e (e (s 2147477503
  (s 2147483647 l l) (s 2147483647 l l)))))) (d [2207] (s 536866807 (d [24337] (e l)) (d [24337] (e l))))) (s
  257917441 (e (s 536866807 (e l) (e l))) (e (s 536866807 (d [24337] l) (d [24337] l)))))) (e (s 137543551 (s
  257917441 (d [2207] l) (d [2207] l)) (s 257917441 (e l) (e l))))))))))))) (b 1310719 [523] (e (s 2991103 u
  (s 4194271 u (s 8123383 (s 10485751 u (s 12058531 u (e (s 33292033 (s 38273023 (e (e (e (e (d [2131] l)))))
  (e (e (e l)))) (s 38273023 (b 67108351 [6451] (e (e (e l))) (e (e (e l)))) (b 67108351 [6451] (e (e l)) (d
  [4987] (e l)))))))) (s 10485751 (s 12058531 (e (s 38273023 u (e (d [1289,1789] (s 257917441 (e (s 612366631
  l (e l))) (s 303792127 (e (e l)) (s 593007031 l (s 612366631 l (d [571,24337] l))))))))) (e (s 33292033 (s
  38273023 (e (e (e l))) (e (d [1289] (e l)))) (s 38273023 (b 67108351 [6451] (e (s 257917441 l l)) (e (s
  257917441 l l))) (b 67108351 [6451] (e (b 257917441 [1289] l l)) (d [4987] (b 257917441 [1289] l l))))))) (s
  12058531 (e (s 38273023 (e (d [1789] l)) (e (d [1289,1789] l)))) (e (s 33292033 (s 38273023 (e (e l)) (e l))
  (s 38273023 (b 67108351 [6451] (e l) (e l)) (b 67108351 [6451] (e l) (d [4987] l))))))))))) (d [613] (s
  2991103 (s 4194271 (b 8123383 [619] (e (b 23928823 [1879] (s 33554167 (s 38273023 (e l) (e l)) (s 38273023
  (e l) (e l))) (s 33554167 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l))))) (e (b 23928823 [739,1879] (s
  33554167 l l) (s 33554167 l l)))) (b 8123383 [619] (e (b 23928823 [1879] l l)) (e (b 23928823 [739,1879] l
  l)))) (s 4194271 (b 8123383 [619] (b 10403839 [1109] (e (s 33554167 l l)) (e (b 29911039 [1879] l l))) (b
  10403839 [1109] (e l) (d [739] l))) (b 8123383 [619] (b 10403839 [1109] (s 12058531 l (e l)) (s 12058531 (d
  [1879] l) (d [1879] l))) (b 10403839 [1109] (s 12058531 l (e l)) (s 12058531 (d [739,1879] l) (d [739,1879]
  l))))))))) (s 1074559 (e (s 2149117 (s 4194271 (s 4298233 (s 8123383 u (e (s 16777183 u (s 33554167 (d
  [1307] (e (s 257917441 (e (e l)) (e (e l))))) (d [1307] (e (s 257917441 l l))))))) (s 8123383 (e (s 16777183
  (s 33554167 (e (s 68771743 (e (e l)) (e (e l)))) (e (s 68771743 (e l) (e l)))) (s 33554167 (e (s 68771743 (e
  l) (e l))) (e l)))) (e (s 16777183 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))))) (s 4298233 (s
  8123383 (e (s 16777183 (s 33292033 (d [1307] (e l)) (d [1307] (s 67108351 (e l) (e l)))) (s 33292033 (d
  [1307] l) (d [1307] l)))) (e (s 16777183 (s 33292033 (d [1307] l) (d [1307] l)) (s 33292033 l (d [1307]
  l))))) (s 8123383 (e (s 16777183 (s 33292033 l l) (s 33292033 l l))) (e (s 16777183 (s 33292033 l l) (s
  33292033 l l)))))) (s 4194271 (s 8123383 (e l) (e l)) (s 8123383 (e l) (e l))))) (b 1310719 [523] (e (s
  2991103 (s 4194271 (s 8123383 (s 10485751 (s 16777183 (s 23928823 (s 33554167 (s 38273023 (e l) (e l)) (s
  38273023 (e l) (e l))) (s 33554167 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l)))) (s 23928823 (s
  33554167 (s 38273023 l l) (s 38273023 l l)) (s 33554167 l l))) (s 16777183 (s 23928823 (s 33554167 l l) (s
  33554167 l l)) (s 23928823 (s 33554167 l l) (s 33554167 l l)))) (s 10485751 (s 16777183 (s 23928823 (s
  33554167 l l) (s 33554167 l l)) (s 23928823 (s 33554167 l l) (s 33554167 l l))) (s 16777183 (s 23928823 l l)
  (s 23928823 l l)))) (s 8123383 (s 10485751 (s 16777183 (s 23928823 l l) (s 23928823 l l)) (s 16777183 (s
  23928823 l l) (s 23928823 l l))) (s 10485751 (s 16777183 l l) (s 16777183 l l)))) (s 4194271 (s 8123383 (s
  10485751 (s 16777183 (s 33554167 l l) (s 33554167 l l)) (s 16777183 (s 33554167 l l) (s 33554167 l l))) (s
  10485751 (s 16777183 l l) (s 16777183 l l))) (s 8123383 (s 10485751 (s 12058531 l (s 16777183 l l)) (s
  12058531 l (s 16777183 l l))) (s 10485751 (s 12058531 l (s 16777183 l l)) (s 12058531 l (s 16777183 l
  l))))))) (d [613] (s 2991103 (s 4194271 (b 8123383 [619] (e l) (e l)) (b 8123383 [619] l l)) (s 4194271 (b
  8123383 [619] (b 10403839 [1109] l l) (b 10403839 [1109] l l)) (b 8123383 [619] l l))))))) (s 1048573 (s
  1074559 (e (s 2149117 (s 4194271 (s 4298233 (e (e (s 33554167 (d [1307] (s 128958847 (e l) (e l))) (d [1307]
  (s 128958847 l l))))) (e (e (s 33554167 l l)))) (s 4298233 (e (e (s 33292033 l l))) (e (e (s 33292033 l
  l))))) (s 4194271 (e (e l)) (e (e l))))) (s 1158217 (s 1310719 (e (s 2991103 u (s 4194271 (e (s 10485751 u
  (e (s 33554167 (e (s 106555963 (e (e l)) (e (e l)))) (e (s 106555963 (e l) (e l))))))) (e (s 10485751 (s
  12058531 (e (e (e l))) (e (s 33292033 (e l) (d [6451] l)))) (s 12058531 (e (e l)) (e (s 33292033 l (d [6451]
  l))))))))) (d [613] (s 2991103 (s 4194271 (e (e (b 23928823 [1879] l l))) (e (e l))) (s 4194271 (e (s
  10403839 (e l) (e l))) (e (s 10403839 l (s 12058531 l l))))))) (b 1310719 [523] (e (s 2991103 (s 4194271 (s
  4632871 (e (s 9265741 (s 10485751 (d [2683] (s 23928823 (s 33554167 (e (s 74125927 (e l) (e l))) (e (s
  74125927 l l))) (s 33554167 (e l) (e l)))) (d [2683] (s 23928823 (s 33554167 (e l) (e l)) (s 33554167 (e l)
  (e l))))) (s 10485751 (e (s 23928823 (s 33554167 (s 37062967 (e l) (e l)) (s 37062967 (e l) (e l))) (s
  33554167 l l))) (e (s 23928823 (s 33554167 l l) (s 33554167 l l)))))) (e (s 10485751 (e (s 23928823 l l)) (e
  l)))) (s 4632871 (e (s 9265741 (s 10485751 (d [2683] (s 23928823 l l)) (d [2683] l)) (s 10485751 (e l) (e
  l)))) (e (s 10485751 (e l) (e l))))) (s 4194271 (s 4632871 (e (s 9265741 (s 10485751 (d [2683] (s 33554167 l
  l)) (d [2683] l)) (s 10485751 (e l) (e l)))) (e (s 10485751 (e l) (e l)))) (s 4632871 (e (s 9265741 (s
  10485751 (s 12058531 l (d [2683] l)) (s 12058531 l (d [2683] l))) (s 10485751 (s 12058531 l (e l)) (s
  12058531 l (e l))))) (e (s 10485751 (s 12058531 l (e l)) (s 12058531 l l))))))) (d [613] (s 2991103 (s
  4194271 (s 4632871 (e l) (d [619] l)) (s 4632871 (e l) (d [619] l))) (s 4194271 (s 4632871 (e l) (d
  [619,1109] l)) (s 4632871 (e l) (d [619,1109] l)))))))) (s 1074559 (e (s 2149117 (s 4194271 (s 4298233 (e (s
  16777183 l l)) (e l)) (s 4298233 (e l) (e l))) (s 4194271 (e l) (e l)))) (s 1158217 (s 1310719 (e (s 2991103
  (s 4194271 (e (s 10485751 (s 16777183 l l) (s 16777183 l l))) (e (s 10485751 (s 16777183 l l) (s 16777183 l
  l)))) (s 4194271 (e (s 10485751 (s 16777183 l l) (s 16777183 l l))) (e (s 10485751 l l))))) (d [613] (s
  2991103 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))))) (b 1310719 [523] (e (s 2991103 (s 4194271 (s
  4632871 (e l) (e l)) (s 4632871 (e l) (e l))) (s 4194271 (s 4632871 (e l) (e l)) (s 4632871 (e l) (e l)))))
  (d [613] (s 2991103 (s 4194271 (s 4632871 l l) (s 4632871 l l)) (s 4194271 (s 4632871 l (d [619,1109] l)) (s
  4632871 l (d [619,1109] l)))))))))))) (s 741679 (s 1015423 (s 1483357 (e (s 2966713 (s 4194271 (s 8123383 l
  l) (s 8123383 l l)) (s 4194271 (s 8123383 l l) (s 8123383 l l)))) (e (s 4194271 l l))) (s 1483357 (e l) (e
  l))) (b 942079 [569] (s 1015423 (d [523] (e l)) (s 1158217 (e (s 4194271 l l)) (d [523] (s 4194271 l l))))
  (s 1015423 (s 1074559 (e (s 2149117 (s 4194271 l l) (s 4194271 l l))) (b 1310719 [523] (e (s 2991103 (s
  4194271 l l) (s 4194271 l l))) (d [613] (s 2991103 l (s 4194271 l l))))) (s 1074559 (e l) (s 1158217 (s
  1310719 (e (s 2991103 l (s 4194271 l l))) (d [613] l)) (b 1310719 [523] (e (s 2991103 l l)) (d [613]
  l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_26 : chk tree_26 (Frame.mk [131071,7933,3967,127,73,37,31,23,19,3,313,157,79,13,7] [235519,149503,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [131071,7933,127,73,23] 40564396920800033738646041395200 20314747649106491232671075530383 1 235519) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_27 : T :=
  (s 149503 (s 235519 (e (s 524287 u (s 1015423 (e (e (e (s 8123383 (e (e l)) (e l))))) (e (e (e l)))))) (e (s
  524287 (s 942079 (s 1015423 (s 1048573 (e (e (s 8123383 (e l) (e l)))) (e (e (s 8123383 l l)))) (s 1048573
  (e (e (e l))) (e (e l)))) (s 1015423 (s 1048573 (s 1310719 (e (s 2991103 (e (s 8123383 (s 10485751 (e l) (e
  l)) (s 10485751 (e l) (e l)))) (e (s 8123383 (s 10485751 (e l) (e l)) (s 10485751 (e l) (e l)))))) (d [613]
  (s 2990059 (s 2991103 (e (s 8123383 l l)) (e (s 8123383 l l))) (s 2991103 (e (s 8123383 l l)) (e (s 8123383
  l l)))))) (s 1310719 (e (s 2991103 (e l) (e l))) (d [613] (s 2990059 (s 2991103 l (e l)) (s 2991103 (e l) (e
  l)))))) (s 1048573 (s 1310719 (e (s 2991103 (e l) (e l))) (d [613] (s 2990059 (s 2991103 l (e l)) (s 2991103
  (e l) (e l))))) (s 1310719 (e (s 2991103 (e l) (e l))) (d [613] (s 2990059 l (s 2991103 l (e l)))))))) (s
  942079 (s 1015423 (e (e l)) (e l)) (s 1015423 (s 1310719 (e l) (d [613] l)) (s 1310719 (e l) (d [613]
  l))))))) (s 235519 (e (s 524287 (s 1015423 (s 1048573 (d [523] (e l)) (d [523] l)) (s 1048573 (s 1158217 (e
  l) (d [523] l)) (s 1158217 (e l) (d [523] l)))) (s 1015423 l l))) (s 429823 (s 524287 (s 1015423 (s 1048573
  (s 1310719 (e l) (d [613] l)) (s 1310719 l l)) (s 1048573 (s 1310719 l l) (s 1310719 l l))) (s 1015423 l l))
  (s 524287 (s 741679 l (b 942079 [569] l (s 1015423 (s 1048573 (s 1074559 l (b 1310719 [523] l l)) (s 1074559
  l (b 1310719 [523] l l))) (s 1048573 (s 1074559 l (s 1158217 l (b 1310719 [523] l l))) (s 1074559 l (s
  1158217 l l)))))) (s 741679 l (b 942079 [569] l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_27 : chk tree_27 (Frame.mk [7933,3967,127,73,37,31,23,19,3,313,157,79,13,7] [131071,94207,81919,74167,63463,40639,29209,26863,20479,18541,10159,9343,8191,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [7933,127,73,23] 309481788031006116780441600 154990407100781189070588273 1 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_28 : T :=
  (s 81919 u (s 94207 u (s 126943 u (s 131071 u (s 163819 u (s 235519 u (s 262111 u (e (s 524287 (s 912409 u
  (s 942079 u (s 1048447 (s 1048573 u (s 1310719 u (s 2031103 u (s 2096893 u (e (s 5077759 u (d [1163] (s
  14598559 u (s 16777183 (d [1879] (s 60293119 u (d [3547] (e (s 241172479 u (s 272934559 u (b 379735039
  [11969] (s 519962623 u (d [10789] (e (s 2147483647 (s 3037880311 (d [9241] (b 8588877823 [3673] (e (d [997]
  (d [33773] (e (e l))))) (e (d [997] (d [33773] (e l)))))) (d [9241] (b 8588877823 [3673] (e (e l)) (e (e
  l))))) (s 3037880311 (e (b 8588877823 [3673] (e (d [997] l)) (e l))) (e (b 8588877823 [3673] (e l) (e
  l)))))))) (s 519962623 (s 607576063 (e (s 1342012159 u (b 2147483647 [17989] u (s 3858284959 u (s 4159700983
  u (s 4860608503 u (b 8588877823 [3673] u (s 10399252459 u (d [2267] (s 21474836479 u (d [33773] (d [1193] (b
  137422045183 [7237] (s 191346245263 (e (e l)) (b 246960619519 [2447,2801] (e (d [21379] l)) (e (e l)))) (s
  191346245263 (e (e l)) (b 246960619519 [2447,2801,31567] (e l) (e l)))))))))))))))) (d [10531] (s 1342012159
  (s 2147483647 (s 4159700983 (d [3673,9241] (e (s 27948498943 (d [26597,33773] l) (d [26597,33773] l)))) (d
  [3673,9241] (e (s 27948498943 l l)))) (s 4159700983 (d [3673] (e l)) (d [3673] (e l)))) (b 2147483647
  [17989] (s 3858284959 (s 4159700983 (d [9241] (e l)) (d [9241] (e l))) (s 4159700983 (d [3673,9241] (s
  8588877823 (e l) (e l))) (d [3673,9241] (s 8588877823 (s 10399252459 l (e l)) (s 10399252459 l (e l)))))) (s
  3858284959 (s 4159700983 (e l) (e l)) (s 4159700983 (d [3673] (s 8588877823 l l)) (d [3673] l))))))) (s
  607576063 (s 934307839 (e (s 2147483647 (e (b 4860608503 [9241] (b 8588877823 [3733] (e (e (d [33773] (e
  l)))) (e (e (d [33773] l)))) (b 8588877823 [3733] (e (e l)) (e (e l))))) (e (s 4860608503 (b 8588877823
  [3733] (e l) (e l)) (b 8588877823 [3733] (e l) (e l)))))) (s 1342012159 (s 2147483647 (e (b 4860608503
  [9241] (d [3673] (e (d [33773] l))) (d [3673] (e l)))) (e (s 4860608503 (d [3673] (e l)) (d [3673] l)))) (b
  2147483647 [17989] (b 3858284959 [5623] (b 4860608503 [9241] (e (e l)) (e l)) (b 4860608503 [9241] (b
  8588877823 [3673] (e l) (e l)) (b 8588877823 [3673] (d [2267] l) (d [2267] l)))) (b 3858284959 [5623] (s
  4860608503 l l) (s 4860608503 (b 8588877823 [3673] l l) (b 8588877823 [3673] l l)))))) (s 934307839 (e (s
  2147483647 (e (b 8588877823 [3733,9241] l l)) (e l))) (b 1342012159 [10531] (s 2147483647 (e (d [3673,9241]
  l)) (e l)) (b 2147483647 [17989] (b 3858284959 [5623] l (b 5884409779 [9241] l l)) (b 3858284959 [5623] l
  l))))))))))))) (d [1879] (s 60293119 (e (d [8111] l)) (b 120586009 [3547] (e l) (s 167771839 l (s 241172479
  l l)))))))))))))) (s 1048573 (s 1310719 u (s 2031103 u (s 2621119 u (s 5077759 u (d [1163] (b 14598559 [769]
  u (d [1531,1879] (s 41937919 (e (e (e l))) (s 60293119 (e (d [8111] l)) (b 83885839 [3547] (e (s 167771677
  (e l) (e l))) (s 167751679 l (s 241172479 l l)))))))))))) (s 1310719 (s 2031103 u (e (d [1163] (s 10485751
  (b 16777183 [769,1531] (e (e (e l))) (e (e (e l)))) (b 16777183 [769,1531] (e (e l)) (e (e l))))))) (s
  2031103 (s 2621119 (e (e (s 16248823 (s 16777183 (e (e (e (e (e l))))) (e (e (e l)))) (s 16777183 (e (e (e
  l))) (e (e (e l))))))) (e (e (b 16248823 [769] (b 16777183 [1531] (d [1879] l) (d [1879] l)) (b 16777183
  [1531] (d [1879] l) (d [1879] l)))))) (s 2621119 (e (d [1163] (s 16777183 l l))) (s 5077759 (e (s 10155517
  (b 16777183 [769,1531] l l) (b 16777183 [769,1531] l l))) (d [1163] (b 14598559 [769] l l)))))))))) (s
  912409 (s 1048447 (e (s 2096893 (e (e (e l))) (e (e l)))) (e (e l))) (s 942079 (s 1048447 (s 2031103 (s
  2096893 u (e (e (s 16248823 (e l) (e l))))) (s 2096893 (e (e (e (e l)))) (e (e (e l))))) (s 2031103 (e (e
  l)) (e (e l)))) (s 1048447 (s 1310719 (s 2031103 (s 2096893 (e (e (s 10485751 (s 16248823 (e (e (e l))) (e
  (e (e l)))) (s 16248823 (e (e l)) (e (e l)))))) (e (e (s 10485751 (s 16248823 l l) (s 16248823 l l))))) (s
  2096893 (e (d [1163] (s 10485751 (e l) (e l)))) (e (d [1163] l)))) (s 2031103 (s 2096893 (e (e (s 16248823 l
  l))) (e (e l))) (s 2096893 (e (s 5077759 (e l) (d [1163] l))) (e (s 5077759 l (d [1163] l)))))) (s 1310719
  (s 2031103 (e (e l)) (e (d [1163] l))) (s 2031103 (s 2621119 (e l) (e l)) (s 2621119 (e l) (s 5077759 l
  l))))))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_28 : chk tree_28 (Frame.mk [74167,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [74167,8191,3967,23] 23700058221120312124463539814400 11869023866195240456611375614957 1 74167) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_29 : T :=
  (s 94207 u (s 126943 u (s 131071 u (s 149503 u (s 262111 (s 429823 u (s 524221 u (s 524287 u (s 655351 u (d
  [523,569] (s 2031103 u (s 2991103 (e (s 11960173 u (e (s 23928823 (b 37067647 [761] u (s 38273023 u (e (e (s
  167770111 (e (s 519962623 (d [5197] (d [4483] (s 2147483647 (s 2449165183 (s 4159700983 u (b 5368643551
  [9241] (e (e (e (e (e (d [2153] (e (s 1064883451903 (e (d [13367,25453] (e l))) (e (d [13367,25453]
  l)))))))))) (e (e (e (e l)))))) (s 4159700983 (b 5368643551 [9241] (e (d [60899] (d [26597] (d [1117] l))))
  (e (d [60899] (d [26597] l)))) (b 5368643551 [9241] (e (d [60899] (e l))) (e (d [60899] l))))) (s 2449165183
  (s 4159700983 (s 5368643551 (e (e (d [26597] l))) (e (e l))) (s 5368643551 (e (e l)) (e (e l)))) (s
  4159700983 (s 5368643551 (e (d [60899] l)) (e (d [60899] l))) (s 5368643551 (e (d [60899] l)) (e l))))))) (d
  [683,5197] (d [4483,25463] (s 2147483647 (s 2449165183 (d [9241] l) (d [9241] l)) (s 2449165183 (e l) (e
  l))))))) (e (s 519962623 (d [5197] (e l)) (d [683,5197] (d [25463] l))))))))) (b 37067647 [761] (e (s
  74135293 (e (s 167770111 (e (d [5197] (e (b 2147483647 [4483] (e l) l)))) (e (d [5197] (e l))))) (e (s
  167770111 (e (d [5197] l)) (e (d [5197] l)))))) (s 38273023 (e (e (s 167770111 (e (s 519962623 (d [5197] l)
  (d [5197] l))) (e (s 519962623 l l))))) (e (e (s 167770111 (e l) (e l)))))))))) (d [857,1163] (s 11960173 (s
  16121887 (e (s 32243773 (d [761] l) (d [761] l))) (e (b 46350427 [761] l l))) (s 16121887 (s 30146191 l (s
  32243773 l l)) (s 30146191 l (b 37067647 [761] l l)))))))))))) (s 429823 (s 524287 u (s 655351 (s 1048447 u
  (s 2031103 u (s 3438583 (b 5242807 [857] u (e (s 16121887 u (d [1531] (d [887] (e (e l))))))) (b 5242807
  [857] (e (s 10485613 (s 16121887 u (d [1531] (d [887] (e (e l))))) (s 16121887 (d [1531] (s 32243773 (e (e
  l)) (e (e l)))) (d [1531] (d [887] l))))) (e (s 16121887 (d [1531] l) (d [1531] l))))))) (s 1048447 (s
  2031103 (s 2096893 u (s 3438583 (e (e (s 16248823 (e (e (d [677] (s 167770111 l l)))) (e (e (d [677] l))))))
  (e (e (s 16248823 (e l) (e l)))))) (s 2096893 (s 3438583 (d [857] (e (s 16121887 (e (s 32243773 (e (e (s
  167770111 l l))) (e (e l)))) (e (e (d [677] l)))))) (d [857] (e (s 16121887 (e l) (e l))))) (s 3438583 (d
  [857] (e (s 16121887 l l))) (d [857] (e l))))) (s 2031103 (s 3438583 (e (e l)) (e (e l))) (s 3438583 (d
  [857] l) (d [857] l)))))) (s 524287 (s 655351 (b 1048447 [569] u (s 1048573 u (b 2031103 [523] (s 2991103 u
  (s 5242807 (e (s 10485613 u (b 16248823 [769] (b 16777183 [1531] u (d [887] (s 38273023 u (e (e (s 303792127
  (e (e l)) (e (e l)))))))) (b 16777183 [1531] (d [887] (s 38273023 u (e (e (s 303792127 (e (e l)) (e (e
  l))))))) (d [887] (s 38273023 (e (e (e l))) (e (e (s 303792127 l l))))))))) (e (b 16248823 [769] (b 16777183
  [1531] (d [887] (s 38273023 (e (e l)) (e (e l)))) (d [887] (s 38273023 (e l) (e l)))) (b 16777183 [1531] (d
  [887] (s 38273023 (e l) (e l))) (d [887] (s 38273023 (e l) (e l)))))))) (s 2991103 (s 5242807 (e (s 10485613
  (b 16777183 [1531] (s 23928823 (s 37067647 (e (s 74135293 (e (e (e (e (s 2147483647 (d [33601] l) l))))) (e
  (e (e (e l)))))) (s 38273023 (e (e (e (s 519962623 (e l) (e l))))) (e (e (e l))))) (s 37067647 (e (s
  74135293 (e (e l)) (e (e l)))) (s 38273023 (e (e (e l))) (e (e l))))) (s 23928823 (s 37067647 (e (s 74135293
  (e (e l)) (e l))) (s 38273023 (e (e (e l))) (e (e l)))) (s 37067647 (e (s 74135293 (e l) (e l))) (s 38273023
  (e (e l)) (e (e l)))))) (b 16777183 [1531] (s 23928823 (s 37067647 (e (s 74135293 (e l) (e l))) (s 38273023
  (e (e l)) (e (e l)))) (s 37067647 (e l) (s 38273023 (e (e l)) (e l)))) (s 23928823 (s 37067647 (e l) (s
  38273023 (e l) (e l))) (s 37067647 (e l) (s 38273023 (e l) (e l))))))) (e (b 16777183 [1531] (s 23928823 (s
  37067647 l l) (s 37067647 l l)) (s 23928823 (s 37067647 l l) (s 37067647 l l))))) (b 5242807 [857] (d [1163]
  (s 10485613 (b 16121887 [769] (b 16777183 [1531] (s 32243773 (s 38273023 l l) (s 38273023 l l)) (s 32243773
  l l)) (b 16777183 [1531] (d [887] l) (d [887] l))) (b 16121887 [769] (b 16777183 [1531] (s 32243773 l l) (s
  32243773 l l)) (b 16777183 [1531] (d [887] l) (d [887] l))))) (d [1163] (b 16121887 [769] l (b 16777183
  [1531] (d [887] l) (d [887] l))))))))) (b 1048447 [569] (s 1048573 (b 2031103 [523] u (s 2096893 u (s
  2991103 (e (s 11960173 u (e (s 23928823 (s 37067647 u (s 38273023 u (e (e (s 167770111 (e (s 519962623 (s
  612366631 u (e (b 2147477503 [4483] (s 2147483647 (s 4159700983 (b 5368643551 [9241] (s 8588877823 u (d
  [3919,60899] (d [26597] (s 39186755071 (e (d [171427] (d [1511] (d [1373] l)))) (d [1117] (s 137422045183 (e
  (b 313532612461 [1511,7949] l l)) (e l))))))) (s 8588877823 (d [60899] (d [26597] (d [1117] (e l)))) (d
  [3919,60899] (d [26597] (s 39186755071 (e l) (d [1117] l)))))) (b 5368643551 [9241] (s 8588877823 (d [60899]
  (e (d [1117] (e l)))) (d [3919,60899] (e (s 39186755071 (e l) (d [1117] l))))) (s 8588877823 (d [60899] (e
  (d [1117] l))) (d [3919,60899] (e l))))) (s 4159700983 (s 5368643551 (s 8588877823 (d [60899] (d [26597] l))
  (d [3919,60899] (d [26597] l))) (s 8588877823 (d [60899] (d [26597] l)) (d [3919,60899] l))) (s 5368643551
  (s 8588877823 (d [60899] (e l)) (d [3919,60899] l)) (s 8588877823 (d [60899] l) (d [3919,60899] l))))) (s
  2147483647 (s 4159700983 (b 5368643551 [9241] (s 8588877823 (d [60899] (d [26597] (d [1117] l))) (d
  [3919,60899] (d [26597] l))) (s 8588877823 (d [60899] (d [26597] l)) (d [3919,60899] (d [26597] l)))) (b
  5368643551 [9241] (s 8588877823 (d [60899] (e l)) (d [3919,60899] (e l))) (s 8588877823 (d [60899] l) (d
  [3919,60899] l)))) (s 4159700983 (s 5368643551 (s 8588877823 (d [60899] l) (d [3919,60899] l)) (s 8588877823
  (d [60899] l) (d [3919,60899] l))) (s 5368643551 (s 8588877823 (d [60899] l) (d [3919,60899] l)) (s
  8588877823 l l))))))) (b 612366631 [683] (e (b 2147483647 [4483] (e (b 5368643551 [9241] (s 8588877823 (e l)
  (e l)) (s 8588877823 (e l) (e l)))) (e (s 5368643551 (s 8588877823 l l) (s 8588877823 l l))))) (e (b
  2147477503 [4483] (s 2147483647 (e (b 5368643551 [9241] (s 8588877823 l l) (s 8588877823 l l))) (e l)) (s
  2147483647 (e (b 5368643551 [9241] l l)) (e l))))))) (e (s 519962623 (s 612366631 (e (s 2147483647 l l)) (e
  (s 2147477503 (s 2147483647 l l) (s 2147483647 l l)))) (b 612366631 [683] (e (s 2147483647 l l)) (e (s
  2147477503 l l)))))))))) (s 37067647 (e (s 74135293 (e (s 167770111 (e (e (e (b 2147477503 [4483] (s
  2147483647 (e l) l) (s 2147483647 (e l) l))))) (e (e (e l))))) (e (s 167770111 (e (e l)) (e (e l)))))) (s
  38273023 (e (e (s 167770111 (e (s 519962623 (e l) (e l))) (e (s 519962623 l l))))) (e (e (s 167770111 (e l)
  (e l)))))))))) (d [857,1163] (s 11960173 (s 16121887 (e (s 32243773 (e l) (e l))) (e (s 46350427 l l))) (s
  16121887 (s 30146191 (s 32243773 l l) (s 32243773 (s 38273023 (e l) (e l)) (s 38273023 l l))) (s 30146191 (s
  37067647 l l) (s 37067647 l l)))))))) (b 2031103 [523] (s 2096893 (s 2991103 (e (s 11960173 u (s 16248823 u
  (s 16777183 u (s 23928823 u (s 38273023 (e (e (s 167770111 (e (e (e (b 2147483647 [4483] (d [21407] (b
  5368643551 [9241] l l)) (d [21407] l))))) (e (e (e (s 2147483647 l l))))))) (e (e (s 167770111 (d [14447] (s
  436701037 l l)) (d [14447] (s 436701037 l l))))))))))) (e (s 11960173 (s 16248823 (s 16777183 (e (e (e l)))
  (e (e l))) (s 16777183 (e (e l)) (e (e l)))) (s 16248823 (s 16777183 (s 30146191 (s 38273023 (s 60292381 (e
  l) (e l)) (s 60292381 l l)) (s 38273023 (e l) (e l))) (s 30146191 (s 38273023 (s 60292381 l l) (s 60292381 l
  l)) (s 38273023 (e l) (e l)))) (s 16777183 (s 30146191 (s 38273023 (s 60292381 l l) (s 60292381 l l)) (s
  38273023 (e l) (e l))) (s 30146191 (s 38273023 l l) (s 38273023 l l))))))) (s 2991103 (e (s 11960173 (s
  16248823 (s 16777183 (s 23928823 (e l) (e l)) (s 23928823 (e l) (e l))) (s 16777183 (s 23928823 (e l) (e l))
  (s 23928823 l l))) (s 16248823 (s 16777183 (s 23928823 (s 38273023 l l) (s 38273023 l l)) (s 23928823 (s
  38273023 l l) (s 38273023 l l))) (s 16777183 (s 23928823 (s 38273023 l l) (s 38273023 l l)) (s 23928823 l
  l))))) (e (s 11960173 (s 16248823 l l) (s 16248823 (s 16777183 l l) (s 16777183 l l)))))) (s 2096893 (s
  2991103 (e (s 11960173 (s 16777183 (s 23928823 (e l) (e l)) (s 23928823 l l)) (s 16777183 (s 23928823 (s
  37067647 l l) (s 37067647 l l)) (s 23928823 l l)))) (d [857,1163] (s 11960173 (s 16121887 l l) (s 16121887 l
  (s 16777183 l l))))) (s 2991103 (e (s 11960173 l (s 16777183 l l))) (d [857,1163] (s 11960173 l l)))))) (s
  1048573 (b 2031103 [523] (s 2991103 (e (s 11960173 (s 16248823 (b 23928823 [1531] (e l) (e l)) (b 23928823
  [1531] l l)) (s 16248823 (b 23928823 [1531] (s 38273023 l l) (s 38273023 l l)) (b 23928823 [1531] l l)))) (e
  (s 11960173 (b 16248823 [769] l l) (b 16248823 [769] (b 30146191 [1531] l l) (b 30146191 [1531] l l))))) (s
  2991103 (e (s 11960173 l (d [1531] l))) (d [857,1163] (s 11960173 l l)))) (b 2031103 [523] (s 2991103 (e (s
  11960173 l l)) (e (s 11960173 l l))) (s 2991103 (e (s 11960173 l l)) (d [857,1163] (s 11960173 l l))))))) (s
  655351 (b 1048447 [569] (b 2031103 [523] (s 2096893 (s 2991103 (s 5242807 (e (s 10485613 (s 16248823 (s
  23928823 (s 38273023 (e (e (e (e (e (s 2147483647 (d [21407] (d [9241] (e l))) (d [21407] (e l)))))))) (e (e
  (d [14447] (e l))))) (s 38273023 (e (e (e l))) (e (e l)))) (s 23928823 (s 38273023 (e (e (e l))) (e (e l)))
  (s 38273023 (e (e l)) (e (e l))))) (s 16248823 (s 23928823 (s 38273023 (e (e l)) (e (e l))) (s 38273023 (e
  l) (e l))) (s 23928823 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l)))))) (e (s 16248823 (s 23928823 (s
  38273023 l l) (s 38273023 l l)) (s 23928823 (s 38273023 l l) (s 38273023 l l))))) (s 5242807 (e (s 10485613
  (s 16248823 (e l) (e l)) (s 16248823 (e l) (e l)))) (e (s 16248823 l l)))) (s 2991103 (s 5242807 (e (s
  10485613 (s 16248823 l l) (s 16248823 l l))) (e (s 16248823 l l))) (s 5242807 (e (s 10485613 (s 16248823 l
  l) (s 16248823 l l))) (e l)))) (s 2096893 (s 2991103 (s 5242807 (e (s 10485613 (e l) (e l))) (e (e l))) (b
  5242807 [857] (d [1163] (s 10485613 (s 16121887 l l) (s 16121887 l l))) (d [1163] l))) (s 2991103 (s 5242807
  (e l) (e l)) (b 5242807 [857] (d [1163] l) (d [1163] l))))) (b 2031103 [523] (s 2991103 (s 5242807 (e l) (e
  l)) (s 5242807 (e l) (e l))) (s 2991103 (s 5242807 l l) (b 5242807 [857] l l)))) (b 1048447 [569] (b 2031103
  [523] (s 2096893 (s 2991103 (e l) (e l)) (s 2991103 (e l) (e l))) (s 2096893 (s 2991103 (e l) (d [857,1163]
  l)) (s 2991103 (e l) (d [857,1163] l)))) (b 2031103 [523] (s 2991103 l (e l)) (s 2991103 l l)))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_29 : chk tree_29 (Frame.mk [81919,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [81919,8191,3967,127,73,23] 26177175729076906067792756736000 13109584668314046718421228834949 0 81919) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_30 : T :=
  (s 126943 u (s 131071 u (s 149503 u (s 163819 u (s 262111 (e (s 524221 (s 524287 u (s 741679 u (b 1310719
  [523] u (b 2031103 [1171] u (d [613,641,857] (s 5077759 u (b 10076179 [619] u (s 10403839 u (s 16121887 (d
  [1447,1879] (s 32243773 u (s 38273023 u (s 55016887 u (e (d [9323] (s 382730239 (d [1291] (e (s 2147483647 l
  l))) (s 482339839 (d [1291] (e (s 2147483647 l l))) (d [683,1291,13921] (d [17989] l)))))))))) (b 23928577
  [1447,1879] (s 37067647 (s 47857153 u (s 74135293 u (e (e (e (e (b 2147483647 [17989] (e (b 7657144639
  [9241] (e (e l)) (e (s 21474836479 l l)))) (e (s 7657144639 l (e l)))))))))) (s 38273023 (s 47857153 u (e (e
  (e (s 519962623 u (s 765460459 (e (s 2147483647 (e (d [9241] (e (s 24494734687 u (e (e (d [96043] (s
  196022902783 (s 274842779647 (e (e l)) (e (e l))) (s 274842779647 (e (e l)) (e l)))))))))) (e (e (e l)))))
  (d [17989] (s 2147483647 (e (b 7657144639 [9241] l (e l))) (e (s 7657144639 l l)))))))))) (s 47857153 (d
  [1597] (e (s 382730239 (s 519962623 (e (e (s 2147483647 (s 4159700983 (d [9241] l) (d [9241] l)) (s
  4159700983 l l)))) (e (e (s 2147483647 (e l) l)))) (s 519962623 (d [13921] (d [17989] (s 2147483647 (s
  4159700983 l l) l))) (d [683,13921] (d [17989] l)))))) (d [1597] (e (s 382730239 l (s 519962623 l l)))))))
  (s 37067647 (e (s 74135293 (e (e (b 482339839 [1217] l l))) (e (e l)))) (s 38273023 (e (e (d [6079] l))) (s
  55016887 (e (d [4271] l)) (s 73556113 (e (e l)) (d [1597,9323] (d [6079] l)))))))))))))))) (s 524287 (s
  741679 u (s 1048573 u (b 1310719 [523] u (b 2031103 [1171] u (d [613,641,857] (s 5077759 u (b 10076179 [619]
  u (s 10403839 u (s 16121887 (s 16777183 u (s 20968879 u (b 32243773 [1879] u (b 38273023 [761] u (s 55016887
  u (e (b 167771839 [9323] (e (d [1291,5197] (d [683] (b 2147483647 [10259] (s 2449165183 (d [9241] (s
  8254406143 (d [769] l) (d [769] l))) (s 3521080831 (d [9241] (b 8254406143 [22961] l l)) (d [9241] (s
  8254406143 l l)))) (s 2449165183 (e (s 8254406143 l l)) (s 3521080831 (e l) (e l))))))) (e (s 382730239 (d
  [1291,5197] (e (s 2147483647 (e l) l))) (s 482339839 (d [1291,5197] (s 1224734431 (s 2147483647 l l) (s
  2147483647 l l))) (d [683,1291,5197] (s 1224734431 (b 2147483647 [17989] l l) (b 1530728239 [17989] l (s
  2147483647 l l)))))))))))))) (s 16777183 (s 20968879 u (b 23928577 [1879] u (b 37067647 [761] u (s 38273023
  u (s 55016887 u (s 73556113 u (d [1597,9323] (d [6079] (s 303792127 (s 482339839 (s 519962623 (d [5197] (e
  (s 2147483647 (b 4159700983 [38833] (d [9241] l) (d [9241] l)) (b 4159700983 [38833] l l)))) (d [5197] (d
  [25463] (s 2147483647 (d [38833] l) l)))) (s 519962623 (d [5197] (d [17989] (s 2147483647 (s 4159700983 l l)
  (s 4159700983 l l)))) (d [5197] (d [17989,25463] (s 2147483647 l l))))) (s 382730239 (b 519962623 [1217] (d
  [5197] (s 1531428991 (s 2147483647 (s 3062857981 l l) l) (s 2147483647 (s 4159700983 l l) l))) (d [5197] (s
  1531428991 (b 2147483647 [25463] l l) (b 2147483647 [25463] l l)))) (b 482339839 [1217] (s 519962623 (d
  [5197] (d [571] (s 2147483647 (s 2449165183 l l) l))) (d [683,5197] (d [571,11783,25463] l))) (s 519962623
  (b 665845759 [5197] (d [683] (s 2147483647 l l)) (d [571,683] (b 1530728239 [17989] l (s 1531428991 (s
  2147483647 l l) (s 2147483647 l l))))) (b 665845759 [683,5197] (d [683] (b 2147483647 [25463] l l)) (d
  [571,683,11783] (b 1530728239 [17989] l (s 1531428991 l (b 2147483647 [25463] l l))))))))))))))))) (s
  20968879 (s 23928577 u (s 37067647 u (s 38273023 u (b 55016887 [1483] (e (d [4271] (d [6079] (s 519962623 (e
  (e (s 2147483647 (s 4159700983 (s 4261412863 (d [9241] (e l)) (d [9241] l)) (s 4261412863 (d [9241] l) (d
  [9241] l))) (s 4159700983 (s 4261412863 (e l) (e l)) (s 4261412863 (e l) (e l)))))) (e (e (s 2147483647 (s
  4261412863 l l) (s 4261412863 l l)))))))) (s 73556113 (e (e (e (e l)))) (e (d [6079] (s 303792127 (s
  519962623 (e l) (e l)) (b 519962623 [1217] (d [683] l) (d [683] l)))))))))) (b 23928577 [1879] (b 37067647
  [761] (s 47857153 u (s 74135293 u (e (s 167771839 u (e (d [5197] (e (b 2147483647 [17989] (e (b 7657144639
  [9241] (e (e l)) (e (s 21474836479 l l)))) (e (s 7657144639 l (e l))))))))))) (s 38273023 (s 47857153 u (e
  (s 167771839 u (e (s 519962623 (b 765460459 [5197] u (d [17989] (s 2147483647 u (s 4159700983 u (s
  7657144639 u (s 10399252459 (e (e (d [20897] (d [28627] (s 196022902783 (s 274842779713 (e (e (e l))) (e (s
  549686607871 (e (e l)) (e (e l))))) (s 274842779713 (e (e l)) (e (s 549686607871 (e l) (e l))))))))) (e (s
  21474836479 (e (d [20897] (d [28627] (s 196022902783 l l)))) (d [3931] (d [20897] (d [28627] l))))))))))) (b
  765460459 [5197] (e (b 2147483647 [25463] (e (d [9241] (d [1009] (s 24494734687 (e (d [20897] l)) (e l)))))
  (e (e (d [1009] l))))) (d [17989] (b 2147483647 [25463] (e (b 7657144639 [9241] (e l) (e l))) (e (s
  7657144639 l l)))))))))) (s 47857153 (d [1597] (s 167771839 (e (s 519962623 u (d [683,5197] (d [10259,25463]
  (s 2147483647 (s 2449165183 (d [9241] (e (e (e l)))) (d [9241] (e (e l)))) (s 2449165183 (e (e l)) (e (e
  l)))))))) (e (s 382730239 (s 519962623 (d [5197] (e (s 2147483647 (s 4159700983 (d [9241] l) (d [9241] l))
  (s 4159700983 l l)))) (d [5197] (d [25463] (s 2147483647 (e l) (e l))))) (s 519962623 (d [5197] (s
  1224734431 (b 2147483647 [17989] (s 4159700983 l l) (s 4159700983 l l)) (b 1530728239 [17989] (s 2147483647
  l l) (s 2147483647 (s 2449165183 l (s 4159700983 l l)) (s 2449165183 l l))))) (d [683,5197] (s 1224734431 (b
  2147483647 [17989,25463] l l) (b 1530728239 [17989] l (b 2147483647 [25463] l l))))))))) (d [1597] (s
  167771839 (e (s 519962623 l l)) (e (s 382730239 l (s 519962623 l l)))))))) (b 37067647 [761] (e (s 74135293
  (e (s 167771839 (e (d [1217,5197] l)) (e (b 482339839 [1217] l l)))) (e (s 167771839 (e l) (e l))))) (s
  38273023 (e (e (s 167771839 (d [6079] l) (d [6079] l)))) (s 55016887 (e (b 167771839 [4271] (d [6079] l) (d
  [6079] l))) (s 73556113 (e (s 167771839 l (e l))) (d [1597,9323] (s 167771839 (b 303792127 [6079] l l) (b
  303792127 [6079] l l))))))))))))))))))) (s 741679 (e (s 1483357 u (s 2031103 (d [641] (e (e (s 16248823 (e
  (d [761] (d [599] l))) (e (d [761] l)))))) (d [641] (e (e l)))))) (b 1310719 [523] (s 2031103 (d [641] (e (s
  10485751 (s 16248823 (s 23928577 l l) (s 23928577 l l)) (s 16248823 (s 23928577 l l) (s 23928577 l l))))) (d
  [641,857] (e (s 10485751 l l)))) (b 2031103 [1171] (d [613,641] (d [619] l)) (d [613,641,857] (s 5077759 l
  (b 10076179 [619] l l))))))))) (e (s 524287 (s 741679 (s 1048447 (s 1048573 (s 1483357 u (s 2031103 (s
  2096893 u (d [641] (e (s 16248823 (e (e (d [599] (e l)))) (e (e (d [599] l))))))) (s 2096893 (d [641] (e (e
  (e (e l))))) (d [641] (e (e l)))))) (s 1483357 (s 2031103 (s 2096893 u (s 2966713 (d [641] (e (s 16248823 (s
  16777183 u (e (e (e (e (e (e l))))))) (s 16777183 (e (e (e (e (e (e l)))))) (e (e (e l))))))) (d [641] (e (s
  16248823 (s 16777183 (e (e l)) (e l)) (s 16777183 (e l) (e l))))))) (s 2096893 (s 2966713 (d [641] (e (s
  16777183 (e (e (e (e (s 519962623 l l))))) (e (e (e l)))))) (d [641] (e (s 16777183 (e l) (e l))))) (s
  2966713 (d [641] (e (s 16777183 (e l) (e l)))) (d [641] (e l))))) (s 2031103 (s 2096893 (d [641] (e (s
  16248823 (s 16777183 l l) (s 16777183 l l)))) (d [641] (e (s 16248823 l l)))) (s 2096893 (d [641] (e (e l)))
  (d [641] (e l)))))) (s 1048573 (s 1483357 (s 2031103 (s 2966713 (d [641] (e (s 16248823 (d [1531] (e (e (e
  (e (e l)))))) (d [1531] (e (e l)))))) (d [641] (e (s 16248823 (d [1531] l) (d [1531] l))))) (s 2966713 (d
  [641] (e (d [1531] l))) (d [641] (e l)))) (s 2031103 (d [641] (e (e l))) (d [641] (e l)))) (s 1483357 (s
  2031103 (s 2966713 (d [641] (e l)) (d [641] (e l))) (s 2966713 (d [641] (e l)) (d [641] l))) (s 2031103 (d
  [641] (e l)) (d [641] l))))) (s 1048447 (s 1048573 (b 1310719 [523] (s 2031103 (s 2096893 (d [641] (e (s
  10485751 (s 16248823 (s 23928577 (s 38273023 (s 47857153 u (e (e (e (e l))))) (s 47857153 (e (e (d [14447]
  (s 612366631 l l)))) (e (e (d [14447] l))))) (s 38273023 (e (e (e l))) (s 55016887 (e (d [4271] l)) (e (e
  l))))) (s 23928577 (s 38273023 (s 47857153 (e (e (e l))) (e (e l))) (s 47857153 (e (e l)) (e (e l)))) (s
  38273023 (e (e l)) (s 55016887 (e l) (e l))))) (s 16248823 (s 23928577 (s 38273023 (s 47857153 (e (e l)) (e
  (e l))) (s 47857153 (e (e l)) (e l))) (s 38273023 (e (e l)) (s 55016887 (e l) (e l)))) (s 23928577 (s
  38273023 (s 47857153 (e l) (e l)) (s 47857153 (e l) (e l))) (s 38273023 (e l) (s 55016887 l (e l)))))))) (d
  [641] (e (s 10485751 (s 16248823 (s 23928577 l l) (s 23928577 l l)) (s 16248823 (s 23928577 l l) (s 23928577
  l l)))))) (s 2096893 (d [641,857] (e (s 10485751 (s 16121887 (e l) (s 23928577 l l)) (s 16121887 (e l) (s
  23928577 l l))))) (d [641,857] (e (s 10485751 (s 16121887 l l) (s 16121887 l l)))))) (b 2031103 [1171] (s
  2096893 (d [613,641] (d [619] (s 10403839 (s 16248823 l l) (s 16248823 l l)))) (d [613,641] (d [619] (s
  10403839 l l)))) (s 2096893 (d [613,641,857] (s 5077759 (e l) (b 10076179 [619] l l))) (d [613,641,857] (s
  5077759 (e l) (b 10076179 [619] l l)))))) (b 1310719 [523] (s 2031103 (s 2096893 (d [641] (e (s 10485751 (s
  16248823 l l) (s 16248823 l l)))) (d [641] (e l))) (s 2096893 (d [641,857] (e l)) (d [641,857] (e l)))) (b
  2031103 [1171] (s 2096893 (d [613,641] (d [619] l)) (d [613,641] (d [619] l))) (s 2096893 (d [613,641,857]
  (s 5077759 l (b 10076179 [619] l l))) (d [613,641,857] (s 5077759 l l)))))) (s 1048573 (b 1310719 [523] (s
  2031103 (d [641] (e (s 10485751 l l))) (d [641,857] (e l))) (b 2031103 [1171] (b 2621119 [613] (d [641] (e
  l)) (d [641] (b 10403839 [619] l l))) (b 2621119 [613] (d [641,857] l) (b 5077759 [641,857] l l)))) (b
  1310719 [523] (s 2031103 (d [641] (e l)) (d [641,857] (e l))) (b 2031103 [1171] (b 2621119 [613] (d [641] l)
  (d [641] l)) (b 2621119 [613] (d [641,857] l) (b 5077759 [641,857] l l))))))) (s 741679 (s 1048447 (s
  1483357 (s 2031103 (s 2096893 (s 2966713 (d [641] l) (d [641] l)) (s 2966713 (d [641] l) (d [641] l))) (s
  2096893 (s 2966713 (d [641] l) (d [641] l)) (s 2966713 l l))) (s 2031103 (s 2096893 (d [641] l) (d [641] l))
  (s 2096893 (d [641] l) (d [641] l)))) (s 1483357 (s 2031103 l l) (s 2031103 l l))) (s 1048447 (b 1310719
  [523] (s 2031103 (s 2096893 (d [641] l) (d [641] l)) (s 2096893 (d [641,857] l) (d [641,857] l))) (b 2031103
  [1171] (s 2096893 (d [613,641] l) (d [613,641] l)) (s 2096893 (d [613,641,857] l) (d [613,641,857] l)))) (b
  1310719 [523] (s 2031103 (d [641] l) (d [641,857] l)) (b 2031103 [1171] (b 2621119 [613] l l) (b 2621119
  [613] l l))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_30 : chk tree_30 (Frame.mk [94207,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [94207,8191,3967,127,73] 30103752088438441977961670246400 15076046373220637449215794929797 1 94207) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_31 : T :=
  (s 131071 (s 149503 u (s 163819 u (s 235519 u (s 262111 u (s 429823 u (s 524287 u (s 741679 u (b 942079
  [569] u (s 1048447 u (s 1074559 u (b 1310719 [523] (e (s 2991103 u (s 4194271 u (e (s 10485751 (b 12058531
  [769] u (s 16248703 u (d [1459,1531] (b 33292033 [887] (s 38273023 u (e (e (s 259979263 (e (d [3907] (b
  1760559103 [3079] l (b 2147483647 [4021] l l)))) (e (s 747440383 (d [3079] l) (b 1186155391 [3907] l
  l))))))) (s 38273023 (b 67108351 [6451] (e (s 259979263 u (e (s 536866807 u (s 747440383 u (d [3079,3907] (b
  2147483647 [1483] (b 4159668223 [2917] (s 4261412863 (d [3673,9241,33601,66089] (d [523,761,42197] (e (s
  61740101887 (e (e l)) (s 85899272191 (s 98783492671 (d [13411] l) (d [13411] l)) (s 98783492671 (e l) (e
  l))))))) (d [3673,9241,33601,66089] (d [523,761,1489,42197] (e (s 61740101887 l l))))) (s 4261412863 (d
  [3673,9241,33601,66089] (d [523,761,42197] (e (s 61740101887 l l)))) (b 8254341631
  [2089,3673,9241,33601,66089] (d [523,761,42197] (e l)) (d [523,761,1489,42197] (s 23731232191 l (e l))))))
  (b 4159668223 [2917] (s 4261412863 (d [3673,33601,66089] (d [523,761,42197] (e l))) (d [3673,33601,66089] (d
  [523,761,1489,42197] (e l)))) (s 4261412863 (d [3673,33601,66089] (d [523,761,42197] l)) (b 8254341631
  [2089,3673,33601,66089] (d [523,761,42197] l) (d [523,761,1489,42197] l))))))))))) (e (s 259979263 (e (d
  [3907] (d [1483,3079,8941] l))) (e (s 747440383 (d [3079,8941] l) (d [3079,3907,8941] l)))))) (b 67108351
  [6451] (e (s 259979263 (s 303792127 (s 536866807 (d [3907] l) (d [3907] l)) (s 536866807 (d [3907] l) (d
  [3907] l))) (s 303792127 (s 536866807 l l) (s 536866807 (s 747440383 l l) (s 747440383 l l))))) (d [4987] (s
  259979263 (s 303792127 (e l) (e l)) (s 303792127 l (e l)))))))))) (b 12058531 [769] (s 16248703 u (d
  [1459,1531] (b 38273023 [887] (e (d [1789] (s 259979263 (e (d [2131] l)) (e l)))) (e (d [1789] (s 259979263
  l l)))))) (s 16248703 (d [1531] (b 33292033 [887] (s 38273023 (e (d [2239] (e (e (d [2131] l))))) (e (d
  [2239] (e l)))) (s 38273023 (b 67108351 [6451] (d [2239] (e (e l))) (d [2239] (e (e l)))) (b 67108351 [6451]
  (d [2239] (e l)) (d [2239,4987] (e l)))))) (d [1459,1531] (b 33292033 [887] (s 38273023 (e (e l)) (e (e l)))
  (s 38273023 (b 67108351 [6451] (e (s 259979263 l l)) (e l)) (b 67108351 [6451] (e l) (d [4987] l))))))))))))
  (b 2621119 [613] (s 2991103 (s 4194271 u (e (s 16248703 (s 23928823 (s 38273023 (s 67108351 (d [2239] (e l))
  (d [2239] (e l))) (s 67108351 (d [2239] (e l)) (d [2239,4987] l))) (s 38273023 (s 67108351 (d [2239] l) (d
  [2239] l)) (s 67108351 (d [2239] l) (d [2239,4987] l)))) (b 23928823 [1459] (s 38273023 (s 67108351 (e l) (e
  l)) (s 67108351 (e l) (d [4987] l))) (s 38273023 (s 67108351 l l) (s 67108351 l l)))))) (s 4194271 (e (s
  16248703 (e (s 33554167 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l)))) (d [1459] (s 33554167 (s
  38273023 (e l) (e l)) (s 38273023 (e l) (e l)))))) (e (s 12058531 (s 16248703 (e l) (d [1459] l)) (s
  16248703 (e l) (d [1459] l)))))) (s 2991103 (s 4194271 (d [619] (s 16248703 (b 23928823 [1531,1879] (s
  33554167 (s 38273023 (s 41937919 (e l) (e l)) (s 41937919 (e l) (e l))) (s 38273023 (s 41937919 (e l) (e l))
  (s 41937919 (e l) (e l)))) (s 33554167 (s 38273023 (s 41937919 l (e l)) (s 41937919 l (e l))) (s 38273023 (s
  41937919 l (e l)) (s 41937919 l (e l))))) (b 23928823 [1459,1531,1879] (s 33554167 (s 38273023 (s 40621759 l
  (s 41937919 l (e l))) (s 40621759 l (s 41937919 l (e l)))) (s 38273023 (s 40621759 l (s 41937919 l (e l)))
  (s 40621759 l (s 41937919 l l)))) (s 33554167 (s 38273023 l l) (s 38273023 l l))))) (d [619] (s 16248703 (b
  23928823 [1531,1879] l l) (b 23928823 [1459,1531,1879] l l)))) (s 4194271 (d [619] (b 10403839 [1109] (b
  16248703 [769] (d [1531] l) (d [1459,1531] l)) (b 16248703 [769] (b 29911039 [1531,1879] l l) (b 29911039
  [1031,1459,1531,1879] l l)))) (d [619] (b 10403839 [1109] (b 12058531 [769] l (s 16248703 l l)) (b 12058531
  [769] (s 16248703 l l) (s 16248703 l l)))))))))))))))))) (s 149503 (s 163819 u (s 235519 u (s 262111 u (e (s
  524287 u (s 942079 (s 1048447 u (e (e (e (s 16248703 l l))))) (s 1048447 (s 1310719 (s 2096893 u (s 2991103
  u (e (s 10485751 (s 16248703 u (e (e (e (s 151895047 (s 259979263 (e (d [3907] l)) (e l)) (s 259979263 (d
  [839] l) (d [839] l))))))) (s 16248703 (e (e (e (b 151895047 [2239] (e l) (e l))))) (e (e (e l)))))))) (s
  2096893 (b 2990059 [613] (s 2991103 u (e (e (s 16248703 (s 23920471 u (e (e (d [2239] (s 275085427 (s
  532610821 (e l) (e l)) (s 532610821 (e l) (e l))))))) (s 23920471 (e (e (e (s 259979263 (e l) (e l))))) (e
  (e (e l)))))))) (s 2991103 (e (s 11960239 u (s 16248703 (b 23928823 [1879] u (d [5009] (e (d [2239] (s
  239288239 (d [839] (e l)) (b 324974059 [839] (e (e l)) (e (d [4507] l)))))))) (b 23928823 [1879] (s 40621759
  (e (d [6637] (d [839] (e (e l))))) (d [5009] (e (s 259979263 (d [839,3251] l) (d [839,3251] l))))) (s
  40621759 (e (d [6637] l)) (d [5009] (e l))))))) (e (s 10403839 (s 16248703 (e (e l)) (e l)) (s 11960239 (s
  16248703 (e (e l)) (e l)) (s 16248703 (b 29911039 [1879] l (d [5009] l)) (b 29911039 [1031,1879] l l)))))))
  (b 2990059 [613] (s 2991103 (e (e (s 16248703 (s 23920471 (s 23928823 (e (e (d [2239] l))) (e (e l))) (s
  23928823 (e (e l)) (e (e l)))) (s 23920471 (s 23928823 (e (e l)) (e l)) (s 23928823 (e l) (e l)))))) (e (e
  (s 16248703 (s 23920471 l l) (s 23920471 l l))))) (s 2991103 (e (s 11960239 (s 16248703 l l) (s 16248703 (b
  23928823 [1879] l l) (b 23928823 [1879] l l)))) (e (s 10403839 (s 16248703 l l) (s 11960239 l (s 16248703 l
  l)))))))) (s 1310719 (e (s 2991103 (e (s 10485751 (s 16248703 l l) (s 16248703 l l))) (e (s 10485751 (b
  16248703 [769] l l) (b 16248703 [769] l l))))) (b 2621119 [613] (s 2991103 (e (e l)) (e (e l))) (s 2990059
  (s 2991103 (e (e l)) (e (e l))) (s 2991103 (e (s 11960239 l l)) (e (s 10403839 l l))))))))))))) (s 163819 (e
  (s 429823 (s 524287 u (e (e (s 3438583 u (d [787] (e (s 16248703 (e (e (e (d [647,2239] l)))) (e (e (e
  l)))))))))) (s 524287 (d [569] (s 1048573 u (d [523] (s 2991103 (d [787] (e (s 16248703 (s 16777183 (s
  23928823 (s 38273023 u (e (d [2239] (e (s 382681183 (e l) (e l)))))) (s 38273023 (e (d [2239] (e l))) (e (d
  [2239] (e l))))) (s 23928823 (s 38273023 (e (d [2239] (e l))) (e (d [2239] l))) (s 38273023 (e (d [2239] l))
  (e (d [2239] l))))) (s 16777183 (b 23928823 [1459] (s 38273023 (e (e (s 259979263 l l))) (e (e l))) (s
  38273023 (e (e l)) (e (e l)))) (b 23928823 [1459] (s 38273023 (e (e l)) (e l)) (s 38273023 (e l) (e l)))))))
  (d [787] (e (b 16248703 [1667] (s 16777183 (e l) (e l)) (s 16777183 (d [1459] l) (d [1459] l))))))))) (d
  [569] (d [523] (s 2991103 (d [787] l) (d [787] l))))))) (s 235519 (s 262111 (e (s 524221 u (s 524287 u (e (d
  [523] (e (e (s 16248703 (e l) (d [1459] l))))))))) (e (s 524287 (s 1048447 (s 1048573 (b 2096893 [523] u (e
  (e (s 16248703 (e l) (d [1459] l))))) (b 2096893 [523] (e (e (s 16248703 l l))) (e (e (s 16248703 l l)))))
  (s 1048573 (d [523] (e (e (s 16248703 l l)))) (d [523] (e (e l))))) (s 1048447 (d [523] (s 2096893 (e l) (e
  l))) (d [523] (e l)))))) (s 262111 (s 429823 (s 524221 (s 524287 u (e (s 1310719 u (d [613] (s 3438583 (e (s
  10403839 (s 16248703 (d [1447] (e (s 83230711 (d [2239] (e (e l))) (d [2239] (e l))))) (d [1447] (e (s
  83230711 (e l) (e l))))) (s 16248703 (d [1447,1879] (e (e l))) (d [1447,1879] (s 40621759 (e l) (e l))))))
  (e (s 8596459 (s 16248703 (d [1447] l) (d [1447] l)) (s 10403839 (s 16248703 (d [1447] l) (d [1447] l)) (s
  16248703 (d [1447,1879] l) (d [1447,1879] l)))))))))) (s 524287 (e (s 1048573 u (s 1310719 u (d [613] (s
  3438583 (e (s 10403839 (s 16248703 (s 16777183 u (d [761] (e (s 83230711 (d [2239] (e (d [5197] l))) (d
  [2239] (e l)))))) (s 16777183 (d [761] (e (s 83230711 (e (s 259979263 (e (d [5197] l)) (e l))) (e (s
  259979263 (d [14591] l) (d [14591] l)))))) (d [761] (e (s 83230711 (e l) (e l)))))) (s 16248703 (s 16777183
  (s 20968879 (e (d [1483] (d [2239] (e (e l))))) (d [761,1879] (e (d [2239] (s 324974059 l l))))) (s 20968879
  (e (d [1483] (d [2239] l))) (d [761,1879] (e (d [2239] l))))) (s 16777183 (s 20968879 (e (d [1483] (e l)))
  (b 40621759 [761,1879] (e (d [6637] l)) (e (e l)))) (s 20968879 (e (d [1483] l)) (b 40621759 [761,1879] (e
  l) (e l))))))) (e (s 8596459 (s 16248703 (s 16777183 (d [761] (e l)) (d [761] l)) (s 16777183 (d [761] l) (d
  [761] l))) (s 10403839 (s 16248703 (s 16777183 (d [761] (e l)) (d [761] l)) (s 16777183 (d [761] l) (d [761]
  l))) (s 16248703 (s 16777183 (s 20968879 (e l) (d [761,1879] l)) (s 20968879 (e l) (d [761,1879] l))) (s
  16777183 (s 20968879 (e l) (b 40621759 [761,1879] l l)) (s 20968879 l (b 40621759 [761,1879] l l))))))))))))
  (e (s 1310719 (e (s 3438583 (e (s 10485751 l l)) (e l))) (d [613] (s 3438583 (e l) (e l))))))) (s 524221 (s
  524287 (s 741679 u (b 942079 [569] u (s 1048573 u (s 1074559 u (b 1310719 [523] (e (s 2991103 u (e (s
  10485751 (s 16248703 u (b 16777183 [1447] u (d [1459] (s 38273023 (s 48228331 u (e (e (s 259979263 (e (d
  [3907] (d [3079] l))) (e (s 747440383 (d [3079] l) (d [3079,3907] l))))))) (s 48228331 (e (e (s 259979263 (s
  303792127 (e (e l)) (e (e l))) (s 303792127 (e (e l)) (e (s 1186155391 l l)))))) (e (e (s 259979263 (s
  303792127 (e l) (e l)) (s 303792127 l (e l)))))))))) (s 16248703 (b 16777183 [1447] (e (s 38273023 u (s
  48228331 u (e (d [2239] (s 303792127 (e (d [2131] l)) (e (d [2131] l)))))))) (e (s 38273023 (s 48228331 (e
  (d [2239] (e (d [2131] l)))) (e (d [2239] (e l)))) (s 48228331 (e (d [2239] (s 303792127 l l))) (e (d [2239]
  l)))))) (b 16777183 [1447] (d [1459] (s 38273023 (s 48228331 (e (e (s 259979263 (e l) (e l)))) (e (e (s
  259979263 (e l) (e l))))) (s 48228331 (e (e (s 259979263 l l))) (e (e l))))) (d [1459] (s 38273023 (s
  48228331 (e (e l)) (e (e l))) (s 48228331 (e (e l)) (e (e l))))))))))) (d [613] (s 2991103 (d [619] (e (s
  16248703 (b 16777183 [1447] (b 23928823 [1879] (s 38273023 l l) (s 38273023 l l)) (b 23928823 [1879] l l))
  (b 16777183 [1447] (b 23928823 [1459,1879] l l) (b 23928823 [1459,1879] l l))))) (d [619] (b 10403839 [1109]
  (s 16248703 l l) (s 16248703 l l)))))))))) (s 741679 (e (s 1483357 (e (s 2966713 (e (e (s 16248703 (d [1447]
  l) (d [1447] l)))) (e (e l)))) (e (e l)))) (b 942079 [569] (d [523] (e (e l))) (s 1074559 (e (s 2149117 (e
  (s 4298233 (e l) (e l))) (e l))) (b 1310719 [523] (e (s 2991103 (e l) (e l))) (d [613] (s 2991103 (d [619]
  l) (d [619] l)))))))) (s 524287 (s 741679 (s 1048573 (s 1483357 u (e (e (e (s 16248703 (e l) (e l)))))) (s
  1483357 (e (s 2966713 (e (e (s 16248703 (s 16777183 (d [761] l) (d [761] l)) (s 16777183 (d [761] l) (d
  [761] l))))) (e (e (s 16248703 l l))))) (e (e (e l))))) (b 942079 [569] (s 1048573 (d [523] (e (e (s
  16248703 l l)))) (d [523] (e (e l)))) (s 1048573 (s 1074559 (e (s 2149117 (e (s 4298233 (e (s 16248703 (e (d
  [761,1307] l)) (e (d [761,1307] l)))) (e (s 16248703 (e l) (e l))))) (e (e (s 16248703 l l))))) (b 1310719
  [523] (e (s 2991103 (e (s 10485751 (s 16248703 (s 23928823 l l) (b 23928823 [1459] l l)) (s 16248703 l l)))
  (e (s 10485751 (s 16248703 l l) (s 16248703 l l))))) (d [613] (s 2991103 (d [619] (e l)) (d [619] (b
  10403839 [1109] l l)))))) (s 1074559 (e (s 2149117 (e (s 4298233 (e l) (e l))) (e (e l)))) (b 1310719 [523]
  (e (s 2991103 (e (s 10485751 l l)) (e (s 10485751 l l)))) (d [613] (s 2991103 (d [619] l) (d [619] l))))))))
  (s 741679 (e (s 1483357 (e (s 2966713 (e l) (e l))) (e l))) (b 942079 [569] (d [523] (e l)) (s 1074559 (e l)
  (b 1310719 [523] (e (s 2991103 l (e l))) (d [613] l)))))))) (s 429823 (s 524287 (s 1048447 (s 1048573 (s
  1310719 (s 2096893 (s 3438583 (e (s 10485751 (s 16248703 l l) (s 16248703 l l))) (e (s 10485751 l l))) (s
  3438583 (e (s 10485751 l l)) (e (s 10485751 l l)))) (s 2096893 (b 3438583 [613] (e (s 10403839 l l)) (e l))
  (b 3438583 [613] (e l) (e l)))) (s 1310719 (s 2096893 (s 3438583 (e l) (e l)) (s 3438583 (e l) (e l))) (s
  2096893 (b 3438583 [613] (e l) (e l)) (b 3438583 [613] (e l) (e l))))) (s 1048573 (s 1310719 (e (s 3438583
  (e l) (e l))) (b 2621119 [613] (s 3438583 l l) (s 3438583 (e l) (e l)))) (s 1310719 (e (s 3438583 l l)) (b
  2621119 [613] l (s 3438583 l l))))) (s 1048447 (s 1310719 (s 2096893 (s 3438583 l l) (s 3438583 l l)) (s
  2096893 l l)) (s 1310719 (e l) (b 2621119 [613] l l)))) (s 524287 (s 741679 (s 1048447 (s 1048573 (s 1483357
  (s 2096893 (s 2966713 (e l) (e l)) (s 2966713 (e l) (e l))) (s 2096893 (e l) (e l))) (s 1483357 (s 2096893
  (s 2966713 (e l) (e l)) (s 2966713 l l)) (s 2096893 (e l) (e l)))) (s 1048573 (s 1483357 (e l) (e l)) (s
  1483357 (e l) (e l)))) (b 942079 [569] (s 1048447 (s 1048573 (b 2096893 [523] (e l) (e l)) (b 2096893 [523]
  (e l) (e l))) (s 1048573 (d [523] (e l)) (d [523] (e l)))) (s 1048447 (s 1048573 (s 1074559 (s 2096893 (s
  2149117 (e l) (e l)) (s 2149117 (e l) (e l))) (b 1310719 [523] (s 2096893 (s 2991103 (e l) (e l)) (s 2991103
  (e l) (e l))) (s 2096893 (b 2991103 [613] l (d [619] l)) (b 2991103 [613] l l)))) (s 1074559 (s 2096893 (s
  2149117 l l) (s 2149117 l l)) (b 1310719 [523] (s 2096893 (s 2991103 l (e l)) (s 2991103 l l)) (s 2096893 (b
  2991103 [613] l l) (b 2991103 [613] l l))))) (s 1048573 (s 1074559 (e l) (b 1310719 [523] (e (s 2991103 l
  l)) (b 2621119 [613] l l))) (s 1074559 (e l) (b 1310719 [523] (e l) (b 2621119 [613] l l))))))) (s 741679 (s
  1048447 l l) (b 942079 [569] (s 1048447 (d [523] l) (d [523] l)) (s 1048447 (s 1074559 l (b 1310719 [523] (s
  2096893 l l) (s 2096893 l l))) (s 1074559 l (b 1310719 [523] (e l) (b 2621119 [613] l l)))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_31 : chk tree_31 (Frame.mk [126943,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [126943,8191,127,73,23] 40564396920800033738646041395200 20314823258948351817973193666853 1 126943) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_32 : T :=
  (s 912409 u (s 942079 u (s 1048447 u (s 1048573 u (s 1310719 u (s 2031103 u (b 2621119 [613] u (s 2990059 u
  (s 2991103 u (b 4194271 [857] u (s 5077759 u (b 10076179 [1163] (b 12058531 [769] u (b 16777183 [1531] (e (b
  67108351 [6451] (e (e (d [839] (s 536866807 (s 880273663 (e (s 2147483647 (d [33601] l) l)) (e (s 2147483647
  (s 3708033871 l l) l))) (s 880273663 (e (s 2147483647 l l)) (e (s 2147483647 l l))))))) (e (e (d [839] (s
  880273663 l l)))))) (e (b 67108351 [6451] (e (e l)) (e (e l)))))) (s 10403839 (b 12058531 [769] (b 16777183
  [1531] u (e (e (s 83230711 u (d [1789] (d [839] (b 519962623 [14591] (e (e (s 2147483647 (s 4159700983 (d
  [9241,33601,61129] (b 9796632583 [1447] u (e (d [26597] (d [20897] (d [593,7817] (e l))))))) (d
  [9241,33601,61129] (b 9796632583 [1447] (e (e (d [20897] l))) (e (e (d [20897] l)))))) (s 4159700983 (d
  [33601,61129] (b 9796632583 [1447] (e (d [26597] l)) (e (d [26597] l)))) (d [33601,61129] (b 9796632583
  [1447] (e l) (e l))))))) (e (e (s 2147483647 (d [33601] (d [1447,9241,61129] l)) (d [33601] (d [1447,61129]
  l)))))))))))) (b 16777183 [1531] (e (b 67108351 [6451] (s 83230711 u (e (d [839] (b 519962623 [14591] (s
  536866807 (s 880273663 (e (s 2147483647 (s 4159700983 l l) l)) (d [22669] (s 2147483647 (s 3828612751 l l)
  l))) (s 880273663 (e (s 2147483647 l l)) (d [22669] (s 2147483647 l l)))) (s 536866807 (s 880273663 (e (s
  2147483647 l l)) (d [22669] (s 2147483647 l l))) (s 880273663 (e l) (d [22669] l))))))) (s 83230711 (e (d
  [839] (s 519962623 (s 880273663 (d [8941] l) (d [8941] l)) (s 880273663 (s 1039917313 l l) (s 1039917313 l
  (d [8941] l)))))) (e (d [839] (b 519962623 [14591] (s 880273663 l l) (s 880273663 l l))))))) (e (b 67108351
  [6451] (s 83230711 (e (d [839] l)) (e (d [839] l))) (s 83230711 (e (d [839] l)) (e (d [839] l))))))) (s
  11960239 (b 12058531 [769] (s 16121887 u (b 16777183 [1531] u (d [887] (e (d [1789] (d [6079] (s 519962623
  (e (e l)) (e l)))))))) (s 16121887 (b 16777183 [1531] u (s 32243773 (d [6451] (s 67108351 u (e (e (e (e (b
  2147205121 [8941] (s 2147483647 (s 4127202943 l l) l) (s 2147483647 (s 3086984191 l l) (s 3086984191 l
  l))))))))) (d [6451] (s 67108351 (e (e (d [1291] (s 536866807 (e l) (e l))))) (e (e (d [1291] l))))))) (b
  16777183 [1531] (b 33292033 [887] (e (e (e (s 519962623 (e (e (s 2147483647 l l))) (e (e l)))))) (s 46350427
  (s 67108351 (e (e (e (s 536866807 (e (e (s 2147483647 u (d [33601] (s 6123642367 (e (s 12247284733 u (e (d
  [33773] (e (e (e l))))))) (e (e (s 24494569471 (d [33773] (s 48989138941 (e l) (e l))) (d [33773] (e
  l)))))))))) (e (e (s 2147483647 (d [33601] (b 6123642367 [9241] (d [761] l) (d [761] l))) (d [33601] (s
  6123642367 l l))))))))) (e (e (e (e l))))) (b 67108351 [6451] (e (d [6079] (s 519962623 (s 536866807 (e l)
  (e l)) (s 536866807 (s 741606847 l l) (s 741606847 l l))))) (e (d [6079] (s 519962623 l l)))))) (b 33292033
  [887] (e (e (e l))) (s 46350427 (s 67108351 (e (e l)) (e l)) (b 67108351 [6451] (e (d [6079] l)) (e (d
  [6079] l)))))))) (b 12058531 [769] (s 16121887 (b 16777183 [1531] u (b 32243773 [1879] (s 41937919 u (d
  [5009] (d [1789] (s 167751679 u (s 167771839 u (d [839] (s 671006719 (e (s 1342013437 (s 2147483647 (s
  4127202943 l l) (s 4127202943 l l)) (s 2147483647 (s 4127202943 l l) (s 4127202943 l l)))) (d [907,4507] (b
  2147483647 [17989] (s 4127202943 l l) l))))))))) (s 41937919 (e (d [1789] (d [839] (d [1291] (e l))))) (d
  [5009] (d [1789] (s 167751679 (d [839] (d [1291] l)) (s 167771839 (d [839] (d [1291] l)) (d [839] (b
  671006719 [1291] l l))))))))) (b 16777183 [1531] (d [887,1879] (s 41937919 (e (b 151895047 [1789] (e (s
  519962623 (e (e l)) (e (e l)))) (d [6079] (b 519962623 [839] (e l) (e l))))) (d [5009] (b 151895047 [1789]
  (s 167751679 (e (s 519962623 l l)) (e (s 519962623 l l))) (s 167751679 (d [839,6079] (s 519962623 l l)) (d
  [839,6079] (s 519962623 l l))))))) (d [887,1879] (s 41937919 (e (b 151895047 [1789] l (d [6079] l))) (d
  [5009] (b 151895047 [1789] l l)))))) (s 14598559 (b 16777183 [1531] (b 33292033 [887] (e (e (e (d
  [839,19211] l)))) (e (s 67108351 (e (s 151895047 (e (b 536866807 [19211] l l)) (e (b 536866807 [839,19211] l
  l)))) (e (s 151895047 (e l) (e l)))))) (b 33292033 [887] (e (e l)) (e (s 67108351 (e l) (e l))))) (s
  16121887 (b 16777183 [1531] (b 30146329 [1879] (s 32243773 u (e (e (e (d [839] l))))) (s 32243773 (s
  41937919 (b 67108351 [6451] u (e (e (d [839] (s 880273663 (d [8941] (s 2147483647 (s 4127202943 l l) (s
  4127202943 l l))) (d [8941] (s 2147483647 (s 3086984191 l l) (s 3086984191 l l)))))))) (b 60293119
  [5009,6451] (s 67108351 u (d [8111] (e (d [839] (e (b 1929379807 [8941] l l)))))) (s 67108351 (e (s
  167751679 (d [839] (s 536866807 (s 880273663 (e (s 2147483647 (s 4127202943 l l) l)) (e (s 2147483647 (s
  4127202943 l l) l))) (s 880273663 (e (s 2147483647 l l)) (e (s 2147483647 l l))))) (s 241172479 (d [839] (s
  482344957 (s 536866807 (e (e (s 2147483647 (s 4127202943 l l) l))) (e (e l))) (s 536866807 (e (e l)) (e (e
  l))))) (d [839] (s 536866807 (s 671006719 (s 880273663 (s 1342013437 l l) (s 1342013437 l l)) (b 880273663
  [4507] (d [17989] l) (d [17989] l))) (s 671006719 (s 880273663 l (s 1342013437 l l)) (b 880273663 [4507] (d
  [17989] l) (d [17989] l)))))))) (e (s 167751679 (d [839] (e l)) (b 241172479 [3767] (d [839] (s 482344957 (e
  l) (e l))) (d [839] (s 671006719 l l)))))))) (s 41937919 (b 67108351 [6451] (e (e (d [839,1291] (s 536866807
  (s 880273663 l l) (s 880273663 l l))))) (e (e (d [839,1291] l)))) (b 60293119 [5009,6451] (s 67108351 (d
  [8111] (e (d [839,1291] l))) (d [8111] (e (d [839,1291] l)))) (s 67108351 (e (s 167751679 (d [839] l) (s
  241172479 (d [839] l) (d [839] l)))) (e (s 167751679 (d [839] l) (b 241172479 [3767] l l)))))))) (b 30146329
  [1879] (s 32243773 (e (e (e l))) (e (e l))) (s 32243773 (s 41937919 (b 67108351 [6451] (e (e l)) (e (e l)))
  (b 60293119 [5009,6451] (s 67108351 (d [8111] (e l)) (d [8111] (e l))) (s 67108351 (s 120586009 (e l) (s
  167751679 l (s 167771839 l (s 241172479 l l)))) (s 120586009 l (s 167751679 l l))))) (s 41937919 (b 67108351
  [6451] (e (e l)) (e l)) (b 60293119 [5009,6451] (s 67108351 (d [8111] (e l)) (d [8111] l)) (s 67108351 (s
  120586009 l (s 167751679 l l)) (s 120586009 l l))))))) (b 16777183 [1531] (b 29911039 [1879] (e (s 67108351
  (e (e l)) (e (e l)))) (s 30146329 (d [887] (e (s 151895047 l l))) (b 33292033 [887] (s 41937919 (e (e (d
  [839] l))) (b 60293119 [5009] (e (d [8111] l)) (e (s 167751679 l l)))) (s 41937919 (s 46350427 (s 67108351
  (e (e l)) (e l)) (b 67108351 [6451] (e (s 151895047 l (d [6079] l))) (e (s 151895047 l l)))) (s 46350427 (b
  67108351 [5009] (e (s 167751679 l l)) (e l)) (b 60293119 [5009,6451] (s 67108351 (d [8111] (s 151895047 l (d
  [6079] l))) (d [8111] (s 151895047 l l))) (s 67108351 (d [2729] (s 151895047 l l)) (d [2729] l)))))))) (b
  29911039 [1879] (e (s 67108351 (e l) (e l))) (s 30146329 (d [887] (e l)) (b 33292033 [887] (s 41937919 (e (e
  l)) (b 60293119 [5009] (e l) (s 120586009 l l))) (s 41937919 (s 46350427 (s 67108351 (e l) (e l)) (b
  67108351 [6451] (e l) (e l))) (s 46350427 (b 67108351 [5009] (e l) (e l)) (b 60293119 [5009,6451] (s
  67108351 (d [8111] l) (d [8111] l)) (s 67108351 (b 120586009 [2729] l l) (b 120586009 [2729] l
  l))))))))))))))))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_32 : chk tree_32 (Frame.mk [524287,149503,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [524287,149503,131071,8191,3967,127,23] 3282959318814483820636988393334668210995200 1644106325691558679130557683901142981716101 1 524287) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_33 : T :=
  (s 912409 (s 1048447 (e (s 2096893 u (e (s 4194271 u (e (e (s 29197087 (s 33292033 u (e (s 67108351 u (e (s
  151895047 u (e (d [839] (s 934306783 (d [8941] (s 2147483647 (s 4260888607 l l) (s 4260888607 l l))) (d
  [8941] (s 2147483647 (s 4260888607 l l) l)))))))))) (s 33292033 (e (e (e (d [839] (e (e l)))))) (e (s
  67108351 (e (s 151895047 (e (s 536866807 l l)) (e (b 536866807 [839] l l)))) (e (s 151895047 (e l) (e
  l))))))))))))) (e (e (s 4194271 (e (d [1531] l)) (e (d [1531] l)))))) (s 942079 (s 1048447 (s 2031103 u (s
  2096893 u (d [857] (s 4194271 u (e (s 16121887 (e (s 32243773 u (e (s 67108351 u (e (e (d [839,1291] (e
  l)))))))) (e (s 33292033 (e (e (e l))) (e (s 67108351 (e (s 151895047 (e l) (d [6079] l))) (e (s 151895047 l
  (d [6079] l))))))))))))) (s 2031103 (e (s 4194271 (e (s 16248823 (d [1531] (b 33554167 [887] (e l) (e l)))
  (d [1531] (b 33554167 [887] (e l) (e l))))) (e (s 16248823 (d [1531] l) (d [1531] l))))) (d [857] (s 4194271
  (e (s 16121887 l l)) (e (s 16121887 l l)))))) (s 1048447 (s 1310719 (s 2031103 u (s 2096893 u (s 2991103 (s
  4194271 u (e (s 10485751 u (e (s 23928823 u (e (s 67108351 (e (e (b 519962623 [839] (s 536866807 (d [2131]
  l) (d [2131] l)) (s 536866807 (d [2131] l) (d [2131] l))))) (e (e (b 519962623 [839] l l)))))))))) (b
  4194271 [857] (d [1163] (s 10485751 (s 16121887 u (e (s 33554167 (s 46350427 u (e (s 151895047 (e (s
  519962623 (d [3907] (s 1073733343 u (d [3079] (s 2147483647 u (s 3086983363 u (b 4159700983 [2917] (d [3673]
  (s 8588877823 u (d [523,4363] (d [26597] (s 61740101887 (d [290141] (s 137422045183 (e (e (e l))) (e (e
  l)))) (b 85899272191 [290141] (s 137422045183 (d [13411] (e (d [2209853] l))) (d [13411] (e l))) (s
  137422045183 (e (e l)) (e (e l))))))))) (d [3673] (s 8588877823 (d [523,4363] (e (s 61740101887 l (b
  85899272191 [290141] l l)))) (d [523,4363] (e (s 61740101887 l l))))))))))) (d [3907] (s 1073733343 (d
  [3079] (s 2147483647 (d [2917] (b 8588877823 [3673,9241] (d [523,4363] (e l)) (d [523,4363] (e l)))) (d
  [2917] (b 8588877823 [3673] (d [523,4363] l) (d [523,4363] l))))) (d [3079] (s 2147483647 (s 3086983363 (d
  [9241] (s 8588877823 l l)) (d [2917,9241] (b 8588877823 [3673] l l))) (s 3086983363 (e l) (d [2917]
  l)))))))) (d [6079] (b 519962623 [839] (s 880273663 (s 1073733343 (d [3079] (s 2147483647 (s 4159700983 l l)
  (s 4159700983 l l))) (d [3079] (s 2147483647 (s 4159700983 l l) l))) (b 1073733343 [3907] (d [3079] (s
  2147483647 (b 4159700983 [2917] l l) (b 4159700983 [2917] l l))) (d [3079] (s 2147483647 (s 3086983363 l l)
  l)))) (s 741606847 (s 1073733343 (d [3079] (s 2147483647 l l)) (d [3079] l)) (s 880273663 (s 1073733343 (d
  [3079] (s 2147483647 l l)) (d [3079] l)) (b 1073733343 [3907] (d [3079] (s 2147483647 l l)) (d [3079]
  l))))))))) (s 46350427 (e (e (d [839] (e l)))) (e (s 151895047 (e (s 519962623 l l)) (d [6079] (b 519962623
  [839] l l)))))))) (s 16121887 (e (s 32243773 (s 33554167 (e (e (e (d [839] (b 880273663 [2131] (s 1073733343
  (e l) (e l)) (s 1073733343 (e l) (e l))))))) (e (e (e (d [839] l))))) (s 33554167 (e (e (e (d [839,1291]
  l)))) (e (e (e l)))))) (e (s 33554167 (s 46350427 (e (e l)) (e (s 151895047 l l))) (s 46350427 (e l) (e (s
  151895047 l l)))))))) (d [1163] (s 10485751 (s 12058531 (s 16121887 (e (s 32243773 (e (d [1789] l)) (e (d
  [1789] l)))) (e (e l))) (s 16121887 (e (s 32243773 (d [6451] (s 67108351 l l)) (d [6451] l))) (e (s 33292033
  (e l) (s 46350427 l (b 67108351 [6451] l l)))))) (s 12058531 (s 16121887 (e (s 32243773 (e l) (e l))) (e (e
  l))) (s 16121887 (e (s 32243773 (d [6451] l) (d [6451] l))) (e (s 33292033 l (s 46350427 l l))))))))))) (s
  2031103 (s 2096893 (b 2990059 [613] u (s 2991103 u (s 4194271 u (e (s 10403839 (s 12058531 u (s 16248823 (e
  (d [6451] (s 67108351 u (s 83230711 u (e (d [839] (d [14591] (s 880273663 (d [8941] (s 2147483647 l l)) (d
  [8941,22669] (s 2147483647 l l)))))))))) (e (d [6451] (s 67108351 (s 83230711 (e (d [839] l)) (e (d [839]
  l))) (s 83230711 (e (d [839] l)) (e (d [839] l)))))))) (s 11960239 (s 12058531 u (s 16248823 (e (s 33292033
  u (d [6451] (s 67108351 (e (e (s 532610821 (s 536866807 (e (e (s 2147483647 (e (b 5979566863 [2927,9241] l
  (s 6123642367 (d [3673] l) (d [3673] l)))) (e (b 5979566863 [2927] l l))))) (e (e (s 2147483647 (e l) (e
  l))))) (s 536866807 (e (e (s 2147483647 (b 4261412863 [55819] l l) (b 4261412863 [55819] l l)))) (e (e (s
  2147483647 (b 4261412863 [55819] l l) l))))))) (e (e (s 532610821 l (e l)))))))) (e (s 33292033 (e (e (e
  l))) (d [6451] (s 67108351 (e (e l)) (e (e l)))))))) (s 12058531 (s 16248823 (d [1879] (d [5009] (d [1789]
  (s 151895047 (e (e (d [907] l))) (e (b 532610821 [839] l (s 665845759 l l))))))) (d [1879] (d [5009] (d
  [1789] (s 151895047 l l))))) (s 16248823 (b 29911039 [1879] (e (s 67108351 (e (e l)) (e (e l)))) (s 30146329
  (e (e (s 151895047 l l))) (s 33292033 (b 60293119 [5009] (e (d [8111] l)) (e (e l))) (b 60293119 [5009,6451]
  (s 67108351 (d [8111] (s 151895047 l (e l))) (d [8111] (s 151895047 l l))) (s 67108351 (e (s 151895047 l (s
  241172479 l l))) (e (s 151895047 l l))))))) (b 29911039 [1879] (e (s 67108351 (e l) (e l))) (s 30146329 (e
  (e l)) (s 33292033 (b 60293119 [5009] (e l) (e l)) (b 60293119 [5009,6451] (s 67108351 (d [8111] l) (d
  [8111] l)) (s 67108351 (e l) (e l)))))))))))))) (b 2990059 [613] (s 2991103 u (s 4194271 (e (s 16248823 (s
  23920471 u (s 33554167 u (e (e (e (s 275085427 (e (e (s 2147483647 (b 4260888607 [55819] l l) l))) (e (e (s
  1530910207 (s 2147483647 l l) (s 2147483647 l l)))))))))) (s 23920471 (s 33554167 u (e (e (e (e l))))) (s
  33554167 (e (e (e (s 275085427 l (e l))))) (e (e (e l))))))) (e (s 12058531 (s 16248823 (s 23920471 (e (e
  l)) (e (e l))) (s 23920471 (e (e l)) (e l))) (s 16248823 (s 23920471 (s 33292033 (e l) (d [6451] l)) (s
  33292033 (e l) (d [6451] l))) (s 23920471 (s 33292033 (e l) (d [6451] l)) (s 33292033 l (d [6451] l))))))))
  (s 2991103 (s 4194271 (e (s 11960239 u (s 16248823 (b 23928823 [1879] u (s 33554167 u (d [5009] (e (s
  239288239 (d [839] (e (e (s 2147483647 (e l) (e l))))) (d [839,11969] (d [4507] (s 1299905839 (s 2147483647
  l l) (s 1342012159 (s 2147483647 l l) (b 2147483647 [17989] l l)))))))))) (b 23928823 [1879] (s 33554167 u
  (d [5009] (e (d [1013] (d [839,3251,11969] l))))) (s 33554167 (d [5009] (e (b 239288239 [1013] (d [839] l)
  (d [839,11969] l)))) (d [5009] (e (b 239288239 [1013] l l)))))))) (e (s 11960239 (s 16248823 (s 23928823 (e
  (s 67108351 (e l) (e l))) (e (s 67108351 l l))) (s 23928823 (e (s 67108351 l l)) (e l))) (s 16248823 (b
  23928823 [1879] (d [5009] (s 67108351 l l)) (d [5009] (s 67108351 l l))) (b 23928823 [1879] (d [5009] l) (d
  [5009] l)))))) (s 4194271 (e (s 10403839 (s 16248823 (e (s 33554167 (e l) (e l))) (e (s 33554167 (e l) (e
  l)))) (s 11960239 (s 16248823 (e (s 33554167 (e l) (e l))) (e (s 33554167 (e l) (e l)))) (s 16248823 (b
  29911039 [1879] l (s 33554167 (b 60293119 [5009] l l) (b 60293119 [5009] l l))) (b 29911039 [1879] l (s
  33554167 (b 60293119 [5009] l l) (b 60293119 [5009] l l))))))) (e (s 10403839 (s 12058531 (s 16248823 (e l)
  (e l)) (s 16248823 (e l) (e l))) (s 11960239 (s 12058531 (s 16248823 (e l) (e l)) (s 16248823 (e l) (e l)))
  (s 12058531 (s 16248823 (d [1879] l) (d [1879] l)) (s 16248823 (b 29911039 [1879] l l) (b 29911039 [1879] l
  l)))))))))) (s 2096893 (b 2990059 [613] (s 2991103 u (b 4194271 [857] (d [1163] (s 16121887 (s 23920471 u (s
  32243773 u (s 33554167 u (e (e (e (s 275085427 (d [1291] l) (d [1291] l)))))))) (s 23920471 (s 33554167 (s
  46350427 u (e (e (d [6079] (s 519962623 (s 532610821 (e (s 1073733343 (e l) (e l))) (e (s 1073733343 (e l)
  (e l)))) (s 532610821 (e l) (s 741606847 l (s 1073733343 l l)))))))) (s 46350427 (e (e (e (e l)))) (e (e (d
  [6079] l))))) (s 33554167 (s 46350427 (e (e (e l))) (e (e (b 275085427 [6079] l l)))) (s 46350427 (e (e l))
  (e (e l))))))) (d [1163] (s 12058531 (s 16121887 (s 23920471 (s 32243773 (e (d [1789] l)) (e l)) (s 32243773
  (e l) (e l))) (s 23920471 (e (e l)) (e l))) (s 16121887 (s 23920471 (s 32243773 (d [6451] l) (d [6451] l))
  (s 32243773 (d [6451] l) (d [6451] l))) (s 23920471 (s 33292033 (e l) (s 46350427 l l)) (s 33292033 l (s
  46350427 l l)))))))) (s 2991103 (s 4194271 (s 5077759 u (e (s 11960239 (e (s 23928823 u (s 33554167 u (e (e
  (e (s 519962623 (e (e (s 2147483647 u (s 4159700983 u (b 6123642367 [21407] u (s 6125778943 u (e (s
  24494569471 (e (s 48989138941 (e (s 137437872127 l l)) (e (s 137437872127 l l)))) (e (e l)))))))))) (e (e (s
  2147483647 (d [21407] (b 6123642367 [9241] (s 6125778943 (s 12247284733 l l) (s 12247284733 l l)) (s
  6125778943 (e l) (e l)))) (d [21407] (s 6123642367 l l)))))))))))) (d [1879] (s 23928823 (s 33554167 (d
  [5009] (e (e (b 519962623 [839,3251] (s 671083339 (e l) (b 1073733343 [4507] (b 1914305839 [17989] l l) (b
  1914305839 [17989] l l))) (s 671083339 (e l) (b 1073733343 [4507] l l)))))) (d [5009] (e (e (b 519962623
  [839,3251] l l))))) (s 33554167 (d [5009] (e (s 239288239 l l))) (d [5009] (e (s 239288239 l l))))))))) (s
  5077759 (e (s 10155517 (e (b 23928823 [2687] u (e (s 67108351 (e (e (d [839] (s 536866807 (e l) (e l))))) (e
  (e (d [839] l))))))) (e (s 23928823 (e (s 67108351 (e (e l)) (e l))) (e (s 67108351 (e l) (e l))))))) (e (s
  11960239 (e (s 23928823 (e (s 67108351 l l)) (e l))) (d [1879] (s 23928823 (d [5009] l) (d [5009] l)))))))
  (b 4194271 [857] (s 5077759 (e (s 10155517 (e (b 33554167 [2687] (e (e l)) (e (e l)))) (e (s 33554167 (e l)
  (e l))))) (b 10076179 [1163] (e (s 33554167 l l)) (s 10403839 (e (s 33554167 (e l) (e l))) (s 11960239 (s
  16121887 (e (s 32243773 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))) (e (s 33554167 (s 46350427 l l)
  (s 46350427 l l)))) (s 14598559 (e l) (s 16121887 (d [1879] (s 32243773 (s 33554167 (b 60293119 [5009] l l)
  (b 60293119 [5009] l l)) (s 33554167 (b 60293119 [5009] l l) (b 60293119 [5009] l l)))) (b 29911039 [1879] l
  (s 33554167 l l)))))))) (s 5077759 (e (s 10155517 (s 12058531 (d [2687] (e l)) (d [2687] (s 33292033 l l)))
  (s 12058531 (e (e l)) (e (s 33292033 l l))))) (b 10076179 [1163] (s 12058531 (e l) (e l)) (s 10403839 (s
  12058531 (e l) (e l)) (s 11960239 (s 12058531 (s 16121887 l (e l)) (s 16121887 (e l) (e l))) (s 12058531 (s
  16121887 (d [1879] l) (d [1879] l)) (s 14598559 (e l) (s 16121887 (b 30146329 [1879] l l) (b 29911039 [1879]
  l l))))))))))) (b 2990059 [613] (s 2991103 (s 4194271 (e (e (s 23920471 (s 23928823 (s 33554167 (e (e l)) (e
  (e l))) (s 33554167 (e l) (e l))) (s 23928823 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))))) (e (e (s
  23920471 l l)))) (b 4194271 [857] (d [1163] (s 16121887 (s 23920471 l l) (s 23920471 l l))) (d [1163] (s
  12058531 (s 16121887 l l) (s 16121887 l l))))) (s 2991103 (s 4194271 (s 5077759 (e (s 10155517 (e (b
  23928823 [2687] (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))) (e (s 23928823 (s 33554167 l l) (s
  33554167 l l))))) (e (s 11960239 (e l) (d [1879] l)))) (s 5077759 (e (s 10155517 (e l) (e l))) (e (s
  11960239 (e l) (d [1879] l))))) (b 4194271 [857] (s 5077759 (e (s 10155517 (e l) (e l))) (b 10076179 [1163]
  (e l) (s 10403839 (e l) (s 11960239 (s 16121887 l l) (s 14598559 l (s 16121887 l l)))))) (s 5077759 (e (s
  10155517 (s 12058531 l (d [2687] l)) (s 12058531 l (e l)))) (b 10076179 [1163] l (s 10403839 (s 12058531 l
  l) (s 11960239 l (s 12058531 l (s 14598559 l l)))))))))))) (s 1310719 (s 2031103 (s 2991103 (s 4194271 (e (s
  10485751 (s 16248823 (b 23928823 [1531] (s 33554167 (e (e (e (d [839] l)))) (e (e (e l)))) (s 33554167 (e (e
  (e l))) (e (e l)))) (b 23928823 [1531] (s 33554167 (e (e l)) (e (e l))) (s 33554167 (e (e l)) (e (e l)))))
  (s 16248823 (b 23928823 [1531] (s 33554167 (e (e l)) (e (e l))) (s 33554167 (e (e l)) (e l))) (b 23928823
  [1531] (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))))) (e (s 10485751 (s 16248823 (b 23928823 [1531]
  (e l) (e l)) (b 23928823 [1531] (e l) (e l))) (s 16248823 (b 23928823 [1531] (e l) (e l)) (b 23928823 [1531]
  (e l) (e l)))))) (s 4194271 (e (s 10485751 (b 16248823 [769] (d [1531] l) (d [1531] l)) (b 16248823 [769] (d
  [1531] l) (d [1531] l)))) (e (s 10485751 (b 12058531 [769] (s 16248823 (d [1531] l) (d [1531] l)) (s
  16248823 (d [1531] l) (d [1531] l))) (b 12058531 [769] (s 16248823 l l) (s 16248823 (d [1531] l) (d [1531]
  l))))))) (s 2991103 (s 4194271 (e (s 10485751 (d [1531] l) (d [1531] l))) (e (s 10485751 (d [1531] l) (d
  [1531] l)))) (b 4194271 [857] (d [1163] (s 10485751 (b 16121887 [769] l l) (b 16121887 [769] l l))) (d
  [1163] (s 10485751 (b 12058531 [769] l l) (b 12058531 [769] l l)))))) (s 2031103 (b 2621119 [613] (s 2991103
  (s 4194271 (e (s 16248823 l l)) (e (s 16248823 l l))) (s 4194271 (e (s 16248823 l l)) (e (s 12058531 l l))))
  (s 2990059 (s 2991103 (s 4194271 (e (s 16248823 l l)) (e (s 16248823 l l))) (s 4194271 (e (b 16248823 [769]
  l l)) (e (b 12058531 [769] l l)))) (s 2991103 (s 4194271 (e (s 11960239 l l)) (e (s 11960239 l l))) (s
  4194271 (e (s 10403839 l l)) (e (s 10403839 l l)))))) (b 2621119 [613] (s 2991103 (s 4194271 (e (e l)) (e
  l)) (b 4194271 [857] (d [1163] l) (d [1163] l))) (s 2990059 (s 2991103 (s 4194271 (e (d [1531] l)) (e l)) (b
  4194271 [857] (d [1163] l) (d [1163] l))) (s 2991103 (s 4194271 (s 5077759 (e l) (e l)) (s 5077759 (e l) (e
  l))) (b 4194271 [857] (s 5077759 (e l) (b 10076179 [1163] l l)) (s 5077759 (e l) (b 10076179 [1163] l
  l)))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_33 : chk tree_33 (Frame.mk [149503,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [524287,262111,235519,163819,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [149503,131071,8191,3967,127,23] 6261747968319862023614861284894310400 3135889933741555062648049034023622523 1 524287) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_34 : T :=
  (e (s 429823 (s 524287 u (e (s 2031103 u (s 3438583 (b 4194271 [857] u (d [787] (s 16121887 u (e (s 33292033
  (e (e (e (s 519962623 l l)))) (e (s 67108351 (e (d [647,6079] l)) (e (d [647,6079] l))))))))) (b 4194271
  [857] (d [787] (s 16121887 (e (s 32243773 (s 33554167 u (e (e (e (e (e l)))))) (s 33554167 (e (e (e (d
  [1291] l)))) (e (e (e l)))))) (e (s 33554167 (e (e l)) (e (e l)))))) (d [787] (s 16121887 (e l) (e l))))))))
  (s 524287 (d [569] (s 1048573 u (b 2031103 [523] (s 2991103 u (s 4194271 (d [787] (b 16248823 [1667] u (s
  16777183 u (s 33554167 (s 38273023 u (e (e (b 241141567 [647] (s 303792127 u (e (s 1073733343 (b 1224734431
  [571] u (s 2147483647 (s 4261412863 u (b 4898937727 [9241] u (d [1549] (d [3187] (d [14543] (d [4253,20897]
  (d [2503,3571,12539] l))))))) (s 4261412863 (s 4898937727 (e (e (e (e l)))) (e (d [3187] (d [14543] l)))) (s
  4898937727 (d [1549] (e (e l))) (d [1549] (d [3187] l)))))) (b 1224734431 [571] (s 2147483647 (s 4261412863
  (d [9241] (d [1553] (e (e (d [2503] (e l)))))) (b 8522758417 [1549,9241] (d [1553] (e (e l))) (d [1553] (e
  (d [4253,74887] l))))) (s 4261412863 (e (d [1553] (e l))) (b 8522758417 [1549] (d [1553] l) (d [1553] l))))
  (s 2147483647 (s 4261412863 (b 4898908381 [9241] (e (e l)) (s 4898937727 (e (e l)) (e (d [3187] l)))) (b
  4898908381 [9241] (d [1549] (e l)) (s 4898937727 (b 8522758417 [1549] (e l) (e l)) (b 8522758417 [1549] (e
  l) (e l))))) (s 4261412863 (s 4898908381 (e l) (s 4898937727 (e l) (e l))) (s 4898908381 (d [1549] l) (s
  4898937727 (b 8522758417 [1549] l l) (b 8522758417 [1549] l l))))))))) (s 303792127 (e (s 1073733343 (e (s
  2147483647 (d [1433] (d [3673,9241] (e l))) (d [1433] (d [3673] l)))) (e (s 2147483647 (s 3086983363 (d
  [9241] (e l)) (d [1433,9241] (d [3673] l))) (s 3086983363 (e l) (d [1433] l)))))) (s 382681183 (e (s
  1073733343 (e (s 2147483647 (b 4261412863 [1129] (d [3673,9241] (e l)) (d [1549,3673,9241] l)) (b 4261412863
  [1129] (d [3673] l) (d [1549,3673] l)))) (e (s 2147483647 (b 3086983363 [1129] (s 4261412863 (d [9241] l) (d
  [1549,9241] l)) (s 4261412863 (d [3673,9241] l) (b 8522758417 [1549,3673,9241] l l))) (b 3086983363 [1129]
  (s 4261412863 l l) (s 4261412863 l l)))))) (e (s 1073733343 (b 1224734431 [571] (s 2147483647 (b 4261412863
  [1433] l l) (b 4261412863 [1433] l l)) (s 1760559103 (s 2147483647 (s 4261412863 l l) (s 4261412863 l l)) (s
  2147483647 (b 4261412863 [1087,1193,1433] l l) (b 4261412863 [1087,1193,1433] l l)))) (b 1224734431 [571] (s
  2147483647 (s 3086983363 l l) (s 3086983363 l l)) (s 1760559103 (s 2147483647 (s 4261412863 l l) (s
  4261412863 l l)) (s 2147483647 (b 3086983363 [1193] l l) (b 3086983363 [1193] l l)))))))))))) (s 38273023 (e
  (e (b 241141567 [647] (e (e (e (s 2147483647 (s 4261412863 l l) (s 4261412863 l l))))) (e (e (e l)))))) (e
  (e (b 241141567 [647] (s 303792127 (e l) (e l)) (s 303792127 (e l) (s 382681183 l (e l))))))))))) (d [787]
  (s 12058531 (s 16248823 (s 16777183 (e (s 38273023 (e (d [1789] (d [647] l))) (e (d [1789] (b 303792127
  [647] l l))))) (e (s 38273023 (e (d [1789] l)) (e (d [1789] l))))) (s 16777183 (e (s 38273023 (e (d [1789]
  l)) (e (d [1789] l)))) (e (s 38273023 (e l) (e l))))) (b 16248823 [1667] (s 16777183 (s 33292033 (s 38273023
  (e (e l)) (e (e l))) (s 38273023 (b 67108351 [6451] (e l) (e l)) (b 67108351 [6451] (e l) (d [4987] l)))) (s
  33292033 (s 38273023 (e (e l)) (e l)) (s 38273023 (b 67108351 [6451] (e l) (e l)) (b 67108351 [6451] l l))))
  (s 16777183 (s 33292033 (s 38273023 (e (e l)) (e l)) (s 38273023 (b 67108351 [6451] (e l) (e l)) (b 67108351
  [6451] l l))) (s 33292033 (s 38273023 (e l) (e l)) (s 38273023 (b 67108351 [6451] l l) (b 67108351 [6451] l
  l))))))))) (s 2991103 (s 4194271 (d [787] (e (s 16777183 (s 23928823 (s 33554167 (s 37067647 (e (s 74135293
  (e (e (e l))) (e (e (e l))))) (s 38273023 (e (e (e (s 519962623 l l)))) (e (e (e l))))) (s 37067647 (e (s
  74135293 (e (e l)) (e (e l)))) (s 38273023 (e (e (e l))) (e (e l))))) (s 33554167 (s 37067647 (e (s 74135293
  (e (e l)) (e l))) (s 38273023 (e (e (e l))) (e (e l)))) (s 37067647 (e (s 74135293 (e l) (e l))) (s 38273023
  (e (e l)) (e (e l)))))) (s 23928823 (s 33554167 (s 37067647 (e (s 74135293 (e l) (e l))) (s 38273023 (e (e
  l)) (e (e l)))) (s 37067647 (e (s 74135293 (e l) (e l))) (s 38273023 (e (e l)) (e (e l))))) (s 33554167 (s
  37067647 (e l) (s 38273023 (e (e l)) (e l))) (s 37067647 (e l) (s 38273023 (e l) (e l)))))))) (d [787] (e (s
  16777183 (s 23928823 (s 37067647 l l) (s 37067647 l l)) (s 23928823 (s 37067647 l l) (s 37067647 l l))))))
  (b 4194271 [857] (d [787,1163] (b 16121887 [1667] (s 16777183 (s 32243773 l l) (s 32243773 l l)) (s 16777183
  (s 33554167 l l) (s 33554167 l l)))) (d [787,1163] (s 12058531 (s 16121887 l (s 16777183 l l)) (b 16121887
  [1667] l (s 16777183 (s 33292033 l l) (s 33292033 l l)))))))))) (d [569] (b 2031103 [523] (s 2991103 (s
  4194271 (d [787] l) (d [787] l)) (s 4194271 (d [787] l) (d [787] l))) (s 2991103 (s 4194271 l l) (b 4194271
  [857] (d [787,1163] l) (d [787,1163] l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_34 : chk tree_34 (Frame.mk [163819,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [163819,131071,3967,127,73,23] 6861351884699806003241295053586432000 3436174210922909967077187378880128279 0 163819) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_35 : T :=
  (s 262111 (e (s 524221 u (s 524287 u (e (b 2031103 [523] (e (s 4194271 u (e (s 16248823 (e (s 33292033 (b
  38273023 [761] (e (d [3467] l)) (e l)) (b 38273023 [761] (s 67108351 (d [3467] l) (d [3467] l)) (s 67108351
  (d [3467] l) (d [3467,4987] l))))) (e (s 33292033 (b 38273023 [761] (e l) (e l)) (b 38273023 [761] (s
  67108351 l l) (s 67108351 l l)))))))) (d [857] (s 4194271 (e (s 16121887 (e l) (e l))) (e (s 16121887 l (e
  l)))))))))) (e (s 524287 (s 1048447 (s 1048573 (b 2031103 [523] (s 2096893 u (e (s 4194271 u (e (s 16248823
  (e (s 33292033 (s 38273023 (e (d [3467] l)) (e (d [3467] l))) (s 38273023 (s 67108351 (d [3467] l) (d [3467]
  l)) (s 67108351 (d [3467] l) (d [3467,4987] l))))) (e (s 33292033 (s 38273023 (e l) (e l)) (s 38273023 (s
  67108351 (d [3467] l) (d [3467] l)) (s 67108351 l l))))))))) (s 2096893 (d [857] (s 4194271 (e (s 16121887 u
  (e (s 33554167 u (s 37067647 u (s 38273023 u (s 73556113 u (d [3467] (d [6079] (s 303792127 u (b 519962623
  [14447] u (s 532610821 u (b 612366631 [683] (e (s 2147483647 u (s 4261412863 u (b 7717486591 [1187,21407] (d
  [2267] (s 16636749061 (e (s 61739892727 (e (s 137437872127 (e (e (e (e (b 4225734261493 [13367] (e l) (e
  l)))))) (e (e (e (e l)))))) (e (s 137437872127 (e (e (e l))) (e (e l)))))) (e (b 61739892727 [182803] (d
  [2203] (s 137437872127 (s 266187984991 l l) (s 266187984991 l l))) (d [2203] (s 137437872127 (s 266187984991
  l l) (s 266187984991 l l))))))) (d [2267] (s 16636749061 (e (d [11959] l)) (e (d [2203,11959,182803]
  l)))))))) (d [571,11783] (s 2147477503 (s 2147483647 (b 4261412863 [6199] (b 4898342047 [9241,21407] (b
  7717486591 [1187] (e (e (e l))) (e (e l))) (b 7717486591 [1187] (e (s 16636749061 (e l) (e l))) (d [1039] (s
  16636749061 (e l) (e l))))) (b 4898342047 [9241,21407] (b 7717486591 [1187] (e (e l)) (e (e l))) (b
  7717486591 [1187] (d [2267] (s 16636749061 (e l) (e l))) (d [1039,2267] (s 16636749061 l (d [5399] l))))))
  (b 4261412863 [6199] (b 4898342047 [21407] (b 7717486591 [1187] (e l) (e l)) (b 7717486591 [1187] (e l) (d
  [1039] l))) (b 4898342047 [21407] (b 7717486591 [1187] (e l) (e l)) (b 7717486591 [1187] (d [2267] l) (d
  [1039,2267] l))))) (s 2147483647 (b 4261412863 [6199] (b 4898342047 [9241,21407] (b 7717486591 [1187] (e (e
  l)) (e l)) (b 7717486591 [1187] (e (s 16636749061 l l)) (d [1039] l))) (b 4898342047 [9241,21407] (b
  7717486591 [1187] (e l) (e l)) (b 7717486591 [1187] (d [2267] l) (d [1039,2267] l)))) (b 4261412863 [6199]
  (b 4898342047 [21407] (b 7717486591 [1187] (e l) (e l)) (b 7717486591 [1187] (e l) (d [1039] l))) (b
  4898342047 [21407] (b 7717486591 [1187] l l) (b 7717486591 [1187] l l))))))))))))))))))) (e (s 16121887 (e
  (s 32243773 (s 38273023 (s 67108351 (d [3467] l) (d [3467] l)) (s 67108351 (d [3467] l) (d [3467,4987] l)))
  (s 38273023 (s 67108351 (d [3467] l) (d [3467] l)) (s 67108351 (d [3467] l) (d [3467,4987] l))))) (e (s
  33292033 (s 37067647 (e l) (s 38273023 (e l) (e l))) (s 37067647 (s 67108351 l l) (s 38273023 (s 67108351 l
  l) (s 67108351 l l))))))))) (d [857] (s 4194271 (e (s 16121887 (e l) (e l))) (e (s 16121887 (e l) (e
  l))))))) (b 2031103 [523] (s 2096893 (e (s 4194271 (e (s 16248823 (s 16777183 (s 33554167 (s 38273023 (e l)
  (e l)) (s 38273023 (e l) (e l))) (s 33554167 (s 38273023 l l) (s 38273023 l l))) (s 16777183 (s 33554167 (s
  38273023 l l) (s 38273023 l l)) (s 33554167 l l)))) (e (s 16248823 (s 16777183 (s 33292033 l l) (s 33292033
  l l)) (s 16777183 (s 33292033 l l) (s 33292033 l l)))))) (e (s 4194271 (e (s 16248823 l l)) (e (s 16248823 l
  l))))) (s 2096893 (d [857] (s 4194271 (e (s 16121887 l l)) (e (s 16121887 l l)))) (d [857] (s 4194271 (e (s
  16121887 l l)) (e l)))))) (s 1048573 (b 2031103 [523] (e (s 4194271 (e (s 16248823 l l)) (e (s 16248823 l
  l)))) (d [857] (s 4194271 (e (s 16121887 l l)) (e l)))) (b 2031103 [523] (e (s 4194271 (e l) (e l))) (d
  [857] (s 4194271 (e l) (e l)))))) (s 1048447 (b 2031103 [523] (s 2096893 (e (s 4194271 (e l) (e l))) (e l))
  (s 2096893 (d [857] l) (d [857] l))) (b 2031103 [523] (e l) (d [857] l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_35 : chk tree_35 (Frame.mk [235519,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [235519,131071,8191,3967,127,73] 9864397484339508667338480106340352000 4940112648608237338379871042348377979 0 235519) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_36 : T :=
  (s 524221 (s 524287 u (e (s 1310719 u (s 2031103 (b 3438583 [613] u (s 4194271 u (e (s 8596459 (s 16248823
  (d [1447] (s 33292033 (e (e (e (s 275086687 (e l) (e l))))) (e (s 67108351 (e (e l)) (e (e l)))))) (d [1447]
  (s 33292033 (e (e l)) (e (s 67108351 (e l) (e l)))))) (s 10403839 (s 16248823 (d [1447] (e (s 67108351 (s
  83230711 (e (e l)) (e l)) (s 83230711 (e l) (e l))))) (d [1447] (e (s 67108351 (s 83230711 l l) (s 83230711
  l l))))) (s 16248823 (d [1447,1879] (s 33292033 (e (e l)) (e (s 67108351 (e l) (e l))))) (d [1447,1879] (s
  33292033 (e l) (e l))))))))) (b 3438583 [613] (b 4194271 [857] (s 5077759 (e (s 10155517 u (d [1447] (s
  33554167 u (e (e (e (e (e (s 2130434143 (s 2147483647 (e (d [3079,9241] l)) (e l)) (s 2147483647 (s
  4261412863 (d [3079,9241] l) (d [3079,9241] l)) (s 4261412863 l l)))))))))))) (s 10076179 (d [1447] (s
  33554167 (e (e l)) (e (e l)))) (s 10403839 (d [1447] (s 33554167 (e (s 83230711 (e (e l)) (e l))) (e (s
  83230711 (e l) (e l))))) (s 16121887 (d [1447,1879] (s 32243773 (s 33554167 (e (e l)) (e (e l))) (s 33554167
  (e (e l)) (e (e l))))) (d [1447,1879] (s 33554167 (e (e l)) (e l))))))) (s 5077759 (e (s 10155517 (d [1447]
  (b 33292033 [2687] (e (e l)) (e (s 67108351 (e l) (e l))))) (d [1447] (s 33292033 (e l) (e l))))) (s
  10076179 (d [1447] (e l)) (s 10403839 (d [1447] (e l)) (s 16121887 (d [1447,1879] l) (d [1447,1879] l))))))
  (b 4194271 [857] (s 5077759 (e (s 10155517 (d [1447] (b 33554167 [2687] (e l) (e l))) (d [1447] (s 33554167
  (e l) (e l))))) (s 8596459 (s 16121887 (d [1447] l) (d [1447] l)) (s 10076179 (d [1447] (s 33554167 l l)) (s
  10403839 (d [1447] (s 33554167 l l)) (s 16121887 (d [1447,1879] l) (d [1447,1879] l)))))) (s 5077759 (e (s
  10155517 (d [1447] (b 33292033 [2687] l l)) (d [1447] l))) (s 8596459 (s 16121887 l (d [1447] l)) (s
  10076179 (d [1447] l) (s 10403839 (d [1447] l) (s 16121887 l (d [1447,1879] l)))))))))))) (s 524287 (e (s
  1048573 u (s 1310719 u (s 2031103 (b 3438583 [613] u (s 4194271 u (e (s 8596459 (s 16248823 (s 16777183 u (s
  33292033 (d [761] (e (e (s 275086687 (d [5197] l) (d [5197] l))))) (d [761] (s 67108351 (e (e (s 275086687
  (b 536866807 [5197] l l) (b 536866807 [5197] l l)))) (e (e l)))))) (s 16777183 (s 33292033 (d [761] (e (e (s
  275086687 (d [5197] l) (d [5197] l))))) (d [761] (s 67108351 (e (e (s 275086687 l l))) (e (e l))))) (s
  33292033 (d [761] (e l)) (d [761] (s 67108351 (e l) (e l)))))) (s 10403839 (s 16248823 (s 16777183 (d [761]
  (s 67108351 (s 83230711 u (e (e (b 536866807 [5197,14591] (e (e (s 2147483647 (e (d [9241] l)) (e (e l)))))
  (e (e (s 2147483647 (e l) (e l)))))))) (s 83230711 (e (e (d [5197] (d [8941] (s 2147483647 l l))))) (e (e (d
  [5197,14591] (d [8941] l))))))) (d [761] (s 67108351 (s 83230711 (e (e l)) (e (e l))) (s 83230711 (e (e l))
  (e l))))) (s 16777183 (d [761] (s 67108351 (s 83230711 (e (e l)) (e (e l))) (s 83230711 (e (e l)) (e l))))
  (d [761] (s 67108351 (s 83230711 (e l) (e l)) (s 83230711 (e l) (e l)))))) (s 16248823 (s 16777183 (s
  20968879 (s 33292033 (d [1483] (e (e (e l)))) (d [1483] (s 67108351 (e (e l)) (e (e l))))) (b 33292033
  [1879] (d [761] (e (e l))) (d [761] (s 67108351 (e (e l)) (e l))))) (s 20968879 (s 33292033 (d [1483] (e l))
  (d [1483] (s 67108351 (e l) (e l)))) (b 33292033 [1879] (d [761] (e l)) (d [761] (s 67108351 (e l) (e
  l)))))) (s 16777183 (s 20968879 (s 33292033 (d [1483] (e l)) (d [1483] (s 67108351 (e l) (e l)))) (b
  33292033 [1879] (d [761] (e l)) (d [761] (s 67108351 (e l) (e l))))) (s 20968879 (s 33292033 (d [1483] l) (d
  [1483] l)) (b 33292033 [1879] (d [761] l) (d [761] l)))))))))) (b 3438583 [613] (b 4194271 [857] (s 5077759
  (e (s 10155517 u (s 16777183 u (b 33554167 [761] u (e (e (e (d [5197] (e (e (s 2147483647 (s 4261412863 (d
  [3079,9241] l) (d [3079,9241] l)) (s 4261412863 (d [3079] l) (d [3079] l))))))))))))) (s 10076179 (s
  16777183 (b 33554167 [761] (e (e (e (d [5197] (e (s 1073733343 (e l) (e l))))))) (e (e (e l)))) (b 33554167
  [761] (e (e (e l))) (e (e l)))) (s 10403839 (s 16777183 (b 33554167 [761] (e (s 83230711 (e (e (s 519962623
  (d [5197] (s 1073733343 u (e (s 2147483647 u (s 2663382751 u (s 4159700983 u (d [3079] (e (e (d [33773] (e
  l))))))))))) (d [5197] (s 1073733343 (d [25463] (s 2147483647 (s 2663382751 (d [9241] (d [3079] (e (d
  [33773] (e l))))) (d [9241] (d [3079] (e l)))) (s 2663382751 (e (d [3079] (e l))) (e (d [3079] l))))) (d
  [25463] (s 2147483647 (s 2663382751 (d [9241] (d [3079] (e l))) (d [9241] (d [3079] l))) (s 2663382751 (e (d
  [3079] l)) (e (d [3079] l)))))))))) (e (e (b 519962623 [14591] (d [5197] (s 1073733343 (e l) (e l))) (d
  [5197] l)))))) (e (s 83230711 (e (e (s 519962623 l l))) (e (e l))))) (b 33554167 [761] (e (s 83230711 (e (e
  l)) (e (e l)))) (e (s 83230711 (e l) (e l))))) (s 16121887 (s 16777183 (s 20968879 (s 32243773 u (s 33554167
  (d [1483] (e (e (d [1291] (e (s 1073733343 u (e (s 2147483647 (e (b 8254406143 [3079,9241] u (e (e (d
  [33773] (e (s 132070498303 (e (e (e l))) (e (e l))))))))) (e (b 8254406143 [3079] (e (e l)) (e (e
  l)))))))))))) (d [1483] (e (e (d [1291] l)))))) (b 32243773 [1879] (b 33554167 [761] (e (e (e (d [5197] (s
  671083339 l (s 1073733343 l l)))))) (e (e (e l)))) (b 33554167 [761] (e (e (e l))) (e (e (e l)))))) (s
  20968879 (s 32243773 (s 33554167 (d [1483] (e (e (e l)))) (d [1483] (e (e l)))) (s 33554167 (d [1483] (e (e
  l))) (d [1483] (e l)))) (b 32243773 [1879] (b 33554167 [761] (e (e (s 167771839 l l))) (e (e l))) (b
  33554167 [761] (e (e l)) (e (e l)))))) (s 16777183 (s 20968879 (s 33554167 (d [1483] (e (d [6079] l))) (d
  [1483] (e l))) (b 33554167 [761,1879] (e (e l)) (e (e l)))) (s 20968879 (s 33554167 (d [1483] (e l)) (d
  [1483] (e l))) (b 33554167 [761,1879] (e (e l)) (e (e l))))))))) (s 5077759 (e (s 10155517 (s 16777183 (b
  33292033 [2687] (d [761] (e (e l))) (d [761] (s 67108351 (e (e l)) (e (e l))))) (b 33292033 [2687] (d [761]
  (e l)) (d [761] (s 67108351 (e l) (e l))))) (s 16777183 (s 33292033 (d [761] (e l)) (d [761] (s 67108351 l
  l))) (s 33292033 (d [761] l) (d [761] l))))) (s 10076179 (s 16777183 (d [761] (s 67108351 l l)) (d [761] l))
  (s 10403839 (s 16777183 (d [761] (s 67108351 l l)) (d [761] (s 67108351 l l))) (s 16121887 (s 16777183 (s
  20968879 (s 32243773 (d [1483] l) (d [1483] l)) (b 32243773 [1879] (d [761] l) (d [761] l))) (s 20968879 (s
  32243773 l l) (b 32243773 [1879] l l))) (s 16777183 (s 20968879 (s 33292033 l (d [1483] l)) (b 33292033
  [1879] l (d [761] l))) (s 20968879 (s 33292033 l l) (b 33292033 [1879] l l)))))))) (b 4194271 [857] (s
  5077759 (e (s 10155517 (s 16777183 (b 33554167 [761,2687] (e (e l)) (e (e l))) (b 33554167 [761,2687] (e (e
  l)) (e l))) (s 16777183 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] (e l) (e l))))) (s 8596459 (s
  16121887 (s 16777183 (s 32243773 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] (e l) (e l))) (s 32243773
  l l)) (s 16777183 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] l l))) (s 10076179 (s 16777183 (b
  33554167 [761] l l) (b 33554167 [761] l l)) (s 10403839 (s 16777183 (b 33554167 [761] (e l) (e l)) (b
  33554167 [761] l l)) (s 16121887 (s 16777183 (s 20968879 (s 32243773 l l) (b 32243773 [1879] (b 33554167
  [761] l l) (b 33554167 [761] l l))) (s 20968879 (s 32243773 l l) (b 32243773 [1879] l l))) (s 16777183 (s
  20968879 (s 33554167 l l) (b 33554167 [761,1879] l l)) (s 20968879 (s 33554167 l l) (b 33554167 [761,1879] l
  l)))))))) (s 5077759 (e (s 10155517 (s 16777183 (b 33292033 [2687] l l) (b 33292033 [2687] l l)) (s 16777183
  (s 33292033 l l) (s 33292033 l l)))) (s 8596459 (s 16121887 (s 16777183 l l) (s 16777183 (s 33292033 l l) (s
  33292033 l l))) (s 10076179 (s 16777183 l l) (s 10403839 (s 16777183 (d [761] l) (d [761] l)) (s 16121887 (s
  16777183 l l) (s 16777183 (s 20968879 l l) (s 20968879 l l))))))))))))) (e (s 1310719 (s 2031103 (s 3438583
  (s 4194271 (e (s 10485751 (s 16248823 l l) (s 16248823 l l))) (e (s 10485751 (s 16248823 l l) (s 16248823 l
  l)))) (s 4194271 (e (s 10485751 (s 16248823 l l) (s 16248823 l l))) (e (s 10485751 l l)))) (s 3438583 (b
  4194271 [857] (e (s 10485751 l l)) (e l)) (b 4194271 [857] (e l) (e l)))) (s 2031103 (b 3438583 [613] (s
  4194271 (e l) (e l)) (s 4194271 (e l) (e l))) (b 3438583 [613] (b 4194271 [857] (s 5077759 l l) (s 5077759 l
  l)) (b 4194271 [857] (s 5077759 l l) (s 5077759 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_36 : chk tree_36 (Frame.mk [429823,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [429823,262111,131071,3967,127] 4718677939982735064859498248180375276748800 2363120142012161753852844685935212524238373 1 429823) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_37 : T :=
  (s 1048573 u (d [523] (s 4194271 u (e (d [1447] (s 16777183 u (s 29197087 (s 33292033 u (s 38273023 u (s
  67108351 (e (e (s 303792127 u (s 536866807 (s 934306783 u (b 1224734431 [571] u (s 2130434143 (s 2147483647
  u (e (s 4898937727 (e (d [569] (e (e l)))) (e (d [569] (e l)))))) (s 2147483647 (s 4261412863 (b 4898937727
  [9241] u (e (d [569] (e (d [20897,127033] (e l)))))) (b 4898937727 [9241] (d [5147] (d [569] (s 29664240391
  (e (e l)) (e (e l))))) (d [5147,51659] (d [569] (s 29664240391 (e l) (e l)))))) (s 4261412863 (s 4898937727
  (e (d [569] (e l))) (e (d [569] (e l)))) (s 4898937727 (d [5147] (d [569] l)) (d [5147,51659] (d [569]
  l)))))))) (s 934306783 (b 1224734431 [571] (s 2130434143 (s 2147483647 u (e (d [761,43867] (d [1553] (e
  l))))) (s 2147483647 (s 4261412863 (d [9241,43867] (d [761,1553] (e (e (e (e l)))))) (d [9241,43867] (d
  [761,1553] (e (e l))))) (s 4261412863 (d [43867] (d [761,1553] (e l))) (d [43867] (d [761,1553] l))))) (s
  2130434143 (s 2147483647 (e (b 4898937727 [9241] (d [761,43867] (e (e l))) (d [761,43867] (e l)))) (e (s
  4898937727 (d [761,43867] l) (d [761,43867] l)))) (s 2147483647 (s 4261412863 (b 4898937727 [9241] (d
  [761,43867] (e l)) (d [761,43867] (e l))) (b 4898937727 [9241] (d [761,43867] (e l)) (d [761,43867,51659] (e
  l)))) (s 4261412863 (s 4898937727 (d [761,43867] l) (d [761,43867] l)) (s 4898937727 (d [761,43867] l) (d
  [761,43867,51659] l)))))) (b 1224734431 [571] (s 2130434143 (s 2147483647 (e (d [761,9241] (d [569,1553]
  l))) (e (d [761] l))) (s 2147483647 (s 4261412863 (d [9241] (d [569,761,1553] l)) (d [5147,9241] (d
  [569,761,1553] l))) (s 4261412863 (e l) (d [5147] l)))) (s 2130434143 (s 2147483647 (e (b 4898937727 [9241]
  (d [761] l) (d [761] l))) (e (s 4898937727 l l))) (s 2147483647 (s 4261412863 (b 4898937727 [9241] (d [761]
  l) (d [761] l)) (b 4898937727 [9241] (d [761,5147] l) (d [761,5147,51659] l))) (s 4261412863 (s 4898937727 l
  l) (s 4898937727 l l)))))))))) (d [4987] (e (s 303792127 (e (s 934306783 l l)) (e (s 934306783 l l))))))))
  (s 33292033 (s 38273023 u (e (s 133211713 (e (e (e l))) (e (e l))))) (s 38273023 (s 67108351 (e (e (e (s
  536866807 (e (s 2130434143 l l)) (e (s 2130434143 l l)))))) (e (e (e l)))) (s 67108351 (s 133211713 (e (e
  l)) (e (s 303792127 l (s 536866807 l l)))) (b 133211713 [4987] (e l) (e l))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_37 : chk tree_37 (Frame.mk [912409,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [912409,524287,524221,131071,127,73] 2752991512615766996914700051845610828336091535245312000 1378698220940805927842296489218629431559523054668009193 0 912409) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_38 : T :=
  (s 1048573 u (b 2031103 [523] u (d [857] (s 4194271 u (e (s 16121887 (b 16777183 [1447] u (s 32243773 u (s
  38273023 u (s 67108351 (e (e (d [1291] (s 536866807 (e (s 1224734431 (s 2147483647 l l) (s 2147483647 l l)))
  (e (s 1224734431 (s 2147483647 l l) (s 2147483647 l l))))))) (d [4987] (e (d [1291] l))))))) (b 16777183
  [1447] (s 33292033 u (s 37067647 u (s 38273023 (s 67108351 u (e (d [6079] (s 519962623 u (b 1039917313
  [1637] u (d [8941] (s 2130434143 (s 2147483647 u (e (e (e (d [6427,33773] (s 68718952447 (e l) (e l)))))))
  (s 2147483647 (b 4261412863 [3931] u (b 8522760703 [9241] (e (d [6427] (d [33773] (e (e (s 274842779647 (d
  [4159] (e (s 2129762718751 (d [13367] (s 7902731436031 l l)) (d [523,13367] (b 7902731436031 [47521] l
  l))))) (d [4159] (e (b 2129762718751 [1423] l (d [523,1039,13367] l)))))))))) (d [877] (d [6427] (d
  [2203,33773] (s 68718952447 (e (s 274842779647 l l)) (e l))))))) (b 4261412863 [3931] (e (e (d [6427] (d
  [33773] l)))) (s 8522760703 (e (d [6427] l)) (d [877] (d [6427] l)))))))))))) (s 67108351 (s 73556113 u (e
  (d [6079] (s 303792127 (s 519962623 (s 536866807 (e (e (s 2147483647 (s 4159700983 l l) (s 4159700983 l
  l)))) (e (e (s 2147483647 l l)))) (s 536866807 (e (e (s 2147483647 l l))) (e (e l)))) (s 519962623 (s
  536866807 (d [1637] (b 2130434143 [571] l (s 2147483647 l l))) (d [1637] (b 2130434143 [571] l l))) (s
  536866807 (d [683,1637] (b 2130434143 [571,11783] l l)) (d [683,1637] (b 2130434143 [571,11783] l l))))))))
  (s 73556113 (e (e (e (d [8941] l)))) (d [4987] (d [6079] (s 303792127 (s 519962623 (e l) (s 1039917313 l l))
  (s 519962623 (d [1637] l) (b 1039917313 [683,1637] l l)))))))))) (s 33292033 (s 37067647 (e (s 74135293 (e
  (e (e (e l)))) (e (e (e l))))) (s 38273023 (e (e (e (s 519962623 l l)))) (e (e (e l))))) (s 37067647 (s
  67108351 (s 74135293 (e (e (s 536866807 l l))) (e (e l))) (s 74135293 (e (e l)) (e (e l)))) (s 38273023 (s
  67108351 (e (d [6079] (s 519962623 l l))) (e (d [6079] l))) (s 67108351 (s 73556113 (e (e l)) (e (d [6079]
  l))) (s 73556113 (e l) (d [4987] (d [6079] l))))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_38 : chk tree_38 (Frame.mk [942079,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [942079,524287,524221,131071,3967,127,73] 2842514049829639934298616438709256857288790251667456000 1423531159036894098694492091010278500381039555526724783 0 942079) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_39 : T :=
  (s 1074559 u (b 1310719 [523] u (s 2031103 u (b 2991103 [613] u (b 4194271 [857] u (s 5077759 u (b 10076179
  [619,1109,1163] (s 12058531 (d [1447] (s 38273023 u (e (d [1789] (e (s 612366631 (e l) (e l))))))) (d [1447]
  (s 38273023 (s 48228331 (s 67108351 (e (e (e l))) (e (e l))) (b 67108351 [6451] (e (e l)) (e (e l)))) (s
  48228331 (s 67108351 (e (e l)) (d [4987] (e l))) (b 67108351 [6451] (e (e l)) (d [4987] l)))))) (s 10403839
  (s 12058531 (d [1447] (s 37067647 u (s 38273023 u (e (s 83230711 (d [1789] (e (s 519962623 (s 612366631 u (e
  (s 2147477503 (s 2147483647 (s 2663382751 u (s 4159700983 u (d [9241,61129] (e (e (e l)))))) (s 2663382751
  (s 4159700983 (d [61129] (e (e (d [26597] (d [593,127033] (e l)))))) (d [61129] (e (e (e l))))) (s
  4159700983 (d [61129] (e (e l))) (d [61129] (e (e l)))))) (s 2147483647 (s 2663382751 (s 4159700983 (d
  [9241,61129] (e (e (d [26597] (d [593,127033] (e l)))))) (d [9241,61129] (e (e (e l))))) (s 4159700983 (d
  [9241,61129] (e (e l))) (d [9241,61129] (e (e l))))) (s 2663382751 (s 4159700983 (d [61129] (e (e l))) (d
  [61129] (e l))) (s 4159700983 (d [61129] (e l)) (d [61129] (e l)))))))) (b 612366631 [683] (e (s 2147483647
  (s 2663382751 (d [9241] (d [61129] (e l))) (d [9241] (d [61129] (e l)))) (s 2663382751 (e (d [61129] l)) (e
  (d [61129] l))))) (e (s 2147477503 (s 2147483647 (s 2663382751 (d [9241] (d [61129] l)) (d [9241] (d [61129]
  l))) (s 2663382751 (e (d [61129] l)) (e l))) (s 2147483647 (s 2663382751 (d [9241] (d [61129] l)) (d [9241]
  (d [61129] l))) (s 2663382751 (e l) (e l))))))))) (d [1789] (e (b 519962623 [14591] (s 612366631 (e l) (e
  l)) (b 612366631 [683] (e l) (e l)))))))))) (d [1447] (s 37067647 (s 48228331 (s 67108351 (s 74135293 (s
  83230711 (e (e (s 536866807 (e (d [2341] l)) (e (d [2341] l))))) (e (e (b 536866807 [14591] l l)))) (s
  83230711 (e (e (s 536866807 l l))) (e (e l)))) (s 74135293 (s 83230711 (e (e (e l))) (e (e l))) (s 83230711
  (e (e l)) (e (e l))))) (b 67108351 [6451] (s 74135293 (s 83230711 (e (e (s 536866807 l l))) (e (e l))) (s
  83230711 (e (e l)) (e (e l)))) (s 74135293 (s 83230711 (e (e l)) (e (e l))) (s 83230711 (e (e l)) (e (e
  l)))))) (s 38273023 (s 48228331 (s 67108351 (s 83230711 (e (e (s 519962623 (s 536866807 (e l) (e l)) (s
  536866807 l l)))) (e (e (b 519962623 [14591] l l)))) (s 83230711 (e (e l)) (e (e l)))) (b 67108351 [6451] (s
  83230711 (e (e l)) (e (e l))) (s 83230711 (e (e l)) (e (e l))))) (s 48228331 (s 67108351 (s 83230711 (e (e
  l)) (e (e l))) (b 83230711 [4987] (e (e l)) (e l))) (b 67108351 [6451] (s 83230711 (s 106569487 (e l) (e l))
  (s 106569487 (e l) (e l))) (b 83230711 [4987] (s 106569487 (e l) (e l)) (s 106569487 l (e l))))))))) (s
  12058531 (s 16121887 (d [1447,1879] (s 32243773 (s 38273023 u (e (s 83885839 (d [1789] (s 167771677 (e (e (e
  (s 2147483647 u (s 4127202943 (d [61129] (e (s 24494664841 u (d [58427] (d [127033] (d [593] (s 274842779647
  (s 395133943807 l l) (s 395133943807 l l)))))))) (d [61129] (e (s 24494664841 (e l) (e l))))))))) (e (e (e
  (s 2147483647 l l)))))) (d [1789] (e (s 382730239 (e l) (s 612366631 (d [907] l) (d [907,13921] l)))))))) (s
  38273023 (e (s 83885839 (d [1789] (s 167771677 (e (d [1291] (e (s 2147483647 (e l) l)))) (e (d [1291] (e
  l))))) (d [1789] (e (d [1291] l))))) (e (s 83885839 (d [1789] (s 167771677 (e (d [1291] l)) (e l))) (d
  [1789] (e l))))))) (d [1447,1879] (s 37067647 (e (s 74135293 (s 83885839 (d [1789] (s 167771677 (e l) (e
  l))) (d [1789] (e l))) (s 83885839 (d [1789] l) (d [1789] l)))) (s 38273023 (e (s 83885839 (d [1789] (s
  167771677 (d [6079] l) (d [6079] l))) (d [1789] (d [6079] l)))) (s 73556113 (s 83885839 l (d [1789] l)) (s
  83885839 (d [1789] l) (d [1597,1789] l))))))) (s 14598559 (d [1447] (s 33292033 (s 38273023 (e (e l)) (e (e
  l))) (s 38273023 (s 67108351 (e (e l)) (e l)) (s 67108351 (e l) (d [4987] l))))) (s 16121887 (b 30146329
  [1447,1879] (s 32243773 (s 38273023 (e (e (e l))) (e (e l))) (s 38273023 (e (e l)) (e (e l)))) (s 32243773
  (s 38273023 (s 48228331 (s 67108351 (s 83885839 (e (s 167771677 (e (s 536866807 l l)) (e (s 536866807 l
  l)))) (e (e l))) (s 83885839 (e (s 167771677 (e l) (e l))) (d [3767] (e l)))) (b 60293119 [6451] (s 67108351
  (d [8111] (e (e l))) (d [8111] (e l))) (s 67108351 (s 83885839 (e (s 167771677 (e l) (e l))) (d [2579] (s
  241172479 l l))) (s 83885839 (e (s 167771677 (e l) (e l))) (d [2579,3767] (s 241172479 l l)))))) (s 48228331
  (s 67108351 (s 83885839 (e (s 167771677 (e l) (e l))) (e (e l))) (b 83885839 [4987] (e l) (d [3767] l))) (b
  60293119 [6451] (s 67108351 (d [8111] (e l)) (d [4987,8111] (e l))) (s 67108351 (b 83885839 [6871] (e l) (d
  [2579] l)) (b 83885839 [4987,6871] (e l) (d [2579,3767] l)))))) (s 38273023 (s 48228331 (s 67108351 (s
  83885839 (e (s 167771677 (e l) (e l))) (e (e l))) (s 83885839 (e l) (d [3767] l))) (b 60293119 [6451] (s
  67108351 (d [8111] (e l)) (d [8111] (e l))) (s 67108351 (s 83885839 (e l) (d [2579] l)) (s 83885839 (e l) (d
  [2579,3767] l))))) (s 48228331 (s 67108351 (s 83885839 (e l) (e l)) (b 83885839 [4987] (e l) (d [3767] l)))
  (b 60293119 [6451] (s 67108351 (d [8111] l) (d [4987,8111] l)) (s 67108351 (b 83885839 [6871] (e l) (d
  [2579] l)) (b 83885839 [4987,6871] (e l) (d [2579,3767] l)))))))) (b 29911039 [1447,1879] (s 37067647 (s
  67108351 (s 74135293 (e l) (e l)) (s 74135293 (e l) (e l))) (s 38273023 (s 67108351 (e l) (e l)) (s 67108351
  (e l) (d [4987] l)))) (s 30146329 (s 37067647 (e (s 74135293 (e l) (e l))) (s 38273023 (e (e l)) (s 73556113
  l (e l)))) (s 33292033 (s 37067647 (s 48228331 (s 74135293 (s 83885839 l (e l)) (s 83885839 l (e l))) (s
  60293119 (s 74135293 (d [8111] l) (d [8111] l)) (s 74135293 (s 83885839 l (d [2579] l)) (s 83885839 l (d
  [2579] l))))) (s 38273023 (s 48228331 (s 83885839 (e l) (e l)) (s 60293119 (e l) (s 83885839 (e l) (d [2579]
  l)))) (s 48228331 (s 83885839 l l) (s 60293119 (e l) (b 83885839 [6871] l (b 106569487 [1597] l l)))))) (s
  37067647 (s 48228331 (s 67108351 (s 74135293 (s 83885839 l (e l)) (s 83885839 l (e l))) (s 74135293 (s
  83885839 l l) (s 83885839 l l))) (b 60293119 [6451] (s 67108351 (s 74135293 (d [8111] l) (d [8111] l)) (s
  74135293 (d [8111] l) (d [8111] l))) (s 67108351 (s 74135293 (s 83885839 l (d [2579] l)) (s 83885839 l (d
  [2579] l))) (s 74135293 (s 83885839 l (d [2579,3767] l)) (s 83885839 l (d [2579,3767] l)))))) (s 38273023 (s
  46350427 (s 67108351 (s 83885839 l (e l)) (s 83885839 l l)) (s 48228331 (s 67108351 (s 83885839 (e l) (e l))
  (s 83885839 l (d [3767] l))) (b 60293119 [6451] (s 67108351 (d [8111] l) (d [8111] l)) (s 67108351 (s
  83885839 (e l) (d [2579,2729] l)) (s 83885839 (e l) (d [2579,2729,3767] l)))))) (s 46350427 (s 67108351 l l)
  (s 48228331 (s 67108351 (s 73556113 l (s 83885839 l l)) (s 73556113 l (b 83885839 [4987] l l))) (b 60293119
  [6451] (s 67108351 (s 73556113 l (d [8111] l)) (s 73556113 l (d [4987,8111] l))) (s 67108351 (b 73556113
  [6871] l (s 83885839 l (b 106569487 [1597] l l))) (b 73556113 [6871] l (b 83885839 [4987] l
  l))))))))))))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_39 : chk tree_39 (Frame.mk [1048573,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [1048573,524221,131071,3967,127,73,23] 3163835690478584477398137561144616486789588940803276800 1584449221376119365520704373356078161152140945565419021 1 1048573) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_40 : T :=
  (s 2031103 u (s 2149117 u (b 4194271 [857] u (e (s 16121887 (b 16777183 [1447] (s 32243773 (s 34385887 (s
  67108351 (e (e (e l))) (e (e (e l)))) (s 67108351 (e (s 137543551 (e l) (e l))) (e (s 137543551 (e l) (e
  l))))) (s 34385887 (s 67108351 (e (e l)) (e (e l))) (s 67108351 (e l) (e l)))) (s 32243773 (s 34385887 (s
  67108351 (e l) (e l)) (s 67108351 (e l) (e l))) (s 34385887 (s 67108351 (e l) (e l)) (s 67108351 l l)))) (b
  16777183 [1447] (s 33292033 (s 34385887 (e (e l)) (e (e l))) (s 34385887 (s 67108351 (e l) (e l)) (s
  67108351 (e l) (e l)))) (s 33292033 (s 34385887 (e l) (e l)) (s 34385887 (s 67108351 l l) (s 67108351 l
  l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_40 : chk tree_40 (Frame.mk [1074559,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [1074559,524287,524221,131071,3967,127] 3242242588086933050059359375402746102845026380808192000 1623715440768264535988016638545083644886415559360989743 0 1074559) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_41 : T :=
  (s 2031103 u (s 2991103 (s 4194271 u (e (s 10485751 u (b 16777183 [1447] u (s 23928823 (s 37067647 u (s
  38273023 u (s 67108351 u (d [4987] (e (s 519962623 (d [2131] (b 1224734431 [8941] (s 2147483647 (s
  2684352511 l l) l) (s 2147483647 (s 2684352511 l l) l))) (b 1039917313 [683,2131] (s 1224734431 (s
  2147483647 l l) (s 2147483647 l l)) (b 1224734431 [8941] (s 2147483647 l l) (s 2147483647 l l))))))))) (s
  37067647 (s 67108351 (s 74135293 u (e (e (s 536866807 (d [2131] (e (s 2147483647 l l))) (d [2131] (e l))))))
  (s 74135293 (e (e (e (d [2131,8941] (s 2147483647 l l))))) (e (e (e l))))) (s 38273023 (s 67108351 (e (e (s
  519962623 (s 536866807 (d [2131] (e (s 2147483647 (s 2684352511 (s 4159700983 l l) (s 4159700983 l l)) (s
  2684352511 l l)))) (d [2131] (e (s 2147483647 l l)))) (s 536866807 (d [2131] (e (s 2147483647 l l))) (d
  [2131] (e l)))))) (e (e (s 519962623 (d [2131] l) (b 1039917313 [2131] l l))))) (s 67108351 (e (e (s
  436701037 l l))) (d [4987] (e (s 436701037 l l))))))))))) (b 4194271 [857] (d [1163] (s 10485751 (s 16121887
  u (b 16777183 [1447] u (s 33554167 (s 37067647 u (s 38273023 u (s 46350427 u (s 48228331 (s 73556113 u (e (d
  [6079] (s 303792127 u (s 519962623 u (d [683] (s 1073733343 u (b 1224734431 [571,11783] u (b 2147483647
  [2341,3079] (s 4261412863 u (b 4898908381 [9241] u (s 4898937727 u (s 8522758417 u (d [1009] (d [44753] (d
  [2203,74887] (b 85899272191 [20897,164531] (s 98771621887 (d [1061,13411] (b 313532612461 [1453,7229] l l))
  (d [1061,13411] (b 313532612461 [1453,7229] l l))) (s 97978857343 (s 98771621887 (e (e l)) (e (e l))) (s
  98771621887 (d [701,1061] (b 313532612461 [1453,7229] l l)) (d [701,1061] (b 313532612461 [1453,7229] l
  l)))))))))))) (s 4261412863 (s 4898908381 (e (d [1009] (e (d [20897] (b 85899272191 [164531] (s 98771621887
  (s 156765068191 l l) (s 156765068191 l l)) (s 98771621887 (s 156765068191 l l) (s 156765068191 l l))))))) (s
  4898937727 (e (e (e (e (b 85899272191 [164531] (s 98771621887 (d [13411] l) (d [13411] l)) (s 98771621887 (e
  l) (e l))))))) (e (d [1009] (d [44753] (d [20897] l)))))) (s 4898908381 (e (d [1009] (e l))) (s 4898937727
  (s 8522758417 (e (e (e l))) (e (e (d [2203,74887] l)))) (s 8522758417 (d [1009] (d [44753] l)) (d [1009] (d
  [44753] l))))))))))))))) (s 73556113 (e (e (e (b 1073733343 [3907] (d [3079] (s 2147483647 l l)) (d [3079]
  l))))) (s 106569487 (e (e (e (s 1073733343 (b 2130434143 [3079] l l) (b 2130434143 [3079] l l))))) (e (b
  303792127 [6079] (s 519962623 (d [3907] l) (d [3907] l)) (s 519962623 (d [3907] l) (b 741606847 [683] l (b
  1073733343 [3907] l l))))))))))) (s 37067647 (s 48228331 (s 74135293 u (e (e (e (e (b 2147483647 [2341,3079]
  (s 4261412863 (d [9241] l) (d [9241] l)) (s 4261412863 l l))))))) (s 74135293 (e (e (e (d [3907] (b
  2130434143 [3079] l l))))) (e (e (e (d [3907] l)))))) (s 38273023 (s 46350427 (e (e (e (e (d [3079] (s
  2147483647 (e (d [9241] l)) (e l))))))) (s 48228331 (e (e (d [6079] (s 519962623 (e (d [2341,3079] (s
  2147483647 (s 4159700983 (s 4261412863 (d [9241] (e l)) (d [9241] (e l))) (s 4261412863 (d [9241] (e l)) (d
  [9241] (e l)))) (s 4159700983 (s 4261412863 (e l) (e l)) (s 4261412863 (e l) (e l)))))) (e (d [2341,3079] (s
  2147483647 (s 4261412863 (d [9241] l) (d [9241] l)) (s 4261412863 l l)))))))) (e (e (d [6079] (s 519962623
  (d [3907] l) (s 741606847 l l))))))) (s 46350427 (e (e (e (e l)))) (s 48228331 (s 73556113 (e (e (e (e l))))
  (e (d [6079] (s 303792127 (s 519962623 l l) (s 519962623 l l))))) (s 73556113 (e (e (e l))) (s 106569487 (e
  (e l)) (e (b 303792127 [6079] l (s 519962623 l l)))))))))))) (s 16121887 (b 16777183 [1447] (s 32243773 u (s
  33554167 u (s 38273023 u (s 48228331 (e (e (e (d [1291,2131] (e (b 2147483647 [2341] (b 2684352511 [6199] (d
  [9241] l) (d [9241] l)) (b 2684352511 [6199] (e l) (e l)))))))) (e (e (e (d [1291,2131] l)))))))) (s
  32243773 (s 33554167 (s 38273023 u (s 48228331 (e (e (e (d [2131] (s 1073733343 (s 1224734431 (b 2147483647
  [2341] (s 2684352511 (s 4127202943 (d [9241] (d [1553] (e (d [58427] (s 85899280351 (s 98771621887 (s
  171798560701 (e (e (e l))) (e (e (e l)))) (s 171798560701 (e (e l)) (e (e l)))) (s 98771621887 (e (d [541]
  (e l))) (e (d [541] l)))))))) (d [9241] (d [1553] (e (e l))))) (s 4127202943 (d [9241] (d [1553] (e l))) (d
  [9241] (d [1553] (e l))))) (s 2684352511 (s 4127202943 (e (d [1553] (e l))) (e (d [1553] l))) (s 4127202943
  (e (d [1553] l)) (e (d [1553] l))))) (b 2147483647 [2341] (s 2684352511 (s 4127202943 (b 4898937727 [9241]
  (e (e l)) (e (e l))) (b 4898937727 [9241] (e (e l)) (e (e l)))) (s 4127202943 (b 4898937727 [9241] (e (e l))
  (e (e l))) (b 4898937727 [9241] (e l) (e l)))) (s 2684352511 (s 4127202943 (s 4898937727 (e l) (e l)) (s
  4898937727 (e l) (e l))) (s 4127202943 (s 4898937727 (e l) (e l)) (s 4898937727 (e l) (e l)))))) (s
  1224734431 (b 2147483647 [2341] (s 2684352511 (s 4127202943 (d [9241] (d [1553] l)) (d [9241] (d [1553] l)))
  (s 4127202943 (d [9241] (d [1553] l)) (d [9241] l))) (s 2684352511 (s 4127202943 (e l) (e l)) (s 4127202943
  (e l) (e l)))) (b 2147483647 [2341] (s 2684352511 (s 4127202943 (b 4898908381 [9241] (e l) (s 4898937727 (e
  l) (e l))) (b 4898908381 [9241] (e l) (s 4898937727 (e l) (e l)))) (s 4127202943 (b 4898908381 [9241] (e l)
  (s 4898937727 (e l) (e l))) (b 4898908381 [9241] (e l) (s 4898937727 (e l) (e l))))) (s 2684352511 (s
  4127202943 (s 4898908381 l l) (s 4898908381 l l)) (s 4127202943 (s 4898908381 l l) (s 4898908381 l
  l)))))))))) (e (e (e (d [2131] l)))))) (s 38273023 (s 48228331 (e (e (e (d [2131] (e (b 2147483647 [2341] l
  l)))))) (e (e (e (d [2131] l))))) (s 48228331 (e (e (e (d [2131] l)))) (e (e (e l)))))) (s 33554167 (s
  38273023 (s 48228331 (e (e (e (d [1291,2131] (s 1073733343 (d [2341] (s 2147483647 l l)) (d [2341] l))))))
  (e (e (e (d [1291,2131] l))))) (s 48228331 (e (e (e l))) (e (e (e l))))) (s 38273023 (s 48228331 (e (e (e
  l))) (e (e (e l)))) (s 48228331 (e (e (e l))) (e (e l))))))) (b 16777183 [1447] (s 33554167 (s 37067647 (s
  48228331 (s 74135293 u (e (e (e (b 1073733343 [2131] (d [2341] l) (d [2341] l)))))) (s 74135293 (e (e (e (b
  1073733343 [2131] l l)))) (e (e (e l))))) (s 38273023 (s 46350427 (e (e (e (d [2131] (s 1073733343 (e l) (e
  l)))))) (s 48228331 (e (e (d [6079] (s 519962623 (d [2131] (s 1073733343 (d [2341] (s 2147483647 (s
  2684352511 l l) l)) (d [2341] (s 2147483647 l l)))) (d [2131] (s 1073733343 (d [2341] l) (d [2341] l)))))))
  (e (e (d [6079] (s 519962623 (d [2131] l) (b 741606847 [2131] l l))))))) (s 46350427 (e (e (e l))) (s
  48228331 (s 73556113 (e (e (e l))) (e (d [6079] (s 303792127 (s 519962623 l l) (s 519962623 l l))))) (s
  73556113 (e (e l)) (s 106569487 (e (e l)) (e (b 303792127 [6079] l l)))))))) (s 37067647 (s 48228331 (s
  74135293 (e (e (e l))) (e (e (e l)))) (s 74135293 (e (e (e l))) (e (e l)))) (s 38273023 (s 46350427 (e (e (e
  l))) (s 48228331 (e (e (d [6079] l))) (e (e (d [6079] l))))) (s 46350427 (e (e (e l))) (s 48228331 (s
  73556113 (e (e l)) (e (d [6079] l))) (s 73556113 (e (e l)) (s 106569487 (e l) (e l)))))))) (s 33554167 (s
  37067647 (s 48228331 (s 74135293 (e (e l)) (e (e l))) (s 74135293 (e (e l)) (e (e l)))) (s 38273023 (s
  46350427 (e (e l)) (s 48228331 (e (e (d [6079] l))) (e (e l)))) (s 46350427 (e (e l)) (s 48228331 (s
  73556113 (e l) (e (d [6079] l))) (s 73556113 (e l) (s 106569487 l (e l))))))) (s 37067647 (s 48228331 (s
  74135293 (e l) (e l)) (s 74135293 (e l) (e l))) (s 38273023 (s 46350427 (e (e l)) (s 48228331 (e (e l)) (e
  (e l)))) (s 46350427 (e (e l)) (s 48228331 (s 73556113 (e l) (e l)) (s 73556113 (e l) (s 106569487 l (e
  l)))))))))))) (d [1163] (s 10485751 (s 12058531 (s 16121887 (b 16777183 [1447] (s 32243773 (s 38273023 (e (d
  [1789] (e (e l)))) (e (d [1789] (e l)))) (s 38273023 (e (d [1789] (e l))) (e (d [1789] l)))) (s 32243773 (s
  38273023 (e (d [1789] l)) (e (d [1789] l))) (s 38273023 (e (d [1789] l)) (e (d [1789] l))))) (b 16777183
  [1447] (e (s 37067647 (e (s 74135293 (d [1789] l) (d [1789] l))) (s 38273023 (e (d [1789] l)) (s 73556113 l
  (d [1789] l))))) (e (s 37067647 (e l) (s 38273023 (e (d [1789] l)) (s 73556113 l l)))))) (s 16121887 (b
  16777183 [1447] (s 32243773 (s 38273023 (s 48228331 (s 67108351 (e (e l)) (e (e l))) (b 67108351 [6451] (e
  (e l)) (e l))) (s 48228331 (s 67108351 (e l) (d [4987] l)) (b 67108351 [6451] (e l) (d [4987] l)))) (s
  38273023 (s 48228331 (s 67108351 (e l) (e l)) (b 67108351 [6451] (e l) (e l))) (s 48228331 (s 67108351 (e l)
  (d [4987] l)) (b 67108351 [6451] (e l) (d [4987] l))))) (s 32243773 (s 38273023 (s 48228331 (s 67108351 (e
  l) (e l)) (b 67108351 [6451] (e l) (e l))) (s 48228331 (s 67108351 l l) (b 67108351 [6451] (e l) (d [4987]
  l)))) (s 38273023 (s 48228331 (s 67108351 l l) (b 67108351 [6451] (e l) (e l))) (s 48228331 (s 67108351 l l)
  (b 67108351 [6451] l l))))) (b 16777183 [1447] (s 33292033 (s 37067647 (s 48228331 (s 74135293 l l) (s
  74135293 l l)) (s 38273023 (s 48228331 (e l) (e l)) (s 48228331 (e l) (e l)))) (s 37067647 (s 48228331 (s
  67108351 l l) (b 67108351 [6451] (s 74135293 l l) (s 74135293 l l))) (s 38273023 (s 46350427 (s 67108351 l
  l) (s 48228331 (s 67108351 (e l) (e l)) (b 67108351 [6451] (e l) (e l)))) (s 46350427 (s 67108351 l l) (s
  48228331 (s 67108351 l l) (b 67108351 [6451] (s 73556113 l l) (s 73556113 l l))))))) (s 33292033 (s 37067647
  (s 48228331 l l) (s 38273023 (s 48228331 l (e l)) (s 48228331 l (e l)))) (s 37067647 (s 48228331 l (b
  67108351 [6451] l l)) (s 38273023 (s 46350427 l (s 48228331 (s 67108351 l l) (b 67108351 [6451] l l))) (s
  46350427 l (s 48228331 (s 67108351 l l) (b 67108351 [6451] l l))))))))) (s 12058531 (s 16121887 (b 16777183
  [1447] (s 32243773 (s 38273023 (e (d [1789] l)) (e (d [1789] l))) (s 38273023 (e (d [1789] l)) (e l))) (s
  32243773 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l)))) (b 16777183 [1447] (e (s 37067647 (e l) (s
  38273023 (e l) (s 73556113 l l)))) (e (s 37067647 (e l) (s 38273023 (e l) (s 73556113 l l)))))) (s 16121887
  (b 16777183 [1447] (s 32243773 (s 38273023 (s 48228331 (s 67108351 l l) (b 67108351 [6451] (e l) (e l))) (s
  48228331 (s 67108351 l l) (b 67108351 [6451] l l))) (s 38273023 (s 48228331 l (b 67108351 [6451] l l)) (s
  48228331 l (b 67108351 [6451] l l)))) (s 32243773 (s 38273023 (s 48228331 l (b 67108351 [6451] l l)) (s
  48228331 l l)) (s 38273023 (s 48228331 l l) (s 48228331 l l)))) (b 16777183 [1447] (s 33292033 (s 37067647
  (s 48228331 l l) (s 38273023 (s 48228331 l l) (s 48228331 l l))) (s 37067647 (s 48228331 l l) (s 38273023 (s
  46350427 l (s 48228331 l (b 67108351 [6451] l l))) (s 46350427 l (s 48228331 l (b 67108351 [6451] l l))))))
  (s 33292033 (s 37067647 l (s 38273023 l l)) (s 37067647 l (s 38273023 (s 46350427 l l) (s 46350427 l
  l))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_41 : chk tree_41 (Frame.mk [1310719,524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [1310719,524287,524221,131071,3967,127,73,23] 3954802156284716430328509827769400844923534263189504000 1980565682115490098119951701541910206830781479239462063 0 1310719) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_42 : T :=
  (s 2031103 (b 2991103 [613] (s 4194271 (d [619] (s 16248823 (b 16777183 [1447] u (b 23928823 [1879] u (s
  33554167 u (s 38273023 u (e (e (s 167771839 (e (s 436701037 (e (s 873402073 (d [10259] l) (d [10259] l))) (e
  (d [10259] l)))) (s 239288239 (e (e l)) (s 382730239 (e l) (s 436701037 (e l) (d [13921] l))))))))))) (b
  16777183 [1447] (b 23928823 [1879] u (s 33554167 u (s 38273023 u (e (e (b 239288239 [1013] (e (e l)) (s
  382730239 (e l) (s 436701037 (e l) (d [13921] l))))))))) (b 23928823 [1879] (s 33554167 (s 38273023 u (e (e
  (b 167771839 [1013] (e (e (s 1073733343 (d [10259] (s 2147483647 (e l) (e l))) (d [10259] (s 2147483647 (e
  l) (e l)))))) (e (s 382730239 (e (s 1073733343 (e l) (e l))) (b 671083339 [3251] (s 1224734431 (s 2147483647
  l l) (s 2147483647 l l)) (b 1073733343 [13921] (s 1224734431 (b 1914305839 [17989] l l) (b 1914305839
  [17989] l l)) (s 1224734431 (b 1914305839 [17989] l l) (b 1914305839 [17989] l l)))))))))) (s 38273023 (e (e
  (b 167771839 [1013] (e (e (e (b 2147483647 [10259] l l)))) (e (d [3251] (s 765460459 (e l) (d [17989]
  l))))))) (e (e (b 167771839 [1013] (e (e l)) (e (s 382730239 l l))))))) (s 33554167 (s 38273023 (e (e (b
  167771839 [1013] (e (e l)) (s 239288239 (e (e l)) (e (s 671083339 l l)))))) (e (e (b 167771839 [1013] (e l)
  (s 239288239 l (s 382730239 l l)))))) (s 38273023 (e (e (b 167771839 [1013] (e l) (s 239288239 l (e l)))))
  (e (e (b 167771839 [1013] l (s 239288239 l l)))))))))) (d [619] (s 16248823 (b 16777183 [1447] (b 23928823
  [1879] (s 38273023 (s 67108351 (e l) (e l)) (s 67108351 (e l) (d [4987] l))) (s 38273023 (s 67108351 (e l)
  (e l)) (s 67108351 (e l) (d [4987] l)))) (b 23928823 [1879] (s 38273023 (s 67108351 (e l) (e l)) (s 67108351
  l l)) (s 38273023 (s 67108351 l l) (s 67108351 l l)))) (b 16777183 [1447] (b 23928823 [1879] (s 38273023 (s
  67108351 (e l) (e l)) (s 67108351 l l)) (s 38273023 (s 67108351 l l) (s 67108351 l l))) (b 23928823 [1879]
  (s 38273023 (s 67108351 l l) (s 67108351 l l)) (s 38273023 (s 67108351 l l) (s 67108351 l l))))))) (s
  4194271 (d [619] (b 10403839 [1109] (s 16248823 (b 16777183 [1447] (s 33554167 (s 38273023 (s 48228331 (s
  83230711 (e l) (e l)) (s 83230711 (e l) (e l))) (s 48228331 (s 83230711 l l) (s 83230711 (e l) (e l)))) (s
  38273023 (s 48228331 (s 83230711 l l) (s 83230711 l l)) (s 48228331 (s 83230711 l l) (s 83230711 l l)))) (s
  33554167 (s 38273023 (s 48228331 (s 83230711 l l) (s 83230711 l l)) (s 48228331 (s 83230711 l l) (s 83230711
  l l))) (s 38273023 (s 48228331 (s 83230711 l l) (s 83230711 l l)) (s 48228331 l (s 83230711 l l))))) (b
  16777183 [1447] (s 33554167 (s 38273023 (s 48228331 (s 83230711 l l) (s 83230711 l l)) (s 48228331 (s
  83230711 l l) (s 83230711 l l))) (s 38273023 (s 48228331 (s 83230711 l l) (s 83230711 l l)) (s 48228331 l (s
  83230711 l l)))) (s 33554167 (s 38273023 (s 48228331 l (s 83230711 l l)) (s 48228331 l l)) (s 38273023 (s
  48228331 l l) (s 48228331 l l))))) (s 16248823 (b 16777183 [1447] (b 29911039 [1879] (s 33554167 (s 38273023
  (e l) (e l)) (s 38273023 (e l) (e l))) (s 33554167 (s 38273023 (s 48228331 (e l) (s 60293119 l (d [2579]
  l))) (s 48228331 (e l) (s 60293119 l l))) (s 38273023 (s 48228331 (e l) (s 60293119 l l)) (s 48228331 l (s
  60293119 l l))))) (b 29911039 [1879] (s 33554167 (s 38273023 l l) (s 38273023 l l)) (s 33554167 (s 38273023
  (s 48228331 l (s 60293119 l l)) (s 48228331 l l)) (s 38273023 (s 48228331 l l) (s 48228331 l l))))) (b
  16777183 [1447] (b 29911039 [1879] (s 33554167 (s 38273023 l l) (s 38273023 l l)) (s 33554167 (s 38273023 (s
  48228331 l (s 60293119 l l)) (s 48228331 l l)) (s 38273023 (s 48228331 l l) (s 48228331 l l)))) (b 29911039
  [1879] l (s 33554167 (s 38273023 (s 48228331 l l) (s 48228331 l l)) (s 38273023 (s 48228331 l l) (s 48228331
  l l)))))))) (d [619] (b 10403839 [1109] (s 12058531 (s 16248823 (b 16777183 [1447] (e (s 38273023 l l)) (e
  l)) (b 16777183 [1447] (e l) (e l))) (s 16248823 (b 16777183 [1447] (e l) (e l)) (b 16777183 [1447] (e l) (e
  l)))) (s 12058531 (s 16248823 (b 16777183 [1447] (d [1879] l) (d [1879] l)) (b 16777183 [1447] (d [1879] l)
  (d [1879] l))) (s 16248823 (b 16777183 [1447] (b 29911039 [1879] l l) (b 29911039 [1879] l l)) (b 16777183
  [1447] (b 29911039 [1879] l l) (b 29911039 [1879] l l)))))))) (b 2991103 [613] (s 4194271 (s 5077759 (e (s
  10155517 (b 16777183 [1447] (b 23928823 [2687] (s 33554167 (s 38273023 (e (e l)) (e (e l))) (s 38273023 (e
  (e l)) (e l))) (s 33554167 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l)))) (b 23928823 [2687] (s
  33554167 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l))) (s 33554167 (s 38273023 (e l) (e l)) (s 38273023
  (e l) (e l))))) (b 16777183 [1447] (s 23928823 (s 33554167 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e
  l))) (s 33554167 (s 38273023 (e l) (e l)) (s 38273023 l l))) (s 23928823 (s 33554167 (s 38273023 l l) (s
  38273023 l l)) (s 33554167 l l))))) (d [619] (b 16777183 [1447] (b 23928823 [1879] (s 33554167 l l) (s
  33554167 l l)) (b 23928823 [1879] (s 33554167 l l) (s 33554167 l l))))) (s 5077759 (e (s 10155517 (b
  16777183 [1447] (b 23928823 [2687] (s 38273023 l l) (s 38273023 l l)) (b 23928823 [2687] l l)) (b 16777183
  [1447] (s 23928823 l l) (s 23928823 l l)))) (d [619] (b 16777183 [1447] (b 23928823 [1879] l l) (b 23928823
  [1879] l l))))) (b 4194271 [857] (s 5077759 (e (s 10155517 (b 16777183 [1447] (b 33554167 [2687] l l) (b
  33554167 [2687] l l)) (b 16777183 [1447] (s 33554167 l l) (s 33554167 l l)))) (b 10076179 [619,1109,1163] (b
  16777183 [1447] l l) (s 10403839 (b 16777183 [1447] l l) (s 14598559 l (s 16121887 l (b 16777183 [1447] (b
  29911039 [1879] l l) (b 29911039 [1879] l l))))))) (s 5077759 (e (s 10155517 (s 12058531 (b 16777183 [1447]
  l l) (b 16777183 [1447] l l)) (s 12058531 (b 16777183 [1447] l l) (b 16777183 [1447] l l)))) (b 10076179
  [619,1109,1163] (s 12058531 l l) (s 10403839 (s 12058531 l (b 16777183 [1447] l l)) (s 12058531 (s 16121887
  l l) (s 14598559 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_42 : chk tree_42 (Frame.mk [524287,524221,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [1310719,1074559,1048573,942079,912409,741679,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [524287,524221,131071,3967,127,73,23] 3017274594333432335150535452094574619234874163200 1511052851233170571358126113638323856471739159377 1 1310719) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_43 : T :=
  (s 741679 (e (s 1483357 (s 2031103 (s 2966713 (s 4194271 u (e (s 12058531 (s 16248823 (d [1447] (e (d [1789]
  (e l)))) (d [1447] (e (d [1789] l)))) (s 16248823 (d [1447] (s 48228331 (s 67108351 l l) (b 67108351 [6451]
  (e l) (e l)))) (d [1447] (s 48228331 l (b 67108351 [6451] l l))))))) (s 4194271 (e (s 16248823 (d [1447] (s
  33554167 (s 48228331 l l) (s 48228331 l l))) (d [1447] (s 33554167 l l)))) (e (s 12058531 (s 16248823 l l)
  (s 16248823 (d [1447] l) (d [1447] l)))))) (s 2966713 (s 4194271 (d [1163] (d [1447] (e l))) (d [1163] (s
  12058531 l (d [1447] l)))) (s 4194271 (d [1163] (d [1447] l)) (d [1163] (s 12058531 l l))))) (s 2031103 (e
  (s 4194271 (e (s 16248823 l l)) (e l))) (e (s 4194271 (d [1163] l) (d [1163] l)))))) (b 912409 [569] (d
  [523] (e (s 4194271 (e l) (e l)))) (s 942079 (d [523] (s 2031103 (e (s 4194271 (e (s 16248823 l l)) (e l)))
  (d [857] (s 4194271 (e l) (e l))))) (s 1074559 (s 2031103 (s 2149117 (s 4194271 (s 4298233 (e (s 16248823 l
  l)) (e (s 16248823 l l))) (s 4298233 (e (s 16248823 l l)) (e l))) (s 4194271 (e l) (e l))) (s 2149117 (b
  4194271 [857] (s 4298233 (e l) (e l)) (s 4298233 (e l) (e l))) (b 4194271 [857] (e l) (e l)))) (b 1310719
  [523] (s 2031103 (s 2991103 (s 4194271 (e (s 10485751 l l)) (e l)) (s 4194271 (e (s 10485751 l l)) (e l)))
  (s 2991103 (s 4194271 (e l) (e l)) (b 4194271 [857] (d [1163] l) (d [1163] l)))) (s 2031103 (b 2991103 [613]
  (s 4194271 (d [619] l) (d [619] l)) (s 4194271 (d [619] l) (d [619] l))) (b 2991103 [613] (s 4194271 l l) (b
  4194271 [857] (s 5077759 l l) (s 5077759 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_43 : chk tree_43 (Frame.mk [524221,262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [524287,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [524221,131071,3967,127,73,23] 5754994572321762724209853080929898489446400 2882110087095752081127562029267030951505071 1 524287) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_44 : T :=
  (s 524287 (s 741679 (s 1048573 (s 1483357 (s 2031103 u (s 2966713 u (s 4194271 u (d [1163] (s 12058531 u (e
  (d [761] (b 67108351 [6451] (d [1013] (e l)) (d [1013] (e l)))))))))) (s 2031103 (e (s 4194271 (e (s
  16248823 u (e (b 33554167 [761] u (e (d [599,1013] (e (s 272937871 (d [5197] (s 545875741 (e l) (e l))) (d
  [5197] (e l)))))))))) (e (s 12058531 (s 16248823 (e (d [761] (d [599,1789] l))) (e (d [761] l))) (s 16248823
  (e (d [761,6451] l)) (e (d [761,6451] l))))))) (e (s 4194271 (d [1163] (e (d [761] l))) (d [1163] (s
  12058531 (e l) (e l))))))) (s 1483357 (s 2031103 (s 2966713 (s 4194271 u (e (s 12058531 (s 16248823 (s
  16777183 u (d [761] (e (d [1789] (e l))))) (s 16777183 (d [761] (e (d [1789] (e l)))) (d [761] (e (d [1789]
  l))))) (s 16248823 (s 16777183 (d [761] (b 67108351 [6451] (d [1013] (e l)) (d [1013] (e l)))) (d [761] (b
  67108351 [6451] (d [1013] l) (d [1013] l)))) (s 16777183 (d [761] (b 67108351 [6451] (d [1013] l) (d [1013]
  l))) (d [761] (b 67108351 [6451] l l))))))) (s 4194271 (e (s 16248823 (s 16777183 (b 33554167 [761] (e (d
  [1013] l)) (e l)) (b 33554167 [761] (e l) (e l))) (s 16777183 (b 33554167 [761] (e l) (e l)) (b 33554167
  [761] (e l) (e l))))) (e (s 12058531 (s 16248823 (s 16777183 (d [761] l) (d [761] l)) (s 16777183 (d [761]
  l) (d [761] l))) (s 16248823 (s 16777183 (d [761] l) (d [761] l)) (s 16777183 (d [761] l) (d [761] l)))))))
  (s 2966713 (s 4194271 (d [1163] (e (s 16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)))) (d [1163] (s
  12058531 (s 16777183 l l) (s 16777183 (d [761] l) (d [761] l))))) (s 4194271 (d [1163] (e l)) (d [1163] (s
  12058531 l l))))) (s 2031103 (e (s 4194271 (e (s 16248823 l l)) (e (s 12058531 l l)))) (e (s 4194271 (d
  [1163] l) (d [1163] l)))))) (b 912409 [569] (s 1048573 (d [523] (s 4194271 (e (e l)) (e (e l)))) (d [523] (s
  4194271 (e l) (e l)))) (s 942079 (s 1048573 (b 2031103 [523] (e (s 4194271 (e (s 16248823 (e (b 33554167
  [761] (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l)))) (e (b 33554167 [761] (s 38273023 (e l) (e l)) (s
  38273023 (e l) (e l)))))) (e (s 16248823 (e l) (e l))))) (d [857] (s 4194271 (e (s 16121887 l (e l))) (e (s
  16121887 l l))))) (b 2031103 [523] (e (s 4194271 (e (s 16248823 l l)) (e (s 16248823 l l)))) (d [857] (s
  4194271 (e l) (e l))))) (s 1048573 (s 1074559 (s 2031103 (s 2149117 (s 4194271 u (s 4298233 u (e (s 16248823
  (e (s 33292033 (d [761] (s 68771743 (e l) (e l))) (d [761] (s 67108351 (s 68771743 (e l) (e l)) (s 68771743
  (e l) (e l)))))) (e (s 33292033 (d [761] l) (d [761] l))))))) (s 4194271 (e (s 16248823 (e l) (e l))) (e (s
  16248823 (e l) (e l))))) (s 2149117 (b 4194271 [857] (s 4298233 (e (s 16121887 (e (s 32243773 (b 33554167
  [761] (d [1307] (e l)) (d [1307] (e l))) (b 33554167 [761] (d [1307] (e l)) (d [1307] l)))) (e (b 33554167
  [761] (d [1307] l) (d [1307] l))))) (e (s 16121887 (e l) (e l)))) (s 4298233 (e (s 16121887 (e l) (e l))) (e
  (s 16121887 l (e l))))) (b 4194271 [857] (e (s 16121887 l l)) (e (s 16121887 l l))))) (b 1310719 [523] (s
  2031103 (s 2991103 (s 4194271 (e (s 10485751 (s 16248823 (s 23928823 (b 33554167 [761] (s 38273023 (e (e (e
  (d [5197] (s 1073733343 l l))))) (e (e (e (b 612366631 [5197] l l))))) (s 38273023 (e (e (e l))) (e (e (e
  l))))) (b 33554167 [761] (s 38273023 (e (e (e l))) (e (e (e l)))) (s 38273023 (e (e (e l))) (e (e l))))) (s
  23928823 (b 33554167 [761] (s 38273023 (e (e (e l))) (e (e l))) (s 38273023 (e (e l)) (e (e l)))) (b
  33554167 [761] (s 38273023 (e (e l)) (e (e l))) (s 38273023 (e (e l)) (e (e l)))))) (s 16248823 (s 23928823
  (b 33554167 [761] (s 38273023 (e (e l)) (e (e l))) (s 38273023 (e (e l)) (e (e l)))) (b 33554167 [761] (s
  38273023 (e (e l)) (e (e l))) (s 38273023 (e l) (e l)))) (s 23928823 (b 33554167 [761] (s 38273023 (e (e l))
  (e l)) (s 38273023 (e l) (e l))) (b 33554167 [761] (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l))))))) (e
  (s 10485751 (s 16248823 (s 23928823 (b 38273023 [761] (s 67108351 l l) (s 67108351 l l)) (b 38273023 [761]
  (s 67108351 l l) (s 67108351 l l))) (s 23928823 (b 38273023 [761] l l) (b 38273023 [761] l l))) (s 16248823
  (s 23928823 (b 38273023 [761] l l) (b 38273023 [761] l l)) (s 23928823 (b 38273023 [761] l l) (b 38273023
  [761] l l)))))) (s 4194271 (e (s 10485751 (s 16248823 (e (b 33554167 [761] (s 38273023 l l) (s 38273023 l
  l))) (e l)) (s 16248823 (e l) (e l)))) (e (s 10485751 (s 12058531 (s 16248823 (e l) (e l)) (s 16248823 (e l)
  (e l))) (s 12058531 (s 16248823 (e l) (e l)) (s 16248823 (e l) (e l))))))) (s 2991103 (s 4194271 (e (s
  10485751 (e l) (e l))) (e (s 10485751 (e l) (e l)))) (b 4194271 [857] (d [1163] (s 10485751 (s 16121887 l l)
  (s 16121887 l l))) (d [1163] (s 10485751 (s 12058531 l (s 16121887 l l)) (s 12058531 l l)))))) (s 2031103 (b
  2991103 [613] (s 4194271 (d [619] (s 16248823 l l)) (d [619] (s 16248823 l l))) (s 4194271 (d [619] (b
  10403839 [1109] l (s 16248823 l l))) (d [619] (b 10403839 [1109] l l)))) (b 2991103 [613] (s 4194271 (s
  5077759 (e l) (d [619] l)) (s 5077759 (e l) (d [619] l))) (b 4194271 [857] (s 5077759 (e l) (b 10076179
  [619,1109,1163] l l)) (s 5077759 (e l) (b 10076179 [619,1109,1163] l l))))))) (s 1074559 (s 2031103 (s
  2149117 (s 4194271 (s 4298233 (e (s 16248823 (s 16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)) (s
  16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)))) (e (s 16248823 l l))) (s 4298233 (e (s 16248823 l
  l)) (e (s 16248823 l l)))) (s 4194271 (e (s 16248823 l l)) (e l))) (s 2149117 (b 4194271 [857] (s 4298233 (e
  (s 16121887 l l)) (e l)) (s 4298233 (e l) (e l))) (b 4194271 [857] (e l) (e l)))) (b 1310719 [523] (s
  2031103 (s 2991103 (s 4194271 (e (s 10485751 (s 16248823 l l) (s 16248823 l l))) (e (s 10485751 l l))) (s
  4194271 (e (s 10485751 l l)) (e (s 10485751 l l)))) (s 2991103 (s 4194271 (e l) (e l)) (b 4194271 [857] (d
  [1163] l) (d [1163] l)))) (s 2031103 (b 2991103 [613] (s 4194271 (d [619] l) (d [619] l)) (s 4194271 (d
  [619] l) (d [619] l))) (b 2991103 [613] (s 4194271 (s 5077759 l (d [619] l)) (s 5077759 l l)) (b 4194271
  [857] (s 5077759 l (b 10076179 [619,1109,1163] l l)) (s 5077759 l (b 10076179 [619,1109,1163] l l)))))))))))
  (s 741679 (e (s 1483357 (s 2031103 (s 2966713 (s 4194271 (e l) (e l)) (s 4194271 l l)) (s 2966713 (s 4194271
  l l) (s 4194271 l l))) (s 2031103 (e l) (e l)))) (b 912409 [569] (d [523] (e l)) (s 942079 (d [523] (s
  2031103 (e l) (d [857] l))) (s 1074559 (s 2031103 (s 2149117 (s 4194271 l l) (s 4194271 l l)) (s 2149117 (b
  4194271 [857] l l) (b 4194271 [857] l l))) (b 1310719 [523] (s 2031103 (s 2991103 (s 4194271 l l) (s 4194271
  l l)) (s 2991103 l (b 4194271 [857] l l))) (s 2031103 (b 2991103 [613] l (s 4194271 l l)) (b 2991103 [613] l
  l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_44 : chk tree_44 (Frame.mk [262111,131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [524221,429823,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [262111,131071,3967,127,73,23] 10978163015519689605186072085738291200 5497891322735548711569284765904133851 1 524221) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_45 : T :=
  (s 429823 (s 524287 (s 1048447 (s 1048573 (s 1310719 (s 2031103 (s 2096893 (s 3438583 (s 4194271 (e (s
  10485751 (s 16248823 (e (s 33554167 (e (e l)) (e l))) (e (s 33554167 (e l) (e l)))) (s 16248823 (e (s
  33554167 (e l) (e l))) (e (s 33554167 (e l) (e l)))))) (e (s 10485751 (s 16248823 (e l) (e l)) (s 16248823
  (e l) (e l))))) (s 4194271 (e (s 10485751 (s 16248823 (e l) (e l)) (s 16248823 (e l) (e l)))) (e (s 10485751
  (s 16248823 (e l) (e l)) (s 16248823 l l))))) (s 3438583 (s 4194271 (e (s 10485751 (s 16248823 (e l) (e l))
  (s 16248823 (e l) (e l)))) (e (s 10485751 (s 16248823 l l) (s 16248823 l l)))) (s 4194271 (e (s 10485751 (s
  16248823 l l) (s 16248823 l l))) (e (s 10485751 l l))))) (s 2096893 (s 3438583 (b 4194271 [857] (e (s
  10485751 (s 16121887 l (e l)) (s 16121887 l (e l)))) (e (s 10485751 (s 16121887 l l) (s 16121887 l l)))) (b
  4194271 [857] (e (s 10485751 (s 16121887 l l) (s 16121887 l l))) (e (s 10485751 l l)))) (s 3438583 (b
  4194271 [857] (e (s 10485751 l l)) (e (s 10485751 l l))) (b 4194271 [857] (e (s 10485751 l l)) (e l))))) (s
  2031103 (s 2096893 (b 3438583 [613] (s 4194271 (e (s 10403839 (s 16248823 l l) (s 16248823 l l))) (e (s
  10403839 l l))) (s 4194271 (e (s 8596459 l (s 10403839 l l))) (e (s 8596459 l l)))) (b 3438583 [613] (s
  4194271 (e (s 10403839 l l)) (e l)) (s 4194271 (e l) (e l)))) (s 2096893 (b 3438583 [613] (b 4194271 [857]
  (s 5077759 (e l) (s 10076179 l l)) (s 5077759 (e l) (s 10076179 l l))) (b 4194271 [857] (s 5077759 (e l) (s
  8596459 l l)) (s 5077759 (e l) (s 8596459 l l)))) (b 3438583 [613] (b 4194271 [857] (s 5077759 l (s 10076179
  l l)) (s 5077759 l (s 10076179 l l))) (b 4194271 [857] (s 5077759 l (s 8596459 l l)) (s 5077759 l (s 8596459
  l l))))))) (s 1310719 (s 2031103 (s 2096893 (s 3438583 (s 4194271 (e (s 10485751 (s 16248823 l l) (s
  16248823 l l))) (e (s 10485751 l l))) (s 4194271 (e (s 10485751 l l)) (e l))) (s 3438583 (s 4194271 (e l) (e
  l)) (s 4194271 (e l) (e l)))) (s 2096893 (s 3438583 (b 4194271 [857] (e l) (e l)) (b 4194271 [857] (e l) (e
  l))) (s 3438583 (b 4194271 [857] (e l) (e l)) (b 4194271 [857] (e l) (e l))))) (s 2031103 (s 2096893 (b
  3438583 [613] (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))) (b 3438583 [613] (s 4194271 (e l) (e l)) (s
  4194271 (e l) (e l)))) (s 2096893 (b 3438583 [613] (b 4194271 [857] (s 5077759 l l) (s 5077759 l l)) (b
  4194271 [857] (s 5077759 l l) (s 5077759 l l))) (b 3438583 [613] (b 4194271 [857] l l) (b 4194271 [857] l
  l)))))) (s 1048573 (s 1310719 (s 2031103 (s 3438583 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))) (s
  3438583 (b 4194271 [857] (e l) (e l)) (b 4194271 [857] (e l) (e l)))) (s 2031103 (b 2621119 [613] (s 3438583
  (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))) (s 3438583 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e
  l)))) (b 2621119 [613] (s 3438583 (b 4194271 [857] l l) (b 4194271 [857] l l)) (s 3438583 (b 4194271 [857] l
  l) (b 4194271 [857] l l))))) (s 1310719 (s 2031103 (s 3438583 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e
  l))) (s 3438583 (b 4194271 [857] l l) (b 4194271 [857] l l))) (s 2031103 (b 2621119 [613] (s 3438583 l l) (s
  3438583 l l)) (b 2621119 [613] (s 3438583 l l) (s 3438583 l l)))))) (s 1048447 (s 1310719 (s 2031103 (s
  2096893 (s 3438583 l l) (s 3438583 l l)) (s 2096893 (s 3438583 l l) (s 3438583 l l))) (s 2031103 (s 2096893
  (b 3438583 [613] l l) (b 3438583 [613] l l)) (s 2096893 (b 3438583 [613] l l) (b 3438583 [613] l l)))) (s
  1310719 (s 2031103 l l) (s 2031103 l l)))) (s 524287 (s 741679 (s 1048447 (s 1048573 (s 1483357 (s 2031103
  (s 2096893 (s 2966713 (s 4194271 (e (s 16248823 l l)) (e l)) (s 4194271 (e l) (e l))) (s 2966713 (s 4194271
  (e l) (e l)) (s 4194271 (e l) (e l)))) (s 2096893 (s 2966713 (s 4194271 (d [1163] l) (d [1163] l)) (s
  4194271 (d [1163] l) (d [1163] l))) (s 2966713 (s 4194271 (d [1163] l) (d [1163] l)) (s 4194271 l l)))) (s
  2031103 (s 2096893 (e (s 4194271 (e l) (e l))) (e l)) (s 2096893 (e l) (e l)))) (s 1483357 (s 2031103 (s
  2096893 (s 2966713 (s 4194271 (e l) (e l)) (s 4194271 l l)) (s 2966713 (s 4194271 l l) (s 4194271 l l))) (s
  2096893 (s 2966713 (s 4194271 l l) (s 4194271 l l)) (s 2966713 (s 4194271 l l) (s 4194271 l l)))) (s 2031103
  (s 2096893 (e l) (e l)) (s 2096893 (e l) (e l))))) (s 1048573 (s 1483357 (s 2031103 (s 2966713 (s 4194271 l
  l) (s 4194271 l l)) (s 2966713 (s 4194271 l l) (s 4194271 l l))) (s 2031103 (e l) (e l))) (s 1483357 (s
  2031103 (s 2966713 l l) (s 2966713 l l)) (s 2031103 (e l) (e l))))) (b 912409 [569] (s 1048447 (s 1048573 (b
  2096893 [523] (e l) (e l)) (b 2096893 [523] (e l) (e l))) (s 1048573 (d [523] (s 4194271 l l)) (d [523] l)))
  (s 942079 (s 1048447 (s 1048573 (b 2031103 [523] (s 2096893 (e (s 4194271 (e l) (e l))) (e l)) (s 2096893 (d
  [857] l) (d [857] l))) (b 2031103 [523] (s 2096893 (e l) (e l)) (s 2096893 (d [857] l) (d [857] l)))) (s
  1048573 (b 2031103 [523] (e l) (d [857] l)) (b 2031103 [523] (e l) (d [857] l)))) (s 1048447 (s 1048573 (s
  1074559 (s 2031103 (s 2096893 (s 2149117 (s 4194271 (s 4298233 (e l) (e l)) (s 4298233 (e l) (e l))) (s
  4194271 l l)) (s 2149117 (s 4194271 l l) (s 4194271 l l))) (s 2096893 (s 2149117 (b 4194271 [857] l l) (b
  4194271 [857] l l)) (s 2149117 (b 4194271 [857] l l) (b 4194271 [857] l l)))) (b 1310719 [523] (s 2031103 (s
  2096893 (s 2991103 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))) (s 2991103 (s 4194271 l l) (s 4194271 (e
  l) (e l)))) (s 2096893 (s 2991103 (s 4194271 l l) (b 4194271 [857] (d [1163] l) (d [1163] l))) (s 2991103 (s
  4194271 l l) (b 4194271 [857] l l)))) (s 2031103 (s 2096893 (b 2991103 [613] (s 4194271 l l) (s 4194271 l
  l)) (b 2991103 [613] (s 4194271 l l) (s 4194271 l l))) (s 2096893 (b 2991103 [613] (s 4194271 l l) (b
  4194271 [857] l l)) (b 2991103 [613] l (b 4194271 [857] l l)))))) (s 1074559 (s 2031103 (s 2096893 (s
  2149117 (s 4194271 l l) (s 4194271 l l)) (s 2149117 (s 4194271 l l) (s 4194271 l l))) (s 2096893 (s 2149117
  (b 4194271 [857] l l) (b 4194271 [857] l l)) (s 2149117 (b 4194271 [857] l l) (b 4194271 [857] l l)))) (b
  1310719 [523] (s 2031103 (s 2096893 (s 2991103 (s 4194271 l l) (s 4194271 l l)) (s 2991103 l (s 4194271 l
  l))) (s 2096893 (s 2991103 l (b 4194271 [857] l l)) (s 2991103 l (b 4194271 [857] l l)))) (s 2031103 (s
  2096893 (b 2991103 [613] l (s 4194271 l l)) (b 2991103 [613] l l)) (s 2096893 (b 2991103 [613] l l) (b
  2991103 [613] l l)))))) (s 1048573 (s 1074559 (s 2031103 (s 2149117 (s 4194271 l l) (s 4194271 l l)) (s
  2149117 (b 4194271 [857] l l) (b 4194271 [857] l l))) (b 1310719 [523] (s 2031103 (s 2991103 l (s 4194271 l
  l)) (s 2991103 l (b 4194271 [857] l l))) (s 2031103 (b 2621119 [613] l (s 2991103 l l)) (b 2621119 [613] l
  (s 2991103 l l))))) (s 1074559 (s 2031103 l l) (b 1310719 [523] (s 2031103 (s 2991103 l l) (s 2991103 l l))
  (s 2031103 (b 2621119 [613] l l) (b 2621119 [613] l l))))))))) (s 741679 (s 1048447 (s 1483357 l l) (s
  1483357 l l)) (b 912409 [569] (s 1048447 (d [523] l) (d [523] l)) (s 942079 (s 1048447 (b 2031103 [523] l l)
  (b 2031103 [523] l l)) (s 1048447 (s 1074559 (s 2031103 l l) (b 1310719 [523] (s 2031103 l l) (s 2031103 l
  l))) (s 1074559 (s 2031103 l l) (b 1310719 [523] (s 2031103 l l) (s 2031103 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_45 : chk tree_45 (Frame.mk [131071,8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [262111,235519,163819,149503,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [131071,8191,3967,127,73,23] 41883481166523049708468410777600 20975431487940409641599493214341 1 262111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_46 : T :=
  (s 149503 (s 163819 (e (s 524287 (e (s 1048573 (s 2031103 (s 2991103 u (d [787] (e (b 16248823 [1667] (e (e
  l)) (e (e l)))))) (s 2991103 (d [787] (e (e (s 23928823 (e l) (e l))))) (d [787,857,1163] (e (b 16121887
  [1667] l l))))) (s 2031103 (s 2991103 (d [787] (e l)) (d [787] (e l))) (s 2991103 (d [787] (e l)) (d
  [787,857,1163] (e l)))))) (e (s 2031103 (s 2991103 l (d [787] l)) (s 2991103 l l))))) (s 235519 (s 262111 (e
  (s 524221 u (s 524287 u (e (s 2031103 (e (e (e l))) (d [857] (e l))))))) (e (s 524287 (s 1048447 (s 1048573
  (s 2031103 (s 2096893 (e (e (s 16248823 (e l) (e l)))) (e (e (s 16248823 l l)))) (s 2096893 (d [857] (e (s
  16121887 l l))) (d [857] (e l)))) (s 2031103 (s 2096893 (e (e l)) (e (e l))) (s 2096893 (d [857] (e l)) (d
  [857] (e l))))) (s 1048573 (s 2031103 (e (e l)) (d [857] (e l))) (s 2031103 (e l) (d [857] l)))) (s 1048447
  (s 2031103 (s 2096893 (e l) (e l)) (s 2096893 (d [857] l) (d [857] l))) (s 2031103 l l))))) (s 262111 (e (s
  524221 (s 524287 (s 912409 (s 1048573 (e (e (e (d [1447] (s 29197087 (e (e (s 151895047 u (e (d [839] (s
  934306783 (e (s 2130434143 (s 2147477503 (s 2147483647 (e (d [9241,43867] l)) (e l)) (s 2147483647 (e l) (e
  l))) (s 2147477503 (s 2147483647 (s 4261412863 (d [9241,43867] l) (d [9241,43867] l)) (s 4261412863 l l)) (s
  2147483647 (s 4261412863 l l) (s 4261412863 l l))))) (e (s 2130434143 (s 2147477503 (s 2147483647 (e l) l)
  (s 2147483647 (e l) l)) (s 2147477503 (s 2147483647 (s 4261412863 l l) (s 4261412863 l l)) (s 2147483647 (s
  4261412863 l l) (s 4261412863 l l))))))))))) (e (e (s 151895047 (e l) (e l))))))))) (e (e (e (d [1447]
  l))))) (s 942079 (s 1048573 (s 2031103 u (d [857] (e (s 16121887 (d [1447] (s 32243773 u (e (e (e (d [839]
  (d [1291] (e l)))))))) (d [1447] (e (e (s 151895047 l (d [6079] l))))))))) (s 2031103 (e (e (e (s 16248823
  (b 16777183 [1447] (e l) (e l)) (b 16777183 [1447] (e l) (e l)))))) (d [857] (e (s 16121887 l l))))) (s
  1048573 (s 1310719 (s 2031103 u (s 2991103 (e (s 10485751 u (d [1447] (s 23928823 u (e (e (e (d [839]
  l)))))))) (d [857,1163] (s 10485751 (s 16121887 (d [1447] (s 32243773 (s 48228331 (e l) (e l)) (s 48228331 l
  (e l)))) (d [1447] (s 46350427 l (s 48228331 l (e l))))) (s 16121887 (d [1447] (s 32243773 (s 48228331 l l)
  (s 48228331 l l))) (d [1447] (s 46350427 l l))))))) (s 2031103 (b 2990059 [613] (s 2991103 u (e (e (s
  16248823 (b 23920471 [1447] (e (s 48228331 (e l) (e l))) (e (s 48228331 l (e l)))) (b 23920471 [1447] (e l)
  (e l)))))) (s 2991103 (e (s 11960239 (s 16248823 (b 23928823 [1447] (e (e l)) (e (e l))) (b 23928823 [1447]
  (e (e l)) (e l))) (s 16248823 (b 23928823 [1447,1879] (d [5009] (s 83885839 l l)) (d [5009] (s 83885839 l
  l))) (b 23928823 [1447,1879] (d [5009] l) (d [5009] l))))) (e (s 10403839 (s 16248823 (d [1447] l) (d [1447]
  l)) (s 11960239 (s 16248823 (d [1447] l) (d [1447] l)) (s 16248823 (b 29911039 [1447,1879] l l) (b 29911039
  [1447,1879] l l))))))) (b 2990059 [613] (s 2991103 (e (e (b 23920471 [1447] l l))) (d [857,1163] (e (s
  16121887 l l)))) (s 2991103 (s 5077759 (e (s 10155517 (d [1447] l) (d [1447] l))) (e (s 11960239 (d [1447]
  l) (d [1447,1879] l)))) (b 5077759 [857] (e (s 10155517 (d [1447] l) (d [1447] l))) (b 10076179 [1163] l (s
  10403839 (d [1447] l) (s 11960239 l (s 14598559 l l))))))))) (s 1310719 (s 2031103 (s 2991103 (e (s 10485751
  (s 16248823 (b 16777183 [1447] (s 23928823 (e (e l)) (e l)) (s 23928823 (e l) (e l))) (b 16777183 [1447] (s
  23928823 (e l) (e l)) (s 23928823 (e l) (e l)))) (s 16248823 (b 16777183 [1447] (s 23928823 (e l) (e l)) (s
  23928823 (e l) (e l))) (b 16777183 [1447] (s 23928823 (e l) (e l)) (s 23928823 (e l) (e l)))))) (e (s
  10485751 (s 16248823 (b 16777183 [1447] (e l) (e l)) (b 16777183 [1447] (e l) (e l))) (s 16248823 (b
  16777183 [1447] (e l) (e l)) (b 16777183 [1447] (e l) (e l)))))) (s 2991103 (e (s 10485751 (b 16777183
  [1447] l l) (b 16777183 [1447] l l))) (d [857,1163] (s 10485751 (s 16121887 l l) (s 16121887 l l))))) (s
  2031103 (b 2990059 [613] (s 2991103 (e (e l)) (e (e l))) (s 2991103 (e (s 11960239 l l)) (e (s 10403839 l
  l)))) (b 2990059 [613] (s 2991103 (e (e l)) (d [857,1163] (e l))) (s 2991103 (s 5077759 (e l) (e l)) (b
  5077759 [857] (e l) (b 10076179 [1163] l l))))))))) (s 912409 (e (e l)) (s 942079 (e (s 2031103 (e (e l)) (d
  [857] l))) (s 1310719 (s 2031103 (s 2991103 (e l) (e l)) (s 2991103 (e l) (d [857,1163] l))) (s 2031103 (b
  2990059 [613] l (s 2991103 l (e l))) (b 2990059 [613] l (s 2991103 l (b 5077759 [857] l l)))))))) (s 524287
  (s 912409 (s 1048573 (e (e (e l))) (e (e l))) (s 942079 (s 1048573 (s 2031103 (e (e l)) (d [857] (e l))) (s
  2031103 (e (e l)) (d [857] (e l)))) (s 1048573 (s 1310719 (s 2031103 (s 2991103 (e (s 10485751 l l)) (e (s
  10485751 l l))) (s 2991103 (e (s 10485751 l l)) (d [857,1163] (s 10485751 l l)))) (s 2031103 (b 2990059
  [613] (s 2991103 (e l) (e l)) (s 2991103 (e l) (e l))) (b 2990059 [613] (s 2991103 (e l) (d [857,1163] l))
  (s 2991103 (s 5077759 l l) (b 5077759 [857] l l))))) (s 1310719 (s 2031103 (s 2991103 (e l) (e l)) (s
  2991103 (e l) (d [857,1163] l))) (s 2031103 (b 2990059 [613] (s 2991103 l (e l)) (s 2991103 (e l) (e l))) (b
  2990059 [613] (s 2991103 l (d [857,1163] l)) (s 2991103 (s 5077759 l l) (b 5077759 [857] l l)))))))) (s
  912409 (e l) (s 942079 (e (s 2031103 (e l) (d [857] l))) (s 1310719 (s 2031103 (s 2991103 l l) (s 2991103 l
  l)) (s 2031103 (b 2990059 [613] l l) (b 2990059 [613] l l)))))))) (e (s 524287 (s 912409 (s 1048447 (s
  1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 942079 (s 1048447 (s 1048573 (s 2031103
  (s 2096893 (e l) (e l)) (s 2096893 (d [857] l) (d [857] l))) (s 2031103 (s 2096893 l l) (s 2096893 l l))) (s
  1048573 (s 2031103 (e l) (d [857] l)) (s 2031103 l l))) (s 1048447 (s 1048573 (s 1310719 (s 2031103 (s
  2096893 (s 2991103 l (e l)) (s 2991103 l l)) (s 2096893 (s 2991103 l l) (s 2991103 l l))) (s 2031103 (s
  2096893 (b 2990059 [613] l l) (b 2990059 [613] l l)) (s 2096893 (b 2990059 [613] l l) (b 2990059 [613] l
  l)))) (s 1310719 (s 2031103 (s 2096893 (s 2991103 l l) (s 2991103 l l)) (s 2096893 (s 2991103 l l) (s
  2991103 l l))) (s 2031103 (s 2096893 l l) (s 2096893 l l)))) (s 1048573 (s 1310719 (s 2031103 (s 2991103 l
  l) (s 2991103 l l)) (s 2031103 (b 2621119 [613] l l) (b 2621119 [613] l l))) (s 1310719 (s 2031103 l l) (s
  2031103 l l)))))) (s 912409 l (s 942079 (s 1048447 (s 2031103 l l) (s 2031103 l l)) (s 1048447 (s 1310719 l
  l) (s 1310719 l l))))))))) (s 163819 (e (s 429823 (s 524287 (e (s 1048573 (s 2031103 l l) (s 2031103 l l)))
  (e l)) (s 524287 (d [569] (s 1048573 (b 2031103 [523] l l) (b 2031103 [523] l l))) (d [569] l)))) (s 235519
  (s 262111 (e (s 524221 (s 524287 (e (s 1048573 (b 2031103 [523] (e l) (d [857] l)) (b 2031103 [523] (e l) (d
  [857] l)))) (e (b 2031103 [523] l l))) (s 524287 (e (s 1048573 (b 2031103 [523] (e l) (d [857] l)) (b
  2031103 [523] l l))) (e (b 2031103 [523] l l))))) (e (s 524287 (s 1048447 (s 1048573 (b 2031103 [523] l l)
  (b 2031103 [523] l l)) (s 1048573 (b 2031103 [523] l l) (b 2031103 [523] l l))) (s 1048447 l l)))) (s 262111
  (s 429823 (s 524221 (s 524287 (e (s 1048573 (s 1310719 (s 2031103 (s 3438583 l l) (s 3438583 l l)) (s
  2031103 (b 3438583 [613] l l) (b 3438583 [613] l l))) (s 1310719 (s 2031103 (s 3438583 l l) (s 3438583 l l))
  (s 2031103 l l)))) (e (s 1310719 l l))) (s 524287 (e (s 1048573 (s 1310719 (s 2031103 l l) (s 2031103 l l))
  (s 1310719 (s 2031103 l l) (s 2031103 l l)))) (e l))) (s 524221 (s 524287 (s 741679 (s 1048573 (s 1483357 l
  l) (s 1483357 l l)) (b 912409 [569] (s 1048573 (d [523] l) (d [523] l)) (s 942079 (s 1048573 (b 2031103
  [523] l l) (b 2031103 [523] l l)) (s 1048573 (s 1074559 (s 2031103 l l) (b 1310719 [523] (s 2031103 l l) (s
  2031103 l l))) (s 1074559 (s 2031103 l l) (b 1310719 [523] (s 2031103 l l) (s 2031103 l l))))))) (s 741679 l
  (b 912409 [569] l (s 942079 l (s 1074559 l (b 1310719 [523] l l)))))) (s 524287 (s 741679 (s 1048573 l l) (b
  912409 [569] l (s 942079 (s 1048573 (b 2031103 [523] l l) (b 2031103 [523] l l)) (s 1048573 (s 1074559 l (b
  1310719 [523] (s 2031103 l l) (s 2031103 l l))) (s 1074559 l (b 1310719 [523] l l)))))) (s 741679 l (b
  912409 [569] l (s 942079 l (s 1074559 l l))))))) (s 429823 (s 524287 (s 1048447 l l) (s 1048447 l l)) (s
  524287 (s 741679 l (b 912409 [569] l (s 942079 l (s 1048447 l l)))) (s 741679 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_46 : chk tree_46 (Frame.mk [8191,3967,127,73,37,31,23,19,3,313,157,79,13,7] [131071,126943,94207,81919,74167,40639,29209,26863,20479,18541,16381,10159,9343,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [8191,3967,127,73,23] 319545602161583326022860800 160031063224820209211797371 1 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_47 : T :=
  (s 10159 u (e (s 20479 u (s 29209 u (s 40639 (e (s 94207 u (s 126943 u (s 131071 u (e (e (s 524287 (e (s
  1048573 (s 2031103 (s 3438223 l l) (s 3438223 l l)) (s 2031103 l l))) (e (s 2031103 l l))))))))) (e (s 81919
  (s 94207 (s 126943 (s 131071 u (e (e (s 524287 u (s 655351 u (e (e (d [641] (e (s 16248703 l l)))))))))) (s
  131071 (e (e (s 524287 u (s 655351 u (e (s 2031103 (d [641] (s 4194271 (e (s 16248823 (s 23928577 (s
  33554167 (s 47857153 (e l) (e l)) (s 47857153 (e l) (e l))) (s 33554167 (e l) (e l))) (s 23928577 (s
  33554167 (s 47857153 l l) (s 47857153 l l)) (s 33554167 (e l) (e l))))) (e (s 16248823 (s 23928577 l (s
  33292033 l l)) (s 23928577 l l))))) (d [641,857] (s 4194271 (e (s 16121887 l l)) (e (s 16121887 l
  l)))))))))) (e (e (s 524287 (s 655351 (s 1048573 (s 2031103 (d [641] l) (d [641,857] l)) (s 2031103 (d [641]
  l) (d [641,857] l))) (s 1048573 (s 2031103 (d [641] l) (d [641,857] l)) (s 2031103 l l))) (s 655351 (e (s
  2031103 l l)) (e l))))))) (s 126943 (s 131071 (e (e (s 524287 (s 655351 (s 1048573 u (e (s 2991103 u (s
  3438223 (s 4194271 u (s 5242807 u (e (s 16248703 u (s 16777183 u (b 33292033 [5059] u (e (s 67108351 (e (s
  259979263 (e (s 536866807 (e (s 1342158847 u (b 2147483647 [4021] u (s 4261412863 u (s 7041480703 u (d
  [27191] (e (s 33277345663 (e (b 85898166271 [20897] (d [569] (d [4421] (e l))) (d [569] (d [4421] l)))) (e
  (b 85898166271 [20897] (d [569] (d [4421] l)) (d [569] l))))))))))) (e (s 1342158847 (b 2147483647 [4021] (b
  4261412863 [42697] (b 7041480703 [9241] (d [761] (e (s 33277345663 (s 42949083103 l l) (s 42949083103 l
  l)))) (d [761] (e (s 33277345663 l l)))) (b 7041480703 [9241] (d [761] (e l)) (d [761,27191] (e l)))) (b
  4261412863 [42697] (s 7041480703 (d [761] (e l)) (d [761] l)) (s 7041480703 (d [761] l) (d [761,27191] l))))
  (b 2147483647 [4021] (s 4261412863 (b 7041480703 [9241] (d [761] l) (d [761] l)) (b 7041480703 [9241] (d
  [761] l) (d [761,27191] l))) (s 4261412863 (s 7041480703 l l) (s 7041480703 l l))))))) (e (s 536866807 (e (s
  1342158847 (s 2147483647 (b 4159668223 [42697] (s 4261412863 (b 7041480703 [9241] l l) (b 7041480703 [9241]
  l l)) (s 4261412863 (b 7041480703 [9241] l l) (b 7041480703 [9241] l l))) (b 4159668223 [42697] l l)) (s
  2147483647 (s 4159668223 l l) (s 4159668223 l l)))) (e (s 1342158847 (s 2147483647 (b 4159668223 [42697] l
  l) (b 4159668223 [42697] l l)) (s 2147483647 (s 4159668223 l l) l))))))) (e (s 259979263 (e (e l)) (e (e
  l)))))))))))) (s 4194271 (s 5242807 u (e (s 16248703 (s 16777183 u (s 33554167 u (e (s 109163611 (d [2239]
  (e (e (s 1342158847 (s 2079833983 (s 2147483647 (d [42697] (d [9241] (e l))) (d [42697] (e l))) (s
  2147483647 (d [42697] (d [9241] (e l))) (d [42697] (e l)))) (s 2079833983 (s 2147483647 (e (d [9241] l)) (e
  (e l))) (s 2147483647 (e (d [9241] l)) (e l))))))) (d [2239] (s 306151423 (e (e (s 1342158847 (s 2079833983
  (s 2147483647 l l) (s 2147483647 l l)) (s 2079833983 (s 2147483647 l l) (s 2147483647 l l))))) (e (s
  880185343 (s 1342158847 (s 2079833983 l l) (s 2079833983 l l)) (s 1342158847 (s 2079833983 l l) (s
  2079833983 l l)))))))))) (s 16777183 (s 33554167 u (e (s 109163611 (e (s 259979263 (e (e (s 1342158847 u (b
  2147483647 [4021] (e (d [9241] (e (s 33277345663 (b 55891768831 [33773] u (s 85898166271 u (s 137437872127 u
  (e (e (e (e (d [839,13367] (e (d [20333] (d [92641] l))))))))))) (b 55891768831 [33773] (s 85898166271 (s
  111783537661 u (s 137437872127 u (e (d [55381,60397] (e (e (d [2371,13367] (d [797] (b 10994965282687
  [20333] (e l) (e l)))))))))) (s 111783537661 (s 137437872127 u (d [17257] (d [55381] (d [186877] (e (d
  [13367] l)))))) (s 137437872127 (e (d [55381,60397] (e (e (d [13367] l))))) (e (d [55381,60397] (e l))))))
  (s 85898166271 (s 137437872127 (e (d [55381] (e l))) (e (d [55381] (e l)))) (s 137437872127 (e (d [55381]
  l)) (e (d [55381] l))))))))) (e (e (e (s 33277345663 l l)))))))) (e (e (s 1342158847 (s 2147483647 (b
  4159668223 [42697] l l) (b 4159668223 [42697] l l)) (s 2147483647 (s 4159668223 l l) (s 4159668223 l
  l))))))) (e (s 259979263 (s 306151423 (e (e (s 1342158847 (b 2147483647 [4021] (b 4261412863 [3931,42697] l
  l) (b 4261412863 [3931,42697] l l)) (b 2147483647 [4021] (b 4261412863 [3931] l l) (b 4261412863 [3931] l
  l))))) (e (s 880185343 (s 1342158847 (b 2147483647 [4021] l l) (b 2147483647 [4021] l l)) (s 1342158847 (b
  2147483647 [4021] l l) (b 2147483647 [4021] l l))))) (s 306151423 (e (s 747440383 (s 1342158847 (s
  2147483647 l l) (s 2147483647 l l)) (s 1342158847 (s 2147483647 l l) (s 2147483647 l l)))) (e (s 747440383
  (s 1342158847 l l) (s 880185343 (s 1342158847 l l) (s 1342158847 l l)))))))))) (s 33554167 (e (s 109163611
  (e (s 259979263 (e l) (e l))) (e (s 259979263 (s 306151423 (e l) (e l)) (s 306151423 (e l) (e l)))))) (e (s
  109163611 (e l) (e l)))))))) (s 5242807 (e (s 10485613 (s 12058531 u (s 16248703 u (s 16777183 u (s 33292033
  u (d [6451] (s 67108351 (s 109163611 (e (s 259979263 u (e (s 536866807 u (e (e (s 2147483647 (s 4159668223
  (d [9241] (d [761] (e l))) (d [9241] (d [761] l))) (s 4159668223 (e (d [761] l)) (e l))))))))) (e (s
  259979263 (s 306151423 (s 536866807 (e (d [4021] (s 2147483647 (s 4261412863 (d [3673,9241] (e (s
  33277345663 l l))) (d [3673,9241] (d [1489,2917] l))) (s 4261412863 (d [3673] (e l)) (d [3673] (d
  [1489,2917] l)))))) (e (d [4021] (s 2147483647 (s 4261412863 (d [3673,9241,66089] l) (d [3673,9241,66089]
  l)) (s 4261412863 l l))))) (s 536866807 (s 880185343 (e (b 2147483647 [4021] (s 4261412863 (b 7041482743
  [9241] l l) (b 7041482743 [9241] l l)) (s 4261412863 l l))) (e (b 2147483647 [4021] (b 4261412863 [883] l l)
  (b 4261412863 [883] l l)))) (s 880185343 (e (b 2147483647 [4021] (s 4261412863 l l) (s 4261412863 l l))) (e
  (b 2147483647 [4021] (b 4261412863 [883] l l) l))))) (s 306151423 (s 536866807 (s 747440383 (e (s 2147483647
  (s 4261412863 l l) (s 4261412863 l l))) (e (s 2147483647 (s 4159668223 l l) (s 4159668223 l l)))) (s
  747440383 (e (s 2147483647 (s 4261412863 l l) l)) (e (s 2147483647 (s 4159668223 l l) l)))) (s 536866807 (s
  747440383 (e (s 2147483647 l l)) (s 880185343 (e (s 2147483647 l l)) (e (s 2147483647 l l)))) (s 747440383
  (e (s 2147483647 l l)) (s 880185343 (e l) (e l)))))))) (s 109163611 (e (s 259979263 (e (e l)) (e (e l)))) (e
  (s 259979263 (s 306151423 (e (d [8941] l)) (e (s 880185343 l l))) (s 306151423 (e (s 747440383 l l)) (e
  l))))))))))) (s 12058531 (s 16248703 u (s 16777183 u (e (e (d [1789] (s 259979263 (s 306151423 (e l) (e l))
  (s 306151423 (e l) (e l)))))))) (s 16248703 (s 16777183 u (s 33292033 (e (d [2239] (e (s 306151423 (e l) (e
  l))))) (d [6451] (s 67108351 (s 109163611 (d [2239] (e l)) (d [2239] (s 306151423 (s 536866807 l l) (s
  536866807 l l)))) (s 109163611 (d [2239] l) (d [2239] (s 306151423 l l))))))) (s 16777183 (s 33292033 (e (e
  (s 259979263 (s 306151423 (e l) (e l)) (s 306151423 (e l) (e l))))) (d [6451] (s 67108351 (s 109163611 (e (s
  259979263 (e l) (e l))) (e (s 259979263 (s 306151423 (s 536866807 l l) (s 536866807 l l)) (s 306151423 (s
  536866807 l l) (s 536866807 l l))))) (s 109163611 (e l) (e (s 259979263 l l)))))) (s 33292033 (e (e (s
  259979263 l l))) (d [6451] (s 67108351 (s 109163611 l (e l)) (s 109163611 l (e l)))))))))) (e (s 12058531 (s
  16248703 (s 16777183 (e (e (d [1789,2239] l))) (e (e (d [1789,2239] l)))) (s 16777183 (e (e (d [1789] l)))
  (e (e l)))) (s 16248703 (s 16777183 (s 33292033 (e (d [2239] l)) (d [6451] (s 67108351 (s 109163611 l l) (s
  109163611 l l)))) (s 33292033 (e l) (d [6451] l))) (s 16777183 (s 33292033 (e l) (d [6451] l)) (s 33292033
  (e l) (d [6451] l)))))))))))) (s 1048573 (e (s 2991103 (s 4194271 (e (s 16248703 (s 23928823 (s 33554167 (e
  (d [2239] l)) (e l)) (s 33554167 (e l) (e l))) (s 23928823 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e
  l))))) (e (s 16248703 (s 23928823 l l) (s 23928823 l l)))) (s 3438223 (s 4194271 (e (s 16248703 (d [5059] (s
  33554167 (e l) (e l))) (d [5059] (s 33554167 (e l) (e l))))) (e (s 16248703 (d [5059] l) (d [5059] l)))) (s
  4194271 (e (s 16248703 (s 30146191 l l) (s 30146191 l l))) (e (s 12058531 (s 16248703 l l) (s 16248703 l
  l))))))) (e (s 2991103 (s 4194271 (e (s 16248703 l l)) (e l)) (s 3438223 (s 4194271 (e (s 16248703 l l)) (e
  l)) (s 4194271 (e (s 16248703 l l)) (e l))))))) (s 655351 (e (e (s 2991103 (s 4194271 (s 5242807 (e l) (e
  l)) (s 5242807 l l)) (s 3438223 (s 4194271 (s 5242807 l l) (s 5242807 l l)) (s 4194271 (s 5242807 (e l) (e
  l)) (s 5242807 (e l) (e l))))))) (e (e (s 2991103 l (s 3438223 l l)))))))) (e (e (s 524287 (s 655351 (s
  1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 655351 (e l) (e l)))))) (s 131071 (e (e (s 524287 (s 655351
  (s 1048573 (s 2031103 l l) (s 2031103 l l)) (s 1048573 (s 2031103 l l) (s 2031103 l l))) (s 655351 (e l) (e
  l))))) (e (e (s 524287 (s 655351 l l) l)))))) (s 94207 (s 126943 (s 131071 (s 186859 u (e (s 524287 (e (s
  1048573 (s 1310719 (e (b 4194271 [641] (e (s 10485751 l l)) (e l))) (d [613,1171] (s 2989759 (b 4194271
  [641] (e l) (e l)) (b 4194271 [641] (e l) (e l))))) (s 1310719 (e (b 4194271 [641] (e l) (e l))) (d
  [613,1171] (s 2989759 (b 4194271 [641] l l) (b 4194271 [641] l l)))))) (e (s 1310719 (e (b 4194271 [641] l
  l)) (d [613,1171] l)))))) (s 186859 (e (s 373717 (s 524287 (e (s 1048573 (e (d [641] (e l))) (e (d [641]
  l)))) (e (e l))) (s 524287 (e (s 1048573 (e (d [641] l)) (e l))) (e (e l))))) (e (s 524287 (e (s 1048573 (s
  1310719 l l) (s 1310719 l l))) (e l))))) (s 131071 (s 186859 (e (s 373717 (s 524287 (e (s 1048573 (s 2031103
  (d [641] (s 4194271 (e l) (e l))) (d [641,857] (s 4194271 (e l) (e l)))) (s 2031103 (d [641] (s 4194271 (e
  l) (e l))) (d [641,857] l)))) (e (s 2031103 l l))) (s 524287 (e (s 1048573 (s 2031103 (d [641] l) (d
  [641,857] l)) (s 2031103 l l))) (e (s 2031103 l l))))) (e (s 524287 (e (s 1048573 (s 1310719 l l) (s 1310719
  l l))) (e l)))) (s 186859 (e (s 373717 (s 524287 (e l) (e l)) (s 524287 (e l) l))) (e (s 524287 (e l) l)))))
  (s 126943 (s 131071 (s 186859 (e (s 373717 (s 524287 (e (s 1048573 (e (s 2991103 l l)) (e l))) (e (e l))) (s
  524287 (e (s 1048573 (e l) (e l))) (e l)))) (s 235519 (e (s 524287 (e (s 1048573 (e l) (e l))) (e l))) (e (s
  524287 (s 942079 l (s 1048573 l l)) (s 942079 l l))))) (s 186859 (e (s 373717 (s 524287 (e l) l) (s 524287
  (e l) l))) (s 235519 (e (s 524287 l l)) (e (s 524287 l l))))) (s 131071 (s 186859 (e (s 373717 (s 524287 (e
  l) (e l)) (s 524287 (e l) (e l)))) (s 235519 (e (s 524287 (e l) l)) (e (s 524287 (s 912409 l l) l)))) (s
  186859 (e (s 373717 (s 524287 l l) (s 524287 l l))) (s 235519 (e l) (e l)))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_47 : chk tree_47 (Frame.mk [9343,3967,127,73,37,31,23,19,3,313,157,79,13,7] [8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [9343,3967,127,23] 364481702465555981244825600 182538178941459554958591483 1 9343) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_48 : T :=
  (s 10159 (e (s 26863 (e (e (s 126943 u (s 131071 u (e (e (s 524287 (e (s 1048573 u (s 2031103 (e (d [587] (e
  (s 16248823 (s 16777183 (e l) (e l)) (s 16777183 (e l) (e l)))))) (e (d [587] (e l)))))) (e (s 2031103 (e l)
  (e l)))))))))) (e (s 94207 (s 126943 (s 131071 (s 149503 (e (s 524287 (e (s 1048573 (e (b 4194271 [641] l
  l)) (e (b 4194271 [641] l l)))) (e (e l)))) (e (s 524287 (e l) (e l)))) (s 149503 (e (s 524287 (e l) (e l)))
  (e (s 524287 l l)))) (s 131071 (s 149503 (e (s 524287 (e l) (e l))) (e (s 524287 (e l) l))) (s 149503 (e (s
  524287 l l)) (e (s 524287 l l))))) (s 126943 (s 131071 (s 149503 (e (s 524287 (e l) (e l))) (e (s 429823 (s
  524287 l l) (s 524287 l l)))) (s 149503 (e (s 524287 l l)) (e (s 429823 l l)))) (s 131071 (s 149503 (e (s
  524287 l l)) (e (s 429823 l l))) (s 149503 (e (s 524287 l l)) (e l)))))))) (s 18541 (s 20479 (e (e (s 94207
  (s 126943 (s 131071 (e (e (s 524287 (e (s 1048573 (e l) (e l))) (e l)))) (e (e (s 524287 (e l) l)))) (s
  131071 (e (e (s 524287 (e l) (e l)))) (e (e l)))) (s 126943 (s 131071 (e (e (s 524287 (e l) l))) (e (e l)))
  (s 131071 (e (e l)) (e (e l))))))) (e (e (s 81919 (s 94207 (s 126943 (s 131071 (e l) l) (s 131071 (e l) l))
  (s 126943 (s 131071 (e l) l) (s 131071 (e l) l))) (s 94207 (s 126943 (s 131071 (e l) l) (s 131071 (e l) l))
  (s 126943 (s 131071 l l) (s 131071 l l))))))) (s 20479 (s 26863 (e (e (s 126943 (s 131071 (e (e l)) (e l))
  (s 131071 (e (e l)) (e l))))) (e (s 74167 (s 94207 (s 126943 (s 131071 (e l) l) (s 131071 (e l) l)) (s
  126943 (s 131071 (e l) l) (s 131071 (e l) l))) (s 94207 (s 126943 (s 131071 (s 149503 (e l) (e l)) (s 149503
  l l)) (s 131071 (s 149503 (e l) (e l)) (s 149503 l l))) (s 126943 (s 131071 (s 149503 (e l) (e l)) l) (s
  131071 (s 149503 (e l) (e l)) l)))))) (s 26863 (s 40639 (e (s 126943 (s 131071 l l) (s 131071 l l))) (e (s
  81919 (s 126943 (s 131071 l l) (s 131071 l l)) (s 126943 l l)))) (s 29209 (e (s 58417 (e l) (e l))) (s 40639
  (e (s 94207 (s 126943 l l) (s 126943 l l))) (s 74167 l (s 81919 (s 94207 (s 126943 l l) (s 126943 l l)) (s
  94207 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_48 : chk tree_48 (Frame.mk [3967,127,73,37,31,23,19,3,313,157,79,13,7] [9343,8191,7933,5839,5119,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [3967,127,73,23] 39007031513865152102400 19537426837360543182981 1 9343) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_49 : T :=
  (s 8191 u (s 9343 u (e (s 26863 (e (s 62983 (e (s 131071 (e (e (s 524287 (e (s 1048573 (e (s 2620927 l l))
  (e l))) (e (e l))))) (e (e (s 524287 (e l) l))))) (e (s 131071 (e (e l)) (e l))))) (e (s 62983 (s 94207 (s
  131071 (s 149503 (e (s 524287 l l)) (e (s 524287 l l))) (s 149503 (e l) (e l))) (s 131071 (s 149503 (e (s
  470947 l l)) (e l)) (s 149503 (e l) (e l)))) (s 94207 (s 131071 (s 149503 (e l) (e l)) (s 149503 (e l) (e
  l))) (s 131071 (s 149503 (e l) (e l)) (s 149503 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_49 : chk tree_49 (Frame.mk [7873,5119,127,73,37,31,23,19,3,313,157,79,13,7] [3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [7873,5119,73,23] 396311440180869945360384000 198486304176978066453017541 0 7873) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_50 : T :=
  (s 131071 u (s 149503 u (s 253951 u (e (s 524287 u (s 574801 u (d [683] (d [523,701] (s 2620927 (d
  [641,1567] (d [541,1553] (s 16249951 l l))) (b 5200903 [641,1567] (d [541,1553] l) (d [541,1553]
  l)))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_50 : chk tree_50 (Frame.mk [94207,16381,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [94207,16381,5119,127,73,31] 636335053822965879332862041260032000 318677061598125498982262806200574449 0 94207) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_51 : T :=
  (s 2991103 u (s 4194271 u (s 8126431 (b 12058531 [541] u (s 16252861 u (e (s 33292033 u (s 33548287 u (s
  38273023 u (b 65011447 [6451] u (s 66572383 u (s 67108351 u (d [1381,4987] (s 153064063 (s 260045791 u (e (e
  (b 1224512503 [2063,8941] (s 2064113473 u (s 2147483647 u (s 3086984191 u (s 4261412863 u (b 8522760703
  [3673] u (d [1489,34919] (s 24502937023 (e (e (e (s 196023496183 (s 266286891007 u (e (e (s 1065147564031 (e
  (d [13367] l)) (e (d [13367] l)))))) (s 266286891007 (e (e (e l))) (e (e l))))))) (s 47848425727 (s
  68718952447 (e (e (e (e l)))) (e (e (e l)))) (s 68718952447 (s 94949219803 (e (e l)) (d [991] (s
  266286891007 (e l) (d [1051] l)))) (s 94949219803 (e (e l)) (d [991] (s 266286891007 l l)))))))))))) (s
  2064113473 (s 2147483647 u (s 3086984191 (e (e (b 19592200063 [1583] (e (e (e (e (e (e l)))))) (e (e (e
  l)))))) (e (d [3673] (b 19592200063 [1583] (e l) (e l)))))) (s 2147483647 (s 3086984191 (s 4261412863 u (d
  [9241] (d [34919] (s 19592200063 (e (e (e (s 266286891007 (e (e l)) (d [1051] l))))) (e (e (e (s
  266286891007 l l)))))))) (s 4261412863 (d [3673,9241] (e (s 19592200063 (e (s 47848425727 (s 68718952447 (e
  (e l)) (e l)) (s 68718952447 (e (s 266286891007 l l)) (e l)))) (e (s 47848425727 (s 68718952447 (e l) (e l))
  (s 68718952447 (e l) (e l))))))) (b 8522760703 [3673,9241] (e (s 19592200063 (e (s 47848425727 l (e l))) (e
  (s 47848425727 l l)))) (d [1489,34919] (s 19592200063 (s 24502937023 (e l) (s 47848425727 l l)) (s
  24502937023 (e l) (s 47848425727 l l))))))) (s 3086984191 (s 4261412863 (e (e (s 19592200063 (e l) (e l))))
  (e (d [34919] (s 19592200063 l l)))) (s 4261412863 (d [3673] (e (s 19592200063 l l))) (b 8522760703 [3673]
  (e l) (d [1489,34919] l)))))))))) (s 260045791 (s 303792127 (d [2473] (d [8941] (s 1543221247 u (b
  2147483647 [7247] u (s 3086984191 u (s 4294148101 (b 8321465311 [3673] u (e (s 23924212771 u (d [1259,89519]
  (e (s 133143444991 (s 137412739231 (d [823] (s 274825478461 (e (e l)) (e (e l)))) (d [823] (d [14083] l)))
  (s 137412739231 (d [823] (s 274825478461 (s 532573779967 (e l) (e l)) (s 532573779967 l l))) (d [823] (b
  532573779967 [14083] l l))))))))) (b 8321465311 [3673] (e (s 16642930621 (e (d [1249] (s 68718952447 (d
  [82219] (d [823] l)) (d [82219] (b 197530812691 [823] l l))))) (e (e (s 66571722487 (s 68718952447 (d
  [82219] l) (d [82219] l)) (s 68718952447 (d [82219] l) (d [82219] l))))))) (e (s 23924212771 (e l) (d [1259]
  l)))))))))) (d [2473,3307] (d [8941] (b 1543221247 [571] (s 2147483647 (s 3086442493 (s 4261412863 (b
  6122485471 [9241] l (s 8321465311 l l)) (b 6122485471 [9241] l (s 8321465311 l l))) (s 4261412863 (b
  6122485471 [9241] l l) (b 6122485471 [9241] l l))) (s 3086442493 (s 4261412863 (s 6122485471 l l) (s
  6122485471 l l)) (s 4261412863 l l))) (s 1760559103 (b 2147483647 [7247] (s 4261412863 (s 4294148101 (b
  8321465311 [9241] l l) (b 8321465311 [9241] l l)) (s 4294148101 (b 8321465311 [9241] l l) (b 8321465311
  [9241] l l))) (s 4261412863 l l)) (b 2147483647 [7247] (s 3086984191 (s 4261412863 (b 6122485471 [9241] l l)
  (b 6122485471 [9241] l l)) (s 4261412863 (s 4294148101 (b 6122485471 [9241] l l) (b 6122485471 [9241] l l))
  (s 4294148101 (b 6122485471 [9241] l l) (b 6122485471 [9241] l l)))) (s 3086984191 (s 4261412863 l l) (s
  4261412863 l l)))))))) (s 303792127 (d [2473] (d [2063,8941] (s 1543221247 (s 2147483647 (s 3086442493 (d
  [9241] l) (d [9241] l)) (s 3086442493 l l)) (b 2147483647 [7247] (s 3086984191 (d [9241] l) (s 4294148101 l
  l)) (s 3086984191 l l))))) (d [2473,3307] (d [2063,8941] (b 1543221247 [571] (s 2064113473 l (s 2147483647 l
  l)) (s 1760559103 (s 2064113473 l (b 2147483647 [7247] l l)) (s 2064113473 (b 2147483647 [7247] l l) (b
  2147483647 [7247] (s 3086984191 l l) l))))))))))))))))))) (b 12058531 [541] (e (s 32505727 (s 33548287 u (s
  38273023 u (s 66572383 (d [1789] (e (e (e (e (s 2147483647 (e (b 6122485471 [9241] (d [61129] l) (d
  [17191,61129] l))) (e (s 6122485471 l l)))))))) (d [1789] (b 153064063 [1381] (e (e (e l))) (s 303792127 (e
  (e l)) (e (e l)))))))) (s 33548287 (s 38273023 u (e (d [577,1789] (s 303792127 (e (d [1483] l)) (e (d [1483]
  l)))))) (s 38273023 (s 66572383 (d [577,1789] (e (e (e (e (s 2147483647 l l)))))) (d [577,1789] (d [1381] (e
  (e l))))) (s 66572383 (d [577,1789] (e (e l))) (d [577,1789] (b 153064063 [1381] (e l) (s 303792127 l
  l)))))))) (e (s 32505727 (s 33292033 (s 33548287 (s 38273023 (e (e (e (e (d [1483] l))))) (e (e (e (e l)))))
  (s 38273023 (e (d [1381] (e l))) (e (b 153064063 [1381] l (e l))))) (s 33548287 (s 38273023 (b 67108351
  [6451] (e (e (e l))) (e (e (e l)))) (b 67108351 [6451] (e (e l)) (d [4987] (e l)))) (s 38273023 (b 66572383
  [6451] (s 67108351 (e (e (e l))) (e (e l))) (s 67108351 (d [1381] (e l)) (d [1381] (e l)))) (b 66572383
  [6451] (s 67108351 (e (e l)) (d [4987] (e l))) (s 67108351 (d [1381] (s 153064063 l (s 303792127 l l))) (d
  [1381,4987] (s 153064063 l l))))))) (s 33292033 (s 33548287 (s 38273023 (e (d [577,5521] (e l))) (e (d
  [577,5521] (e l)))) (s 38273023 (e (d [577,1381,5521] (e l))) (e (b 153064063 [577,1381,5521] l l)))) (s
  33548287 (s 38273023 (b 67108351 [6451] (d [577,5521] (e l)) (d [577,5521] (e l))) (b 67108351 [6451] (d
  [577,5521] (e l)) (d [577,4987,5521] (e l)))) (s 38273023 (b 66572383 [6451] (s 67108351 (d [577,5521] (e
  l)) (d [577,5521] (e l))) (s 67108351 (d [577,1381,5521] (e l)) (d [577,1381,5521] (e l)))) (b 66572383
  [6451] (s 67108351 (d [577,5521] l) (d [577,4987,5521] l)) (s 67108351 (d [577,1381,5521] l) (d
  [577,1381,4987,5521] l))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_51 : chk tree_51 (Frame.mk [2620927,253951,131071,16381,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [2620927,253951,131071,16381,127,73,23] 589270524640050975488842169129572107842224128000 295106717237708879619762516729708754372295414769 0 2620927) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_52 : T :=
  (s 2991103 (s 4194271 u (s 8126431 (d [541,2689] (s 16252861 u (s 23928823 (s 33548287 u (s 38273023 u (s
  65011447 u (s 67108351 u (d [1381,4987] (s 153064063 (s 260045791 (e (e (b 1224512503 [8941] (s 1341904897
  (s 2147483647 (e (b 8321465311 [9241] (e (s 16642930621 (e (b 42940956703 [1249] l l)) (e l))) (e (e l))))
  (e (s 8321465311 (e l) (e l)))) (s 2147483647 (e (b 8321465311 [9241] (d [57773] l) (d [57773] l))) (e (s
  8321465311 l l)))) (s 1341904897 (s 2147483647 (e (b 8321465311 [9241] l l)) (e (s 8321465311 l l))) (s
  2147483647 (e (b 8321465311 [9241] l l)) (e l)))))) (e (e (b 1224512503 [2063,8941] (s 1341904897 (s
  2147483647 l l) (s 2147483647 l l)) (s 1341904897 (s 2147483647 l l) (s 2147483647 l l)))))) (s 260045791 (e
  (e (b 1341904897 [8941] (b 2147483647 [7247] l l) (b 2147483647 [7247] l l)))) (e (e (b 1341904897
  [2063,8941] l l)))))))))) (s 33548287 (s 38273023 u (s 65011447 (s 67108351 u (d [4987] (e (s 436701037 (e
  (s 873402073 (b 1341904897 [1483,8941] (s 2080366303 (s 2147483647 l l) (s 2147483647 l l)) (s 2080366303 (s
  2147483647 l l) (s 2147483647 l l))) (b 1341904897 [1483,8941] (s 2080366303 l l) (s 2080366303 l l)))) (e
  (b 1341904897 [1483,8941] l (s 2080366303 l l))))))) (s 67108351 (e (s 260045791 (s 436701037 (s 536866807
  (s 873402073 (d [1483] (s 2147483647 (e (b 8321465311 [9241,14411] (d [57773] (s 16642930621 (e (d [1249] (d
  [1033] l))) (e (e l)))) (d [57773] (e (d [1259] l))))) (e (b 8321465311 [14411] (d [57773] l) (d [57773]
  l))))) (d [1483] (s 2147483647 (e (b 8321465311 [9241] l l)) (e (s 8321465311 l l))))) (s 873402073 (d
  [1483] (s 2147483647 (e (b 8321465311 [9241,14411] l l)) (e l))) (d [1483] (s 2147483647 (e l) (e l))))) (s
  536866807 (d [1483] (e (s 2147483647 (e l) (e l)))) (d [1483] (e (s 2147483647 (e l) l))))) (s 436701037 (s
  536866807 (s 873402073 (d [1483,2063] (s 2147483647 (e l) (e l))) (d [1483,2063] (s 2147483647 l l))) (s
  873402073 (d [1483,2063] (s 2147483647 l l)) (d [1483,2063] l))) (s 536866807 (d [1483,2063] (e l)) (d
  [1483,2063] (e l)))))) (d [4987] (s 260045791 (s 436701037 (e l) (e l)) (s 436701037 l (e l))))))) (s
  38273023 (s 65011447 (s 67108351 u (d [1381] (e (e (e l))))) (s 67108351 (d [1381] (s 260045791 (e (s
  536866807 (e (d [7247] l)) (e (d [7247] l)))) (e (s 536866807 (d [2063] (d [7247] l)) (d [2063] l))))) (d
  [1381] (s 260045791 (e (e l)) (e l))))) (s 65011447 (s 67108351 (d [1381] (s 153064063 (e (s 536866807 (e l)
  (e l))) (e (s 436701037 (s 536866807 l l) (s 536866807 l l))))) (d [1381,4987] (s 153064063 (e (e l)) (e (s
  436701037 l l))))) (s 67108351 (d [1381] (s 153064063 (s 260045791 (e l) (e l)) (s 260045791 (s 436701037 l
  l) (s 436701037 l l)))) (d [1381,4987] (s 153064063 (s 260045791 l l) (s 260045791 l l)))))))))) (d
  [541,2689] (s 23928823 (s 32505727 (s 33548287 (s 38273023 (s 67108351 (e (e (e l))) (e (e l))) (s 67108351
  (e (e l)) (d [4987] (e l)))) (s 38273023 (s 67108351 (d [1381] (e l)) (d [1381] (e l))) (s 67108351 (d
  [1381] (s 153064063 l l)) (d [1381,4987] l)))) (s 33548287 (s 38273023 (s 67108351 (d [577] (e l)) (d [577]
  (e l))) (s 67108351 (d [577] (e l)) (d [577,4987] l))) (s 38273023 (s 67108351 (d [577,1381] l) (d
  [577,1381] l)) (s 67108351 (d [577,1381] l) (d [577,1381,4987] l))))) (s 32505727 (s 33548287 (s 38273023 (s
  67108351 (e (e l)) (e (e l))) (s 67108351 (e l) (d [4987] l))) (s 38273023 (s 67108351 (d [1381] l) (d
  [1381] l)) (s 67108351 (d [1381] l) (d [1381,4987] l)))) (s 33548287 (s 38273023 (s 67108351 (d [577] l) (d
  [577] l)) (s 67108351 (d [577] l) (d [577,4987] l))) (s 38273023 (s 67108351 (d [577,1381] l) (d [577,1381]
  l)) (s 67108351 (d [577,1381] l) (d [577,1381,4987] l))))))))) (s 4194271 (s 5200903 (s 8126431 u (d [541]
  (e (s 32505727 (s 33548287 (s 33554167 u (s 38273023 u (e (e (e (e (d [1483] l))))))) (s 33554167 (s
  38273023 u (e (b 153064063 [1381] (e (e (s 1073733343 l l))) (e (d [2473,3307] (s 1073733343 l l)))))) (s
  38273023 (e (d [1381] (e (d [2473] l)))) (e (b 153064063 [1381] (e l) (e l)))))) (s 33548287 (s 33554167 (s
  38273023 u (e (d [577,5521] (e (e l))))) (s 38273023 (e (d [577,5521] (e (e l)))) (e (d [577,5521] (e l)))))
  (s 33554167 (s 38273023 (e (d [577,1381,5521] (e (d [2473] l)))) (e (b 153064063 [577,1381,5521] (e l) (e
  l)))) (s 38273023 (e (d [577,1381,5521] (e l))) (e (b 153064063 [577,1381,5521] l l))))))))) (s 7535167 (s
  8126431 (b 15070333 [541] u (s 16252861 u (e (s 33548287 u (s 33554167 u (s 38273023 u (s 65011447 (s
  66572383 u (e (b 153064063 [1381] u (s 303792127 u (e (d [18617] (b 2080366303 [571] (b 2147483647 [7247] (b
  4261412863 [6199] (d [1301,9241] (e l)) (d [1301,9241] (s 17042530303 l l))) (b 4261412863 [6199] (d [1301]
  l) (d [1301] l))) (b 2147483647 [7247] (b 4261412863 [6199] (d [1301,9241] l) (d [1301,9241] l)) (b
  4261412863 [6199] (d [1301] l) (d [1301] l)))))))))) (s 66572383 (e (s 260045791 u (e (e (d [2063,18617] (s
  2147483647 (d [6199] (d [1301,9241] l)) (d [6199] l))))))) (e (b 153064063 [1381] (s 260045791 (e (e (s
  1224512503 (s 2147483647 l l) (s 2147483647 l l)))) (e (e (b 1224512503 [2063] l l)))) (s 260045791 (s
  303792127 (e (e l)) (e (d [18617] l))) (s 303792127 (e (d [2063] l)) (e (d [2063,18617] l)))))))))))))) (b
  15070333 [541] (e (s 32505727 (s 33548287 (s 33554167 u (s 38273023 u (e (e (s 303792127 (e (d [1483] l)) (e
  (d [1483] l))))))) (s 33554167 (s 38273023 u (s 66572383 u (e (b 153064063 [1381] (e (e (s 1073733343 (s
  1224512503 (s 2147483647 l l) (s 2147483647 l l)) (s 1224512503 (s 2147483647 l l) (s 2147483647 l l))))) (s
  303792127 (e (s 1073733343 (d [7247] l) (d [7247] l))) (e (s 1073733343 l l))))))) (s 38273023 (s 66572383
  (e (e (e (e (e (s 2147483647 (e (d [9241] l)) (e l))))))) (e (d [1381] (e (e l))))) (s 66572383 (e (e (e
  l))) (e (b 153064063 [1381] (e l) (s 303792127 l l))))))) (s 33548287 (s 33554167 (s 38273023 u (e (d [577]
  (s 303792127 (e (b 1073733343 [1483] l l)) (e (b 1073733343 [1483] l l)))))) (s 38273023 (e (d [577] (e (e
  (d [1483] l))))) (e (d [577] (s 303792127 l l))))) (s 33554167 (s 38273023 (s 66572383 (d [577] (e (e (e (s
  1073733343 (e (s 2147483647 (e (d [3089,9241] l)) (e l))) (e (s 2147483647 (e l) (e l)))))))) (d [577] (d
  [1381] (e (e l))))) (s 66572383 (d [577] (e (e l))) (d [577] (b 153064063 [1381] (e l) (s 303792127 l l)))))
  (s 38273023 (s 66572383 (d [577] (e (e l))) (d [577] (d [1381] l))) (s 66572383 (d [577] (e l)) (d [577] (b
  153064063 [1381] l (s 303792127 l l))))))))) (e (s 32505727 (s 33548287 (s 33554167 (s 38273023 (e (e (e (e
  l)))) (e (e (s 303792127 l l)))) (s 38273023 (e (e (e l))) (e (e l)))) (s 33554167 (s 38273023 (s 66572383
  (e (e (e l))) (e (d [1381] l))) (s 66572383 (e (e l)) (e (b 153064063 [1381] l l)))) (s 38273023 (s 66572383
  (e (e l)) (e (d [1381] l))) (s 66572383 (e l) (e l))))) (s 33548287 (s 33554167 (s 38273023 (e (d [577] (e
  l))) (e (d [577] l))) (s 38273023 (e (d [577] l)) (e (d [577] l)))) (s 33554167 (s 38273023 (s 66572383 (d
  [577] (e l)) (d [577] (d [1381] l))) (s 66572383 (d [577] l) (d [577] l))) (s 38273023 (s 66572383 (d [577]
  l) (d [577] l)) (s 66572383 (d [577] l) (d [577] l))))))))) (s 8126431 (d [541,2689] (s 16252861 (e (s
  33548287 (s 33554167 (s 34379203 (e (e (e (e (b 1073733343 [1483] u (d [19753] (s 2147483647 u (s 4261412863
  (d [50047] (e (e (e (e (e l)))))) (b 8522758417 [3079,50047] (e (e (e l))) (e (e l))))))))))) (s 38273023 (e
  (e (e (e (b 1073733343 [1483] (s 1929003007 (b 2147483647 [19753] (s 3858006013 (s 4261412863 (d
  [9241,50047] (e l)) (d [3079,9241,50047] (e l))) (s 4261412863 (d [9241,50047] (e l)) (d [3079,9241,50047]
  (e l)))) (s 3858006013 (s 4261412863 (d [50047] (e l)) (d [3079,50047] l)) (s 4261412863 (d [50047] l) (d
  [3079,50047] l)))) (b 2147483647 [19753] (s 4261412863 (d [3673,9241,50047] (d [42197,57773] l)) (d
  [3079,3673,9241,50047] (d [1489,42197,57773] l))) (s 4261412863 (d [3673,50047] l) (d [3079,3673,50047]
  l)))) (s 1929003007 (b 2147483647 [19753] (s 3858006013 (s 4261412863 (d [9241,50047] l) (b 8522758417
  [3079,9241,50047] l l)) (s 4261412863 (d [9241,50047] l) (b 8522758417 [3079,9241,50047] l l))) (s
  3858006013 (s 4261412863 (d [50047] l) (b 8522758417 [3079,50047] l l)) (s 4261412863 (d [50047] l) (b
  8522758417 [3079,50047] l l)))) (b 2147483647 [19753] (s 3086983363 (s 4261412863 (d [9241,50047] l) (d
  [3079,9241,50047] l)) (s 4261412863 (d [3673,9241,50047] l) (b 8522758417 [3079,3673,9241,50047] l l))) (s
  3086983363 (s 4261412863 l l) (s 4261412863 (d [3673,50047] l) (b 8522758417 [3079,3673,50047] l l))))))))))
  (e (e (s 303792127 (e l) (d [19793] l)))))) (s 34379203 (e (e (e (e l)))) (s 38273023 (e (e (e (e l)))) (e
  (e (s 303792127 l l)))))) (s 33554167 (s 34379203 (s 66572383 (e (e (e (e l)))) (e (d [1381] (e l)))) (s
  38273023 (s 66572383 (e (e (e (e l)))) (e (d [1381] (d [2473] l)))) (s 66572383 (e (e (e l))) (e (b
  153064063 [1381] (e l) (s 303792127 l l)))))) (s 34379203 (s 66572383 (e (e l)) (e (d [1381] l))) (s
  38273023 (s 66572383 (e (e l)) (e (d [1381] l))) (s 66572383 (e (e l)) (e (b 153064063 [1381] l (s 303792127
  l l))))))))) (e (s 33548287 (s 33554167 (s 34379203 (s 65011447 (e (e l)) (e (e l))) (s 38273023 (s 65011447
  (e (e (e l))) (e (e l))) (s 65011447 (e (e l)) (e (e l))))) (s 34379203 (s 65011447 (e (e l)) (e l)) (s
  38273023 (s 65011447 (e (e l)) (e (e l))) (s 65011447 (e (e l)) (e l))))) (s 33554167 (s 34379203 (s
  65011447 (s 66572383 (e (e l)) (e (d [1381] l))) (s 66572383 (e l) (e l))) (s 38273023 (s 65011447 (s
  66572383 (e (e l)) (e (d [1381] l))) (s 66572383 (e (s 260045791 l l)) (e (b 260045791 [1381] l l)))) (s
  65011447 (s 66572383 (e (e l)) (e (b 153064063 [1381] l l))) (s 66572383 (e l) (e l))))) (s 34379203 (s
  65011447 (s 66572383 (e l) (e l)) (s 66572383 l (e l))) (s 38273023 (s 65011447 (s 66572383 (e l) (e l)) (s
  66572383 (e l) (e l))) (s 65011447 (s 66572383 (e l) (e l)) (s 66572383 (e l) (e l)))))))))) (d [541,2689]
  (e (s 32505727 (s 33548287 (s 33554167 (s 34379203 (e l) (s 38273023 (e (e l)) (e (e l)))) (s 34379203 (e l)
  (s 38273023 (e l) (e l)))) (s 33554167 (s 34379203 (s 66572383 l l) (s 38273023 (s 66572383 l (e l)) (s
  66572383 l l))) (s 34379203 (s 66572383 l l) (s 38273023 (s 66572383 l l) (s 66572383 l l))))) (s 33548287
  (s 33554167 (s 34379203 (e l) (s 38273023 (e l) (e l))) (s 34379203 (e l) (s 38273023 (e l) (e l)))) (s
  33554167 (s 34379203 (s 66572383 l l) (s 38273023 (s 66572383 l l) (s 66572383 l l))) (s 34379203 (s
  66572383 l l) (s 38273023 (s 66572383 l l) (s 66572383 l l))))))))))) (s 5200903 (s 8126431 (b 12058531
  [541] (s 16252861 (e (s 33548287 (s 38273023 u (e (d [1789] (e (e l))))) (s 38273023 (e (d [1381,1789] (e (e
  l)))) (e (b 153064063 [1381,1789] (e l) (e l)))))) (e (s 33548287 (s 38273023 (s 65011447 (d [1789] (e l))
  (d [1789] (e l))) (s 65011447 (d [1789] (e l)) (d [1789] l))) (s 38273023 (s 65011447 (d [1789] (d [1381]
  l)) (d [1789] l)) (s 65011447 (d [1789] l) (d [1789] l)))))) (s 16252861 (e (s 33548287 (s 38273023 (b
  67108351 [6451] (e (e l)) (e (e l))) (b 67108351 [6451] (e (e l)) (d [4987] l))) (s 38273023 (b 67108351
  [6451] (d [1381] l) (d [1381] l)) (b 67108351 [6451] (d [1381] l) (d [1381,4987] l))))) (e (s 33548287 (s
  38273023 (b 65011447 [6451] (s 67108351 (e l) (e l)) (s 67108351 (e l) (e l))) (b 65011447 [6451] (s
  67108351 (e l) (d [4987] l)) (s 67108351 (e l) (d [4987] l)))) (s 38273023 (b 65011447 [6451] (s 67108351 (d
  [1381] l) (d [1381] l)) (s 67108351 (d [1381] l) (d [1381] l))) (b 65011447 [6451] l l)))))) (b 12058531
  [541] (e (s 32505727 (s 33548287 (s 38273023 (e l) (e l)) (s 38273023 (e l) (e l))) (s 33548287 (s 38273023
  (e l) (e l)) (s 38273023 (e l) (e l))))) (e (s 32505727 (s 33548287 (s 38273023 (b 67108351 [6451] l l) (b
  67108351 [6451] l l)) (s 38273023 (b 67108351 [6451] l l) (b 67108351 [6451] l l))) (s 33548287 (s 38273023
  (b 67108351 [6451] l l) (b 67108351 [6451] l l)) (s 38273023 l l)))))) (s 7535167 (s 8126431 (b 15070333
  [541] (s 16252861 (e (s 33292033 (s 33548287 (s 38273023 (e (e (e l))) (e (e l))) (s 38273023 (e (d [1381]
  l)) (e (b 153064063 [1381] l l)))) (s 33548287 (s 38273023 (s 67108351 (e (e l)) (e (e l))) (s 67108351 (e
  (e l)) (d [4987] l))) (s 38273023 (s 66572383 (s 67108351 (e (e l)) (e l)) (s 67108351 (d [1381] (e l)) (d
  [1381] l))) (s 66572383 (s 67108351 (e l) (d [4987] l)) (s 67108351 (d [1381] l) (d [1381,4987] l))))))) (e
  (s 33292033 (s 33548287 (s 38273023 (s 65011447 (e l) (e l)) (s 65011447 (e l) (e l))) (s 38273023 (s
  65011447 (e l) (e l)) (s 65011447 l l))) (s 33548287 (s 38273023 (s 65011447 (s 67108351 (e l) (e l)) (s
  67108351 (e l) (e l))) (s 65011447 (s 67108351 (e l) (d [4987] l)) (s 67108351 (e l) (d [4987] l)))) (s
  38273023 (s 65011447 (s 66572383 l (s 67108351 (d [1381] l) (d [1381] l))) (s 66572383 l (s 67108351 (d
  [1381] l) (d [1381] l)))) (s 65011447 l l)))))) (s 16252861 (e (s 33292033 (s 33548287 (s 38273023 (e (e l))
  (e l)) (s 38273023 (e l) (e l))) (s 33548287 (s 38273023 (s 67108351 (e l) (e l)) (s 67108351 (e l) (d
  [4987] l))) (s 38273023 (s 66572383 l (s 67108351 (d [1381] l) (d [1381] l))) (s 66572383 l l))))) (e (s
  33292033 (s 33548287 (s 38273023 (s 65011447 l l) (s 65011447 l l)) (s 38273023 (s 65011447 l l) (s 65011447
  l l))) (s 33548287 (s 38273023 (s 65011447 l l) (s 65011447 l l)) (s 38273023 (s 65011447 l l) (s 65011447 l
  l))))))) (b 15070333 [541] (e (s 32505727 (s 33292033 l (s 33548287 (s 38273023 (s 67108351 l l) (s 67108351
  l l)) (s 38273023 (s 66572383 l l) (s 66572383 l l)))) (s 33292033 l (s 33548287 (s 38273023 (s 67108351 l
  l) (s 67108351 l l)) (s 38273023 (s 66572383 l l) (s 66572383 l l)))))) (e (s 32505727 l l)))) (s 8126431 (b
  12058531 [541,2689] (s 16252861 (e (s 33548287 (s 38273023 (e l) (e l)) (s 38273023 (s 66572383 l l) (s
  66572383 l l)))) (e (s 33548287 (s 38273023 (s 65011447 l l) (s 65011447 l l)) (s 38273023 (s 65011447 l l)
  (s 65011447 l l))))) (s 16252861 (e (s 33292033 (s 33548287 (s 34379203 l (s 38273023 (e l) (e l))) (s
  34379203 l (s 38273023 l l))) (s 33548287 (s 34379203 l (s 38273023 (b 67108351 [6451] l l) (b 67108351
  [6451] l l))) (s 34379203 l (s 38273023 (b 66572383 [6451] l l) (b 66572383 [6451] l l)))))) (e (s 33292033
  l (s 33548287 (s 34379203 l (s 38273023 l l)) (s 34379203 l (s 38273023 l l))))))) (b 12058531 [541,2689] (e
  (s 32505727 l l)) (e (s 32505727 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_52 : chk tree_52 (Frame.mk [253951,131071,16381,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [2620927,524287,507901,470947,429823,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [253951,131071,16381,5119,127,73,23] 224832778557843243114210756315920203776000 112596313150922890877831590399011019525647 0 2620927) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_53 : T :=
  (s 362203 (s 524287 u (e (e (s 2620927 (b 4194271 [659] (e (d [541] l)) (e l)) (b 4194271 [659] (e l) (e
  l)))))) (s 429823 (s 524287 (d [683] (s 1048573 u (d [701] (s 2620927 u (s 3438583 u (b 4194271 [1567] u (s
  5200903 (s 8126401 u (s 16249951 u (s 16777183 u (s 32505793 u (s 33548287 u (d [4027] (s 67108351 (d [1381]
  (s 260046847 (e (s 536866807 (e (d [7247] (s 2147483647 (e (d [9241] l)) (e l)))) (e (d [7247] (s 2147483647
  (e l) (e l)))))) (e (s 536866807 (e (s 1289823943 (b 2147483647 [7247] l l) (b 2147483647 [4943,7247] l l)))
  (e (s 1289823943 (b 2147483647 [7247] l l) (b 2147483647 [4943,7247] l l))))))) (d [1381] (s 260046847 (e (e
  l)) (e (e l))))))))))) (s 8126401 (e (s 16252801 (s 16777183 u (s 33548287 (e (e (e (d [587,619] (e (d
  [1483] (s 2147483647 (s 4261412863 (d [9241] (d [57773] (e l))) (b 6987202687 [9241] (d [57773] l) (d
  [3079,57773] l))) (s 4261412863 (e (d [57773] l)) (s 6987202687 l (d [3079,57773] l)))))))))) (s 66572383 (e
  (e (d [587] (e l)))) (e (d [1381] (d [587,619] l)))))) (s 16777183 (s 33548287 (e (e (e (d [619] (e (b
  2064105853 [1483] (s 2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (b 4261412863 [3931,7823] (d [9241] l)
  (b 6987202687 [9241] l l)) (b 4261412863 [3931,7823] l l)))))))) (s 66572383 (e (e (e (e l)))) (e (d [1381]
  (d [619] l))))) (s 33548287 (e (e (e l))) (s 66572383 (e l) (e l)))))) (s 16249951 (s 16777183 (s 33292033
  (e (e (e l))) (e (s 67108351 (e (e l)) (e l)))) (s 33292033 (e (e l)) (e (s 67108351 (e l) (e l))))) (s
  16777183 (s 20312191 (s 33292033 (s 33548287 (e (e (e l))) (e (e l))) (s 33548287 (e (s 67108351 (e (e l))
  (e (e l)))) (s 66572383 (s 67108351 (e l) (e l)) (s 67108351 (d [1381] l) (d [1381] l))))) (s 32251903 (s
  33548287 (e (s 67108351 (e (d [5261] l)) (e l))) (e (s 67108351 (d [1381] l) (d [1381] l)))) (s 33292033 (s
  33548287 (e (e l)) (d [4027] (e l))) (s 33548287 (e (s 67108351 (e l) (e l))) (b 66572383 [4027] (s 67108351
  (e l) (e l)) (s 67108351 (d [1381] l) (d [1381] l))))))) (s 20312191 (s 33292033 (s 33548287 (e (e l)) (e (e
  l))) (s 33548287 (e (s 67108351 (e l) (e l))) (s 66572383 l (s 67108351 (d [1381] l) (d [1381] l))))) (s
  32251903 (s 33548287 (e (s 67108351 (e l) (e l))) (e l)) (s 32505793 (s 33292033 (s 33548287 (e (e l)) (e
  l)) (s 33548287 (e (s 67108351 (e l) (e l))) (s 66572383 l l))) (s 33292033 (s 33548287 (e (e l)) (d [4027]
  l)) (s 33548287 (e (s 67108351 (e l) (e l))) (b 66572383 [4027] l l)))))))))))))))) (d [683] (d [701] (s
  2620927 (s 3438583 (b 4194271 [1567] (e (s 16249951 l l)) (s 8126401 l (s 16249951 l l))) (b 4194271 [1567]
  (e l) (s 8126401 l l))) (s 3438583 (b 4194271 [1567] (s 5200903 (e l) (e l)) (s 5200903 l (s 8126401 l l)))
  (b 4194271 [1567] (s 5200903 l (e l)) (s 5200903 l (s 8126401 l l)))))))) (s 470947 (s 524287 (s 574801 u (b
  1048573 [683] u (d [523] (b 4194271 [1567] (e (b 16249951 [541] (s 16777183 (s 33554167 (s 38273023 (e (e (e
  (e (s 1073733343 (s 1913928607 (s 2147483647 (e (b 8319974911 [9241] l l)) (e (s 8319974911 l l))) (s
  2147483647 (b 4261412863 [3931] (b 8319974911 [9241] l l) (b 8319974911 [9241] l l)) (b 4261412863 [3931] (s
  8319974911 l l) (s 8319974911 l l)))) (s 1913928607 (s 2147483647 (e (b 8319974911 [9241] l l)) (e l)) (s
  2147483647 (b 4261412863 [3931] (b 8319974911 [9241] l l) (b 8319974911 [9241] l l)) (b 4261412863 [3931] l
  l)))))))) (e (e (s 275033047 (e l) (s 303792127 (e l) (e l)))))) (s 38273023 (e (e (e (e l)))) (e (e (s
  275033047 l l))))) (s 33554167 (s 38273023 (e (e (e l))) (e (e l))) (s 38273023 (e (e l)) (e (e l))))) (s
  16777183 (s 29198713 (s 33548287 (s 33554167 (s 38273023 (e (e (e (e (b 1073733343 [1483] (e (s 2147483647 u
  (s 3737435263 u (b 4261412863 [3931] u (d [1699,3079] (e (e (d [33773] (s 118663569631 l (d [210437]
  l)))))))))) (e (s 2147483647 (s 3737435263 (b 4261412863 [3931] (d [9241] (e (e (d [33773] (e (e (d [677]
  l))))))) (b 8522758417 [3079,9241] (e (e (d [33773] (e l)))) (e (e (d [33773,74887] l))))) (b 4261412863
  [3931] (d [9241] (e (e (d [33773] l)))) (b 8522758417 [1699,3079,9241] (e (e l)) (e (e l))))) (s 3737435263
  (b 4261412863 [3931] (e (e (e l))) (b 8522758417 [3079] (e l) (e l))) (b 4261412863 [3931] (e (e l)) (b
  8522758417 [1699,3079] (e l) (e l))))))))))) (e (e (s 303792127 (e l) (e l))))) (s 38273023 (e (e (e (e
  l)))) (e (e (s 303792127 l l))))) (s 33554167 (s 38273023 (s 66572383 (e (e (e (e l)))) (e (d [1381] (e
  l)))) (s 66572383 (e (e l)) (e (b 153064063 [1381] (e l) (s 303792127 l l))))) (s 38273023 (s 66572383 (e (e
  l)) (e (d [1381] l))) (s 66572383 (e (e l)) (e (b 153064063 [1381] l l)))))) (s 32251903 (s 33548287 (s
  33554167 (s 38273023 (e (e (d [5261] (e (b 1073733343 [1483] (e (s 2147483647 (e (d [9241] l)) (e l))) (e (s
  2147483647 (e l) (e l)))))))) (e (e (b 275033047 [5261] (e l) (e l))))) (s 38273023 (e (e (d [5261] (e l))))
  (e (e (b 275033047 [5261] l l))))) (s 33554167 (s 38273023 (e (d [1381] (d [5261] (e l)))) (e (b 153064063
  [1381] (d [5261] l) (b 275033047 [5261] l l)))) (s 38273023 (e (d [1381] (d [5261] l))) (e (b 153064063
  [1381] l l))))) (s 33548287 (s 33554167 (s 38273023 (e (e (s 260046847 (e l) (e l)))) (e (e (s 260046847 l
  l)))) (s 38273023 (e (e (s 260046847 l l))) (e (e (s 260046847 l l))))) (s 33554167 (s 38273023 (b 66572383
  [4027] (e (s 260046847 l l)) (e (b 260046847 [1381] l l))) (b 66572383 [4027] (e (s 260046847 l l)) (e (b
  153064063 [1381] l (s 260046847 l l))))) (s 38273023 (b 66572383 [4027] (e (s 260046847 l l)) (e (b
  260046847 [1381] l l))) (b 66572383 [4027] (e l) (e l))))))) (s 29198713 (s 33548287 (s 33554167 (s 38273023
  (e (e (e l))) (e (e l))) (s 38273023 (e (e l)) (e (e l)))) (s 33554167 (s 38273023 (s 66572383 (e (e l)) (e
  (d [1381] l))) (s 66572383 (e l) (e l))) (s 38273023 (s 66572383 (e l) (e l)) (s 66572383 (e l) (e l))))) (s
  32251903 (s 33548287 (s 33554167 (s 38273023 (e (e (d [5261] l))) (e (e l))) (s 38273023 (e (e l)) (e (e
  l)))) (s 33554167 (s 38273023 (e (d [1381] l)) (e (b 153064063 [1381] l l))) (s 38273023 (e (d [1381] l)) (e
  (b 153064063 [1381] l l))))) (s 32505793 (s 33548287 (s 33554167 (s 38273023 (e (e (e l))) (e (e l))) (s
  38273023 (e (e l)) (e (e l)))) (s 33554167 (s 38273023 (s 66572383 (e l) (e l)) (s 66572383 (e l) (e l))) (s
  38273023 (s 66572383 (e l) (e l)) (s 66572383 (e l) (e l))))) (s 33548287 (s 33554167 (s 38273023 (e (e l))
  (e (e l))) (s 38273023 (e (e l)) (e (e l)))) (s 33554167 (s 38273023 (b 66572383 [4027] (e l) (e l)) (b
  66572383 [4027] (e l) (e l))) (s 38273023 (b 66572383 [4027] (e l) (e l)) (b 66572383 [4027] (e l) (e
  l))))))))))) (s 8126401 (d [541] (s 16252801 (s 16777183 (s 33548287 (s 38273023 (e (e l)) (e (e l))) (s
  38273023 (s 66572383 l (e l)) (s 66572383 l (e l)))) (s 33548287 (s 38273023 (e l) (e l)) (s 38273023 (s
  66572383 l l) (s 66572383 l l)))) (s 16777183 (s 33548287 (s 38273023 (e l) (e l)) (s 38273023 (s 66572383 l
  l) (s 66572383 l l))) (s 33548287 (s 38273023 (e l) (e l)) (s 38273023 (s 66572383 l l) (s 66572383 l
  l)))))) (b 16249951 [541] (s 16777183 (s 33292033 (s 38273023 l l) (s 38273023 (s 67108351 l l) (s 67108351
  l l))) (s 33292033 l (s 38273023 l l))) (s 16777183 (s 29198713 (s 33292033 l (s 33548287 (s 38273023 l l)
  (s 38273023 l l))) (s 32251903 (s 33548287 (s 38273023 l l) (s 38273023 l l)) (s 33292033 (s 33548287 (s
  38273023 l l) (s 38273023 l l)) (s 33548287 (s 38273023 (s 67108351 l l) (s 67108351 l l)) (s 38273023 (b
  66572383 [4027] l l) (b 66572383 [4027] l l)))))) (s 29198713 l (s 32251903 l (s 32505793 l (s 33292033 l (s
  33548287 (s 38273023 l l) (s 38273023 l l))))))))))))) (s 574801 (e (s 1149601 u (e (s 4194271 (e (e (s
  33548287 l l))) (e (e l)))))) (d [683] (d [523] (b 4194271 [1567] (e l) (s 8126401 l l)))))) (s 524287 (s
  574801 (s 1048573 u (s 1149601 u (e (s 2620927 (s 4194271 (e (e (s 16777183 (s 33548287 (s 33554167 (e (e (e
  l))) (e (e l))) (s 33554167 (e (d [1381] l)) (e (d [1381] l)))) (s 33548287 (s 33554167 (e (e l)) (e (e l)))
  (s 33554167 (e (d [1381] l)) (e l)))))) (e (s 12058531 (s 16777183 (s 33548287 (e l) (e l)) (s 33548287 l
  l)) (s 16777183 (s 33548287 l l) (s 33548287 l l))))) (s 4194271 (s 7535167 (e (s 15070333 (s 16777183 (s
  33548287 l l) (s 33548287 l l)) (s 16777183 (s 33548287 l l) (s 33548287 l l)))) (e (s 16777183 (s 33548287
  l l) (s 33548287 l l)))) (s 7535167 (e l) (s 12058531 (s 16777183 l l) (s 16777183 l l)))))))) (s 730111 (s
  1048573 (d [523] (s 2620927 u (s 4194271 u (s 5200903 (d [541] (e (s 23363551 u (s 33548287 u (s 38273023 (s
  67108351 u (d [1381] (e (s 373816831 u (e (d [8941] (b 2147477503 [7247] (s 2147483647 u (s 4294148101 u (e
  (e (e (e l)))))) (s 2147483647 (s 4294148101 u (d [9241] (e (e (e l))))) (s 4294148101 (e (e (e l))) (e (e
  (e l)))))))))))) (s 67108351 (d [1381] (s 153064063 (e (s 373816831 (s 536866807 (e (s 1224512503 (s
  2147477503 u (s 2147483647 u (d [3271] (e (e (e (e (e (e (e (e l))))))))))) (s 2147477503 (s 2147483647 u (d
  [3271] (e (e (s 19592200063 (e l) (e l)))))) (s 2147483647 (d [3271] (d [9241] (e (s 19592200063 (e l) (e
  l))))) (d [3271] (e (e l))))))) (e (s 1224512503 (s 2147477503 (s 2147483647 (d [3271] (d [761,9241] (e l)))
  (d [3271] (d [761] l))) (s 2147483647 (d [3271] (d [761,9241] l)) (d [3271] (d [761] l)))) (s 2147477503 (s
  2147483647 (d [3271] (d [761,9241] l)) (d [3271] (d [761] l))) (s 2147483647 (d [3271] (d [761,9241] l)) (d
  [3271] l)))))) (s 536866807 (e (s 1224512503 (s 2147477503 (s 2147483647 (e (d [9241] l)) (e (e l))) (s
  2147483647 (e (d [9241] l)) (e l))) (s 2147477503 (s 2147483647 (e (d [9241] l)) (e l)) (s 2147483647 (e l)
  (e l))))) (e (s 1224512503 (s 2147477503 (s 2147483647 (e l) l) (s 2147483647 (e l) l)) (s 2147477503 (s
  2147483647 (e l) l) (s 2147483647 (e l) l))))))) (e (s 373816831 (s 536866807 (s 612366631 (e (b 2147483647
  [7247] l l)) (e (b 2147477503 [7247] (s 2147483647 l l) (s 2147483647 l l)))) (s 612366631 (e (b 2147483647
  [7247] l l)) (e (b 2147477503 [7247] l l)))) (s 426384823 (s 536866807 (e (d [7247] l)) (e (d [7247] l))) (s
  536866807 (s 612366631 (e (b 2147483647 [7247] l l)) (e (b 2147477503 [7247] l l))) (s 612366631 (e l) (e
  l)))))))) (d [1381,4987] (s 153064063 (e (s 373816831 (e l) (e l))) (e (s 373816831 (s 612366631 l l) (s
  426384823 l (s 612366631 l l)))))))))))) (d [541] (d [2689] (s 23363551 (s 33292033 (s 33548287 (s 38273023
  (e (e l)) (e (e l))) (s 38273023 (e (d [1381] l)) (e (b 153064063 [1381] l l)))) (s 33548287 (s 38273023 (s
  67108351 (e (e l)) (e l)) (s 67108351 (e l) (d [4987] l))) (s 38273023 (s 66572383 (s 67108351 (e l) (e l))
  (s 67108351 (d [1381] l) (d [1381] l))) (s 66572383 (s 67108351 (e l) (d [4987] l)) (s 67108351 (d [1381] l)
  (d [1381,4987] l)))))) (s 33292033 (s 33548287 (s 38273023 (e (e l)) (e l)) (s 38273023 (e l) (e l))) (s
  33548287 (s 38273023 (s 67108351 (e l) (e l)) (s 67108351 (e l) (d [4987] l))) (s 38273023 (s 66572383 l (s
  67108351 (d [1381] l) (d [1381] l))) (s 66572383 l l))))))))))) (d [523] (s 2620927 (s 4194271 (e (d [541]
  (s 16777183 (s 23363551 (s 33548287 l l) (s 33548287 l l)) (s 23363551 (s 33548287 l l) (s 33548287 l l)))))
  (e (d [541] (s 16777183 (s 23363551 l l) (s 23363551 l l))))) (s 4194271 (s 5200903 (d [541] (s 16777183 l
  l)) (d [541] (b 16777183 [2689] l l))) (s 5200903 (d [541] (s 16777183 l l)) (d [541] (b 16777183 [2689] l
  l))))))) (b 1048573 [569,683] (d [523,701] (s 2620927 (s 2991103 (b 4194271 [1567] (e (b 16249951 [541] (s
  23928823 l l) (s 23928823 l l))) (s 8126401 (d [541] l) (b 16249951 [541] l l))) (b 4194271 [1567] (s
  5795263 (d [541] (e l)) (d [541] (s 16249951 l (s 32251903 l l)))) (s 5795263 (d [541] (e l)) (s 8126401 (d
  [541] l) (b 12058531 [541] l (s 16249951 l l)))))) (s 2991103 (b 4194271 [1567] (e (b 16249951 [541,2689] l
  l)) (s 8126401 (d [541,2689] l) (b 16249951 [541,2689] l l))) (b 4194271 [1567] (s 5200903 (d [541] (s
  16249951 l l)) (s 5795263 (d [541] l) (s 7535167 (d [541] l) (d [541,2689] l)))) (s 5200903 (s 8126401 (d
  [541] l) (b 12058531 [541] l l)) (s 5795263 (d [541] l) (s 7535167 (s 8126401 l (b 15070333 [541] l l)) (s
  8126401 (d [541,2689] l) (b 12058531 [541,2689] l l))))))))) (d [523,701] (s 2620927 (s 2991103 (b 4194271
  [1567] (e (b 16249951 [541] l l)) (s 8126401 l l)) (b 4194271 [1567] (s 5795263 (d [541] l) (d [541] l)) (s
  5795263 l (s 8126401 l l)))) (s 2991103 (b 4194271 [1567] (e l) (s 8126401 l l)) (b 4194271 [1567] (s
  5200903 (d [541] l) (s 5795263 l (s 7535167 l l))) (s 5200903 (s 8126401 l l) (s 5795263 l (s 7535167 l
  l)))))))))) (s 574801 (e (s 1149601 (e (s 2620927 (s 4194271 (e l) (e l)) (s 4194271 (s 7535167 l l) (s
  7535167 l l)))) (e (s 2620927 (s 4194271 l l) (s 4194271 l l))))) (s 730111 (d [523] (s 2620927 (s 4194271
  (e l) (e l)) (s 4194271 l l))) (d [523,569,683,701] (s 2620927 (s 2991103 l (b 4194271 [1567] l l)) (s
  2991103 l (b 4194271 [1567] l l))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_53 : chk tree_53 (Frame.mk [131071,16381,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [253951,149503,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [131071,16381,5119,127,73,31,23] 885335727058039484289199361753088000 443378105031769478670419058790912497 0 253951) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_54 : T :=
  (s 149503 (s 253951 (s 470947 u (s 507901 u (s 524287 u (e (d [587] (s 2620927 (s 2991103 (e (s 8126431 (e
  (s 16252861 (s 23928823 l l) (s 23928823 l l))) (e l))) (e (s 8126431 (e l) (e l)))) (s 2991103 (e (s
  8126431 (e l) (e l))) (s 5200903 (s 8126431 l l) (s 7535167 l (s 8126431 (e l) (e l))))))))))) (s 362203 (s
  524287 (e (s 1048573 u (e (s 2620927 (d [659] (e (s 16777183 (s 33548287 (e l) (e l)) (s 33548287 l l)))) (d
  [659] (e (s 16777183 l l))))))) (e (e (s 2620927 (d [659] l) (d [659] l))))) (s 470947 (s 524287 (d [683] (s
  1048573 (e (d [1567] (e (s 16249951 (e l) (s 29198713 l (s 32251903 l l)))))) (e (d [1567] (e (s 16249951 l
  l)))))) (d [683] (e (d [1567] l)))) (s 524287 (s 730111 (s 1048573 (e (s 2620927 (e (e (e l))) (s 5200903 (e
  l) (e l)))) (e (s 2620927 (e (e l)) (s 5200903 l (e l))))) (b 1048573 [683] (d [701] (s 2620927 (s 2991103
  (d [1567] (e l)) (b 5795263 [1567] l (e l))) (s 2991103 (d [1567] l) (b 5200903 [1567] l (s 5795263 l l)))))
  (d [701] (s 2620927 (s 2991103 (d [1567] l) (b 5795263 [1567] l l)) (s 2991103 (d [1567] l) (b 5200903
  [1567] l l)))))) (s 730111 (e (s 2620927 l l)) (d [683,701] (s 2620927 l l))))))) (s 253951 (s 429823 (s
  507901 (s 524287 (e (s 1048573 (e (s 2620927 (s 3438583 (e (e (e (s 33548287 (e l) (s 66572383 l l))))) (e
  (e (e l)))) (s 3438583 (s 5200903 (e (e l)) (e (e l))) (s 5200903 (e (e l)) (e (e l)))))) (e (s 2620927 (s
  3438583 (e (e l)) (e (e l))) (s 3438583 (s 5200903 (e l) (e l)) (s 5200903 l (e l))))))) (e (e (s 2620927 l
  l)))) (s 524287 (e (s 1048573 (d [587] (s 2620927 (s 3438583 (e l) (e l)) (s 3438583 (s 5200903 l l) (s
  5200903 l l)))) (d [587] (s 2620927 (s 3438583 l l) (s 3438583 l l))))) (e (d [587] l)))) (s 470947 (s
  507901 (s 524287 (e (s 1048573 (d [523] (e (e (d [541] l)))) (d [523] (e (e l))))) (e (d [523] (e l)))) (s
  524287 (e (s 1048573 (d [523,587] (e l)) (d [523,587] (e l)))) (e (d [523,587] l)))) (s 507901 (s 524287 (d
  [569] (s 1048573 (d [523] (s 2620927 (s 2991103 (e l) (e l)) (s 2991103 (e l) (s 5200903 l l)))) (d [523] (s
  2620927 (s 2991103 l (e l)) (s 2991103 l (s 5200903 l l)))))) (d [569] (d [523] l))) (s 524287 (d [569] (s
  1048573 (d [523,587] (s 2620927 (s 2991103 l l) (s 2991103 l l))) (d [523,587] (s 2620927 l l)))) (d [569]
  (d [523,587] l)))))) (s 362203 (s 524287 (e (s 1048573 (e l) (e l))) (e l)) (s 429823 (s 524287 (d [683] (s
  1048573 (d [701] l) (d [701] l))) (d [683] l)) (s 470947 (s 524287 (s 574801 (s 1048573 (s 1149601 (e l) (e
  l)) (s 1149601 (e l) (e l))) (b 1048573 [683] (d [523] l) (d [523] l))) (s 574801 l (d [683] l))) (s 524287
  (s 574801 (s 1048573 (s 1149601 (e l) (e l)) (s 1149601 (e l) (e l))) (s 730111 (s 1048573 (d [523] l) (d
  [523] l)) (b 1048573 [569,683] (d [523,701] l) (d [523,701] l)))) (s 574801 (e l) (s 730111 (d [523] l) (d
  [523,569,683,701] l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_54 : chk tree_54 (Frame.mk [16381,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [131071,94207,74167,63487,45631,26863,18541,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [16381,5119,127,73,31,23] 6754575554336849092782587904000 3382732298004665247617085845007 0 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_55 : T :=
  (s 94207 u (s 131071 u (s 262111 u (s 470947 (s 524287 u (s 1048447 (d [1051] (s 2096893 u (s 2373247 u (e
  (e (s 9492991 (e (e l)) (e (e l)))))))) (d [1051] (s 2373247 (e (s 4746493 (e (d [1531] l)) (e l))) (e (e
  l)))))) (s 524287 (s 1048447 (s 1048573 u (b 2096893 [1051] (s 2373247 u (s 2620927 u (e (s 7535167 u (s
  9492991 u (s 16777183 (d [1021] (e (d [5323] (s 151887871 (e (s 303775741 (e l) (e l))) (d [6277] l))))) (d
  [1021] (e (d [5323] l))))))))) (s 2373247 (s 2620927 u (s 4746493 u (s 7535167 (e (s 15070333 u (s 16777183
  u (e (e (e (e (e l)))))))) (e (s 16777183 (e (e (e l))) (e (e (e l)))))))) (s 2620927 (e (s 9492991 (s
  16777183 (e (e (e (e (e l))))) (e (e (e l)))) (s 16777183 (d [1021] (e (d [5323] l))) (d [1021] (e l))))) (e
  (s 7535167 (s 9492991 (s 15070333 (s 16777183 (e (e l)) (e (e l))) (s 16777183 (e (e l)) (e l))) (s 15070333
  (s 16777183 (e l) (e l)) (s 16777183 (e l) (e l)))) (s 9492991 (s 16777183 (e l) (e l)) (s 16777183 (d
  [1021] l) (d [1021] l))))))))) (s 1048573 (d [1051] (s 2373247 (s 2620927 u (s 4746493 u (s 7535167 (e (s
  15070333 u (d [1531] (e (e (e (e l))))))) (d [769] (d [1531] (e (e l))))))) (s 2620927 (e (s 9492991 (d
  [769,1531] (e (e (e l)))) (d [769,1531] (d [1021] (e l))))) (e (s 7535167 (s 9492991 (s 15070333 (d [1531]
  (e l)) (d [1531] l)) (s 15070333 (d [1531] l) (d [1531] l))) (s 9492991 (d [769,1531] (e l)) (d [769,1531]
  (d [1021] l)))))))) (d [1051] (s 2373247 (s 2620927 (s 4746493 (e (b 16777183 [769,1531] (e l) (e l))) (e (b
  16777183 [769,1531] l l))) (s 4746493 (s 7535167 (e l) (d [769] l)) (s 7535167 (e l) (d [769] l)))) (s
  2620927 (e (s 9492991 (b 16777183 [769,1531] l l) (b 16777183 [769,1531] l l))) (e (s 7535167 l (s 9492991 l
  l)))))))) (s 1048447 (d [1051] (s 2096893 (s 2373247 (s 2620927 (s 4746493 (e (e l)) (e l)) (s 4746493 (s
  7535167 l l) (s 7535167 l l))) (s 2620927 (e (s 9492991 l l)) (e l))) (s 2373247 (s 2620927 (s 4746493 (e l)
  (e l)) (s 4746493 (s 7535167 l l) (s 7535167 l l))) (s 2620927 (e l) (e l))))) (d [1051] (s 2373247 (s
  2620927 (s 4746493 l l) (s 4746493 l l)) (s 2620927 (e l) (e l))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_55 : chk tree_55 (Frame.mk [63487,18541,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [63487,18541,8191,5119,23] 485377192368543992309013295398912000 243077733990894981205769720430191649 0 63487) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_56 : T :=
  (s 131071 (s 253951 u (s 262111 u (e (s 524287 u (s 1048447 u (d [701,997] (s 2373247 (s 2620927 (b 4194271
  [641,1567] u (s 4746493 u (b 8126401 [1321,1553] (e (s 16252801 u (d [1531] (e (e (e (e (e l)))))))) (e (d
  [1531] (e (s 67108351 (e l) (e l)))))))) (b 4194271 [641,1567] (s 4746493 (d [1321,1553] (d [1531] (s
  20312191 (s 33554167 u (e (e (e (e l))))) (s 33554167 (e (e (s 260046847 (e l) (e l)))) (e (e (s 260046847 l
  l))))))) (d [1321,1553] (d [1531] (s 20312191 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))))) (s
  4746493 (b 8126401 [1321,1553] (e (s 16252801 (d [1531] (e (e l))) (d [1531] (e l)))) (e (b 20312191 [1531]
  (e l) (e l)))) (b 8126401 [1321,1553] (e (s 16252801 (d [1531] l) (d [1531] l))) (e (b 20312191 [1531] l (e
  l))))))) (s 2620927 (b 4194271 [641,1567] (d [1321,1553] (s 9492991 (d [1531] (s 33554167 (e l) (e l))) (d
  [1531] (s 33554167 (e l) (e l))))) (b 8126401 [1321,1553] (s 9492991 (s 16252801 (d [1531] (e l)) (d [1531]
  l)) (s 16252801 (d [1531] l) (d [1531] l))) (s 9492991 (d [1531] (e l)) (d [1531] (e l))))) (b 4194271
  [641,1567] (d [1321,1553] (s 9492991 (d [1531] (s 20312191 l l)) (d [1531] l))) (b 8126401 [1321,1553] (s
  9492991 (s 16252801 l l) (s 16252801 l l)) (s 9492991 (d [1531] l) (d [1531] l)))))))))))) (s 253951 (s
  262111 (s 507901 u (s 524221 u (s 524287 u (e (d [587] (s 2373247 (s 2620927 (b 4746493 [641] u (s 8126431 u
  (e (e (s 32505727 u (d [761] (e (d [577] (e (d [5197] l)))))))))) (b 4746493 [641] (s 8126431 (e (s 16252861
  (e (d [761] (e (e (e (b 607551103 [5197] (e (b 2147483647 [19753] (e l) (e l))) (e (b 2147483647 [19753] l
  l)))))))) (e (d [761] (s 65011447 (e (e l)) (e (e l))))))) (e (e (s 32505727 (d [761] l) (d [761] l))))) (s
  8126431 (e (s 16252861 (e (d [761] l)) (e (d [761] l)))) (e (e l))))) (s 2620927 (d [641] (s 8126431 (s
  9492991 (s 16252861 (e (d [761] (e l))) (e (d [761] l))) (s 16252861 (e (d [761] l)) (e l))) (s 9492991 (e
  (s 32505727 l l)) (e (s 32505727 l l))))) (d [641] (s 8126431 (s 9492991 (s 16252861 (e l) (e l)) (s
  16252861 l l)) (s 9492991 (e l) (e l))))))))))) (s 507901 (s 524287 (s 1048447 u (s 1048573 u (e (s 2373247
  (s 2620927 u (b 4746493 [641] (e (b 16777183 [1531] (e (e (e (e l)))) (e (e (e l))))) (e (b 16777183 [1531]
  (e (e l)) (e (e l)))))) (s 2620927 (d [641] (s 9492991 (b 16777183 [1531] (e (e l)) (e (e l))) (b 16777183
  [1531] (e (e l)) (e l)))) (d [641] (s 9492991 (b 16777183 [1531] (e l) (e l)) (b 16777183 [1531] l l))))))))
  (s 1048447 (e (s 2096893 (s 2373247 (s 2620927 (b 4746493 [641] (e (e (e (e l)))) (e (e (e l)))) (b 4746493
  [641] (e (e l)) (e (e l)))) (s 2620927 (d [641] (s 9492991 (e l) (e l))) (d [641] (s 9492991 l l)))) (s
  2373247 (s 2620927 (b 4746493 [641] (e (e l)) (e (e l))) (b 4746493 [641] (e l) (e l))) (s 2620927 (d [641]
  (s 9492991 l l)) (d [641] (s 9492991 l l)))))) (e (s 2373247 (s 2620927 (b 4746493 [641] (e l) (e l)) (b
  4746493 [641] l l)) (s 2620927 (d [641] l) (d [641] l)))))) (s 524287 (s 1048447 (s 1048573 (b 2096893 [587]
  (s 2373247 u (s 2620927 u (d [641] (s 8126431 (s 9492991 (s 16252861 (e (e (e (e l)))) (e (e (s 65011447 (e
  l) (e l))))) (s 16252861 (e (e (e l))) (e (e l)))) (s 9492991 (e (s 32505727 (e l) (e l))) (e (s 32505727 (e
  l) (e l)))))))) (s 2373247 (s 2620927 (b 4746493 [641] u (s 8126431 u (e (e (s 32505727 u (e (e (d [577] (e
  (e l)))))))))) (b 4746493 [641] (s 8126431 (e (s 16252861 (e (e (e (e (e (s 607551103 (e (b 2147477503
  [19753] (s 2147483647 (e l) (e l)) (s 2147483647 (e l) (e l)))) (e (b 2147477503 [19753] (s 2147483647 (e l)
  l) (s 2147483647 (e l) l))))))))) (e (e (s 65011447 (e (e l)) (e (e l))))))) (e (e (s 32505727 (e (e l)) (e
  l))))) (s 8126431 (e (s 16252861 (e (e l)) (e (e l)))) (e (e l))))) (s 2620927 (d [641] (s 8126431 (s
  9492991 (s 16252861 (e (e (e l))) (e (e l))) (s 16252861 (e (e l)) (e (e l)))) (s 9492991 (e (s 32505727 (e
  l) (e l))) (e (s 32505727 l l))))) (d [641] (s 8126431 (s 9492991 (s 16252861 (e l) (e l)) (s 16252861 (e l)
  (e l))) (s 9492991 (e l) (e l))))))) (b 2096893 [587] (s 2373247 (s 2620927 (b 4746493 [641] (s 8126431 (e
  (s 16252861 (s 16777183 (e (e (e (e (e l))))) (e (e (e l)))) (s 16777183 (e (s 65011447 (e (e l)) (e l))) (e
  (s 65011447 (e l) (e l)))))) (e (s 16777183 (s 32505727 (e l) (e l)) (s 32505727 (e l) (e l))))) (s 8126431
  (e (s 16252861 (s 16777183 (e (e l)) (e (e l))) (s 16777183 (e (s 65011447 l l)) (e l)))) (e (s 16777183 (s
  32505727 l l) (s 32505727 l l))))) (b 4746493 [641] (s 8126431 (e (s 16252861 (s 16777183 (e l) (e l)) (s
  16777183 (e l) (e l)))) (e (s 16777183 (s 32505727 l l) (s 32505727 l l)))) (s 8126431 (e l) (e l)))) (s
  2620927 (d [641] (s 8126431 (s 9492991 (s 16252861 (s 16777183 (e l) (e l)) (s 16777183 (e l) (e l))) (s
  16252861 l l)) (s 9492991 (s 16777183 l l) (s 16777183 l l)))) (d [641] (s 8126431 (s 9492991 (s 16252861 l
  l) (s 16252861 l l)) (s 9492991 l l))))) (s 2373247 (s 2620927 (b 4746493 [641] (s 8126431 (e (s 16252861 (s
  16777183 (e l) (e l)) (s 16777183 (e l) (e l)))) (e l)) (s 8126431 (e l) (e l))) (b 4746493 [641] (s 8126431
  (e l) (e l)) (s 8126431 (e l) (e l)))) (s 2620927 (d [641] (s 8126431 (s 9492991 l l) (s 9492991 l l))) (d
  [641] (s 8126431 l l)))))) (s 1048573 (d [587] (s 2373247 (s 2620927 (b 4746493 [641] (s 8126431 (e (s
  16252861 (d [1531] l) (d [1531] l))) (e l)) (s 8126431 (e l) (e l))) (b 4746493 [641] (s 8126431 (e l) (e
  l)) (s 8126431 (e l) (e l)))) (s 2620927 (d [641] (s 8126431 (s 9492991 l l) (s 9492991 l l))) (d [641] (s
  8126431 l l))))) (d [587] (s 2373247 (s 2620927 (b 4746493 [641] (s 8126431 l l) (s 8126431 l l)) (b 4746493
  [641] (s 8126431 l l) (s 8126431 l l))) (s 2620927 (d [641] l) (d [641] l)))))) (s 1048447 (d [587] (s
  2096893 (s 2373247 (s 2620927 (b 4746493 [641] l l) (b 4746493 [641] l l)) (s 2620927 (d [641] l) (d [641]
  l))) (s 2373247 (s 2620927 (b 4746493 [641] l l) (b 4746493 [641] l l)) (s 2620927 (d [641] l) (d [641]
  l))))) (d [587] (s 2373247 l l)))))) (s 262111 (e (s 524221 (s 524287 (e (s 1048573 u (d [701,997] (s
  2373247 (s 2620927 (b 4746493 [641,1567] u (d [1553] (b 16777183 [1447] (e (e (e (s 260046847 l l)))) (s
  32505793 (e (e l)) (e (e l)))))) (b 4746493 [641,1567] (d [1553] (b 16777183 [1447] (s 20312191 (e (e l)) (e
  (e l))) (s 20312191 (e l) (s 32505793 l (e l))))) (d [1553] (b 16777183 [1447] (s 20312191 l (e l)) (s
  20312191 l (s 32505793 l l)))))) (s 2620927 (d [641,1567] (b 9492991 [1553] (b 16777183 [1447] (e l) (s
  32505793 l l)) (b 16777183 [1447] (e l) (s 32505793 l l)))) (d [641,1567] (b 9492991 [1553] (b 16777183
  [1447] l l) (b 16777183 [1447] l l)))))))) (e (d [701,997] (s 2373247 (s 2620927 (b 4746493 [641,1567] (d
  [1553] l) (d [1553] l)) (b 4746493 [641,1567] l l)) (s 2620927 (d [641,1567] l) (d [641,1567] l)))))) (s
  524287 (e (s 1048573 (d [701,997] (s 2373247 (s 2620927 (b 4746493 [641,1567] (d [1553] (e l)) (d [1553] (e
  l))) (b 4746493 [641,1567] (d [1553] l) (d [1553] l))) (s 2620927 (d [641,1567] (b 9492991 [1553] l l)) (d
  [641,1567] (b 9492991 [1553] l l))))) (d [701,997] (s 2373247 (s 2620927 (b 4746493 [641,1567] (d [1553] l)
  (d [1553] l)) (b 4746493 [641,1567] (d [1553] l) (d [1553] l))) (s 2620927 (d [641,1567] l) (d [641,1567]
  l)))))) (e (d [701,997] (s 2373247 l l)))))) (e (s 524287 (s 1048447 (s 1048573 (b 2096893 [701,997] (s
  2373247 (s 2620927 (b 4746493 [641,1567] l l) (b 4746493 [641,1567] l l)) (s 2620927 (d [641,1567] l) (d
  [641,1567] l))) (s 2373247 (s 2620927 l l) (s 2620927 l l))) (b 2096893 [701,997] (s 2373247 l l) (s 2373247
  l l))) (s 1048573 (d [701,997] (s 2373247 l l)) (d [701,997] l))) (s 1048447 (d [701,997] l) (d [701,997]
  l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_56 : chk tree_56 (Frame.mk [94207,18541,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [94207,18541,8191,5119,31] 720237124159774956329503599624192000 360697845008903295075400445013421089 0 94207) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_57 : T :=
  (s 470947 (s 507901 u (s 524221 u (s 524287 u (e (d [587] (s 2373247 (s 4194271 (s 4746493 (s 8126431 (e l)
  (e l)) (s 8126431 (e l) (e l))) (s 4746493 (s 8126431 (e l) (e l)) (s 8126431 l l))) (s 4194271 (s 8126431 l
  l) (s 8126431 l l)))))))) (s 507901 (s 524221 u (s 524287 u (e (e (s 2373247 (s 2620927 (s 4194271 (s
  4746493 (e (e (b 33554167 [761] l l))) (e (e l))) (s 4746493 (e (s 12058531 (e l) (e l))) (e (s 12058531 l
  l)))) (s 4194271 (s 4746493 (s 7535167 (e l) (e l)) (s 7535167 (e l) (e l))) (s 4746493 (s 7535167 (e l) (s
  12058531 l l)) (s 7535167 l (s 12058531 l l))))) (s 2620927 (s 4194271 (e (s 9492991 (e l) (e l))) (e l)) (s
  4194271 (s 7535167 l l) (s 7535167 l l)))))))) (s 524221 (s 524287 u (e (d [587] (s 2373247 (s 2620927 (s
  4194271 (s 4746493 (s 8126431 (e (s 16252861 (d [1447] l) (d [1447] l))) (e (d [1447] l))) (s 8126431 (e (s
  16252861 (d [1447] l) (d [1447] l))) (e l))) (s 4746493 (s 8126431 (s 12058531 (s 16252861 l l) (s 16252861
  l l)) (s 12058531 l (d [1447] l))) (s 8126431 (s 12058531 l l) (s 12058531 l l)))) (s 4194271 (s 4746493 (s
  7535167 (s 8126431 (s 15070333 l l) (s 15070333 l l)) (s 8126431 (e l) (e l))) (s 7535167 (s 8126431 (s
  15070333 l l) (s 15070333 l l)) (s 8126431 (e l) (e l)))) (s 4746493 (s 7535167 (s 8126431 l l) (s 8126431
  (s 12058531 l l) (s 12058531 l l))) (s 7535167 l (s 8126431 l l))))) (s 2620927 (s 4194271 (s 8126431 (s
  9492991 (s 16252861 l l) (s 16252861 l l)) (s 9492991 l l)) (s 8126431 l l)) (s 4194271 (s 7535167 l l) (s
  7535167 l l))))))) (s 524287 (e (s 1048573 (d [587] (s 2373247 (s 2620927 (s 4194271 u (s 4746493 u (s
  8126431 (s 12058531 u (s 16252861 u (e (d [761,6451] (s 65011447 (s 67108351 u (d [1013] (d [743] (d [5197]
  (e (b 2080366303 [2017,8941] (s 2147477503 (s 2147483647 (s 3086984191 l (d [3541,9241] l)) (s 3086984191 l
  l)) (s 2147483647 (s 3086984191 l l) (s 3086984191 l l))) (s 2147477503 (s 2147483647 (s 3086984191 l l) (s
  3086984191 l l)) (s 2147483647 (s 3086984191 l l) (s 3086984191 l l))))))))) (s 67108351 (d [1013] (b
  260045791 [743] (e (b 536866807 [5197] (e (d [2017] (s 2147477503 (s 2147483647 u (d [3541] (b 8321465311
  [3673] (e (s 16642930621 u (e (e (s 66571722487 (d [809] (d [28627] (d [1021,1511] l))) (d [809] (d [28627]
  (d [1021,1511] l)))))))) (e (s 23924212771 (e (e (d [28627] l))) (d [1259] (e l))))))) (s 2147483647 (d
  [3541] (b 8321465311 [3673,9241] (e (s 16642930621 u (e (e (s 66571722487 (d [809] (d [28627] (d [1021] (s
  549686607871 l l)))) (d [809] (d [28627] (d [1021] l)))))))) (e (s 23924212771 (e (e (d [28627] l))) (d
  [1259] (e (b 133143444991 [809] l l))))))) (d [3541] (b 8321465311 [3673] (e (s 16642930621 (e l) (e l))) (e
  (s 23924212771 l l)))))))) (e (d [2017] (s 2147477503 (s 2147483647 (d [3541] (b 8321465311
  [3673,9241,66089] (d [761] l) (d [761] l))) (d [3541] (b 8321465311 [3673,66089] l l))) (s 2147483647 (d
  [3541] (b 8321465311 [3673,9241,66089] l l)) (d [3541] (b 8321465311 [3673,66089] l l)))))))) (e (b
  536866807 [5197] (d [2063] (d [2017] (s 2147477503 (s 2147483647 (d [3541] (d [3673,9241] l)) (d [3541] l))
  (s 2147483647 (d [3541] l) (d [3541] l))))) (d [2063] (d [2017] (s 2147477503 (s 2147483647 (d [3541] l) (d
  [3541] l)) (s 2147483647 (d [3541] l) (d [3541] l))))))))) (d [1013] (b 260045791 [743] (e (d [5197] l)) (e
  (d [5197] l)))))))))) (s 12058531 (e (s 32505727 (d [761] (d [1789] (e (e l)))) (d [761] (d [1789] (d [577]
  l))))) (e (s 32505727 (d [761,6451] (s 67108351 (d [1013] (d [743] l)) (d [1013] l))) (d [761,6451] (s
  67108351 (d [577,1013,5521] l) (d [577,1013,5521] l))))))))) (s 4194271 (s 4746493 (s 7535167 u (s 8126431 u
  (e (e (s 32505727 (b 33554167 [761] (e (d [1013] (e (d [5197] (s 607551103 (s 1073733343 (b 1929003007
  [2017] l l) (b 1929003007 [2017] l l)) (s 1073733343 l l)))))) (e (d [1013] (e (d [5197] l))))) (b 33554167
  [761] (e (d [577,1013,5521] (e (d [5197] l)))) (e (d [577,1013,5521] (e l))))))))) (s 7535167 (s 8126431 (s
  15070333 u (s 16252861 u (e (b 33554167 [761] (s 65011447 u (e (e (s 260045791 u (e (d [5197] (b 1073733343
  [2063] (e (s 2147477503 (s 2147483647 u (e (e (e (e l))))) (s 2147483647 (e (d [9241] (e (e l)))) (e (e (e
  l)))))) (e (s 2147477503 (s 2147483647 (e (d [9241] (e l))) (e (e (e l)))) (s 2147483647 (e (d [9241] (e
  l))) (e (e l)))))))))))) (s 65011447 (e (e (e (d [5197] l)))) (e (e (s 260045791 (e l) (e l))))))))) (s
  15070333 (e (s 32505727 (b 33554167 [761] (e (e (e (d [5197] l)))) (e (e (e l)))) (b 33554167 [761] (e (d
  [577] (e l))) (e (d [577] (e l)))))) (e (s 32505727 (b 33554167 [761] (e (e l)) (e (e l))) (b 33554167 [761]
  (e (d [577] l)) (e (d [577] l))))))) (s 8126431 (e (s 16252861 (e (b 33554167 [761] (e (d [1013] (d [743]
  l))) (e (d [1013] (d [743] l))))) (e (b 33554167 [761] (s 65011447 (d [1013] l) (d [1013] l)) (s 65011447 (d
  [1013] l) (d [1013] l)))))) (e (e (s 32505727 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] (e l) (e
  l)))))))) (s 4746493 (s 7535167 (s 8126431 (s 15070333 u (s 16252861 u (e (d [761] (s 65011447 (s 67108351
  (e (e (d [5197] l))) (e (e (d [5197] l)))) (s 67108351 (e (s 260045791 (e l) (e l))) (e (s 260045791 l
  l)))))))) (s 15070333 (e (s 32505727 (d [761] (s 67108351 (e (e l)) (e (e l)))) (d [761] (s 67108351 (d
  [577] l) (d [577] l))))) (e (s 32505727 (d [761] (s 67108351 (e l) (e l))) (d [761] (s 67108351 l l)))))) (s
  8126431 (s 12058531 (s 16252861 (e (d [761] (d [1789] (e (e l))))) (e (d [761] (s 65011447 (d [1789] (e l))
  (d [1789] l))))) (s 16252861 (e (d [761,6451] (s 67108351 (d [1013] l) (d [1013] l)))) (e (d [761,6451] (s
  65011447 (s 67108351 (d [1013] l) (d [1013] l)) (s 67108351 (d [1013] l) (d [1013] l))))))) (s 12058531 (e
  (s 32505727 (d [761] l) (d [761] l))) (e (s 32505727 (d [761,6451] l) (d [761,6451] l)))))) (s 7535167 (s
  8126431 (s 15070333 (s 16252861 (e (d [761] (s 67108351 (e l) (e l)))) (e (d [761] l))) (s 16252861 (e (d
  [761] l)) (e (d [761] l)))) (s 15070333 (e (s 32505727 (d [761] l) (d [761] l))) (e (s 32505727 l l)))) (s
  8126431 (s 12058531 (s 16252861 (e (d [761] l)) (e (d [761] l))) (s 16252861 (e (d [761,6451] l)) (e (d
  [761,6451] l)))) (s 12058531 (e (s 32505727 l l)) (e (s 32505727 l l)))))))) (s 2620927 (s 4194271 (s
  8126431 (s 9492991 (s 16252861 (e (b 33554167 [761] (e (d [1013] (e (d [5197] (e (s 1073733343 (d
  [2017,19753] (s 2147477503 (s 2147483647 (s 3493420687 l l) l) (s 2147483647 (s 3493420687 l l) l))) (d
  [2017,19753] (s 2147477503 (s 2147483647 l l) (s 2147483647 l l))))))))) (e (d [1013] (e (d [5197] l))))))
  (e (b 33554167 [761] (s 65011447 (d [1013] (e (e l))) (d [1013] (e l))) (s 65011447 (d [1013] (e l)) (d
  [1013] (e l)))))) (s 16252861 (d [1021] (b 33554167 [761] (e (d [1013,5323] l)) (e (d [1013,5323] l)))) (d
  [1021] (b 33554167 [761] (s 65011447 (d [1013,5323] l) (d [1013,5323] l)) (s 65011447 (d [1013,5323] l) (d
  [1013,5323] l)))))) (s 9492991 (e (s 32505727 (b 33554167 [761] (e (d [1013] l)) (e (d [1013] l))) (b
  33554167 [761] (e (d [577,1013,5521] l)) (e l)))) (e (b 32505727 [1021] (b 33554167 [761] (e l) (e l)) (b
  33554167 [761] (e l) (e l)))))) (s 8126431 (s 9492991 (s 12058531 (s 16252861 (e (d [761] l)) (e (d [761]
  l))) (s 16252861 (e (d [761,6451] l)) (e (d [761,6451] l)))) (s 12058531 (s 16252861 (e (d [761] l)) (e (d
  [761] l))) (s 16252861 (d [1021] (d [761,6451] l)) (d [1021] l)))) (s 9492991 (s 12058531 (e (s 32505727 l
  l)) (e (s 32505727 l l))) (s 12058531 (e (s 32505727 l l)) (e (b 32505727 [1021] l l)))))) (s 4194271 (s
  7535167 (s 8126431 (s 9492991 (s 15070333 (s 16252861 (e (b 33554167 [761] (e l) (e l))) (e (b 33554167
  [761] (s 65011447 l l) (s 65011447 l l)))) (s 16252861 (e (b 33554167 [761] (e l) (e l))) (e (b 33554167
  [761] (s 65011447 l l) (s 65011447 l l))))) (s 15070333 (s 16252861 (e (b 33554167 [761] (e l) (e l))) (e
  l)) (s 16252861 (e l) (e l)))) (s 9492991 (s 15070333 (e l) (e l)) (s 15070333 (e l) (e l)))) (s 8126431 (s
  9492991 (s 16252861 (e (b 33554167 [761] (e l) (e l))) (e l)) (s 16252861 (d [1021] l) (d [1021] l))) (s
  9492991 (e (s 32505727 l l)) (e (b 32505727 [1021] l l))))) (s 7535167 (s 8126431 (s 9492991 (s 15070333 (s
  16252861 (e l) (e l)) (s 16252861 (e l) (e l))) (s 15070333 (s 16252861 (e l) (e l)) (s 16252861 (e l) (e
  l)))) (s 9492991 (s 15070333 (e l) (e l)) (s 15070333 l l))) (s 8126431 (s 9492991 (s 12058531 (s 16252861
  (e l) (e l)) (s 16252861 (e l) (e l))) (s 12058531 (s 16252861 l l) (s 16252861 (d [1021] l) (d [1021] l))))
  (s 9492991 (s 12058531 (e l) (e l)) (s 12058531 (e l) (e l))))))))) (d [587] (s 2373247 (s 2620927 (s
  4194271 (s 4746493 (s 8126431 (e (s 16252861 (s 16777183 (b 33554167 [761] (e l) (e l)) (b 33554167 [761] l
  l)) (s 16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)))) (e (s 16777183 (s 32505727 l l) (s 32505727
  l l)))) (s 8126431 (e (s 16252861 (s 16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)) (s 16777183 (b
  33554167 [761] l l) (b 33554167 [761] l l)))) (e (s 16777183 l l)))) (s 4746493 (s 8126431 (s 12058531 (s
  16252861 (s 16777183 (d [761] l) (d [761] l)) (s 16777183 l l)) (s 16252861 (s 16777183 (d [761] l) (d [761]
  l)) (s 16777183 (d [761] l) (d [761] l)))) (s 12058531 (s 16777183 l l) (s 16777183 l l))) (s 8126431 (s
  12058531 l (s 16252861 l l)) (s 12058531 l (s 16777183 l l))))) (s 4194271 (s 4746493 (s 7535167 (s 8126431
  (s 15070333 (s 16252861 l l) (s 16252861 l l)) (s 15070333 l l)) (s 8126431 (e l) (e l))) (s 7535167 (s
  8126431 (s 15070333 l l) (s 15070333 l l)) (s 8126431 (e l) (e l)))) (s 4746493 (s 7535167 (s 8126431 (s
  15070333 l l) (s 15070333 l l)) (s 8126431 (s 12058531 l l) (s 12058531 l l))) (s 7535167 (s 8126431 (s
  15070333 l l) (s 15070333 l l)) (s 8126431 (s 12058531 l l) (s 12058531 l l)))))) (s 2620927 (s 4194271 (s
  8126431 (s 9492991 (s 16252861 l l) (s 16252861 l l)) (s 9492991 (s 16777183 l l) (s 16777183 l l))) (s
  8126431 (s 9492991 l l) (s 9492991 l l))) (s 4194271 (s 7535167 l (s 8126431 (s 9492991 l l) (s 9492991 l
  l))) (s 7535167 l l))))))) (e (d [587] (s 2373247 (s 2620927 (s 4194271 l l) (s 4194271 l l)) (s 2620927 (s
  4194271 l l) (s 4194271 l l)))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_57 : chk tree_57 (Frame.mk [262111,253951,131071,18541,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [262111,253951,131071,18541,5119,23] 66701590080312470621179133497756678694633472000 33404283523183385372392002795343682500476239937 0 262111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_58 : T :=
  (s 470947 (s 507901 (s 524287 (s 1048447 (s 1048573 u (s 2096893 (s 2373247 u (s 4194271 u (e (s 9492991 (s
  16777183 (e (s 67108351 (e (e (e (s 536866807 (e (e l)) (e l))))) (e (e (e l))))) (e (s 67108351 (e (e l))
  (e (e l))))) (s 16777183 (e (s 67108351 (e l) (e l))) (e (s 67108351 l l))))))) (s 2373247 (s 4194271 (s
  4746493 u (e (s 16777183 u (s 33554167 u (e (e (e (e (e (e l)))))))))) (s 4746493 (e (s 16777183 u (e (s
  67108351 (e (e (e (s 536866807 (s 607551103 l l) (s 607551103 l l))))) (e (e (e l))))))) (e (s 16777183 (e
  (s 67108351 l l)) (e (s 67108351 l l)))))) (s 4194271 (e (s 9492991 (s 16777183 (s 33554167 (e l) (e l)) (s
  33554167 (e l) (e l))) (s 16777183 (s 33554167 l l) (s 33554167 l l)))) (e (s 9492991 (s 16777183 (e l) (e
  l)) (s 16777183 (e l) (e l)))))))) (s 1048573 (e (s 2373247 (s 4194271 (s 4746493 u (e (d [1531] (s 33554167
  u (e (e (e (e (e (e l)))))))))) (s 4746493 (e (d [1531] (e (s 67108351 (e (e (e (s 536866807 (s 607551103 l
  l) (s 607551103 l l))))) (e (e (e l))))))) (e (d [1531] (e (s 67108351 l l)))))) (s 4194271 (e (s 9492991 (d
  [1531] (s 33554167 (e l) (e l))) (d [1531] (s 33554167 l l)))) (e (s 9492991 (d [1531] (e l)) (d [1531]
  l)))))) (e (s 2373247 (s 4194271 (s 4746493 (e (b 16777183 [1531] l l)) (e (b 16777183 [1531] l l))) (s
  4746493 (e (b 16777183 [1531] l l)) (e (b 16777183 [1531] l l)))) (s 4194271 (e (s 9492991 l l)) (e l))))))
  (s 1048447 (e (s 2096893 (s 2373247 (s 4194271 (s 4746493 (e l) (e l)) (s 4746493 (e l) (e l))) (s 4194271
  (e l) (e l))) (s 2373247 (s 4194271 (s 4746493 (e l) (e l)) (s 4746493 l l)) (s 4194271 l l)))) (e (s
  2373247 (s 4194271 l l) (s 4194271 l l))))) (s 524287 (s 1048447 (s 1048573 (b 2096893 [587] (s 2373247 (s
  4194271 (s 4746493 (s 8126431 (e (s 16252861 (e (s 33554167 (e (e l)) (e (e l)))) (e (s 33554167 (s 65011447
  (e l) (e l)) (s 65011447 l l))))) (e (e (s 32505727 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))))) (s
  8126431 (e (s 16252861 (e (s 33554167 l l)) (e l))) (e (e l)))) (s 4746493 (s 8126431 (e (s 16252861 (e l)
  (e l))) (e (e l))) (s 8126431 (e (s 16252861 (e l) (e l))) (e l)))) (s 4194271 (s 8126431 (s 9492991 (s
  16252861 l l) (s 16252861 l l)) (s 9492991 (e l) (e l))) (s 8126431 (s 9492991 (s 16252861 l l) (s 16252861
  l l)) (s 9492991 (e l) (e l))))) (s 2373247 (s 4194271 (s 4746493 (s 8126431 (e (s 16252861 (e l) (e l))) (e
  l)) (s 8126431 (e l) (e l))) (s 4746493 (s 8126431 (e l) (e l)) (s 8126431 (e l) (e l)))) (s 4194271 (s
  8126431 (s 9492991 l l) (s 9492991 l l)) (s 8126431 l l)))) (b 2096893 [587] (s 2373247 (s 4194271 (s
  4746493 (s 8126431 (e l) (e l)) (s 8126431 l l)) (s 4746493 (s 8126431 l l) (s 8126431 l l))) (s 4194271 (s
  8126431 l l) (s 8126431 l l))) (s 2373247 (s 4194271 (s 4746493 (s 8126431 l l) (s 8126431 l l)) (s 4746493
  (s 8126431 l l) (s 8126431 l l))) (s 4194271 (s 8126431 l l) (s 8126431 l l))))) (s 1048573 (d [587] (s
  2373247 (s 4194271 (s 4746493 (s 8126431 l l) (s 8126431 l l)) (s 4746493 (s 8126431 l l) (s 8126431 l l)))
  (s 4194271 (s 8126431 l l) (s 8126431 l l)))) (d [587] (s 2373247 (s 4194271 l l) (s 4194271 l l))))) (s
  1048447 (d [587] (s 2096893 (s 2373247 l l) (s 2373247 l l))) (d [587] l)))) (s 507901 (s 524287 (s 1048447
  (s 1048573 (s 2096893 (s 2373247 (s 2620927 (s 4194271 (s 4746493 (e (e (s 33554167 (d [1789] (e (e l))) (d
  [1789] (e l))))) (e (e (s 33554167 (d [1789] l) (d [1789] l))))) (s 4746493 (e (s 12058531 (e (e l)) (e (d
  [1789] l)))) (e (s 12058531 (e (e l)) (e (d [1789] l)))))) (s 4194271 (s 4746493 (s 7535167 (e (s 15070333
  (e (s 33554167 (e l) (e l))) (e (s 33554167 l l)))) (e (e l))) (s 7535167 (e (s 15070333 (e l) (e l))) (e (e
  l)))) (s 4746493 (s 7535167 (e (s 15070333 (e l) (e l))) (s 12058531 (e l) (e l))) (s 7535167 (e l) (s
  12058531 (e l) (e l)))))) (s 2620927 (s 4194271 (e (s 9492991 (e (s 33554167 l l)) (e l))) (e (s 9492991 (s
  12058531 (e l) (e l)) (s 12058531 (e l) (e l))))) (s 4194271 (s 7535167 (s 9492991 (s 15070333 l l) (s
  15070333 l l)) (s 9492991 (e l) (e l))) (s 7535167 (s 9492991 l l) (s 9492991 (s 12058531 l l) (s 12058531 l
  l)))))) (s 2373247 (s 2620927 (s 4194271 (s 4746493 (e (e (s 33554167 l l))) (e (e l))) (s 4746493 (e (s
  12058531 (e l) (e l))) (e (s 12058531 l (e l))))) (s 4194271 (s 4746493 (s 7535167 (e l) (e l)) (s 7535167
  (e l) (e l))) (s 4746493 (s 7535167 (e l) (s 12058531 l l)) (s 7535167 (e l) (s 12058531 l l))))) (s 2620927
  (s 4194271 (e (s 9492991 (e l) (e l))) (e (s 9492991 (s 12058531 l l) (s 12058531 l l)))) (s 4194271 (s
  7535167 l (s 9492991 l l)) (s 7535167 l (s 9492991 l l)))))) (s 2096893 (s 2373247 (s 2620927 (s 4194271 (s
  4746493 (e (s 16777183 l l)) (e (s 16777183 l l))) (s 4746493 (e (s 12058531 l l)) (e l))) (s 4194271 (s
  4746493 (s 7535167 (e l) (e l)) (s 7535167 l (e l))) (s 4746493 (s 7535167 l (s 12058531 l l)) (s 7535167 l
  l)))) (s 2620927 (s 4194271 (e l) (e l)) (s 4194271 (s 7535167 l l) (s 7535167 l l)))) (s 2373247 (s 2620927
  (s 4194271 (s 4746493 (e l) (e l)) (s 4746493 (e l) (e l))) (s 4194271 (s 4746493 (s 7535167 l l) (s 7535167
  l l)) (s 4746493 (s 7535167 l l) (s 7535167 l l)))) (s 2620927 (s 4194271 (e l) (e l)) (s 4194271 (s 7535167
  l l) (s 7535167 l l)))))) (s 1048573 (e (s 2373247 (s 2620927 (s 4194271 (s 4746493 (e l) (e l)) (s 4746493
  (e l) (e l))) (s 4194271 (s 4746493 (s 7535167 l l) (s 7535167 l l)) (s 4746493 (s 7535167 l l) (s 7535167 l
  l)))) (s 2620927 (s 4194271 (e l) (e l)) (s 4194271 (s 7535167 l l) (s 7535167 l l))))) (e (s 2373247 (s
  2620927 (s 4194271 (s 4746493 (e l) (e l)) (s 4746493 l l)) (s 4194271 l l)) (s 2620927 (s 4194271 l l) (s
  4194271 l l)))))) (s 1048447 (e (s 2096893 (s 2373247 (s 2620927 (s 4194271 l l) (s 4194271 l l)) (s 2620927
  (s 4194271 l l) (s 4194271 l l))) (s 2373247 (s 2620927 l l) (s 2620927 l l)))) (e (s 2373247 l l)))) (s
  524287 (s 1048447 (s 1048573 (b 2096893 [587] (s 2373247 (s 2620927 (s 4194271 (s 4746493 (s 8126431 l l) (s
  8126431 l l)) (s 4746493 (s 8126431 l l) (s 8126431 l l))) (s 4194271 (s 4746493 (s 7535167 l l) (s 7535167
  l l)) (s 4746493 (s 7535167 l l) (s 7535167 l l)))) (s 2620927 (s 4194271 (s 8126431 l l) (s 8126431 l l))
  (s 4194271 (s 7535167 l l) (s 7535167 l l)))) (s 2373247 (s 2620927 (s 4194271 (s 4746493 l l) (s 4746493 l
  l)) (s 4194271 l l)) (s 2620927 (s 4194271 l l) (s 4194271 l l)))) (b 2096893 [587] (s 2373247 (s 2620927 (s
  4194271 l l) (s 4194271 l l)) (s 2620927 (s 4194271 l l) (s 4194271 l l))) (s 2373247 (s 2620927 (s 4194271
  l l) (s 4194271 l l)) (s 2620927 (s 4194271 l l) (s 4194271 l l))))) (s 1048573 (d [587] (s 2373247 (s
  2620927 (s 4194271 l l) (s 4194271 l l)) (s 2620927 (s 4194271 l l) (s 4194271 l l)))) (d [587] (s 2373247
  (s 2620927 l l) (s 2620927 l l))))) (s 1048447 (d [587] l) (d [587] l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_58 : chk tree_58 (Frame.mk [253951,131071,18541,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [262111,94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [253951,131071,18541,8191,5119,23] 254477437432519192639707962618104774656000 127443272213617075866300928977966138393567 0 262111) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_59 : T :=
  (s 262111 (s 470947 (s 524221 (s 524287 (e (s 1048573 (d [997] (s 2373247 (b 4194271 [1567] (s 4746493 u (e
  (d [1447] (s 29198713 (s 33554167 (e (e l)) (e l)) (s 33554167 (e (e l)) (e l)))))) (s 4746493 (s 8126401 (e
  (s 16252801 (d [1447] (e (e (e (e l))))) (d [1447] (e (e l))))) (e (b 29198713 [1447] (e l) (e l)))) (s
  8126401 (e (s 16252801 (d [1447] (e l)) (d [1447] l))) (e (b 29198713 [1447] l l))))) (b 4194271 [1567] (e
  (s 9492991 (d [1447] (s 29198713 l l)) (d [1447] (s 29198713 l l)))) (s 8126401 (s 9492991 (s 16252801 l l)
  (s 16252801 l l)) (s 9492991 (d [1447] l) (d [1447] l)))))) (d [997] (s 2373247 (b 4194271 [1567] (s 4746493
  (e (b 16777183 [1447] l l)) (e (b 16777183 [1447] l l))) (s 4746493 (s 8126401 (e l) (e l)) (s 8126401 l (e
  l)))) (b 4194271 [1567] (e l) (s 8126401 l l)))))) (e (d [997] (s 2373247 (b 4194271 [1567] l l) (b 4194271
  [1567] l l))))) (s 524287 (e (s 1048573 (d [997] (s 2373247 (b 4194271 [1567] (s 4746493 (e l) (e l)) (s
  4746493 (s 8126401 l l) (s 8126401 l l))) (b 4194271 [1567] (e l) (s 8126401 l l)))) (d [997] (s 2373247 (b
  4194271 [1567] l l) (b 4194271 [1567] l l))))) (e (d [997] l)))) (s 524221 (s 524287 (s 730111 (s 1048573 (e
  (s 2373247 (s 2620927 (s 4194271 (s 4746493 (e (d [1447] (s 23363551 (s 33554167 (e l) (e l)) (s 33554167 (e
  l) (e l))))) (e (d [1447] (s 23363551 l l)))) (s 4746493 (e (d [1447] (s 23363551 l l))) (e (d [1447] l))))
  (s 4194271 (s 4746493 (e (d [1447] l)) (e (d [1447] l))) (s 4746493 (e (d [1447] l)) (e (d [1447] l))))) (s
  2620927 (s 4194271 (e (s 9492991 (d [1447] l) (d [1447] l))) (e (s 9492991 (d [1447] l) (d [1447] l)))) (s
  4194271 (e (s 9492991 l l)) (e l))))) (e (s 2373247 (s 2620927 (s 4194271 (s 4746493 (e l) (e l)) (s 4746493
  (e l) (e l))) (s 4194271 (s 4746493 (e l) (e l)) (s 4746493 (e l) (e l)))) (s 2620927 (s 4194271 (e l) (e
  l)) (s 4194271 (e l) (e l)))))) (s 1048573 (d [701,997] (s 2373247 (s 2620927 (b 4194271 [1567] (s 4746493
  (e l) (e l)) (s 4746493 (s 8126401 l l) (s 8126401 l l))) (b 4194271 [1567] (s 4746493 (s 7535167 l l) (s
  7535167 l l)) (s 4746493 (s 7535167 l l) (s 7535167 l l)))) (s 2620927 (b 4194271 [1567] (e l) (s 8126401 l
  l)) (b 4194271 [1567] (s 7535167 l l) (s 7535167 l l))))) (d [701,997] (s 2373247 (s 2620927 (b 4194271
  [1567] (s 4746493 l l) (s 4746493 l l)) (b 4194271 [1567] l l)) (s 2620927 (b 4194271 [1567] l l) (b 4194271
  [1567] l l)))))) (s 730111 (e (s 2373247 l l)) (d [701,997] (s 2373247 l l)))) (s 524287 (s 730111 (s
  1048573 (e (s 2373247 (s 2620927 (s 4194271 l l) (s 4194271 l l)) (s 2620927 (s 4194271 l l) (s 4194271 l
  l)))) (e (s 2373247 (s 2620927 (s 4194271 l l) (s 4194271 l l)) (s 2620927 (s 4194271 l l) (s 4194271 l
  l))))) (s 1048573 (d [701,997] (s 2373247 (s 2620927 (b 4194271 [1567] l l) (b 4194271 [1567] l l)) (s
  2620927 (b 4194271 [1567] l l) (b 4194271 [1567] l l)))) (d [701,997] (s 2373247 (s 2620927 l l) (s 2620927
  l l))))) (s 730111 (e (s 2373247 l l)) (d [701,997] (s 2373247 l l)))))) (s 470947 (s 524287 (s 1048447 (s
  1048573 (b 2096893 [997] (s 2373247 l l) (s 2373247 l l)) (b 2096893 [997] l l)) (s 1048573 (d [997] l) (d
  [997] l))) (s 1048447 (d [997] l) (d [997] l))) (s 524287 (s 730111 (s 1048447 (s 1048573 (s 2096893 l l) (s
  2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 (s 1048573 (b 2096893 [701,997] l l) (b 2096893 [701,997]
  l l)) (s 1048573 (d [701,997] l) (d [701,997] l)))) (s 730111 (s 1048447 l l) (s 1048447 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_59 : chk tree_59 (Frame.mk [131071,18541,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [253951,94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [131071,18541,8191,5119,31,23] 1002069042309252113154091964694528000 501841978230513271718957314513296417 0 253951) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_60 : T :=
  (s 253951 (s 262111 (s 470947 (s 507901 (s 524221 (s 524287 (e (s 1048573 (e (s 2373247 (e l) (e l))) (e (s
  2373247 (e l) (e l))))) (e (e l))) (s 524287 (e (s 1048573 (e (s 2373247 l l)) (e l))) (e (e l)))) (s 524221
  (s 524287 (e (s 1048573 (d [587] (s 2373247 l l)) (d [587] l))) (e (d [587] l))) (s 524287 (e (s 1048573 (d
  [587] l) (d [587] l))) (e l)))) (s 507901 (s 524221 (s 524287 (e (s 1048573 (e (s 2373247 (s 2620927 l l) (s
  2620927 l l))) (e (s 2373247 l l)))) (e (e l))) (s 524287 (e (s 1048573 (e l) (e l))) (e (e l)))) (s 524221
  (s 524287 (e (s 1048573 (d [587] l) (d [587] l))) (e (d [587] l))) (s 524287 (e (s 1048573 (d [587] l) (d
  [587] l))) (e l))))) (s 470947 (s 507901 (s 524287 (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s
  1048573 (e l) (e l))) (s 1048447 l l)) (s 524287 (s 1048447 l l) (s 1048447 l l))) (s 507901 (s 524287 (s
  1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)) (s 524287 (s
  1048447 l l) (s 1048447 l l))))) (s 262111 (s 470947 (s 524221 (s 524287 (e (s 1048573 (d [997] l) (d [997]
  l))) (e l)) (s 524287 (e l) (e l))) (s 524221 (s 524287 (s 730111 (s 1048573 l l) (s 1048573 l l)) (s 730111
  l l)) (s 524287 (s 730111 l (s 1048573 l l)) (s 730111 l l)))) (s 470947 (s 524287 (s 1048447 l l) l) (s
  524287 (s 730111 l l) l))))

set_option maxHeartbeats 40000000 in
private theorem ok_60 : chk tree_60 (Frame.mk [18541,8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [131071,94207,63487,45631,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [18541,8191,5119,31,23] 7645180071329132943375335424000 3828779655534124800443708482527 0 131071) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_61 : T :=
  (s 26863 (e (s 63487 (e (s 131071 (s 262111 (e (s 524221 (s 524287 (e (s 1048573 (d [1051] (s 2620927 (s
  4194271 l l) (s 4194271 l l))) (d [1051] (s 2620927 (s 4194271 l l) (s 4194271 l l))))) (e (d [1051] l))) (s
  524287 (e (s 1048573 (d [1051] (s 2620927 l l)) (d [1051] l))) (e (d [1051] l))))) (e (s 524287 (s 1048447
  (s 1048573 (b 2096893 [1051] l l) (b 2096893 [1051] l l)) (s 1048573 (d [1051] l) (d [1051] l))) (s 1048447
  l l)))) (s 262111 (e (s 524221 (s 524287 (e l) (e l)) (s 524287 (e l) (e l)))) (e (s 524287 (s 1048447 l l)
  l))))) (e (s 131071 (s 253951 (s 262111 (s 507901 (s 524221 (s 524287 (e l) (e l)) (s 524287 (e l) (e l)))
  (s 524221 (s 524287 (e l) (e l)) (s 524287 (e l) (e l)))) (s 507901 (s 524287 (s 1048447 l l) l) (s 524287
  (s 1048447 l l) l))) (s 262111 (e (s 524221 (s 524287 (e l) l) (s 524287 (e l) l))) (e (s 524287 l l)))) (s
  253951 (s 262111 (s 507901 l l) (s 507901 l l)) (s 262111 (e l) (e l))))))) (s 45631 (s 74167 (s 131071 (s
  262111 (e (s 524221 (s 524287 l l) (s 524287 l l))) (e l)) (s 262111 (e l) (e l))) (s 131071 (s 149503 (s
  262111 (e l) (e l)) (s 262111 (e l) (e l))) (s 149503 (s 262111 (e l) (e l)) (s 262111 l l)))) (s 63487 (s
  74167 (s 94207 (s 131071 (s 262111 (e (s 524221 (s 524287 (e l) (e l)) (s 524287 (e l) (e l)))) (e (s 524287
  (s 1048447 l l) l))) (s 262111 (e l) (e l))) (s 131071 (s 262111 (s 470947 l (s 524221 l l)) (s 470947 l l))
  (s 262111 (s 470947 l l) (s 470947 l l)))) (s 94207 (s 131071 (s 149503 (s 262111 (e (s 524221 (s 524287 (e
  l) l) (s 524287 (e l) l))) (e (s 524287 l l))) (s 262111 (e l) (e l))) (s 149503 (s 262111 (e l) (e l)) (s
  262111 (e l) (e l)))) (s 131071 (s 149503 (s 262111 (s 470947 l l) (s 470947 l l)) (s 262111 (s 429823 l l)
  (s 429823 l l))) (s 149503 (s 262111 (s 470947 l l) (s 470947 l l)) (s 262111 l l))))) (s 74167 (s 94207 (s
  131071 (s 253951 (s 262111 (s 507901 l l) (s 507901 l l)) (s 262111 (e l) (e l))) (s 253951 l l)) (s 131071
  (s 253951 (s 262111 (s 470947 l l) (s 470947 l l)) (s 262111 (s 470947 l l) (s 470947 l l))) (s 253951 l
  l))) (s 94207 (s 131071 (s 149503 (s 253951 (s 262111 (s 507901 l l) (s 507901 l l)) (s 262111 (e l) (e l)))
  (s 253951 (s 262111 (s 507901 l l) (s 507901 l l)) (s 262111 (e l) (e l)))) (s 149503 (s 253951 l l) (s
  253951 l l))) (s 131071 (s 149503 (s 253951 (s 262111 (s 470947 l l) (s 470947 l l)) (s 262111 (s 362203 l
  l) (s 362203 l l))) (s 253951 l l)) (s 149503 (s 253951 l l) (s 253951 l l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_61 : chk tree_61 (Frame.mk [8191,5119,127,73,37,31,23,19,3,313,157,79,13,7] [18541,16381,9343,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [8191,5119,127,73,31,23] 412316906014946227126272000 206503406263638681864177147 0 18541) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_62 : T :=
  (s 9343 (e (e (s 45631 (e (s 131071 (e l) (e l))) (s 63487 (s 94207 (s 131071 (e l) (e l)) (s 131071 (e l)
  (e l))) (s 94207 (s 131071 (s 253951 l l) (s 253951 l l)) (s 131071 (s 253951 l l) l)))))) (s 18541 (e (s
  45631 (e l) (s 63487 (s 94207 l l) (s 94207 l l)))) (s 26863 (e (s 63487 l l)) (s 45631 (s 74167 l l) (s
  63487 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_62 : chk tree_62 (Frame.mk [5119,127,73,37,31,23,19,3,313,157,79,13,7] [8191,7873,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [5119,127,73,31,23] 50331653566277615616000 25211012851134010726917 0 8191) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_63 : T :=
  (s 8191 u (s 11677 (e (e (s 62983 u (s 94207 u (s 131071 u (e (e (s 524287 (e (s 1048573 (e (s 2897263 l l))
  (e l))) (e l))))))))) (e (e (s 62983 (s 94207 (s 131071 l l) (s 131071 l l)) (s 94207 (s 131071 l l) (s
  131071 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_63 : chk tree_63 (Frame.mk [7873,5839,127,73,37,31,23,19,3,313,157,79,13,7] [5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [7873,5839,23] 452042736456304781426688000 226403893356002135186397621 0 7873) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_64 : T :=
  (s 16381 u (e (s 45631 u (s 63487 u (s 94207 (s 131071 u (s 253951 u (s 262111 u (e (s 524287 u (s 723973 u
  (s 1048447 (e (s 2096893 u (d [641,1567] (d [1553] (e (s 23928577 u (s 32251903 u (e (s 65003713 u (s
  95657983 u (e (s 260046847 (d [1217] (e (s 1530527743 u (s 1531428991 u (s 2147483647 u (b 4260888607 [827]
  (e (d [769,821] (e (d [523] l)))) (s 4261412863 (e (s 8588877823 (d [769] (e (d [523] (e (e l))))) (d [769]
  (e (d [523] l))))) (e (s 8588877823 (d [769] (e l)) (d [769] (e l))))))))))) (d [1217,6899] (s 741785917 (e
  (s 1483571833 (s 1530527743 (s 2147483647 (e (b 8588877823 [9241] l l)) (e l)) (s 2147483647 (e (b
  8588877823 [9241] l l)) (e l))) (s 1530527743 (s 2147483647 (e (b 8588877823 [9241] l l)) (e l)) (s
  2147483647 (e l) l)))) (e (b 1530527743 [991] (s 1531428991 (s 2147483647 (s 3062857981 (d [9241] l) (d
  [9241] l)) (s 3062857981 l l)) (s 2147483647 (s 4260888607 l l) (s 4260888607 l l))) (s 1531428991 (s
  2147483647 (s 2965397503 l l) l) (s 2147483647 (b 2965397503 [827] l (s 4260888607 l l)) (b 2965397503 [827]
  l l))))))))))))))))))) (e (d [641,1567] (d [1321,1553] (e l))))))))))) (s 131071 (s 253951 (s 262111 u (s
  507901 u (s 524287 u (s 1048447 u (d [587] (s 2991103 u (s 4194271 u (s 8126431 u (b 12058531 [769] u (d
  [1531] (s 32505727 u (b 33292033 [887] u (d [6451] (s 67108351 u (b 95657983 [5521] u (d [577] (e (s
  545736271 (d [8941] (b 2147205121 [2609] (s 2147483647 l l) (s 2147483647 (d [33601] l) l))) (d [8941] (s
  1495263487 (s 1530527743 (s 2147205121 (s 2147483647 l l) (s 2147483647 (s 4261412863 l l) l)) (s 2147205121
  (s 2147483647 l l) (s 2147483647 (s 4261412863 l l) l))) (s 1530527743 (b 2147205121 [1483] (s 2147483647 (s
  2967163483 l l) l) (s 2147483647 (s 2967163483 l l) (s 2967163483 l l))) (b 2147205121 [1483] (s 2147483647
  l l) (s 2147483647 (s 2182945087 l (s 2967163483 l l)) l))))))))))))))))))))))) (s 262111 (s 362203 u (s
  524221 u (s 524287 u (s 723973 u (s 730111 u (e (e (s 2991103 u (b 4194271 [1567] u (s 5795263 u (s 8126401
  (e (s 16252801 u (e (d [761] (s 95657983 u (d [1013] (e (b 545736271 [5197] (e (b 2147483647 [2609] (d
  [7823] l) l)) (e (s 1530527743 (b 2064105853 [2017] (s 2147483647 l l) (s 2147483647 (s 3062504923 l l) l))
  (b 2064105853 [2017] (s 2147483647 l l) (s 2147483647 (s 2182945087 l (s 3062504923 l l)) l)))))))))))) (s
  12058531 (e (s 32251903 (d [761] (s 95657983 (d [1789] (d [5261] (d [5197] (e (s 2147483647 (e l) l))))) (d
  [1789] (d [5261] (d [5197] l))))) (d [761] (s 95657983 (d [1789] (s 260046847 (e l) (e l))) (d [1789] (s
  260046847 l l)))))) (e (s 32251903 (d [761,6451] (s 67108351 (s 95657983 (d [1013] l) (d [1013] l)) (s
  95657983 (d [1013] l) (d [1013] l)))) (s 33292033 (s 33302803 (d [761] (e l)) (d [761] (s 95657983 (b
  186908671 [1013] l l) (b 186908671 [1013] l l)))) (s 33302803 (d [761] (s 67108351 (e l) (e l))) (d
  [761,6451] (s 67108351 (s 95657983 (b 186908671 [1013] l l) (b 186908671 [1013] l l)) (s 95657983 l
  l))))))))))))))))))) (s 362203 (s 524287 u (s 1048447 (e (s 2096893 u (d [659] (s 4194271 u (e (e (e (e
  l)))))))) (e (d [659] (s 4194271 (e (d [1531] l)) (e l)))))) (s 524287 (s 723973 (s 1048447 u (s 1048573 u
  (e (s 2991103 (s 4194271 (e (d [1531] (s 16777183 (s 23928823 u (s 33554167 u (e (e (e (e l)))))) (s
  23928823 (s 33554167 (e (e (e (e (e (s 1073733343 (d [4831] l) (d [4831] l))))))) (e (e (e l)))) (s 33554167
  (e (e (e l))) (e (e l))))))) (e (d [1531] (s 16777183 (s 23928823 (e l) (e l)) (s 23928823 (e l) (e l))))))
  (s 4194271 (e (d [769,1531] (s 16777183 (b 33554167 [887] (e l) (e l)) (b 33554167 [887] l l)))) (e (b
  12058531 [769] (b 16777183 [1531] l l) (b 16777183 [1531] (b 33292033 [887] l l) (b 33292033 [887] l
  l))))))))) (s 730111 (s 1048447 u (s 1048573 u (e (s 4194271 (e (d [1531] (s 16777183 (s 23363551 (b
  33554167 [887] (e l) (e l)) (b 33554167 [887] l l)) (s 23363551 (b 33554167 [887] l l) (b 33554167 [887] l
  l))))) (e (d [1531] (s 16777183 (s 23363551 l l) (s 23363551 l l)))))))) (s 1048447 (s 1048573 (s 2096893 u
  (s 2991103 u (b 4194271 [1567] u (s 5795263 u (s 8126401 (e (s 16252801 u (e (e (s 95657983 u (e (e (s
  545736271 (e (b 2147477503 [2609] (s 2147483647 (d [7823] l) l) (s 2147483647 (d [7823] l) l))) (e (s
  1530527743 (s 2064105853 (s 2147477503 (s 2147483647 (e l) l) (s 2147483647 (e l) l)) (s 2147477503 (s
  2147483647 (b 4260888607 [7823] l l) (b 4260888607 [7823] l l)) (s 2147483647 (b 4260888607 [7823] l l) (b
  4260888607 [7823] l l)))) (s 2064105853 (s 2147477503 (s 2147483647 (e l) l) (s 2147483647 (e l) l)) (s
  2147477503 (s 2147483647 (s 2182945087 l (b 4260888607 [7823] l l)) l) (s 2147483647 (s 2182945087 l (b
  4260888607 [7823] l l)) l))))))))))))) (s 12058531 (e (s 32251903 (e (s 95657983 (d [1789] (d [5261] (e (e
  (s 2147477503 (s 2147483647 (e l) (e l)) (s 2147483647 (e l) (e l))))))) (d [1789] (d [5261] (e (e l))))))
  (e (s 65003713 (s 95657983 (d [1789] (e (e l))) (d [1789] (e l))) (s 95657983 (d [1789] (s 260046847 (e l)
  (e l))) (d [1789] (s 260046847 (e l) (d [6899] l)))))))) (e (s 32251903 (d [6451] (s 67108351 (s 95657983 (e
  l) (e l)) (s 95657983 (e l) (e l)))) (s 33292033 (s 33302803 (e (e l)) (s 65003713 (s 95657983 (e l) (e l))
  (s 95657983 (s 186908671 l l) (s 186908671 l l)))) (s 33302803 (e (s 67108351 (e l) (e l))) (b 65003713
  [6451] (s 67108351 (s 95657983 (e l) (e l)) (s 95657983 (e l) (e l))) (s 67108351 (s 95657983 (s 186908671 l
  l) (s 186908671 l l)) (s 95657983 (s 186908671 l l) (s 186908671 l l)))))))))))))) (s 2096893 (s 2991103 (b
  4194271 [1567] (e (e (s 16777183 u (s 23928823 u (s 32505793 (s 33554167 u (e (s 95657983 u (e (e (e (e (s
  1530527743 (s 2147483647 (d [21407] (b 6125778943 [9241] (s 12244221943 (e l) (e l)) (s 12244221943 (e l) (e
  l)))) (d [21407] (s 6125778943 (s 12244221943 l l) (s 12244221943 l l)))) (s 2147483647 (d [21407] (b
  6125778943 [9241] (e l) (e l))) (d [21407] (s 6125778943 l l))))))))))) (s 33554167 (e (s 95657983 u (e (s
  260046847 u (s 520029463 (e (s 1073733343 (s 1530527743 u (s 2147483647 u (e (s 6125778943 u (d [20183] (e
  (e (d [20897] (d [2659] l))))))))) (s 1530527743 (s 2147483647 u (e (s 6125778943 (s 12244221943 (e (e (d
  [1187,20897] (e l)))) (e (e (d [1187,20897] l)))) (s 12244221943 (e (e l)) (e (e l)))))) (s 2147483647 (e (b
  6125778943 [9241] (d [20183] (e (e l))) (d [20183] (e l)))) (e (s 6125778943 (d [20183] l) (d [20183]
  l))))))) (d [11161] (s 1073733343 (s 1530527743 (s 2147483647 (d [21407] (b 6125778943 [9241] (s 12244221943
  (e l) (e l)) (s 11868696703 (s 12244221943 (e l) (e l)) (s 12244221943 (e l) (e l))))) (d [21407] (s
  6125778943 (s 12244221943 l l) (s 11868696703 l l)))) (s 2147483647 (s 2965397503 (d [9241,21407] (s
  6125778943 (e l) (e l))) (d [9241,21407] (s 6125778943 (d [20183] l) (s 11868696703 l l)))) (s 2965397503 (d
  [21407] (s 6125778943 l l)) (d [21407] (s 6125778943 l l))))) (s 1530527743 (b 2147483647 [607] (d [21407]
  (b 6125778943 [9241] (s 12244221943 l l) (s 11868696703 l l))) (d [21407] (s 6125778943 l l))) (b 2147483647
  [607] (s 2965397503 (d [9241,21407] l) (d [9241,21407] l)) (s 2965397503 (d [21407] l) (d [21407]
  l))))))))))) (e (s 95657983 (e (s 260046847 (e (e l)) (s 520029463 l (d [11161] l)))) (e (s 260046847 (e l)
  (s 520029463 l l))))))))))) (s 8126401 (e (s 16252801 (s 16777183 (s 23928823 u (e (s 95657983 (e (e (d
  [587] l))) (e (e (d [587] l)))))) (s 23928823 (e (s 95657983 (e (e l)) (e (e l)))) (e (s 95657983 (e l) (e
  l))))) (s 16777183 (s 23928823 (e (s 95657983 (e (e l)) (e (e l)))) (e (s 95657983 (e l) (e l)))) (s
  23928823 (e (s 95657983 (e l) (e l))) (e (s 95657983 l l)))))) (e (s 16777183 (s 23928823 (e (s 67108351 (s
  95657983 l l) (s 95657983 l l))) (e (s 67108351 l l))) (s 23928823 (s 32505793 (e l) (e l)) (s 32505793 (e
  l) (e l))))))) (b 4194271 [1567] (s 5795263 (e (s 16777183 (s 33554167 (e (s 95657983 (e l) (e l))) (e (s
  95657983 l l))) (s 33554167 (e l) (e l)))) (e (s 16777183 (s 32251903 (s 33554167 (e l) (e l)) (s 33302803 l
  (s 33554167 (e l) (e l)))) (s 32251903 (s 33554167 l l) (s 32505793 (s 33554167 l l) (s 33302803 l (s
  33554167 (e l) (e l)))))))) (s 5795263 (e (s 16777183 (e l) (e l))) (s 8126401 (e (s 16252801 (s 16777183 (e
  l) (e l)) (s 16777183 (e l) (e l)))) (s 12058531 (s 16777183 (s 32251903 l l) (s 32251903 l l)) (s 16777183
  (s 32251903 l l) (s 32251903 l l))))))) (s 2991103 (b 4194271 [1567] (e (e (s 16777183 (s 23928823 (s
  33554167 l l) (s 33554167 l l)) (s 23928823 l l)))) (s 8126401 (e l) (e l))) (b 4194271 [1567] (s 5795263 (e
  (s 16777183 l l)) (e (s 16777183 l l))) (s 5795263 (e l) (s 8126401 (e l) (s 12058531 l (s 16777183 l
  l)))))))) (s 1048573 (e (s 2991103 (b 4194271 [1567] (d [1321] (d [1531] (s 23928823 l l))) (b 8126401
  [1321] (e l) (e l))) (b 4194271 [1567] (s 5795263 (e (d [1531] l)) (d [1321] (d [769,1531] l))) (s 5795263
  (e l) (b 8126401 [1321] (d [769] l) (b 12058531 [769] l (b 23360731 [1531] l l))))))) (e (s 2991103 (b
  4194271 [1567] (d [1321] l) (b 8126401 [1321] l l)) (b 4194271 [1567] (s 5795263 l (d [1321] l)) (s 5795263
  l (b 8126401 [1321] l l))))))))) (s 723973 (s 1048447 (e (s 2096893 (s 2991103 (s 4194271 (e (e l)) (e (e
  l))) (s 4194271 (e (e l)) (e (s 12058531 l l)))) (s 2991103 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e
  l))))) (e (s 2991103 (s 4194271 l l) (s 4194271 l l)))) (s 730111 (s 1048447 (e (s 2096893 (e (s 4194271 (e
  (e l)) (e (e l)))) (e (s 4194271 (e l) (e l))))) (e (e l))) (s 1048447 (e (s 2096893 (s 2991103 (b 4194271
  [1567] (e l) (s 8126401 l l)) (b 4194271 [1567] (s 5795263 l l) (s 5795263 l l))) (s 2991103 (b 4194271
  [1567] l l) (b 4194271 [1567] l l)))) (e (s 2991103 l (b 4194271 [1567] l l)))))))))) (s 253951 (s 262111 (s
  507901 (s 524221 u (s 524287 u (e (e (s 2991103 (e l) (e l)))))) (s 524221 (s 524287 (e (s 1048573 u (d
  [587] (s 2991103 u (e (s 8126431 u (e (b 16777183 [1447] u (s 32505727 u (s 48228331 u (b 95657983 [5521] u
  (d [577] (e (s 545736271 (e (b 2147483647 [2609] (e l) (e l))) (e (s 1495263487 (s 1530527743 (s 2130434143
  (s 2147483647 (e l) l) (s 2147483647 (s 4261412863 l l) (s 4261412863 l l))) (s 2130434143 (s 2147483647 (e
  l) l) (s 2147483647 (s 4261412863 l l) (s 4261412863 l l)))) (s 1530527743 (s 2130434143 (s 2147483647 (e l)
  l) (s 2147483647 (s 2967163483 l (b 4261412863 [3461] l l)) (s 2967163483 l l))) (s 2130434143 (s 2147483647
  (e l) l) (s 2147483647 (s 2182945087 l (s 2967163483 l l)) (s 2182945087 l (s 2967163483 l
  l))))))))))))))))))))) (e (d [587] (s 2991103 (e l) (e l))))) (s 524287 (e (s 1048573 (d [587] (s 2991103 (e
  (s 8126431 (e (s 16252861 (s 23928823 l l) (s 23928823 l l))) (e l))) (e (s 8126431 (e l) (e l))))) (d [587]
  (s 2991103 (e (s 8126431 l l)) (e (s 8126431 l l)))))) (e (d [587] (s 2991103 l l)))))) (s 507901 (s 524287
  (s 1048447 (s 1048573 (s 2096893 (s 2991103 (e (e l)) (e (e l))) (s 2991103 (e (e l)) (e (e l)))) (s 2096893
  (s 2991103 (e l) (e l)) (s 2991103 (e l) (e l)))) (s 1048573 (e (s 2991103 (e l) (e l))) (e (s 2991103 l (e
  l))))) (s 1048447 (e (s 2096893 (s 2991103 l l) (s 2991103 l l))) (e l))) (s 524287 (s 1048447 (s 1048573 (b
  2096893 [587] (s 2991103 l (e l)) (s 2991103 l (e l))) (b 2096893 [587] (s 2991103 l l) (s 2991103 l l))) (s
  1048573 (d [587] (s 2991103 l l)) (d [587] l))) (s 1048447 (d [587] l) (d [587] l))))) (s 262111 (s 362203
  (s 524221 (s 524287 (e (s 1048573 (e (d [659] (e (d [1447] (e (e l)))))) (e (d [659] (e l))))) (e (e l))) (s
  524287 (e (s 1048573 (e (d [659] l)) (e (d [659] l)))) (e (e l)))) (s 524221 (s 524287 (s 723973 (s 1048573
  (e (s 2991103 (e (e l)) (e (e l)))) (e (s 2991103 (e l) (e l)))) (s 730111 (s 1048573 (e (e (e l))) (e (e
  l))) (s 1048573 (e (s 2991103 (d [1567] l) (b 5795263 [1567] l l))) (e (s 2991103 l (b 5795263 [1567] l
  l)))))) (s 723973 (e (e l)) (s 730111 (e (e l)) (e (e l))))) (s 524287 (s 723973 (s 1048573 (e (s 2991103 l
  l)) (e (s 2991103 l l))) (s 730111 (s 1048573 (e (e l)) (e (e l))) (s 1048573 (e (s 2991103 l l)) (e l))))
  (s 723973 (e l) (s 730111 (e l) (e l)))))) (s 362203 (s 524287 (s 1048447 (s 1048573 (s 2096893 l l) (s
  2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)) (s 524287 (s 723973 (s 1048447 (s 1048573 (s 2096893
  l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 730111 (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l
  l)) (s 1048573 (e l) (e l))) (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e
  l))))) (s 723973 l (s 730111 l (s 1048447 l l)))))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_64 : chk tree_64 (Frame.mk [11677,8191,5839,127,73,37,31,23,19,3,313,157,79,13,7] [7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [11677,8191,127,31,23] 5492151382442274514809126912000 2750501243480685953854145698239 0 11677) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_65 : T :=
  (s 16381 (e (s 45631 (e (s 131071 (e (e (s 524287 (s 747391 (s 1048573 (s 1494781 (e (b 4194271 [953] (s
  5840767 (e l) (e l)) (s 5840767 (e l) (e l)))) (e (s 4194271 (s 5840767 l l) (s 5840767 l l)))) (s 1494781
  (e (b 4194271 [953] (s 5840767 l l) (s 5840767 l l))) (e (s 4194271 l l)))) (s 1048573 (e (s 4194271 l l))
  (e (s 4194271 l l)))) (s 747391 (e (s 1494781 (e l) (e l))) (e (e l)))))) (e (e (s 524287 (s 747391 (s
  1048573 l l) (s 1048573 l l)) (s 747391 l l)))))) (s 63487 (s 94207 (s 131071 (e (e (s 524287 (s 747391 u (s
  1048573 u (d [1051] (b 4194271 [641] (e (e (s 16777183 u (s 23928577 u (s 33548287 u (s 33554167 u (s
  64502791 (e (b 191297317 [1381] (e (e (e (s 2147483647 (e (d [9241] (d [769] l))) (e (e l)))))) (e (e (e (b
  2147483647 [7247] l l)))))) (s 66572383 (e (e (e (e (e (s 2147483647 l l)))))) (s 94918783 (d [1381] (e (e
  (e l)))) (d [1381] (s 191297317 (d [773] (d [1217] (e l))) (d [773] (d [1217] l))))))))))))) (e (e (s
  16777183 (s 23928577 (s 33548287 (s 47857153 (s 67108351 (e l) (e l)) (s 67108351 (e l) (e l))) (s 47857153
  (s 67108351 (d [1381] l) (d [1381] l)) (s 67108351 (d [1381] l) (d [1381] l)))) (s 33292033 (s 33548287 (e
  (e l)) (e (e l))) (s 33548287 (s 64502791 (s 67108351 (e l) (e l)) (s 67108351 (s 94918783 l l) (s 94918783
  l l))) (s 64502791 l (s 66572383 l (s 67108351 (s 94918783 l l) (s 94918783 l l))))))) (s 23928577 (s
  33548287 (s 47857153 (s 67108351 (e l) (e l)) (s 67108351 l l)) (s 47857153 (s 67108351 l l) (s 67108351 l
  l))) (s 33292033 (s 33548287 (e l) (e l)) (s 33548287 (s 64502791 l l) (s 64502791 l l))))))))))) (s 747391
  (e (s 1494781 (d [1051] (b 4194271 [641,953] u (e (e (s 23928577 (s 33548287 (s 47832991 (s 47857153 (s
  67108351 (e (e (e l))) (e (e l))) (s 67108351 (e (e l)) (e (e l)))) (s 47857153 (s 67108351 (e (e l)) (e (e
  l))) (s 67108351 (e (e l)) (e l)))) (s 47832991 (s 47857153 (s 67108351 (d [1381] (e l)) (d [1381] l)) (s
  67108351 (d [1381] l) (d [1381] l))) (s 47857153 (s 67108351 (d [1381] l) (d [1381] l)) (s 67108351 (d
  [1381] l) (d [1381] l))))) (s 33292033 (s 33548287 (s 47832991 (e (e l)) (e (e l))) (s 47832991 (e l) (e
  l))) (s 33548287 (s 47832991 (s 64502791 (s 67108351 (e l) (e l)) (s 67108351 (e l) (e l))) (s 64502791 (s
  67108351 (e l) (e l)) (s 67108351 (e l) (e l)))) (s 47832991 (s 64502791 (s 67108351 (d [1381] l) (d [1381]
  l)) (s 66572383 (s 67108351 (e l) (e l)) (s 67108351 (d [1381] l) (d [1381] l)))) (s 64502791 l (s 66572383
  l (s 67108351 (d [1381] l) (d [1381] l)))))))))))) (d [1051] (b 4194271 [641] (e (e (s 23916511 l l))) (e (e
  l)))))) (e (d [1051] (b 4194271 [641] (e l) (e l)))))))) (e (e (s 524287 (s 747391 (s 1048573 (s 1494781 (d
  [1051] l) (d [1051] l)) (s 1494781 (d [1051] l) (d [1051] l))) (s 1048573 (d [1051] l) (d [1051] l))) (s
  747391 (e l) (e l)))))) (s 131071 (e (e (s 524287 (s 747391 (s 1048573 (s 1494781 (d [1051] l) (d [1051] l))
  (s 1494781 l l)) (s 1048573 (d [1051] l) (d [1051] l))) (s 747391 (e l) (e l))))) (e (e (s 524287 (s 747391
  l l) l))))) (s 94207 (s 131071 (s 253951 (e (s 507901 (s 524287 (s 747391 (s 1048573 (s 1494781 (e l) (e l))
  (s 1494781 (e l) (e l))) (s 1048573 (e l) (e l))) (s 747391 (e l) (e l))) (s 524287 (s 747391 (s 1048573 (s
  1494781 l l) (s 1494781 l l)) (s 1048573 (d [587] l) (d [587] l))) (s 747391 (e l) (e l))))) (e (s 524287 (s
  747391 (b 1048573 [683] l l) (b 1048573 [683] l l)) (s 747391 l l)))) (s 253951 (e (s 507901 (s 524287 (s
  747391 l l) l) (s 524287 (s 747391 l l) l))) (e (s 524287 l l)))) (s 131071 (s 253951 (e (s 507901 (s 524287
  (s 747391 l l) l) (s 524287 (s 747391 l l) l))) (s 362203 (s 524287 l l) (s 524287 l l))) (s 253951 (e l) (s
  362203 l l))))))) (e (s 45631 (e (s 131071 (s 262111 l l) l)) (s 63487 (s 94207 (s 131071 (s 262111 l l) (s
  262111 l l)) (s 131071 (s 262111 l l) (s 262111 l l))) (s 94207 (s 131071 (s 253951 l l) l) (s 131071 (s
  253951 l l) l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_65 : chk tree_65 (Frame.mk [8191,5839,127,73,37,31,23,19,3,313,157,79,13,7] [11677,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [8191,5839,127,31,23] 470298970923298040315904000 235548620662900227271914507 0 11677) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_66 : T :=
  (s 11677 (e (s 45631 (e l) (s 63487 (s 94207 l l) (s 94207 l l)))) (e (s 45631 l l)))

set_option maxHeartbeats 40000000 in
private theorem ok_66 : chk tree_66 (Frame.mk [5839,127,73,37,31,23,19,3,313,157,79,13,7] [8191,7873,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [5839,127,31,23] 57409542349035405312000 28757004109742427941877 0 8191) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_67 : T :=
  (s 8191 (s 9343 (s 16381 u (e (e (e (s 131071 (s 228127 (s 262111 (e (s 524221 (s 524287 (e (s 1048573 (e (s
  4194271 (e (d [1447] (e (s 33554167 (e l) (e l))))) (e (d [1447] (s 33292033 l l))))) (e (s 4194271 (e (d
  [1447] l)) (e l))))) (e (e (s 4194271 l l)))) (s 524287 (e (s 1048573 (e (s 4194271 (e l) (e l))) (e (s
  4194271 l l)))) (e (e l))))) (e (s 524287 (s 1048447 (s 1048573 (s 2096893 (e l) (e l)) (s 2096893 l l)) (s
  1048573 (e l) (e l))) (s 1048447 (e l) (e l))))) (s 262111 (e (s 524221 (s 524287 (s 912511 (s 1048573 (e (s
  4194271 l l)) (e (s 4194271 l l))) (s 1048573 (e (s 4194271 l l)) (e l))) (s 912511 (e l) (e l))) (s 524287
  (s 912511 (s 1048573 (e l) (e l)) (s 1048573 (e l) (e l))) (s 912511 (e l) (e l))))) (e (s 524287 (s 912511
  (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)) (s 912511 l
  l))))) (s 228127 (s 262111 (e (s 524221 (s 524287 (e (s 1048573 (e l) (e l))) (e l)) (s 524287 (e l) (e
  l)))) (e (s 524287 (s 1048447 l l) l))) (s 262111 (e (s 524221 (s 524287 (s 912511 l l) l) (s 524287 (s
  912511 l l) l))) (e (s 524287 l l))))))))) (s 16381 (s 18541 (e (e (s 131071 (s 228127 (e (s 524287 u (e (e
  (s 2373247 (s 4194271 (s 4746493 (e (e (s 33548287 l l))) (e (e l))) (s 4746493 (e (e l)) (e (e l)))) (s
  4194271 (e l) (e l))))))) (e (s 524287 (s 912511 (s 1048573 (e (s 2373247 (s 4194271 (s 4746493 (e (e l)) (e
  (e l))) (s 4746493 (e (e l)) (e l))) (s 4194271 (e l) (e l)))) (e (s 2373247 (s 4194271 (s 4746493 (e l) (e
  l)) (s 4746493 l l)) (s 4194271 l l)))) (s 1048573 (e (s 2373247 (s 4194271 (s 4746493 l l) (s 4746493 l l))
  (s 4194271 l l))) (e (s 2373247 (s 4194271 l l) (s 4194271 l l))))) (s 912511 (e l) (e l))))) (s 228127 (e
  (s 524287 (e (s 1048573 (e l) (e l))) (e l))) (e (s 524287 (s 912511 l l) l)))))) (e (e (s 74167 (s 131071
  (s 228127 l l) l) (s 131071 (s 149503 (s 228127 l l) (s 228127 l l)) (s 149503 l l)))))) (s 18541 (e (e (s
  131071 l l))) (e (e (s 74167 l (s 131071 l l))))))) (s 9343 (e (e (e l))) (s 18541 l (e l))))

set_option maxHeartbeats 40000000 in
private theorem ok_67 : chk tree_67 (Frame.mk [7129,127,73,37,31,23,19,3,313,157,79,13,7] [5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [7129,127,73] 70090759751476445184000 35110238448082508785347 0 7129) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_68 : T :=
  (s 81919 (s 94207 u (s 131071 u (s 262111 (e (s 524221 (s 524287 u (s 655351 u (e (e (s 3438223 (e (e (d
  [1447] l))) (e (e (d [1447] l)))))))) (s 524287 (s 655351 u (s 1048573 u (e (s 3438223 (e (e (s 16777183 (d
  [761,5059] (e l)) (d [761,5059] l)))) (e (e (s 16777183 (s 30146191 l l) (s 30146191 l l)))))))) (s 655351
  (e (e (s 3438223 (s 5242807 (e (s 10485613 (e l) (e l))) (e (e l))) (s 5242807 (e (s 10485613 (e l) (e l)))
  (e l))))) (e (e (s 3438223 l (e l)))))))) (e (s 524287 (s 655351 (s 1048447 (s 1048573 (s 2096893 (s 3438223
  (s 5242807 (e (s 10485613 u (e (d [5059] (e (e (e l))))))) (e (e (d [5059] (e l))))) (s 5242807 (e (s
  10485613 (e (e (e l))) (e (e l)))) (e (e (e l))))) (s 3438223 (s 5242807 (e (s 10485613 (e (d [5059] l)) (e
  l))) (e (e l))) (s 5242807 (e (s 10485613 (e l) (e l))) (e (e l))))) (s 2096893 (s 3438223 (s 5242807 (e l)
  (e l)) (s 5242807 (e l) (e l))) (s 3438223 (s 5242807 (e l) (e l)) (s 5242807 (e l) (e l))))) (s 1048573 (e
  (s 3438223 (s 5242807 (e l) (e l)) (s 5242807 (e l) (e l)))) (e (s 3438223 (s 5242807 l l) (s 5242807 l
  l))))) (s 1048447 (s 1048573 (s 2096893 (s 3438223 (e l) (e l)) (s 3438223 (e l) (e l))) (s 2096893 (s
  3438223 l (e l)) (s 3438223 l (e l)))) (s 1048573 (e (s 3438223 l (e l))) (e (s 3438223 l l))))) (s 655351
  (s 1048447 (e (s 2096893 (s 3438223 l l) (s 3438223 l l))) (e l)) (s 1048447 (e l) (e l)))))))) (s 94207 (s
  131071 (s 163819 u (s 186859 u (s 262111 u (e (s 524287 u (s 1048447 u (s 1259659 u (s 1310719 u (b 2621119
  [1171] u (s 2989759 u (b 4194271 [641] (e (s 11959039 u (d [1531,1879] (s 33554167 (s 41937919 (e (e (s
  306151423 (e (s 1073733343 (e (s 2147483647 (e (d [593,9241] l)) (e l))) (e (s 2147483647 (e l) (e l))))) (e
  (s 1073733343 (s 1760352001 (s 2147483647 l l) (s 2147483647 l l)) (s 1760352001 l (s 2147483647 l l)))))))
  (e (e (s 167751679 (s 306151423 (e l) (e l)) (s 306151423 (s 482339839 l l) (s 482339839 l l)))))) (s
  41937919 (e (e (s 306151423 l l))) (e (e (s 167751679 (s 306151423 l l) (s 306151423 l l))))))))) (e (s
  11959039 (d [1531] (e l)) (d [1531,1879] (s 41937919 l l))))))))))))))) (s 163819 (e (s 524287 u (e (e (d
  [641] (d [787] l)))))) (s 186859 (s 262111 u (s 373717 u (s 524287 (s 1048447 u (s 1048573 u (e (d [641] (d
  [2161] (d [1531] l)))))) (s 1048447 (e (s 2096893 (d [641] (d [2161] l)) (d [641] (d [2161] l)))) (e (d
  [641] l)))))) (s 262111 (e (s 524221 (s 524287 (e (s 1048573 u (s 1259659 u (s 1310719 u (d [1171] (s
  2989759 u (d [641] (e (s 11959039 (b 16777183 [1447] (e (e l)) (e (e l))) (b 16777183 [1447] (d [1879] (e
  l)) (d [1879] (e l)))))))))))) (e (s 1259659 (e (d [641] (e l))) (s 1310719 (e (d [641] (e l))) (d [1171] (s
  2989759 (d [641] l) (d [641] l))))))) (s 524287 (e (s 1048573 (s 1259659 (e (d [641] (e (d [1193] (d [761]
  l))))) (s 1310719 (e (d [641] (e (s 10485751 (e (d [761] l)) (e (d [761] l)))))) (d [1171] (s 2989759 (d
  [641] (e l)) (d [641] (e l)))))) (s 1259659 (e (d [641] (e l))) (s 1310719 (e (d [641] (e l))) (d [1171] (s
  2989759 (d [641] l) (d [641] l))))))) (e (s 1259659 (e l) (s 1310719 (e (d [641] l)) (d [1171] l))))))) (e
  (s 524287 (s 1048447 (s 1048573 (s 1259659 (s 2096893 (d [641] l) (d [641] l)) (s 1310719 (s 2096893 (d
  [641] l) (d [641] l)) (b 2096893 [1171] (s 2989759 l (d [641] l)) (s 2989759 l l)))) (s 1259659 (s 2096893
  (d [641] l) (d [641] l)) (s 1310719 (s 2096893 (d [641] l) (d [641] l)) (b 2096893 [1171] (s 2989759 l l) (s
  2989759 l l))))) (s 1048573 (s 1259659 (e l) (s 1310719 (e (d [641] l)) (b 2621119 [1171] l l))) (s 1259659
  (e l) (s 1310719 (e l) (b 2621119 [1171] l l))))) (s 1048447 (s 1259659 l (s 1310719 (s 2096893 l l) (b
  2096893 [1171] l l))) (s 1259659 l (s 1310719 l l))))))))) (s 131071 (s 163819 (e (s 524287 (e (s 1048573 (e
  (s 3438223 (s 4194271 (d [787] l) (d [787] l)) (s 4194271 (d [787] l) (d [787] l)))) (e (s 3438223 (s
  4194271 l l) (s 4194271 l l))))) (e (e l)))) (s 186859 (s 262111 (s 373717 u (s 524221 u (s 524287 u (e (e
  (s 4194271 (d [2161] l) (d [2161] l))))))) (s 373717 (s 524287 (s 1048447 (s 1048573 u (s 2096893 u (e (s
  4194271 u (e (s 11958943 u (s 12058531 u (s 16777183 u (e (b 67108351 [6451] (e (e (e (s 536866807 (d [941]
  (e l)) (d [941] (e l)))))) (e (e (e l))))))))))))) (s 1048573 (e (s 4194271 u (e (s 11958943 u (b 12058531
  [769] u (d [1531] (e (b 67108351 [6451] (e (e (e (s 536866807 (d [941] (e l)) (d [941] (e l)))))) (e (e (e
  l))))))))))) (e (s 4194271 (e (s 11958943 (b 16777183 [769,1531] (s 33554167 l l) (s 33554167 l l)) (b
  16777183 [769,1531] l l))) (e (s 11958943 (b 12058531 [769] l (b 16777183 [1531] l l)) (b 12058531 [769] l
  (b 16777183 [1531] l l)))))))) (s 1048447 (e (s 2096893 (e (s 4194271 (e l) (e l))) (e (s 4194271 (e l) (e
  l))))) (e (e l)))) (s 524287 (s 1048447 (s 1048573 (s 2096893 (e (s 4194271 (d [2161] (e l)) (d [2161] (s
  12058531 l l)))) (e (s 4194271 (d [2161] l) (d [2161] l)))) (s 2096893 (e (s 4194271 (d [2161] l) (d [2161]
  l))) (e (s 4194271 (d [2161] l) (d [2161] l))))) (s 1048573 (e (s 4194271 (d [2161] l) (d [2161] l))) (e (s
  4194271 l l)))) (s 1048447 (e (s 2096893 (e l) (e l))) (e l))))) (s 235519 (s 262111 (e (s 524221 (s 524287
  u (e (e (s 4194271 (e (d [1447] l)) (e (d [1447] l)))))) (s 524287 (e (s 1048573 u (e (s 4194271 (e (e (s
  16777183 (b 33554167 [761] l l) (b 33554167 [761] l l)))) (e (e l)))))) (e (e (s 4194271 l l)))))) (e (s
  524287 (s 1048447 (s 1048573 (s 2096893 (e (s 4194271 (e l) (e l))) (e (s 4194271 (e l) (e l)))) (s 2096893
  (e l) (e l))) (s 1048573 (e (s 4194271 l l)) (e (s 4194271 l l)))) (s 1048447 (e l) (e l))))) (s 262111 (e
  (s 524221 (s 524287 (s 942079 (s 1048573 (e (s 4194271 (e (d [1447] l)) (e (d [1447] l)))) (e (s 4194271 (e
  l) (e l)))) (s 1048573 (s 1259659 (e (s 3438223 (s 4194271 (e (d [1193,1447] l)) (e l)) (s 4194271 (e (d
  [1193,1447] l)) (e l)))) (s 1310719 (e (s 3438223 (s 4194271 (e (s 10485751 (d [1447] l) (d [1447] l))) (e
  (s 10485751 l l))) (s 4194271 (e (s 10485751 (d [1447] l) (d [1447] l))) (e (s 10485751 l l))))) (e (s
  2989759 (s 4194271 (e l) (e l)) (s 3438223 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l))))))) (s 1259659
  (e (s 3438223 (s 4194271 (e l) (e l)) (s 4194271 (e l) (e l)))) (s 1310719 (e (s 3438223 (s 4194271 (e l) (e
  l)) (s 4194271 (e l) (e l)))) (e (s 2989759 (s 4194271 l l) (s 3438223 (s 4194271 l l) (s 4194271 (e l) (e
  l))))))))) (s 942079 (e (e l)) (s 1259659 (e l) (s 1310719 (e (s 3438223 l l)) (e l))))) (s 524287 (s 942079
  (s 1048573 (e (s 4194271 l l)) (e (s 4194271 l l))) (s 1048573 (s 1259659 (e (s 3438223 l (s 4194271 l l)))
  (s 1310719 (e (s 3438223 (s 4194271 l l) (s 4194271 l l))) (e (s 2989759 l (s 3438223 l l))))) (s 1259659 (e
  (s 3438223 l l)) (s 1310719 (e (s 3438223 l l)) (e (s 2989759 l l)))))) (s 942079 (e l) (s 1259659 (e l) (s
  1310719 (e l) (e l))))))) (e (s 524287 (s 942079 (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s
  1048573 (e l) (e l))) (s 1048447 (s 1048573 (s 1259659 (s 2096893 l l) (s 1310719 (s 2096893 (s 3438223 l l)
  (s 3438223 l l)) (s 2096893 l l))) (s 1259659 (s 2096893 l l) (s 1310719 (s 2096893 l l) (s 2096893 l l))))
  (s 1048573 (s 1259659 (e l) (s 1310719 (e l) (s 2621119 l l))) (s 1259659 (e l) (s 1310719 (e l) (s 2621119
  l l)))))) (s 942079 l (s 1048447 (s 1259659 l l) (s 1259659 l l))))))))) (s 163819 (e (s 524287 (e l) (e
  l))) (s 186859 (s 262111 (s 373717 (s 524221 (s 524287 (e (s 1048573 (e (e (e l))) (e (e l)))) (e (e l))) (s
  524287 (e (s 1048573 (e (e l)) (e l))) (e (e l)))) (s 524221 (s 524287 (e (s 1048573 (e (e l)) (e l))) (e (e
  l))) (s 524287 (e (s 1048573 (e l) (e l))) (e l)))) (s 373717 (s 524287 (s 1048447 (s 1048573 (s 2096893 l
  l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)) (s 524287 (s 1048447 l l) (s 1048447 l l))))
  (s 235519 (s 262111 (e (s 524221 (s 524287 (e (s 1048573 (e l) (e l))) (e l)) (s 524287 (e (s 1048573 (e l)
  (e l))) (e l)))) (e (s 524287 (s 1048447 l l) (s 1048447 l l)))) (s 262111 (e (s 524221 (s 524287 (s 942079
  l (s 1048573 (s 1259659 l l) (s 1259659 l l))) (s 942079 l l)) (s 524287 (s 942079 l l) (s 942079 l l)))) (e
  (s 524287 (s 942079 l l) (s 942079 l l))))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_68 : chk tree_68 (Frame.mk [62983,9343,8191,7873,127,73,37,31,23,19,3,313,157,79,13,7] [20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [62983,9343,8191,23] 373181116749760434711802897917542400 186892568871130429652131931701610781 1 62983) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_69 : T :=
  (s 81919 (s 94207 (s 131071 (s 262111 (e (s 524221 u (s 524287 u (s 655351 u (e (e (b 4194271 [641] u (e (s
  16123903 (e (d [761] (s 67108351 (e (s 167770111 l l)) (e l)))) (e (d [761] (s 67108351 (e l) (e
  l))))))))))))) (e (s 524287 (s 655351 (s 1048447 u (s 1048573 u (e (b 4194271 [641] (s 5242807 (e (s
  10485613 (s 16123903 u (b 16777183 [1531] u (s 33554167 u (e (e (e (s 306151423 (e (e (s 2147483647 l l)))
  (s 612228103 (e (s 2147483647 l l)) (e (s 1760352001 l l)))))))))) (s 16123903 (b 16777183 [1531] u (s
  33554167 (e (e (e (s 306151423 (e (s 1073733343 (d [17737] l) (d [17737] l))) (s 612228103 (s 1073733343 l
  l) (s 1073733343 l l)))))) (e (e (e (s 306151423 (e l) (s 612228103 l l))))))) (b 16777183 [1531] (s
  33554167 (e (e (e (s 306151423 (e (s 1073733343 (e l) (e l))) (s 612228103 (s 1073733343 l l) (s 1073733343
  l l)))))) (e (e (e (s 306151423 (e l) (s 612228103 l l)))))) (s 33554167 (e (e (e l))) (e (e l))))))) (e (s
  16123903 (b 16777183 [1531] (s 33554167 (e (e l)) (e (e l))) (s 33554167 (e (e l)) (e l))) (b 16777183
  [1531] (s 33554167 (e (e l)) (e l)) (s 33554167 (e l) (e l)))))) (s 5242807 (e (s 10485613 (s 16123903 (b
  16777183 [1531] (e (s 67108351 (e l) (e l))) (e (s 67108351 (e l) (e l)))) (b 16777183 [1531] (e (s 67108351
  (e l) (e l))) (e (s 67108351 l l)))) (s 16123903 (b 16777183 [1531] (e (s 67108351 l l)) (e (s 67108351 l
  l))) (b 16777183 [1531] (e (s 67108351 l l)) (e (s 67108351 l l)))))) (e (s 16123903 (b 16777183 [1531] (e
  (s 67108351 l l)) (e l)) (b 16777183 [1531] (e l) (e l))))))))) (s 1048447 (s 1048573 (s 2096893 u (d [641]
  (s 4194271 u (e (s 16123903 (e (e (s 67108351 (e (s 167770111 (s 306151423 l l) (s 306151423 l l))) (e (s
  167770111 l l))))) (e (e (s 67108351 (e l) (e l))))))))) (s 2096893 (d [641] (s 4194271 (e (s 16123903 (s
  16777183 (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l))) (s 16777183 (s 33554167 (e l) (e l)) (s 33554167
  (e l) (e l))))) (e (s 16123903 (s 16777183 (e l) (e l)) (s 16777183 (e l) (e l)))))) (d [641] (s 4194271 (e
  (s 16123903 (s 16777183 l l) (s 16777183 l l))) (e (s 16123903 l l)))))) (s 1048573 (e (b 4194271 [641] (e
  (s 16123903 (d [1531] l) (d [1531] l))) (e (s 16123903 l l)))) (e (b 4194271 [641] (e l) (e l)))))) (s
  655351 (s 1048447 (e (s 2096893 (d [641] (s 4194271 (s 5242807 (e (s 10485613 (s 16123903 (e l) (e l)) (s
  16123903 (e l) (e l)))) (e (s 16123903 l l))) (s 5242807 (e (s 10485613 (s 16123903 l l) (s 16123903 l l)))
  (e (s 16123903 l l))))) (d [641] (s 4194271 (s 5242807 (e (s 10485613 (s 16123903 l l) (s 16123903 l l))) (e
  l)) (s 5242807 (e l) (e l)))))) (e (d [641] (s 4194271 (s 5242807 l l) (s 5242807 l l))))) (s 1048447 (e (s
  2096893 (d [641] (s 4194271 (e l) (e l))) (d [641] l))) (e (d [641] l))))))) (s 262111 (e (s 524221 (s
  524287 (s 655351 (s 1048573 (e (d [641] (s 5242807 (e l) (e l)))) (e (d [641] (s 5242807 l l)))) (s 1048573
  (e (d [641] l)) (e (d [641] l)))) (s 655351 (e (e l)) (e (e l)))) (s 524287 (s 655351 (s 1048573 (e (d [641]
  l)) (e (d [641] l))) (s 1048573 (e (d [641] l)) (e l))) (s 655351 (e (e l)) (e l))))) (e (s 524287 (s 655351
  (s 1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 (s 1048573 (s
  2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l)))) (s 655351 (s 1048447 l l) (s 1048447 l l)))))) (s
  131071 (s 262111 (e (s 524221 (s 524287 (s 655351 (s 1048573 (e (s 2897263 l (s 3438223 l l))) (e (s 2897263
  l l))) (s 1048573 (e (s 2897263 l l)) (e l))) (s 655351 (e (e l)) (e (e l)))) (s 524287 (s 655351 (s 1048573
  (e (s 2897263 l l)) (e l)) (s 1048573 (e l) (e l))) (s 655351 (e l) (e l))))) (e (s 524287 (s 655351 (s
  1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 (s 1048573 (s
  2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l)))) (s 655351 (s 1048447 l l) (s 1048447 l l))))) (s
  262111 (e (s 524221 (s 524287 (s 655351 (s 1048573 l l) (s 1048573 l l)) (s 655351 l l)) (s 524287 (s 655351
  (s 1048573 l l) (s 1048573 l l)) (s 655351 l l)))) (e (s 524287 (s 655351 l l) l))))) (s 94207 (s 131071 (s
  163819 (e (s 524287 (e (s 1048573 (e l) (e l))) (e l))) (s 186859 (s 262111 (s 373717 (s 524221 (s 524287 (e
  (s 1048573 u (e (b 4194271 [641] (e (s 11958943 (s 16123903 (b 16777183 [1447] (s 33554167 (e (e (e (e l))))
  (e (e (e l)))) (s 33554167 (e (e l)) (e (e l)))) (b 16777183 [1447] (s 33554167 (e (e l)) (e (e l))) (s
  33554167 (e (e l)) (e l)))) (s 16123903 (b 16777183 [1447] (s 33554167 (e (e l)) (e (e l))) (s 33554167 (e
  l) (e l))) (b 16777183 [1447] (s 33554167 (e l) (e l)) (s 33554167 (e l) (e l)))))) (e (s 11958943 (s
  16123903 (b 16777183 [1447] (e (s 67108351 l l)) (e l)) (b 16777183 [1447] (e l) (e l))) (s 16123903 (b
  16777183 [1447] (e l) (e l)) (b 16777183 [1447] (e l) (e l))))))))) (e (e (b 4194271 [641] l l)))) (s 524287
  (e (s 1048573 (e (b 4194271 [641] (e (s 11958943 l l)) (e l))) (e (b 4194271 [641] (e l) (e l))))) (e (e (b
  4194271 [641] l l))))) (s 524221 (s 524287 (e (s 1048573 (e (b 4194271 [641] (d [2161] l) (d [2161] l))) (e
  (b 4194271 [641] l l)))) (e (e l))) (s 524287 (e (s 1048573 (e (b 4194271 [641] l l)) (e (b 4194271 [641] l
  l)))) (e (e l))))) (s 373717 (s 524287 (s 1048447 (s 1048573 (s 2096893 (d [641] l) (d [641] l)) (s 2096893
  (d [641] l) (d [641] l))) (s 1048573 (e (b 4194271 [641] l l)) (e l))) (s 1048447 (e l) (e l))) (s 524287 (s
  1048447 (s 1048573 (s 2096893 l l) (s 2096893 l l)) (s 1048573 (e l) (e l))) (s 1048447 l l)))) (s 262111 (e
  (s 524221 (s 524287 (e (s 1048573 (s 1310719 (e l) (d [1171] l)) (s 1310719 (e l) (d [1171] l)))) (e (s
  1310719 l l))) (s 524287 (e (s 1048573 (s 1310719 (e l) (d [1171] l)) (s 1310719 (e l) (d [1171] l)))) (e
  l)))) (e (s 524287 (s 1048447 l l) (s 1048447 l l)))))) (s 163819 (e (s 524287 (e l) l)) (s 186859 (s 262111
  (s 373717 (s 524221 (s 524287 (e (s 1048573 (e l) (e l))) (e l)) (s 524287 (e l) (e l))) (s 524221 (s 524287
  (e l) (e l)) (s 524287 (e l) (e l)))) (s 373717 (s 524287 (s 1048447 l l) l) (s 524287 (s 1048447 l l) l)))
  (s 262111 (e (s 524221 (s 524287 (e l) l) (s 524287 (e l) l))) (e (s 524287 l l)))))) (s 131071 (s 163819 (e
  (s 524287 (e l) l)) (s 186859 (s 262111 (s 373717 (s 524221 (s 524287 (e (s 1048573 (e l) (e l))) (e l)) (s
  524287 (e l) (e l))) (s 524221 (s 524287 (e l) (e l)) (s 524287 (e l) (e l)))) (s 373717 (s 524287 (s
  1048447 l l) l) (s 524287 (s 1048447 l l) l))) (s 235519 (s 262111 (e (s 524221 (s 524287 (e l) (e l)) (s
  524287 (e l) (e l)))) (e (s 524287 (s 1048447 l l) l))) (s 262111 (e (s 524221 (s 524287 (s 942079 l l) l)
  (s 524287 (s 942079 l l) l))) (e (s 524287 l l)))))) (s 163819 (e (s 524287 l l)) (s 186859 (s 262111 (s
  373717 (s 524221 l l) (s 524221 l l)) (s 373717 l l)) (s 235519 (s 262111 (e l) (e l)) (s 262111 (e l) (e
  l))))))))

set_option maxHeartbeats 40000000 in
private theorem ok_69 : chk tree_69 (Frame.mk [9343,8191,7873,127,73,37,31,23,19,3,313,157,79,13,7] [62983,20479,16381,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [9343,8191,7873,23] 5925014555280078031115884953600 2967349425577226071354681925307 1 62983) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_70 : T :=
  (s 16381 (s 20479 (s 26863 u (e (s 62983 (s 94207 (s 131071 u (s 149503 u (e (s 524287 (e (s 1048573 (e (d
  [641] (e l))) (e (d [641] l)))) (e (e l)))))) (s 131071 (s 149503 (e (s 524287 u (e (e (s 4194271 (e (e l))
  (e (s 12058531 l l))))))) (e (s 429823 (s 524287 (e (s 1048573 (e (s 3438583 (s 4194271 (e l) (e l)) (s
  4194271 l l))) (e (s 3438583 l l)))) (e (e l))) (s 524287 (e (s 1048573 (e (s 4194271 l l)) (e (s 4194271 l
  l)))) (e (e l)))))) (s 149503 (e (s 524287 (e (s 1048573 (e l) (e l))) (e (e l)))) (e (s 429823 (s 524287 (e
  l) (e l)) (s 524287 (e l) (e l))))))) (s 94207 (s 131071 (s 149503 (e (s 524287 (e (s 1048573 (e (b 4194271
  [641] l l)) (e (b 4194271 [641] l l)))) (e (e l)))) (e (s 524287 (e (s 1048573 (s 1149457 l (e l)) (s
  1149457 l (e l)))) (e l)))) (s 149503 (e (s 524287 (e l) (e l))) (e (s 524287 (e l) l)))) (s 131071 (s
  149503 (e (s 524287 (e l) (e l))) (e (s 429823 (s 524287 l l) (s 524287 (e l) l)))) (s 149503 (e (s 524287 l
  l)) (e (s 429823 l l)))))))) (s 26863 (e (s 62983 (s 81919 (s 131071 (e (e (s 524287 (s 655351 (s 1048573 (e
  (s 4194271 l l)) (e (s 4194271 l l))) (s 1048573 (e (s 4194271 l l)) (e (s 4194271 l l)))) (s 655351 (e (e
  l)) (e (e l)))))) (e (e (s 524287 (s 655351 (s 1048573 l l) (s 1048573 l l)) (s 655351 l l))))) (s 131071 (e
  (s 327619 (s 524287 (e l) l) (s 524287 (e l) l))) (e (s 327619 l (s 524287 l l))))) (s 81919 (s 131071 (e (e
  (s 524287 l l))) (e (e l))) (s 131071 (e (s 327619 l (s 524287 l l))) (e l))))) (e (s 62983 (s 81919 (s
  94207 (s 131071 (s 149503 (e (s 524287 l l)) (e (s 524287 l l))) (s 149503 (e (s 524287 l l)) (e l))) (s
  131071 (s 149503 (e (s 524287 l l)) (e (s 429823 l l))) (s 149503 (e l) (e l)))) (s 94207 (s 131071 (s
  149503 (e (s 327619 l (s 524287 l l))) (e (s 327619 l l))) (s 149503 (e l) (e l))) (s 131071 (s 149503 (s
  235519 l (s 327619 l l)) (s 235519 l (s 327619 l l))) (s 149503 (s 235519 l l) (s 235519 l l))))) (s 81919
  (s 94207 (s 131071 (s 149503 (e (s 524287 l l)) (e l)) (s 149503 (e l) (e l))) (s 131071 (s 149503 (e l) (e
  l)) (s 149503 (e l) (e l)))) (s 94207 (s 131071 (s 149503 (e l) (e l)) (s 149503 (e l) (e l))) (s 131071 (s
  149503 (s 235519 l l) (s 235519 l l)) (s 149503 l l)))))))) (s 20479 (s 26863 (e (s 62983 (e (s 131071 (s
  262111 (e l) (e l)) (s 262111 l l))) (e (s 131071 (s 262111 l l) (s 262111 l l))))) (e (s 62983 (s 94207 (s
  131071 (s 149503 (s 262111 (e l) (e l)) (s 262111 l l)) (s 149503 (s 262111 l l) (s 262111 l l))) (s 131071
  (s 149503 (s 262111 l l) (s 262111 l l)) (s 149503 l l))) (s 94207 (s 131071 (s 149503 (s 262111 l l) (s
  262111 l l)) l) (s 131071 (s 149503 l l) l))))) (s 26863 (e (s 62983 (s 81919 (s 131071 (s 262111 l l) l) (s
  131071 l l)) (s 81919 (s 131071 l l) (s 131071 l l)))) (e (s 62983 (s 81919 (s 94207 (s 131071 l l) (s
  131071 l l)) (s 94207 (s 131071 l l) (s 131071 l l))) (s 81919 (s 94207 l l) (s 94207 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_70 : chk tree_70 (Frame.mk [8191,7873,127,73,37,31,23,19,3,313,157,79,13,7] [9343,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [8191,7873,73,23] 634098304289391912576614400 317601351340814093048772549 1 9343) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_71 : T :=
  (s 9343 (e (s 20479 (e (s 62983 (s 94207 (s 131071 l l) (s 131071 l l)) (s 94207 (s 131071 l l) (s 131071 l
  l)))) (e (s 62983 (s 81919 l l) (s 81919 l l))))) (e (s 20479 (s 26863 (e l) (e l)) (s 26863 l (e l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_71 : chk tree_71 (Frame.mk [7873,127,73,37,31,23,19,3,313,157,79,13,7] [8191,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [7873,73,23] 77404578160326161203200 38774429415311206574139 1 8191) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_72 : T :=
  (s 8191 (s 9343 (s 10159 (s 16381 (e (s 45631 u (s 63487 u (s 94207 u (s 131071 u (s 253951 u (e (s 524287
  (s 629857 u (s 730111 u (b 1048573 [683] u (e (s 3438223 u (d [587,1567] (e (s 16249951 u (s 16777183 u (s
  32505793 (s 33548287 u (e (e (d [1381] (s 306151423 (d [2473,12671] (e l)) (d [2473,12671] (s 880185343 l
  l))))))) (s 33548287 (d [1303] (s 106584943 (e (e (e (d [1483,14633] l)))) (s 115893871 (e (s 306151423 (e
  (d [1483] (s 2147483647 l l))) (e (d [1483] l)))) (s 161243647 (s 306151423 (d [2053] (d [1483] (s
  2147483647 l l))) (d [2053] (s 880185343 l (d [1483] l)))) (s 186908671 (s 306151423 (d [4111] (d [1483] (b
  2147483647 [1723] l l))) (d [4111] (d [1483] l))) (s 260046847 (s 306151423 (e (d [1483] (s 2147483647 l
  l))) (e (s 880185343 l (d [1483] l)))) (s 306151423 (d [4409] (s 644974591 (d [1483] l) (d [1483] l))) (d
  [1951,4409] (s 644974591 (s 880185343 l l) (s 880185343 l l)))))))))) (d [1303,4027] (s 106584943 (d [1381]
  (d [12671] l)) (s 115893871 (d [1381] l) (b 161243647 [1381] (s 306151423 l l) (s 186908671 (s 306151423 l
  l) (s 260046847 (s 306151423 l l) (s 306151423 l l)))))))))))))))))) (s 629857 (e (e (s 3438223 (e (e (e (b
  33548287 [5059] (e (e (e l))) (e (e l)))))) (e (e (e l)))))) (s 730111 (e (e (d [587] (e (e l))))) (d [683]
  (e (s 3438223 (d [587,1567] l) (d [587,1567] l)))))))))))))) (e (s 45631 (e (s 131071 (s 262111 (e l) (e l))
  (s 262111 l l))) (s 63487 (s 94207 (s 131071 (s 262111 (e (s 524221 (s 524287 (e l) l) (s 524287 (e l) l)))
  (e (s 524287 l l))) (s 262111 (e l) (e l))) (s 131071 (s 262111 (e l) (e l)) (s 262111 l l))) (s 94207 (s
  131071 (s 253951 (s 262111 (s 507901 l l) (s 507901 l l)) (s 262111 (e l) (e l))) (s 253951 l l)) (s 131071
  (s 253951 l l) (s 253951 l l))))))) (s 16381 (s 20479 (e (s 45631 (e (s 131071 (e (e (s 524287 (e l) (e
  l)))) (e (e l)))) (s 63487 (s 94207 (s 131071 (e (e (s 524287 (e l) (e l)))) (e (e (s 524287 (e l) l)))) (s
  131071 (e (e (s 524287 (e l) l))) (e (e l)))) (s 94207 (s 131071 (s 253951 (e (s 507901 (s 524287 (e l) l)
  (s 524287 (e l) l))) (e (s 524287 l l))) (s 253951 (e l) (e l))) (s 131071 (s 253951 (e l) (s 362203 l (s
  524287 l l))) (s 253951 (e l) (s 362203 l l))))))) (s 29209 (e (s 58417 (s 63487 (s 116833 (s 131071 (e (e
  (s 524287 (e l) (e l)))) (e (e l))) (s 131071 (e (e (s 524287 l l))) (e (e l)))) (s 116833 (s 131071 (s
  253951 (e l) (e l)) (s 253951 l l)) (s 131071 (s 253951 (e l) (e l)) (s 253951 l l)))) (s 63487 (e (s 131071
  (e (e l)) (e l))) (e (s 131071 (s 253951 l l) (s 253951 l l)))))) (s 39679 (e (s 79357 (s 94207 (s 131071 (e
  (e l)) (e l)) (s 131071 (e l) (e l))) (s 94207 (s 131071 (e l) (e l)) (s 131071 (e l) (e l))))) (s 40639 (s
  45631 (e (s 131071 (e l) (e l))) (s 63487 (s 94207 (s 131071 (e (e l)) (e l)) (s 131071 (e (e l)) (e l))) (s
  94207 (s 131071 (s 253951 l l) (s 253951 l l)) (s 131071 (s 253951 l l) (s 253951 l l))))) (s 45631 (s 81919
  (s 131071 (e l) (e l)) (s 131071 (s 186859 l l) (s 186859 l l))) (s 63487 (s 81919 (s 94207 (s 131071 (e (e
  l)) (e l)) (s 131071 (e l) (e l))) (s 94207 (s 131071 (s 186859 (e l) (s 327619 l l)) (s 186859 l l)) (s
  131071 (s 186859 l (s 235519 l l)) (s 186859 l l)))) (s 81919 (s 94207 (s 131071 (s 253951 l l) (s 253951 l
  l)) (s 131071 (s 253951 l l) (s 253951 l l))) (s 94207 (s 131071 (s 186859 l l) (s 186859 l l)) (s 131071 (s
  186859 l l) l))))))))) (s 20479 (e (s 45631 (e (s 131071 (s 262111 l l) l)) (s 63487 (s 94207 (s 131071 (s
  262111 l l) (s 262111 l l)) (s 131071 (s 262111 l l) (s 262111 l l))) (s 94207 (s 131071 (s 253951 l l) l)
  (s 131071 (s 253951 l l) l))))) (s 29209 (e (s 58417 (s 63487 (s 116833 (s 131071 l l) (s 131071 l l)) (s
  116833 l l)) (s 63487 (e l) (e l)))) (s 39679 (e (s 79357 (s 94207 (s 131071 l l) (s 131071 l l)) (s 94207
  (s 131071 l l) (s 131071 l l)))) (s 40639 (s 45631 (e (s 131071 l l)) (s 63487 (s 94207 (s 131071 l l) (s
  131071 l l)) (s 94207 l l))) (s 45631 (s 81919 (s 131071 l l) (s 131071 l l)) (s 63487 (s 81919 (s 94207 (s
  131071 l l) (s 131071 l l)) (s 94207 (s 131071 l l) (s 131071 l l))) (s 81919 (s 94207 l l) (s 94207 l
  l)))))))))) (s 10159 (s 16381 (s 26863 (e (s 63487 (e (s 131071 (e l) (e l))) (e (s 131071 (s 253951 l l)
  l)))) (s 45631 (e (s 131071 l l)) (s 63487 (s 94207 (s 131071 (s 149503 (e l) (e l)) l) (s 131071 (s 149503
  l l) l)) (s 94207 (s 131071 l l) (s 131071 l l))))) (s 26863 (e (s 63487 (e l) (e l))) (s 45631 (e l) (s
  63487 (s 94207 l l) (s 94207 l l))))) (s 16381 (s 18541 (s 20479 (e (s 45631 (e (s 131071 (e l) l)) (s 63487
  (s 94207 (s 131071 (e l) (e l)) (s 131071 (e l) l)) (s 94207 (s 131071 (s 253951 l l) l) (s 131071 l l)))))
  (s 39679 (e (s 79357 (s 94207 l l) (s 94207 l l))) (s 45631 (s 81919 l l) (s 63487 (s 81919 (s 94207 l l) (s
  94207 l l)) (s 81919 l l))))) (s 20479 (s 26863 (e (s 63487 (e (s 131071 l l)) (e l))) (s 45631 (s 74167 l
  (s 131071 l l)) (s 63487 (s 74167 (s 94207 l l) (s 94207 (s 131071 l l) (s 131071 l l))) (s 74167 (s 94207 l
  l) (s 94207 l l))))) (s 26863 (s 39679 (e l) (s 40639 (s 63487 (e l) (e l)) (s 63487 (s 81919 l l) (s 81919
  l l)))) (s 29209 (e l) (s 39679 (s 74167 l l) (s 40639 (s 45631 (e l) (s 63487 l l)) (s 45259 l (s 45631 (s
  74167 l l) (s 63487 (s 74167 l l) (s 74167 l l)))))))))) (s 18541 (s 20479 (e (s 45631 (e l) (s 63487 (s
  94207 l l) (s 94207 l l)))) (s 39679 (e l) (s 45631 l (s 63487 l l)))) (s 20479 (s 26863 (e (s 63487 (e l)
  (e l))) (s 45631 (s 74167 l l) (s 63487 l l))) (s 26863 (s 39679 l (s 40639 l (s 63487 l l))) (s 29209 (e l)
  (s 39679 (s 74167 l l) (s 40639 (s 45631 l l) (s 45259 l (s 45631 l (s 63487 l l)))))))))))) (s 9343 (s
  10159 (e (e (s 45631 l (s 63487 l l)))) (e (s 20479 (e (s 45631 l (s 63487 l l))) (s 29209 l (s 39679 l
  l))))) (s 10159 (e (s 26863 l (s 45631 l l))) (s 18541 (s 20479 (e l) (s 39679 l l)) (s 20479 (s 26863 l (s
  45631 l l)) (s 26863 l (s 29209 l l)))))))

set_option maxHeartbeats 40000000 in
private theorem ok_72 : chk tree_72 (Frame.mk [127,73,37,31,23,19,3,313,157,79,13,7] [7873,7129,5839,5119,3967,2851,2539,1471,1459,1279,991,919,619,367,229,61,11,5] [127,73,31,23] 9830401087163596800 4924987859178357243 1 7873) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_73 : T :=
  (s 229 (e (s 457 (e (s 991 (e (e (e (s 7927 (s 8191 (s 9343 (s 16381 (e (e l)) (e l)) (s 16381 (e l) (e l)))
  (s 9343 (e l) (e l))) (s 8191 (s 9343 (s 16381 (e l) (e l)) (s 16381 l l)) (s 9343 l l)))))) (e (e (s 3967
  (e l) (e l)))))) (e (s 991 (s 1831 (e l) (e l)) (s 1831 l l))))) (s 367 (s 619 (s 733 (s 1237 (e (s 2473 (e
  (s 8191 l l)) (e l))) (e (e l))) (s 1237 (e l) (e l))) (s 733 (s 991 (s 1279 (e (s 2557 (e (s 5113 (s 7927 l
  l) (s 7927 l l))) (e l))) (s 1459 (e (s 2917 (e l) (e l))) (e (s 5119 l l)))) (s 1279 (e (s 2557 (s 3967 l
  l) (s 3967 l l))) (s 1459 (e l) (e l)))) (s 991 (s 1279 (e l) (s 1459 l (e l))) (s 1279 (e l) (s 1459 l (e
  l)))))) (s 619 (e l) (s 919 l (s 991 (s 1279 l l) (s 1279 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_73 : chk tree_73 (Frame.mk [73,37,31,23,19,3,313,157,79,13,7] [127,61,11,5] [73,31,23] 76800008493465600 38779431962034309 1 127) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_74 : T :=
  (s 127 (s 229 (e (s 457 (e (s 991 (e l) (e l))) (e l))) (s 367 (s 619 (s 733 (s 1237 l l) (s 1237 l l)) (s
  733 (s 739 (s 991 l l) (s 991 (s 1279 l l) (s 1279 l l))) (s 739 (s 991 l l) (s 991 l l)))) (s 619 l (s 739
  l (s 919 l l))))) (s 229 (e l) (s 367 (s 619 l l) (s 619 l l))))

set_option maxHeartbeats 40000000 in
private theorem ok_74 : chk tree_74 (Frame.mk [37,31,23,19,3,313,157,79,13,7] [73,61,11,5] [37,31,23] 1037837952614400 531225095370333 1 73) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_75 : T :=
  (s 61 (e (s 127 (s 151 (s 229 (e (s 457 (s 487 (e l) (e l)) (s 487 (e l) (e l)))) (s 367 (s 487 (s 733 (s
  1279 l l) (s 1279 l l)) (s 733 l l)) (s 487 (s 919 l l) (s 919 l l)))) (s 229 (e l) (s 367 (s 379 l (s 487 l
  l)) (s 379 l (s 487 l l))))) (s 151 (s 229 l (s 367 l l)) (s 229 l (s 367 l l))))) (e (s 127 (s 151 (s 229 l
  (s 367 l l)) (s 229 l (s 367 l l))) (s 151 (s 229 l l) (s 229 l l)))))

set_option maxHeartbeats 40000000 in
private theorem ok_75 : chk tree_75 (Frame.mk [31,23,19,3,313,157,79,13,7] [37,11,5] [31,23,19] 27311525068800 14357435010009 1 37) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_76 : T :=
  (s 37 (e (s 73 (s 127 (s 229 l (s 367 l l)) (s 229 l l)) (s 127 (s 229 l l) l))) (e (s 127 l l)))

set_option maxHeartbeats 40000000 in
private theorem ok_76 : chk tree_76 (Frame.mk [23,19,3,313,157,79,13,7] [31,11,5] [23,19] 853485158400 463143064839 1 31) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_77 : T :=
  (s 29 (s 31 (s 37 (s 61 (s 73 (s 127 u (e (s 463 u (s 487 u (e (e (s 1951 (e (e (s 8191 u (s 8467 (s 15607 u
  (e (e (e (s 131071 u (s 249727 u (e (s 524287 u (d [967] (e (s 3995647 (s 4335103 (d [2647] (e l)) (d [2647]
  l)) (s 4335103 (e l) (e l))))))))))))) (s 9343 (s 15607 u (e (e (e (s 131071 (s 249727 (e (s 524287 u (e (s
  1900543 u (e (s 4194271 u (s 4335151 u (e (e (s 17340607 (e (s 67108351 l l)) (e (s 67108351 l l))))))))))))
  (e (s 524287 (d [967] (s 1048573 (s 1900543 (e (s 3995647 (s 4194271 (d [2647] (e (e (s 33554167 (e l) (e
  l))))) (d [2647] (e (e l)))) (s 4194271 (e (e (e l))) (e (e l))))) (e (s 3995647 (s 4194271 (s 4335151 (d
  [2647] (s 8670301 (e l) (e l))) (d [2647] (e l))) (s 4335151 (d [2647] (s 8670301 (e l) (e l))) (d [2647] (e
  l)))) (s 4194271 (s 4335151 (e (s 8670301 (e l) (e l))) (e (e l))) (s 4335151 (e l) (e l)))))) (s 1900543 (e
  (s 3995647 (s 4194271 (d [2647] l) (d [2647] l)) (s 4194271 (e l) (e l)))) (e (s 3995647 (s 4194271 (s
  4335151 l (d [2647] l)) (s 4335151 l (d [2647] l))) (s 4194271 (s 4335151 l (e l)) (s 4335151 l (e l))))))))
  (d [967] (s 1900543 (e l) (e l)))))) (s 249727 (e (s 524287 (e (s 1048573 (s 1900543 l l) (s 1900543 l l)))
  (e l))) (e (s 524287 (d [967] l) l)))))))) (s 15607 (e (s 33871 (e (s 67741 (s 131071 (e (s 499423 (s 524287
  u (s 541927 u (e (e (s 4194271 (e (e l)) (e l)))))) (s 524287 (s 541927 u (s 1048573 u (e (s 4194271 (e (e
  l)) (e (e l)))))) (s 541927 (e (e (s 4194271 (e l) (e l)))) (e (e l)))))) (e (s 499423 (s 524287 (s 541927
  (s 1048573 (e l) (e l)) (s 1048573 l l)) l) (s 524287 (s 541927 (s 1048573 l l) (s 1048573 l l)) l)))) (s
  131071 (e (s 270967 (s 499423 (s 524287 (e l) l) (s 524287 (e l) l)) (s 499423 (s 524287 l l) (s 524287 l
  l)))) (e l)))) (e (s 131071 (s 149503 (e l) (e l)) l)))) (e (s 33871 (e (s 67741 (s 131071 l l) (s 131071 l
  l))) (e (s 131071 l l)))))))))) (e (e (s 8191 (s 8467 (s 16381 (s 31231 l l) (s 31231 l l)) (s 9343 (s 16381
  (s 31231 l l) (s 31231 l l)) (s 16381 (s 31231 l l) (s 31231 l l)))) (s 8467 l (s 9343 (e l) (e
  l))))))))))))) (s 127 (e (s 463 (s 487 (e (e (e (e l)))) (e (e (s 1951 (e l) (e l))))) (s 487 (e (e (e l)))
  (e (e l))))) (e (s 463 l l)))) (s 73 (s 127 (e (s 463 (e (s 991 (e l) (e l))) (e (s 991 l l)))) (e (s 463 l
  l))) (s 127 (e (s 463 l l)) (e l)))) (s 61 (e (s 127 (s 151 (e (s 463 l l)) (e l)) (s 151 l l))) (e (s 127
  (s 151 l l) l)))) (s 37 (e (s 73 (s 127 l l) (s 127 l l))) (e l))) (s 31 (s 37 (s 47 (s 61 (s 73 (s 127 (e
  (s 487 (s 751 (s 1279 (e (s 2557 (e (s 5113 (s 6007 (s 8191 (s 9343 (s 15583 (s 16381 (e (s 40903 l l)) (e
  l)) (s 16381 (e l) (e l))) (s 15583 (s 16381 (s 18541 (e l) (e l)) (s 18541 l (e l))) (s 16381 (s 18541 l (e
  l)) (s 18541 l (e l))))) (s 9343 (s 15583 (e l) (e l)) (s 15583 l l))) (s 8191 (s 9343 (s 15583 (s 16381 (e
  l) (e l)) (s 16381 (e l) (e l))) (s 15583 (s 16381 (s 18541 l l) (s 18541 l l)) (s 16381 l l))) (s 9343 (s
  15583 l l) (s 15583 l l)))) (s 6007 (s 8191 (s 9343 (s 15583 (s 16381 (e l) (e l)) (s 16381 (e l) (e l))) (s
  15583 (s 16381 l l) (s 16381 l l))) (s 9343 (s 15583 l l) (s 15583 l l))) (s 8191 (s 9343 (s 15583 l l) (s
  15583 l l)) (s 9343 (s 15583 l l) (s 15583 l l)))))) (e (s 6007 (s 8191 (s 9343 l l) l) (s 8191 (s 9343 l l)
  l))))) (s 1459 (e (s 2917 (e (s 6007 (s 8191 (s 15583 l l) l) (s 8191 (s 15583 l l) l))) (e (s 6007 (s 8191
  l l) (s 8191 l l))))) (s 2539 (e (s 5077 (s 6007 (s 8191 l l) (s 8191 l l)) (s 6007 l l))) (e (s 5119 (s
  6007 l l) (s 5839 l l)))))) (s 1279 (e (s 2557 (e (s 5113 (s 8191 l l) (s 8191 l l))) (e l))) (s 1459 (e (s
  2917 (e l) (e l))) (s 1879 (e l) (s 2539 (e l) (e l)))))) (s 751 (s 1279 (s 1951 (s 2557 (e l) (e l)) (s
  2557 (e l) (e l))) (s 1459 (s 1951 (s 2917 l l) (s 2917 l l)) (s 1951 (s 2539 l (e l)) (s 2539 l (e l)))))
  (s 1279 (s 1951 (s 2557 l l) (s 2557 l l)) (s 1459 (s 1951 l l) (s 1879 l (s 1951 l l))))))) (e (s 487 (s
  751 l l) (s 751 l l)))) (s 127 (e (s 487 (s 739 l l) (s 739 l l))) (e (s 487 l l)))) (s 73 (s 127 (e (e l))
  (e (e l))) (s 127 (e (e l)) (e l)))) (s 59 (s 61 (s 73 (s 127 (e (s 487 (e (e l)) (e l))) (e (s 487 l l)))
  (s 127 (e (s 487 l l)) (e l))) (s 73 (s 127 (e (e l)) (e l)) (s 127 (e l) (e l)))) (s 61 (s 73 (s 127 (s 191
  (e (s 487 l l)) (s 239 (e l) (s 383 l l))) (s 191 (e l) (s 239 l l))) (s 127 (s 191 (e l) (s 239 l (s 383 l
  l))) (s 191 l l))) (s 73 (s 127 (s 191 (e l) (s 239 l l)) (s 191 l l)) (s 127 (s 191 l l) l))))) (s 47 (s 61
  (e (s 127 (s 151 (e l) (e l)) (s 151 l l))) (e (s 127 (s 151 l l) l))) (s 59 (s 61 (e (s 127 (s 151 l l) l))
  (e (s 127 l l))) (s 61 (s 113 (s 127 l l) (s 127 (s 151 l l) l)) (s 113 l (s 127 l l)))))) (s 37 (s 47 (s 73
  (s 127 (e l) l) (s 127 l l)) (s 59 l (s 73 (s 127 l l) (s 127 l l)))) (s 47 (e l) (s 59 l (s 113 l l))))))

set_option maxHeartbeats 40000000 in
private theorem ok_77 : chk tree_77 (Frame.mk [19,3,313,157,79,13,7] [23,11,5] [19,3] 35561881600 20136654993 1 23) = true := by
  decide +kernel
set_option maxRecDepth 200000 in
private def tree_78 : T :=
  (s 23 (s 31 (e (s 61 (e (s 127 l l)) (e l))) (e l)) (s 29 (s 31 (e (s 61 (e l) (e l))) l) (s 31 (s 47 (s 61
  (e l) (e l)) (s 59 l (s 61 (e l) (e l)))) (s 47 l l))))

set_option maxHeartbeats 40000000 in
private theorem ok_78 : chk tree_78 (Frame.mk [3,313,157,79,13,7] [19,11,5] [3] 1778094080 1059823947 2 19) = true := by
  decide +kernel

end Chunks

-- Section 8. The step proof.

private theorem led_of_sub {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    {R : ℕ} (hR : R ∣ 2 ^ m + 1) {r k : ℕ} (hRk : 5 ^ r ∣ R)
    {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hXk : 5 ^ k ∣ succProd X)
    (hrk : r + k ≤ 4) :
    ∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ X) → ¬ 5 ^ (4 - r - k + 1) ∣ ∏ q ∈ T, (q + 1) := by
  intro T hTP hTX hTd
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  have hsub : T ∪ X.toFinset ⊆ P := Finset.union_subset hTP fun x hx => hXP x (List.mem_toFinset.mp hx)
  have hprod : ∏ q ∈ T ∪ X.toFinset, (q + 1) = (∏ q ∈ T, (q + 1)) * succProd X := by
    rw [Finset.prod_union hdisj, succProd_eq hXn]
  have h5all : 5 ^ (4 + 1) ∣ R * (1 + 5 ^ 4) * ∏ q ∈ T ∪ X.toFinset, (q + 1) := by
    rw [hprod]
    have h1 := Nat.mul_dvd_mul hRk (Nat.mul_dvd_mul hTd hXk)
    rw [← pow_add, ← pow_add, show r + (4 - r - k + 1 + k) = 4 + 1 by omega] at h1
    have h2 : R * ((∏ q ∈ T, (q + 1)) * succProd X) ∣ R * (1 + 5 ^ 4) * ((∏ q ∈ T, (q + 1)) * succProd X) :=
      ⟨1 + 5 ^ 4, by ring⟩
    exact h1.trans h2
  exact kill_v5 hP h5 E hR hsub h5all

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨127, fun n hn hS he h4 h128 _ _ _ _ _ h35 => ?_⟩
  exfalso
  obtain ⟨hP, h5P, E⟩ := setup hn hS
  rw [he] at E
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP h5P E
  generalize padicValNat 2 n = m at E h4 h128 h35
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ := facts hP (hK5 4) E
  have h313d : 313 ∣ 1 + 5 ^ 4 := by norm_num
  have h313P : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have h157P : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hn5 (by norm_num)) 313 h313P (by norm_num)
  have h79P : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hn5 (by norm_num)) 157 h157P (by norm_num)
  have h313lock : ∀ p ∈ P, ¬ 313 ∣ p + 1 := S8 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have C : Ctx P m :=
    {
      hP := hP
      E := by
        have e1 : (1 + 5 ^ 4 : ℕ) = 626 := by norm_num
        have e2 : (5 ^ 4 : ℕ) = 625 := by norm_num
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hm := h128
    }
  rcases h35 with h3m | h5m
  · have h6 : 2 ^ 6 + 1 ∣ 2 ^ m + 1 := tpd (mod_of_dvd_two_mod_four h3m (by norm_num) h4)
    have h13d : 13 ∣ 2 ^ m + 1 := Dvd.dvd.trans (by norm_num) h6
    have h13P : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
    have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hn5 (by norm_num)) 13 h13P (by norm_num)
    have h13lock : ∀ p ∈ P, ¬ 13 ∣ p + 1 := S4 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
    have hX0 : ∀ x ∈ ([313, 157, 79, 13, 7] : List ℕ), x ∈ P := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hbase : (Frame.mk [313, 157, 79, 13, 7] [5] [] (314 * 158 * 80 * 14 * 8)
        (313 * 157 * 79 * 13 * 7) 2 3).Holds P := by
      refine ⟨hX0, by decide, ?_, ?_, by simp, by decide, ?_, by decide, by decide, ?_⟩
      · intro y hy; rw [List.mem_singleton.mp hy]; exact h5P
      · intro p hp hp3
        have hpp := (hP p hp).1; have hp2 := (hP p hp).2
        interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
      · intro c hc hno hex
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨p, hp, hd⟩ := hex; exact absurd hd (h313lock p hp)
        · exact absurd (by norm_num : 157 ∣ 313 + 1) (hno 313 (by simp))
        · exact absurd (by norm_num : 79 ∣ 157 + 1) (hno 157 (by simp))
        · obtain ⟨p, hp, hd⟩ := hex; exact absurd hd (h13lock p hp)
        · exact absurd (by norm_num : 7 ∣ 13 + 1) (hno 13 (by simp))
      · exact led_of_sub hP h5P E h6 (r := 1) (k := 1) (by norm_num) hX0 (by decide) (by decide) (by omega)
    by_cases h3P : 3 ∈ P
    · have hf := incl_holds hbase 3 h3P (by decide) (by decide)
      have hf := extend_holds C hf [] 5 (by decide +kernel)
      have hf := extend_holds C hf [] 9 (by decide +kernel)
      have hf := extend_holds C hf [] 11 (by decide +kernel)
      by_cases h_11 : 11 ∈ P
      · have hf := incl_holds hf 11 h_11 (by decide) (by decide)
        have hf := extend_holds C hf [] 19 (by decide +kernel)
        by_cases h_19 : 19 ∈ P
        · have hf := incl_holds hf 19 h_19 (by decide) (by decide)
          have hf := extend_holds C hf [] 31 (by decide +kernel)
          by_cases h_31 : 31 ∈ P
          · have hf := incl_holds hf 31 h_31 (by decide) (by decide)
            have hf := extend_holds C hf [] 37 (by decide +kernel)
            by_cases h_37 : 37 ∈ P
            · have hf := incl_holds hf 37 h_37 (by decide) (by decide)
              exact up_kill C hf (by decide +kernel)
            · have hf := excl_holds hf 37 h_37
              have hf := extend_holds C hf [] 43 (by decide +kernel)
              by_cases h_43 : 43 ∈ P
              · have hf := incl_holds hf 43 h_43 (by decide) (by decide)
                exact up_kill C hf (by decide +kernel)
              · have hf := excl_holds hf 43 h_43
                have hf := extend_holds C hf [] 61 (by decide +kernel)
                by_cases h_61 : 61 ∈ P
                · have hf := incl_holds hf 61 h_61 (by decide) (by decide)
                  exact up_kill C hf (by decide +kernel)
                · have hf := excl_holds hf 61 h_61
                  have hf := extend_holds C hf [] 109 (by decide +kernel)
                  by_cases h_109 : 109 ∈ P
                  · have hf := incl_holds hf 109 h_109 (by decide) (by decide)
                    exact up_kill C hf (by decide +kernel)
                  · have hf := excl_holds hf 109 h_109
                    have hf := extend_holds C hf [] 127 (by decide +kernel)
                    by_cases h_127 : 127 ∈ P
                    · have hf := incl_holds hf 127 h_127 (by decide) (by decide)
                      exact up_kill C hf (by decide +kernel)
                    · have hf := excl_holds hf 127 h_127
                      have hf := extend_holds C hf [] 151 (by decide +kernel)
                      by_cases h_151 : 151 ∈ P
                      · have hf := incl_holds hf 151 h_151 (by decide) (by decide)
                        exact up_kill C hf (by decide +kernel)
                      · have hf := excl_holds hf 151 h_151
                        have hf := extend_holds C hf [] 301 (by decide +kernel)
                        have hf := extend_holds C hf [] 379 (by decide +kernel)
                        by_cases h_379 : 379 ∈ P
                        · have hf := incl_holds hf 379 h_379 (by decide) (by decide)
                          exact chk_sound C tree_0 _ ok_0 hf
                        · have hf := excl_holds hf 379 h_379
                          have hf := extend_holds C hf [] 439 (by decide +kernel)
                          by_cases h_439 : 439 ∈ P
                          · have hf := incl_holds hf 439 h_439 (by decide) (by decide)
                            exact chk_sound C tree_1 _ ok_1 hf
                          · have hf := excl_holds hf 439 h_439
                            have hf := extend_holds C hf [] 607 (by decide +kernel)
                            by_cases h_607 : 607 ∈ P
                            · have hf := incl_holds hf 607 h_607 (by decide) (by decide)
                              have hf := extend_holds C hf [] 619 (by decide +kernel)
                              by_cases h_619 : 619 ∈ P
                              · have hf := incl_holds hf 619 h_619 (by decide) (by decide)
                                exact chk_sound C tree_2 _ ok_2 hf
                              · have hf := excl_holds hf 619 h_619
                                exact chk_sound C tree_3 _ ok_3 hf
                            · have hf := excl_holds hf 607 h_607
                              exact chk_sound C tree_4 _ ok_4 hf
          · have hf := excl_holds hf 31 h_31
            exact chk_sound C tree_5 _ ok_5 hf
        · have hf := excl_holds hf 19 h_19
          exact chk_sound C tree_6 _ ok_6 hf
      · have hf := excl_holds hf 11 h_11
        have hf := extend_holds C hf [] 19 (by decide +kernel)
        by_cases h_19 : 19 ∈ P
        · have hf := incl_holds hf 19 h_19 (by decide) (by decide)
          have hf := extend_holds C hf [] 23 (by decide +kernel)
          by_cases h_23 : 23 ∈ P
          · have hf := incl_holds hf 23 h_23 (by decide) (by decide)
            have hf := extend_holds C hf [] 31 (by decide +kernel)
            by_cases h_31 : 31 ∈ P
            · have hf := incl_holds hf 31 h_31 (by decide) (by decide)
              have hf := extend_holds C hf [] 37 (by decide +kernel)
              by_cases h_37 : 37 ∈ P
              · have hf := incl_holds hf 37 h_37 (by decide) (by decide)
                have hf := extend_holds C hf [] 61 (by decide +kernel)
                by_cases h_61 : 61 ∈ P
                · have hf := incl_holds hf 61 h_61 (by decide) (by decide)
                  have hf := extend_holds C hf [] 73 (by decide +kernel)
                  by_cases h_73 : 73 ∈ P
                  · have hf := incl_holds hf 73 h_73 (by decide) (by decide)
                    exact up_kill C hf (by decide +kernel)
                  · have hf := excl_holds hf 73 h_73
                    have hf := extend_holds C hf [] 127 (by decide +kernel)
                    by_cases h_127 : 127 ∈ P
                    · have hf := incl_holds hf 127 h_127 (by decide) (by decide)
                      exact up_kill C hf (by decide +kernel)
                    · have hf := excl_holds hf 127 h_127
                      have hf := extend_holds C hf [] 229 (by decide +kernel)
                      by_cases h_229 : 229 ∈ P
                      · have hf := incl_holds hf 229 h_229 (by decide) (by decide)
                        exact chk_sound C tree_7 _ ok_7 hf
                      · have hf := excl_holds hf 229 h_229
                        have hf := extend_holds C hf [] 367 (by decide +kernel)
                        by_cases h_367 : 367 ∈ P
                        · have hf := incl_holds hf 367 h_367 (by decide) (by decide)
                          have hf := extend_holds C hf [] 487 (by decide +kernel)
                          by_cases h_487 : 487 ∈ P
                          · have hf := incl_holds hf 487 h_487 (by decide) (by decide)
                            exact chk_sound C tree_8 _ ok_8 hf
                          · have hf := excl_holds hf 487 h_487
                            have hf := extend_holds C hf [] 733 (by decide +kernel)
                            by_cases h_733 : 733 ∈ P
                            · have hf := incl_holds hf 733 h_733 (by decide) (by decide)
                              have hf := extend_holds C hf [] 739 (by decide +kernel)
                              by_cases h_739 : 739 ∈ P
                              · have hf := incl_holds hf 739 h_739 (by decide) (by decide)
                                exact chk_sound C tree_9 _ ok_9 hf
                              · have hf := excl_holds hf 739 h_739
                                have hf := extend_holds C hf [] 1279 (by decide +kernel)
                                by_cases h_1279 : 1279 ∈ P
                                · have hf := incl_holds hf 1279 h_1279 (by decide) (by decide)
                                  have hf := extend_holds C hf [] 1951 (by decide +kernel)
                                  by_cases h_1951 : 1951 ∈ P
                                  · have hf := incl_holds hf 1951 h_1951 (by decide) (by decide)
                                    have hf := extend_holds C hf [] 2557 (by decide +kernel)
                                    by_cases h_2557 : 2557 ∈ P
                                    · have hf := incl_holds hf 2557 h_2557 (by decide) (by decide)
                                      exact up_kill C hf (by decide +kernel)
                                    · have hf := excl_holds hf 2557 h_2557
                                      have hf := extend_holds C hf [] 5113 (by decide +kernel)
                                      have hf := extend_holds C hf [] 8191 (by decide +kernel)
                                      by_cases h_8191 : 8191 ∈ P
                                      · have hf := incl_holds hf 8191 h_8191 (by decide) (by decide)
                                        have hf := extend_holds C hf [] 15607 (by decide +kernel)
                                        by_cases h_15607 : 15607 ∈ P
                                        · have hf := incl_holds hf 15607 h_15607 (by decide) (by decide)
                                          have hf := extend_holds C hf [] 16381 (by decide +kernel)
                                          by_cases h_16381 : 16381 ∈ P
                                          · have hf := incl_holds hf 16381 h_16381 (by decide) (by decide)
                                            exact up_kill C hf (by decide +kernel)
                                          · have hf := excl_holds hf 16381 h_16381
                                            have hf := extend_holds C hf [] 32761 (by decide +kernel)
                                            have hf := extend_holds C hf [] 40927 (by decide +kernel)
                                            by_cases h_40927 : 40927 ∈ P
                                            · have hf := incl_holds hf 40927 h_40927 (by decide) (by decide)
                                              exact up_kill C hf (by decide +kernel)
                                            · have hf := excl_holds hf 40927 h_40927
                                              have hf := extend_holds C hf [] 81853 (by decide +kernel)
                                              have hf := extend_holds C hf [] 131071 (by decide +kernel)
                                              by_cases h_131071 : 131071 ∈ P
                                              · have hf := incl_holds hf 131071 h_131071 (by decide) (by decide)
                                                have hf := extend_holds C hf [] 216967 (by decide +kernel)
                                                by_cases h_216967 : 216967 ∈ P
                                                · have hf := incl_holds hf 216967 h_216967 (by decide) (by decide)
                                                  exact chk_sound C tree_10 _ ok_10 hf
                                                · have hf := excl_holds hf 216967 h_216967
                                                  have hf := extend_holds C hf [] 262111 (by decide +kernel)
                                                  by_cases h_262111 : 262111 ∈ P
                                                  · have hf := incl_holds hf 262111 h_262111 (by decide) (by decide)
                                                    exact chk_sound C tree_11 _ ok_11 hf
                                                  · have hf := excl_holds hf 262111 h_262111
                                                    have hf := extend_holds C hf [] 378583 (by decide +kernel)
                                                    by_cases h_378583 : 378583 ∈ P
                                                    · have hf := incl_holds hf 378583 h_378583 (by decide) (by decide)
                                                      exact chk_sound C tree_12 _ ok_12 hf
                                                    · have hf := excl_holds hf 378583 h_378583
                                                      have hf := extend_holds C hf [] 499423 (by decide +kernel)
                                                      by_cases h_499423 : 499423 ∈ P
                                                      · have hf := incl_holds hf 499423 h_499423 (by decide) (by decide)
                                                        exact chk_sound C tree_13 _ ok_13 hf
                                                      · have hf := excl_holds hf 499423 h_499423
                                                        exact chk_sound C tree_14 _ ok_14 hf
                                              · have hf := excl_holds hf 131071 h_131071
                                                exact chk_sound C tree_15 _ ok_15 hf
                                        · have hf := excl_holds hf 15607 h_15607
                                          exact chk_sound C tree_16 _ ok_16 hf
                                      · have hf := excl_holds hf 8191 h_8191
                                        exact chk_sound C tree_17 _ ok_17 hf
                                  · have hf := excl_holds hf 1951 h_1951
                                    exact chk_sound C tree_18 _ ok_18 hf
                                · have hf := excl_holds hf 1279 h_1279
                                  exact chk_sound C tree_19 _ ok_19 hf
                            · have hf := excl_holds hf 733 h_733
                              exact chk_sound C tree_20 _ ok_20 hf
                        · have hf := excl_holds hf 367 h_367
                          exact chk_sound C tree_21 _ ok_21 hf
                · have hf := excl_holds hf 61 h_61
                  have hf := extend_holds C hf [] 73 (by decide +kernel)
                  by_cases h_73 : 73 ∈ P
                  · have hf := incl_holds hf 73 h_73 (by decide) (by decide)
                    have hf := extend_holds C hf [] 127 (by decide +kernel)
                    by_cases h_127 : 127 ∈ P
                    · have hf := incl_holds hf 127 h_127 (by decide) (by decide)
                      have hf := extend_holds C hf [] 229 (by decide +kernel)
                      by_cases h_229 : 229 ∈ P
                      · have hf := incl_holds hf 229 h_229 (by decide) (by decide)
                        exact up_kill C hf (by decide +kernel)
                      · have hf := excl_holds hf 229 h_229
                        have hf := extend_holds C hf [] 367 (by decide +kernel)
                        by_cases h_367 : 367 ∈ P
                        · have hf := incl_holds hf 367 h_367 (by decide) (by decide)
                          exact up_kill C hf (by decide +kernel)
                        · have hf := excl_holds hf 367 h_367
                          have hf := extend_holds C hf [] 619 (by decide +kernel)
                          by_cases h_619 : 619 ∈ P
                          · have hf := incl_holds hf 619 h_619 (by decide) (by decide)
                            exact up_kill C hf (by decide +kernel)
                          · have hf := excl_holds hf 619 h_619
                            have hf := extend_holds C hf [] 919 (by decide +kernel)
                            by_cases h_919 : 919 ∈ P
                            · have hf := incl_holds hf 919 h_919 (by decide) (by decide)
                              exact up_kill C hf (by decide +kernel)
                            · have hf := excl_holds hf 919 h_919
                              have hf := extend_holds C hf [] 991 (by decide +kernel)
                              by_cases h_991 : 991 ∈ P
                              · have hf := incl_holds hf 991 h_991 (by decide) (by decide)
                                exact up_kill C hf (by decide +kernel)
                              · have hf := excl_holds hf 991 h_991
                                have hf := extend_holds C hf [] 1279 (by decide +kernel)
                                by_cases h_1279 : 1279 ∈ P
                                · have hf := incl_holds hf 1279 h_1279 (by decide) (by decide)
                                  exact up_kill C hf (by decide +kernel)
                                · have hf := excl_holds hf 1279 h_1279
                                  have hf := extend_holds C hf [] 1459 (by decide +kernel)
                                  by_cases h_1459 : 1459 ∈ P
                                  · have hf := incl_holds hf 1459 h_1459 (by decide) (by decide)
                                    exact up_kill C hf (by decide +kernel)
                                  · have hf := excl_holds hf 1459 h_1459
                                    have hf := extend_holds C hf [] 1471 (by decide +kernel)
                                    by_cases h_1471 : 1471 ∈ P
                                    · have hf := incl_holds hf 1471 h_1471 (by decide) (by decide)
                                      exact up_kill C hf (by decide +kernel)
                                    · have hf := excl_holds hf 1471 h_1471
                                      have hf := extend_holds C hf [] 2539 (by decide +kernel)
                                      by_cases h_2539 : 2539 ∈ P
                                      · have hf := incl_holds hf 2539 h_2539 (by decide) (by decide)
                                        exact up_kill C hf (by decide +kernel)
                                      · have hf := excl_holds hf 2539 h_2539
                                        have hf := extend_holds C hf [] 2851 (by decide +kernel)
                                        by_cases h_2851 : 2851 ∈ P
                                        · have hf := incl_holds hf 2851 h_2851 (by decide) (by decide)
                                          exact chk_sound C tree_22 _ ok_22 hf
                                        · have hf := excl_holds hf 2851 h_2851
                                          have hf := extend_holds C hf [] 3967 (by decide +kernel)
                                          by_cases h_3967 : 3967 ∈ P
                                          · have hf := incl_holds hf 3967 h_3967 (by decide) (by decide)
                                            have hf := extend_holds C hf [] 5119 (by decide +kernel)
                                            by_cases h_5119 : 5119 ∈ P
                                            · have hf := incl_holds hf 5119 h_5119 (by decide) (by decide)
                                              exact up_kill C hf (by decide +kernel)
                                            · have hf := excl_holds hf 5119 h_5119
                                              have hf := extend_holds C hf [] 5839 (by decide +kernel)
                                              by_cases h_5839 : 5839 ∈ P
                                              · have hf := incl_holds hf 5839 h_5839 (by decide) (by decide)
                                                exact up_kill C hf (by decide +kernel)
                                              · have hf := excl_holds hf 5839 h_5839
                                                have hf := extend_holds C hf [] 7933 (by decide +kernel)
                                                by_cases h_7933 : 7933 ∈ P
                                                · have hf := incl_holds hf 7933 h_7933 (by decide) (by decide)
                                                  have hf := extend_holds C hf [] 8191 (by decide +kernel)
                                                  by_cases h_8191 : 8191 ∈ P
                                                  · have hf := incl_holds hf 8191 h_8191 (by decide) (by decide)
                                                    exact up_kill C hf (by decide +kernel)
                                                  · have hf := excl_holds hf 8191 h_8191
                                                    have hf := extend_holds C hf [] 9343 (by decide +kernel)
                                                    by_cases h_9343 : 9343 ∈ P
                                                    · have hf := incl_holds hf 9343 h_9343 (by decide) (by decide)
                                                      exact up_kill C hf (by decide +kernel)
                                                    · have hf := excl_holds hf 9343 h_9343
                                                      have hf := extend_holds C hf [] 10159 (by decide +kernel)
                                                      by_cases h_10159 : 10159 ∈ P
                                                      · have hf := incl_holds hf 10159 h_10159 (by decide) (by decide)
                                                        exact up_kill C hf (by decide +kernel)
                                                      · have hf := excl_holds hf 10159 h_10159
                                                        have hf := extend_holds C hf [] 18541 (by decide +kernel)
                                                        by_cases h_18541 : 18541 ∈ P
                                                        · have hf := incl_holds hf 18541 h_18541 (by decide) (by decide)
                                                          exact up_kill C hf (by decide +kernel)
                                                        · have hf := excl_holds hf 18541 h_18541
                                                          have hf := extend_holds C hf [] 20479 (by decide +kernel)
                                                          by_cases h_20479 : 20479 ∈ P
                                                          · have hf := incl_holds hf 20479 h_20479 (by decide) (by decide)
                                                            exact up_kill C hf (by decide +kernel)
                                                          · have hf := excl_holds hf 20479 h_20479
                                                            have hf := extend_holds C hf [] 26863 (by decide +kernel)
                                                            by_cases h_26863 : 26863 ∈ P
                                                            · have hf := incl_holds hf 26863 h_26863 (by decide) (by decide)
                                                              exact up_kill C hf (by decide +kernel)
                                                            · have hf := excl_holds hf 26863 h_26863
                                                              have hf := extend_holds C hf [] 29209 (by decide +kernel)
                                                              by_cases h_29209 : 29209 ∈ P
                                                              · have hf := incl_holds hf 29209 h_29209 (by decide) (by decide)
                                                                exact up_kill C hf (by decide +kernel)
                                                              · have hf := excl_holds hf 29209 h_29209
                                                                have hf := extend_holds C hf [] 40639 (by decide +kernel)
                                                                by_cases h_40639 : 40639 ∈ P
                                                                · have hf := incl_holds hf 40639 h_40639 (by decide) (by decide)
                                                                  exact up_kill C hf (by decide +kernel)
                                                                · have hf := excl_holds hf 40639 h_40639
                                                                  have hf := extend_holds C hf [] 63463 (by decide +kernel)
                                                                  by_cases h_63463 : 63463 ∈ P
                                                                  · have hf := incl_holds hf 63463 h_63463 (by decide) (by decide)
                                                                    exact up_kill C hf (by decide +kernel)
                                                                  · have hf := excl_holds hf 63463 h_63463
                                                                    have hf := extend_holds C hf [] 74167 (by decide +kernel)
                                                                    by_cases h_74167 : 74167 ∈ P
                                                                    · have hf := incl_holds hf 74167 h_74167 (by decide) (by decide)
                                                                      exact up_kill C hf (by decide +kernel)
                                                                    · have hf := excl_holds hf 74167 h_74167
                                                                      have hf := extend_holds C hf [] 81919 (by decide +kernel)
                                                                      by_cases h_81919 : 81919 ∈ P
                                                                      · have hf := incl_holds hf 81919 h_81919 (by decide) (by decide)
                                                                        exact chk_sound C tree_23 _ ok_23 hf
                                                                      · have hf := excl_holds hf 81919 h_81919
                                                                        have hf := extend_holds C hf [] 94207 (by decide +kernel)
                                                                        by_cases h_94207 : 94207 ∈ P
                                                                        · have hf := incl_holds hf 94207 h_94207 (by decide) (by decide)
                                                                          exact chk_sound C tree_24 _ ok_24 hf
                                                                        · have hf := excl_holds hf 94207 h_94207
                                                                          have hf := extend_holds C hf [] 131071 (by decide +kernel)
                                                                          by_cases h_131071 : 131071 ∈ P
                                                                          · have hf := incl_holds hf 131071 h_131071 (by decide) (by decide)
                                                                            have hf := extend_holds C hf [] 149503 (by decide +kernel)
                                                                            by_cases h_149503 : 149503 ∈ P
                                                                            · have hf := incl_holds hf 149503 h_149503 (by decide) (by decide)
                                                                              exact up_kill C hf (by decide +kernel)
                                                                            · have hf := excl_holds hf 149503 h_149503
                                                                              have hf := extend_holds C hf [] 235519 (by decide +kernel)
                                                                              by_cases h_235519 : 235519 ∈ P
                                                                              · have hf := incl_holds hf 235519 h_235519 (by decide) (by decide)
                                                                                exact chk_sound C tree_25 _ ok_25 hf
                                                                              · have hf := excl_holds hf 235519 h_235519
                                                                                exact chk_sound C tree_26 _ ok_26 hf
                                                                          · have hf := excl_holds hf 131071 h_131071
                                                                            exact chk_sound C tree_27 _ ok_27 hf
                                                · have hf := excl_holds hf 7933 h_7933
                                                  have hf := extend_holds C hf [] 8191 (by decide +kernel)
                                                  by_cases h_8191 : 8191 ∈ P
                                                  · have hf := incl_holds hf 8191 h_8191 (by decide) (by decide)
                                                    have hf := extend_holds C hf [] 9343 (by decide +kernel)
                                                    by_cases h_9343 : 9343 ∈ P
                                                    · have hf := incl_holds hf 9343 h_9343 (by decide) (by decide)
                                                      exact up_kill C hf (by decide +kernel)
                                                    · have hf := excl_holds hf 9343 h_9343
                                                      have hf := extend_holds C hf [] 10159 (by decide +kernel)
                                                      by_cases h_10159 : 10159 ∈ P
                                                      · have hf := incl_holds hf 10159 h_10159 (by decide) (by decide)
                                                        exact up_kill C hf (by decide +kernel)
                                                      · have hf := excl_holds hf 10159 h_10159
                                                        have hf := extend_holds C hf [] 16381 (by decide +kernel)
                                                        by_cases h_16381 : 16381 ∈ P
                                                        · have hf := incl_holds hf 16381 h_16381 (by decide) (by decide)
                                                          exact up_kill C hf (by decide +kernel)
                                                        · have hf := excl_holds hf 16381 h_16381
                                                          have hf := extend_holds C hf [] 18541 (by decide +kernel)
                                                          by_cases h_18541 : 18541 ∈ P
                                                          · have hf := incl_holds hf 18541 h_18541 (by decide) (by decide)
                                                            exact up_kill C hf (by decide +kernel)
                                                          · have hf := excl_holds hf 18541 h_18541
                                                            have hf := extend_holds C hf [] 20479 (by decide +kernel)
                                                            by_cases h_20479 : 20479 ∈ P
                                                            · have hf := incl_holds hf 20479 h_20479 (by decide) (by decide)
                                                              exact up_kill C hf (by decide +kernel)
                                                            · have hf := excl_holds hf 20479 h_20479
                                                              have hf := extend_holds C hf [] 26863 (by decide +kernel)
                                                              by_cases h_26863 : 26863 ∈ P
                                                              · have hf := incl_holds hf 26863 h_26863 (by decide) (by decide)
                                                                exact up_kill C hf (by decide +kernel)
                                                              · have hf := excl_holds hf 26863 h_26863
                                                                have hf := extend_holds C hf [] 29209 (by decide +kernel)
                                                                by_cases h_29209 : 29209 ∈ P
                                                                · have hf := incl_holds hf 29209 h_29209 (by decide) (by decide)
                                                                  exact up_kill C hf (by decide +kernel)
                                                                · have hf := excl_holds hf 29209 h_29209
                                                                  have hf := extend_holds C hf [] 40639 (by decide +kernel)
                                                                  by_cases h_40639 : 40639 ∈ P
                                                                  · have hf := incl_holds hf 40639 h_40639 (by decide) (by decide)
                                                                    exact up_kill C hf (by decide +kernel)
                                                                  · have hf := excl_holds hf 40639 h_40639
                                                                    have hf := extend_holds C hf [] 74167 (by decide +kernel)
                                                                    by_cases h_74167 : 74167 ∈ P
                                                                    · have hf := incl_holds hf 74167 h_74167 (by decide) (by decide)
                                                                      exact chk_sound C tree_28 _ ok_28 hf
                                                                    · have hf := excl_holds hf 74167 h_74167
                                                                      have hf := extend_holds C hf [] 81919 (by decide +kernel)
                                                                      by_cases h_81919 : 81919 ∈ P
                                                                      · have hf := incl_holds hf 81919 h_81919 (by decide) (by decide)
                                                                        exact chk_sound C tree_29 _ ok_29 hf
                                                                      · have hf := excl_holds hf 81919 h_81919
                                                                        have hf := extend_holds C hf [] 94207 (by decide +kernel)
                                                                        by_cases h_94207 : 94207 ∈ P
                                                                        · have hf := incl_holds hf 94207 h_94207 (by decide) (by decide)
                                                                          exact chk_sound C tree_30 _ ok_30 hf
                                                                        · have hf := excl_holds hf 94207 h_94207
                                                                          have hf := extend_holds C hf [] 126943 (by decide +kernel)
                                                                          by_cases h_126943 : 126943 ∈ P
                                                                          · have hf := incl_holds hf 126943 h_126943 (by decide) (by decide)
                                                                            exact chk_sound C tree_31 _ ok_31 hf
                                                                          · have hf := excl_holds hf 126943 h_126943
                                                                            have hf := extend_holds C hf [] 131071 (by decide +kernel)
                                                                            by_cases h_131071 : 131071 ∈ P
                                                                            · have hf := incl_holds hf 131071 h_131071 (by decide) (by decide)
                                                                              have hf := extend_holds C hf [] 149503 (by decide +kernel)
                                                                              by_cases h_149503 : 149503 ∈ P
                                                                              · have hf := incl_holds hf 149503 h_149503 (by decide) (by decide)
                                                                                have hf := extend_holds C hf [] 163819 (by decide +kernel)
                                                                                by_cases h_163819 : 163819 ∈ P
                                                                                · have hf := incl_holds hf 163819 h_163819 (by decide) (by decide)
                                                                                  exact up_kill C hf (by decide +kernel)
                                                                                · have hf := excl_holds hf 163819 h_163819
                                                                                  have hf := extend_holds C hf [] 235519 (by decide +kernel)
                                                                                  by_cases h_235519 : 235519 ∈ P
                                                                                  · have hf := incl_holds hf 235519 h_235519 (by decide) (by decide)
                                                                                    exact up_kill C hf (by decide +kernel)
                                                                                  · have hf := excl_holds hf 235519 h_235519
                                                                                    have hf := extend_holds C hf [] 262111 (by decide +kernel)
                                                                                    by_cases h_262111 : 262111 ∈ P
                                                                                    · have hf := incl_holds hf 262111 h_262111 (by decide) (by decide)
                                                                                      exact up_kill C hf (by decide +kernel)
                                                                                    · have hf := excl_holds hf 262111 h_262111
                                                                                      have hf := extend_holds C hf [] 524221 (by decide +kernel)
                                                                                      have hf := extend_holds C hf [] 524287 (by decide +kernel)
                                                                                      by_cases h_524287 : 524287 ∈ P
                                                                                      · have hf := incl_holds hf 524287 h_524287 (by decide) (by decide)
                                                                                        exact chk_sound C tree_32 _ ok_32 hf
                                                                                      · have hf := excl_holds hf 524287 h_524287
                                                                                        exact chk_sound C tree_33 _ ok_33 hf
                                                                              · have hf := excl_holds hf 149503 h_149503
                                                                                have hf := extend_holds C hf [] 163819 (by decide +kernel)
                                                                                by_cases h_163819 : 163819 ∈ P
                                                                                · have hf := incl_holds hf 163819 h_163819 (by decide) (by decide)
                                                                                  exact chk_sound C tree_34 _ ok_34 hf
                                                                                · have hf := excl_holds hf 163819 h_163819
                                                                                  have hf := extend_holds C hf [] 235519 (by decide +kernel)
                                                                                  by_cases h_235519 : 235519 ∈ P
                                                                                  · have hf := incl_holds hf 235519 h_235519 (by decide) (by decide)
                                                                                    exact chk_sound C tree_35 _ ok_35 hf
                                                                                  · have hf := excl_holds hf 235519 h_235519
                                                                                    have hf := extend_holds C hf [] 262111 (by decide +kernel)
                                                                                    by_cases h_262111 : 262111 ∈ P
                                                                                    · have hf := incl_holds hf 262111 h_262111 (by decide) (by decide)
                                                                                      have hf := extend_holds C hf [] 429823 (by decide +kernel)
                                                                                      by_cases h_429823 : 429823 ∈ P
                                                                                      · have hf := incl_holds hf 429823 h_429823 (by decide) (by decide)
                                                                                        exact chk_sound C tree_36 _ ok_36 hf
                                                                                      · have hf := excl_holds hf 429823 h_429823
                                                                                        have hf := extend_holds C hf [] 524221 (by decide +kernel)
                                                                                        by_cases h_524221 : 524221 ∈ P
                                                                                        · have hf := incl_holds hf 524221 h_524221 (by decide) (by decide)
                                                                                          have hf := extend_holds C hf [] 524287 (by decide +kernel)
                                                                                          by_cases h_524287 : 524287 ∈ P
                                                                                          · have hf := incl_holds hf 524287 h_524287 (by decide) (by decide)
                                                                                            have hf := extend_holds C hf [] 741679 (by decide +kernel)
                                                                                            by_cases h_741679 : 741679 ∈ P
                                                                                            · have hf := incl_holds hf 741679 h_741679 (by decide) (by decide)
                                                                                              exact up_kill C hf (by decide +kernel)
                                                                                            · have hf := excl_holds hf 741679 h_741679
                                                                                              have hf := extend_holds C hf [569] 912409 (by decide +kernel)
                                                                                              by_cases h_912409 : 912409 ∈ P
                                                                                              · have hf := incl_holds hf 912409 h_912409 (by decide) (by decide)
                                                                                                exact chk_sound C tree_37 _ ok_37 hf
                                                                                              · have hf := excl_holds hf 912409 h_912409
                                                                                                have hf := extend_holds C hf [] 942079 (by decide +kernel)
                                                                                                by_cases h_942079 : 942079 ∈ P
                                                                                                · have hf := incl_holds hf 942079 h_942079 (by decide) (by decide)
                                                                                                  exact chk_sound C tree_38 _ ok_38 hf
                                                                                                · have hf := excl_holds hf 942079 h_942079
                                                                                                  have hf := extend_holds C hf [] 1048573 (by decide +kernel)
                                                                                                  by_cases h_1048573 : 1048573 ∈ P
                                                                                                  · have hf := incl_holds hf 1048573 h_1048573 (by decide) (by decide)
                                                                                                    exact chk_sound C tree_39 _ ok_39 hf
                                                                                                  · have hf := excl_holds hf 1048573 h_1048573
                                                                                                    have hf := extend_holds C hf [] 1074559 (by decide +kernel)
                                                                                                    by_cases h_1074559 : 1074559 ∈ P
                                                                                                    · have hf := incl_holds hf 1074559 h_1074559 (by decide) (by decide)
                                                                                                      exact chk_sound C tree_40 _ ok_40 hf
                                                                                                    · have hf := excl_holds hf 1074559 h_1074559
                                                                                                      have hf := extend_holds C hf [523] 1310719 (by decide +kernel)
                                                                                                      by_cases h_1310719 : 1310719 ∈ P
                                                                                                      · have hf := incl_holds hf 1310719 h_1310719 (by decide) (by decide)
                                                                                                        exact chk_sound C tree_41 _ ok_41 hf
                                                                                                      · have hf := excl_holds hf 1310719 h_1310719
                                                                                                        exact chk_sound C tree_42 _ ok_42 hf
                                                                                          · have hf := excl_holds hf 524287 h_524287
                                                                                            exact chk_sound C tree_43 _ ok_43 hf
                                                                                        · have hf := excl_holds hf 524221 h_524221
                                                                                          exact chk_sound C tree_44 _ ok_44 hf
                                                                                    · have hf := excl_holds hf 262111 h_262111
                                                                                      exact chk_sound C tree_45 _ ok_45 hf
                                                                            · have hf := excl_holds hf 131071 h_131071
                                                                              exact chk_sound C tree_46 _ ok_46 hf
                                                  · have hf := excl_holds hf 8191 h_8191
                                                    have hf := extend_holds C hf [] 9343 (by decide +kernel)
                                                    by_cases h_9343 : 9343 ∈ P
                                                    · have hf := incl_holds hf 9343 h_9343 (by decide) (by decide)
                                                      exact chk_sound C tree_47 _ ok_47 hf
                                                    · have hf := excl_holds hf 9343 h_9343
                                                      exact chk_sound C tree_48 _ ok_48 hf
                                          · have hf := excl_holds hf 3967 h_3967
                                            have hf := extend_holds C hf [] 5119 (by decide +kernel)
                                            by_cases h_5119 : 5119 ∈ P
                                            · have hf := incl_holds hf 5119 h_5119 (by decide) (by decide)
                                              have hf := extend_holds C hf [] 7873 (by decide +kernel)
                                              by_cases h_7873 : 7873 ∈ P
                                              · have hf := incl_holds hf 7873 h_7873 (by decide) (by decide)
                                                exact chk_sound C tree_49 _ ok_49 hf
                                              · have hf := excl_holds hf 7873 h_7873
                                                have hf := extend_holds C hf [] 8191 (by decide +kernel)
                                                by_cases h_8191 : 8191 ∈ P
                                                · have hf := incl_holds hf 8191 h_8191 (by decide) (by decide)
                                                  have hf := extend_holds C hf [] 9343 (by decide +kernel)
                                                  by_cases h_9343 : 9343 ∈ P
                                                  · have hf := incl_holds hf 9343 h_9343 (by decide) (by decide)
                                                    exact up_kill C hf (by decide +kernel)
                                                  · have hf := excl_holds hf 9343 h_9343
                                                    have hf := extend_holds C hf [] 16381 (by decide +kernel)
                                                    by_cases h_16381 : 16381 ∈ P
                                                    · have hf := incl_holds hf 16381 h_16381 (by decide) (by decide)
                                                      have hf := extend_holds C hf [] 18541 (by decide +kernel)
                                                      by_cases h_18541 : 18541 ∈ P
                                                      · have hf := incl_holds hf 18541 h_18541 (by decide) (by decide)
                                                        exact up_kill C hf (by decide +kernel)
                                                      · have hf := excl_holds hf 18541 h_18541
                                                        have hf := extend_holds C hf [] 26863 (by decide +kernel)
                                                        by_cases h_26863 : 26863 ∈ P
                                                        · have hf := incl_holds hf 26863 h_26863 (by decide) (by decide)
                                                          exact up_kill C hf (by decide +kernel)
                                                        · have hf := excl_holds hf 26863 h_26863
                                                          have hf := extend_holds C hf [] 45631 (by decide +kernel)
                                                          by_cases h_45631 : 45631 ∈ P
                                                          · have hf := incl_holds hf 45631 h_45631 (by decide) (by decide)
                                                            exact up_kill C hf (by decide +kernel)
                                                          · have hf := excl_holds hf 45631 h_45631
                                                            have hf := extend_holds C hf [] 63487 (by decide +kernel)
                                                            by_cases h_63487 : 63487 ∈ P
                                                            · have hf := incl_holds hf 63487 h_63487 (by decide) (by decide)
                                                              exact up_kill C hf (by decide +kernel)
                                                            · have hf := excl_holds hf 63487 h_63487
                                                              have hf := extend_holds C hf [] 74167 (by decide +kernel)
                                                              by_cases h_74167 : 74167 ∈ P
                                                              · have hf := incl_holds hf 74167 h_74167 (by decide) (by decide)
                                                                exact up_kill C hf (by decide +kernel)
                                                              · have hf := excl_holds hf 74167 h_74167
                                                                have hf := extend_holds C hf [] 94207 (by decide +kernel)
                                                                by_cases h_94207 : 94207 ∈ P
                                                                · have hf := incl_holds hf 94207 h_94207 (by decide) (by decide)
                                                                  exact chk_sound C tree_50 _ ok_50 hf
                                                                · have hf := excl_holds hf 94207 h_94207
                                                                  have hf := extend_holds C hf [] 131071 (by decide +kernel)
                                                                  by_cases h_131071 : 131071 ∈ P
                                                                  · have hf := incl_holds hf 131071 h_131071 (by decide) (by decide)
                                                                    have hf := extend_holds C hf [] 149503 (by decide +kernel)
                                                                    by_cases h_149503 : 149503 ∈ P
                                                                    · have hf := incl_holds hf 149503 h_149503 (by decide) (by decide)
                                                                      exact up_kill C hf (by decide +kernel)
                                                                    · have hf := excl_holds hf 149503 h_149503
                                                                      have hf := extend_holds C hf [] 253951 (by decide +kernel)
                                                                      by_cases h_253951 : 253951 ∈ P
                                                                      · have hf := incl_holds hf 253951 h_253951 (by decide) (by decide)
                                                                        have hf := extend_holds C hf [] 429823 (by decide +kernel)
                                                                        by_cases h_429823 : 429823 ∈ P
                                                                        · have hf := incl_holds hf 429823 h_429823 (by decide) (by decide)
                                                                          exact up_kill C hf (by decide +kernel)
                                                                        · have hf := excl_holds hf 429823 h_429823
                                                                          have hf := extend_holds C hf [] 470947 (by decide +kernel)
                                                                          by_cases h_470947 : 470947 ∈ P
                                                                          · have hf := incl_holds hf 470947 h_470947 (by decide) (by decide)
                                                                            exact up_kill C hf (by decide +kernel)
                                                                          · have hf := excl_holds hf 470947 h_470947
                                                                            have hf := extend_holds C hf [] 507901 (by decide +kernel)
                                                                            by_cases h_507901 : 507901 ∈ P
                                                                            · have hf := incl_holds hf 507901 h_507901 (by decide) (by decide)
                                                                              exact up_kill C hf (by decide +kernel)
                                                                            · have hf := excl_holds hf 507901 h_507901
                                                                              have hf := extend_holds C hf [] 524287 (by decide +kernel)
                                                                              by_cases h_524287 : 524287 ∈ P
                                                                              · have hf := incl_holds hf 524287 h_524287 (by decide) (by decide)
                                                                                exact up_kill C hf (by decide +kernel)
                                                                              · have hf := excl_holds hf 524287 h_524287
                                                                                have hf := extend_holds C hf [569] 1048573 (by decide +kernel)
                                                                                have hf := extend_holds C hf [523,587] 2097145 (by decide +kernel)
                                                                                have hf := extend_holds C hf [] 2620927 (by decide +kernel)
                                                                                by_cases h_2620927 : 2620927 ∈ P
                                                                                · have hf := incl_holds hf 2620927 h_2620927 (by decide) (by decide)
                                                                                  exact chk_sound C tree_51 _ ok_51 hf
                                                                                · have hf := excl_holds hf 2620927 h_2620927
                                                                                  exact chk_sound C tree_52 _ ok_52 hf
                                                                      · have hf := excl_holds hf 253951 h_253951
                                                                        exact chk_sound C tree_53 _ ok_53 hf
                                                                  · have hf := excl_holds hf 131071 h_131071
                                                                    exact chk_sound C tree_54 _ ok_54 hf
                                                    · have hf := excl_holds hf 16381 h_16381
                                                      have hf := extend_holds C hf [] 18541 (by decide +kernel)
                                                      by_cases h_18541 : 18541 ∈ P
                                                      · have hf := incl_holds hf 18541 h_18541 (by decide) (by decide)
                                                        have hf := extend_holds C hf [] 37081 (by decide +kernel)
                                                        have hf := extend_holds C hf [] 45631 (by decide +kernel)
                                                        by_cases h_45631 : 45631 ∈ P
                                                        · have hf := incl_holds hf 45631 h_45631 (by decide) (by decide)
                                                          exact up_kill C hf (by decide +kernel)
                                                        · have hf := excl_holds hf 45631 h_45631
                                                          have hf := extend_holds C hf [] 63487 (by decide +kernel)
                                                          by_cases h_63487 : 63487 ∈ P
                                                          · have hf := incl_holds hf 63487 h_63487 (by decide) (by decide)
                                                            exact chk_sound C tree_55 _ ok_55 hf
                                                          · have hf := excl_holds hf 63487 h_63487
                                                            have hf := extend_holds C hf [] 94207 (by decide +kernel)
                                                            by_cases h_94207 : 94207 ∈ P
                                                            · have hf := incl_holds hf 94207 h_94207 (by decide) (by decide)
                                                              exact chk_sound C tree_56 _ ok_56 hf
                                                            · have hf := excl_holds hf 94207 h_94207
                                                              have hf := extend_holds C hf [] 131071 (by decide +kernel)
                                                              by_cases h_131071 : 131071 ∈ P
                                                              · have hf := incl_holds hf 131071 h_131071 (by decide) (by decide)
                                                                have hf := extend_holds C hf [] 253951 (by decide +kernel)
                                                                by_cases h_253951 : 253951 ∈ P
                                                                · have hf := incl_holds hf 253951 h_253951 (by decide) (by decide)
                                                                  have hf := extend_holds C hf [] 262111 (by decide +kernel)
                                                                  by_cases h_262111 : 262111 ∈ P
                                                                  · have hf := incl_holds hf 262111 h_262111 (by decide) (by decide)
                                                                    exact chk_sound C tree_57 _ ok_57 hf
                                                                  · have hf := excl_holds hf 262111 h_262111
                                                                    exact chk_sound C tree_58 _ ok_58 hf
                                                                · have hf := excl_holds hf 253951 h_253951
                                                                  exact chk_sound C tree_59 _ ok_59 hf
                                                              · have hf := excl_holds hf 131071 h_131071
                                                                exact chk_sound C tree_60 _ ok_60 hf
                                                      · have hf := excl_holds hf 18541 h_18541
                                                        exact chk_sound C tree_61 _ ok_61 hf
                                                · have hf := excl_holds hf 8191 h_8191
                                                  exact chk_sound C tree_62 _ ok_62 hf
                                            · have hf := excl_holds hf 5119 h_5119
                                              have hf := extend_holds C hf [] 5839 (by decide +kernel)
                                              by_cases h_5839 : 5839 ∈ P
                                              · have hf := incl_holds hf 5839 h_5839 (by decide) (by decide)
                                                have hf := extend_holds C hf [] 7873 (by decide +kernel)
                                                by_cases h_7873 : 7873 ∈ P
                                                · have hf := incl_holds hf 7873 h_7873 (by decide) (by decide)
                                                  exact chk_sound C tree_63 _ ok_63 hf
                                                · have hf := excl_holds hf 7873 h_7873
                                                  have hf := extend_holds C hf [] 8191 (by decide +kernel)
                                                  by_cases h_8191 : 8191 ∈ P
                                                  · have hf := incl_holds hf 8191 h_8191 (by decide) (by decide)
                                                    have hf := extend_holds C hf [] 11677 (by decide +kernel)
                                                    by_cases h_11677 : 11677 ∈ P
                                                    · have hf := incl_holds hf 11677 h_11677 (by decide) (by decide)
                                                      exact chk_sound C tree_64 _ ok_64 hf
                                                    · have hf := excl_holds hf 11677 h_11677
                                                      exact chk_sound C tree_65 _ ok_65 hf
                                                  · have hf := excl_holds hf 8191 h_8191
                                                    exact chk_sound C tree_66 _ ok_66 hf
                                              · have hf := excl_holds hf 5839 h_5839
                                                have hf := extend_holds C hf [] 7129 (by decide +kernel)
                                                by_cases h_7129 : 7129 ∈ P
                                                · have hf := incl_holds hf 7129 h_7129 (by decide) (by decide)
                                                  exact chk_sound C tree_67 _ ok_67 hf
                                                · have hf := excl_holds hf 7129 h_7129
                                                  have hf := extend_holds C hf [] 7873 (by decide +kernel)
                                                  by_cases h_7873 : 7873 ∈ P
                                                  · have hf := incl_holds hf 7873 h_7873 (by decide) (by decide)
                                                    have hf := extend_holds C hf [] 8191 (by decide +kernel)
                                                    by_cases h_8191 : 8191 ∈ P
                                                    · have hf := incl_holds hf 8191 h_8191 (by decide) (by decide)
                                                      have hf := extend_holds C hf [] 9343 (by decide +kernel)
                                                      by_cases h_9343 : 9343 ∈ P
                                                      · have hf := incl_holds hf 9343 h_9343 (by decide) (by decide)
                                                        have hf := extend_holds C hf [] 16381 (by decide +kernel)
                                                        by_cases h_16381 : 16381 ∈ P
                                                        · have hf := incl_holds hf 16381 h_16381 (by decide) (by decide)
                                                          exact up_kill C hf (by decide +kernel)
                                                        · have hf := excl_holds hf 16381 h_16381
                                                          have hf := extend_holds C hf [] 20479 (by decide +kernel)
                                                          by_cases h_20479 : 20479 ∈ P
                                                          · have hf := incl_holds hf 20479 h_20479 (by decide) (by decide)
                                                            exact up_kill C hf (by decide +kernel)
                                                          · have hf := excl_holds hf 20479 h_20479
                                                            have hf := extend_holds C hf [] 40957 (by decide +kernel)
                                                            have hf := extend_holds C hf [] 62983 (by decide +kernel)
                                                            by_cases h_62983 : 62983 ∈ P
                                                            · have hf := incl_holds hf 62983 h_62983 (by decide) (by decide)
                                                              exact chk_sound C tree_68 _ ok_68 hf
                                                            · have hf := excl_holds hf 62983 h_62983
                                                              exact chk_sound C tree_69 _ ok_69 hf
                                                      · have hf := excl_holds hf 9343 h_9343
                                                        exact chk_sound C tree_70 _ ok_70 hf
                                                    · have hf := excl_holds hf 8191 h_8191
                                                      exact chk_sound C tree_71 _ ok_71 hf
                                                  · have hf := excl_holds hf 7873 h_7873
                                                    exact chk_sound C tree_72 _ ok_72 hf
                    · have hf := excl_holds hf 127 h_127
                      exact chk_sound C tree_73 _ ok_73 hf
                  · have hf := excl_holds hf 73 h_73
                    exact chk_sound C tree_74 _ ok_74 hf
              · have hf := excl_holds hf 37 h_37
                exact chk_sound C tree_75 _ ok_75 hf
            · have hf := excl_holds hf 31 h_31
              exact chk_sound C tree_76 _ ok_76 hf
          · have hf := excl_holds hf 23 h_23
            exact chk_sound C tree_77 _ ok_77 hf
        · have hf := excl_holds hf 19 h_19
          exact chk_sound C tree_78 _ ok_78 hf
    · have hf := excl_holds hbase 3 h3P
      have hf := extend_holds C hf [] 5 (by decide +kernel)
      exact chk_sound C tree_case3_out _ ok_case3_out hf
  · have h10 : 2 ^ 10 + 1 ∣ 2 ^ m + 1 := tpd (mod_of_dvd_two_mod_four h5m (by norm_num) h4)
    have h41d : 41 ∣ 2 ^ m + 1 := Dvd.dvd.trans (by norm_num) h10
    have h41P : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hn5 (by norm_num)) h41d
    have h3P : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (hn5 (by norm_num)) 41 h41P (by norm_num)
    have h7P : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hn5 (by norm_num)) 41 h41P (by norm_num)
    have h41lock : ∀ p ∈ P, ¬ 41 ∣ p + 1 := S4 41 (by norm_num) (by norm_num) (hn5 (by norm_num)) h41d
    have hX0 : ∀ x ∈ ([313, 157, 79, 41, 3, 7] : List ℕ), x ∈ P := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hbase : (Frame.mk [313, 157, 79, 41, 3, 7] [5] [] 5334282240
        3342521679 1 5).Holds P := by
      refine ⟨hX0, by decide, ?_, ?_, by simp, by decide, ?_, by decide, by decide, ?_⟩
      · intro y hy; rw [List.mem_singleton.mp hy]; exact h5P
      · intro p hp hp5
        have hpp := (hP p hp).1; have hp2 := (hP p hp).2
        interval_cases p
        · exact absurd hpp (by norm_num)
        · exact absurd hpp (by norm_num)
        · exact absurd rfl hp2
        · simp
        · exact absurd hpp (by norm_num)
      · intro c hc hno hex
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨p, hp, hd⟩ := hex; exact absurd hd (h313lock p hp)
        · exact absurd (by norm_num : 157 ∣ 313 + 1) (hno 313 (by simp))
        · exact absurd (by norm_num : 79 ∣ 157 + 1) (hno 157 (by simp))
        · obtain ⟨p, hp, hd⟩ := hex; exact absurd hd (h41lock p hp)
        · exact absurd (by norm_num : 3 ∣ 41 + 1) (hno 41 (by simp))
        · exact absurd (by norm_num : 7 ∣ 41 + 1) (hno 41 (by simp))
      · exact led_of_sub hP h5P E h10 (r := 2) (k := 1) (by norm_num) hX0 (by decide) (by decide) (by omega)
    exact chk_sound C tree_case5 _ ok_case5 hbase

end OMA.P_Erdos1052_z5_e4_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  have hanc : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := OMA.P_Erdos1052_z5_e4_H1.step_proof
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 at hanc
  obtain ⟨A, hA⟩ := hanc
  have hprimes : ∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), q.Prime ∧ 7 ≤ q ∧ q ≤ 3449 := by decide +kernel
  refine ⟨A, fun n hU hp h5 hmod4 _ h3606 _ _ h15 h25 h27 hq3449 => hA n hU hp h5 ?_ ?_ ?_ h15 h25 h27 ?_ ?_⟩
  · omega
  · omega
  · exact fun q hqp h7 h420 => hq3449 q hqp h7 (by omega)
  · exact fun q hqm => hq3449 q (hprimes q hqm).1 (hprimes q hqm).2.1 (hprimes q hqm).2.2
  · left; omega
