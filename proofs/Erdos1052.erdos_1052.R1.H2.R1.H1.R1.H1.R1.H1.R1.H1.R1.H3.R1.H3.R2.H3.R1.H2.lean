import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H3.R1
-- The step is the ancestor statement with extra hypotheses; its budget hypothesis on the
-- remaining factors of three, plus the charges of the removed primes 5, 17, 23 (1, 2, 1),
-- gives the ancestor's budget of 3. The ancestor proof is copied below, with its
-- OMA.solution renamed to p5_ancestor_main.

/-! Batched divisibility certificates for small candidates in a Fermat layer. -/

namespace OMA.Erdos1052HighFermatBlocks

/-- Candidate divisors in the class one modulo 2^(t+1) and two modulo 3. -/
def candidate (t i : ℕ) : ℕ := 2 ^ (t + 1) * (3 * i + 2 ^ (t + 1) % 3) + 1

def block (t first width : ℕ) : ℕ := ((List.range width).map (fun i => candidate t (first + i))).prod

def powModFermat (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | t + 1 => (powModFermat d t) ^ 2 % d

def blockGood (t first width : ℕ) : Bool :=
  let d := block t first width
  Nat.gcd (powModFermat d t + 1) d == 1

lemma powModFermat_eq (d : ℕ) : ∀ t, powModFermat d t = 2 ^ (2 ^ t) % d
  | 0 => by simp [powModFermat]
  | t + 1 => by
    change powModFermat d t ^ 2 % d = 2 ^ (2 ^ (t + 1)) % d
    rw [powModFermat_eq d t, ← Nat.pow_mod, pow_succ (2 : ℕ) t, pow_mul]

lemma block_excludes {t first width i : ℕ} (hgood : blockGood t first width = true)
    (hi1 : first ≤ i) (hi2 : i < first + width) (hp : (candidate t i).Prime) :
    ¬ candidate t i ∣ 2 ^ (2 ^ t) + 1 := by
  intro hdvd
  let d := block t first width
  have hD : candidate t i ∣ d := by
    unfold d block
    apply List.dvd_prod
    apply List.mem_map.mpr
    exact ⟨i - first, List.mem_range.mpr (by omega), by rw [Nat.add_sub_of_le hi1]⟩
  have hg : Nat.gcd (powModFermat d t + 1) d = 1 := by
    exact beq_iff_eq.mp hgood
  have hsource : candidate t i ∣ (powModFermat d t + 1) % d := by
    rw [powModFermat_eq d t, Nat.mod_add_mod]
    exact (Nat.dvd_mod_iff hD).mpr hdvd
  have h := Nat.dvd_gcd ((Nat.dvd_mod_iff hD).mp hsource) hD
  rw [hg] at h
  exact hp.not_dvd_one h

def candidateCount (t : ℕ) : ℕ := (2 ^ 53 / 2 ^ (t + 1)) / 3 + 1

def blockCount (t : ℕ) : ℕ := (candidateCount t + 511) / 512

def goodAt (t b : ℕ) : Bool := blockGood t (512*b) (min 512 (candidateCount t - 512*b))

private lemma useGroup {t b g len : ℕ}
    (good : ∀ j : Fin len, goodAt t (8*g + j.val) = true)
    (h : b / 8 = g) (hmod : b % 8 < len) : goodAt t b = true := by
  have hsum : 8 * g + b % 8 = b := by omega
  simpa only [hsum] using good ⟨b%8,hmod⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_0 : ∀ i : Fin 8, goodAt 33 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_1 : ∀ i : Fin 8, goodAt 33 (8+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_2 : ∀ i : Fin 8, goodAt 33 (16+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_3 : ∀ i : Fin 8, goodAt 33 (24+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_4 : ∀ i : Fin 8, goodAt 33 (32+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_5 : ∀ i : Fin 8, goodAt 33 (40+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_6 : ∀ i : Fin 8, goodAt 33 (48+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_7 : ∀ i : Fin 8, goodAt 33 (56+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_8 : ∀ i : Fin 8, goodAt 33 (64+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_9 : ∀ i : Fin 8, goodAt 33 (72+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_10 : ∀ i : Fin 8, goodAt 33 (80+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_11 : ∀ i : Fin 8, goodAt 33 (88+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_12 : ∀ i : Fin 8, goodAt 33 (96+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_13 : ∀ i : Fin 8, goodAt 33 (104+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_14 : ∀ i : Fin 8, goodAt 33 (112+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_15 : ∀ i : Fin 8, goodAt 33 (120+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_16 : ∀ i : Fin 8, goodAt 33 (128+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_17 : ∀ i : Fin 8, goodAt 33 (136+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_18 : ∀ i : Fin 8, goodAt 33 (144+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_19 : ∀ i : Fin 8, goodAt 33 (152+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_20 : ∀ i : Fin 8, goodAt 33 (160+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_21 : ∀ i : Fin 8, goodAt 33 (168+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_22 : ∀ i : Fin 8, goodAt 33 (176+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_23 : ∀ i : Fin 8, goodAt 33 (184+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_24 : ∀ i : Fin 8, goodAt 33 (192+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_25 : ∀ i : Fin 8, goodAt 33 (200+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_26 : ∀ i : Fin 8, goodAt 33 (208+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_27 : ∀ i : Fin 8, goodAt 33 (216+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_28 : ∀ i : Fin 8, goodAt 33 (224+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_29 : ∀ i : Fin 8, goodAt 33 (232+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_30 : ∀ i : Fin 8, goodAt 33 (240+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_31 : ∀ i : Fin 8, goodAt 33 (248+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_32 : ∀ i : Fin 8, goodAt 33 (256+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_33 : ∀ i : Fin 8, goodAt 33 (264+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_34 : ∀ i : Fin 8, goodAt 33 (272+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_35 : ∀ i : Fin 8, goodAt 33 (280+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_36 : ∀ i : Fin 8, goodAt 33 (288+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_37 : ∀ i : Fin 8, goodAt 33 (296+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_38 : ∀ i : Fin 8, goodAt 33 (304+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_39 : ∀ i : Fin 8, goodAt 33 (312+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_40 : ∀ i : Fin 8, goodAt 33 (320+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_41 : ∀ i : Fin 8, goodAt 33 (328+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group33_42 : ∀ i : Fin 6, goodAt 33 (336+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level33 (b : ℕ) (hb : b < 342) : goodAt 33 b = true := by
  generalize h : b/8 = g
  have hg : g < 43 := by omega
  interval_cases g
  · exact useGroup (t := 33) (b := b) (g := 0) (len := 8) group33_0 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 1) (len := 8) group33_1 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 2) (len := 8) group33_2 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 3) (len := 8) group33_3 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 4) (len := 8) group33_4 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 5) (len := 8) group33_5 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 6) (len := 8) group33_6 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 7) (len := 8) group33_7 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 8) (len := 8) group33_8 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 9) (len := 8) group33_9 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 10) (len := 8) group33_10 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 11) (len := 8) group33_11 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 12) (len := 8) group33_12 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 13) (len := 8) group33_13 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 14) (len := 8) group33_14 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 15) (len := 8) group33_15 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 16) (len := 8) group33_16 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 17) (len := 8) group33_17 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 18) (len := 8) group33_18 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 19) (len := 8) group33_19 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 20) (len := 8) group33_20 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 21) (len := 8) group33_21 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 22) (len := 8) group33_22 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 23) (len := 8) group33_23 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 24) (len := 8) group33_24 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 25) (len := 8) group33_25 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 26) (len := 8) group33_26 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 27) (len := 8) group33_27 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 28) (len := 8) group33_28 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 29) (len := 8) group33_29 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 30) (len := 8) group33_30 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 31) (len := 8) group33_31 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 32) (len := 8) group33_32 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 33) (len := 8) group33_33 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 34) (len := 8) group33_34 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 35) (len := 8) group33_35 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 36) (len := 8) group33_36 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 37) (len := 8) group33_37 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 38) (len := 8) group33_38 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 39) (len := 8) group33_39 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 40) (len := 8) group33_40 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 41) (len := 8) group33_41 h (by omega)
  · exact useGroup (t := 33) (b := b) (g := 42) (len := 6) group33_42 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_0 : ∀ i : Fin 8, goodAt 34 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_1 : ∀ i : Fin 8, goodAt 34 (8+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_2 : ∀ i : Fin 8, goodAt 34 (16+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_3 : ∀ i : Fin 8, goodAt 34 (24+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_4 : ∀ i : Fin 8, goodAt 34 (32+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_5 : ∀ i : Fin 8, goodAt 34 (40+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_6 : ∀ i : Fin 8, goodAt 34 (48+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_7 : ∀ i : Fin 8, goodAt 34 (56+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_8 : ∀ i : Fin 8, goodAt 34 (64+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_9 : ∀ i : Fin 8, goodAt 34 (72+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_10 : ∀ i : Fin 8, goodAt 34 (80+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_11 : ∀ i : Fin 8, goodAt 34 (88+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_12 : ∀ i : Fin 8, goodAt 34 (96+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_13 : ∀ i : Fin 8, goodAt 34 (104+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_14 : ∀ i : Fin 8, goodAt 34 (112+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_15 : ∀ i : Fin 8, goodAt 34 (120+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_16 : ∀ i : Fin 8, goodAt 34 (128+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_17 : ∀ i : Fin 8, goodAt 34 (136+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_18 : ∀ i : Fin 8, goodAt 34 (144+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_19 : ∀ i : Fin 8, goodAt 34 (152+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_20 : ∀ i : Fin 8, goodAt 34 (160+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group34_21 : ∀ i : Fin 3, goodAt 34 (168+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level34 (b : ℕ) (hb : b < 171) : goodAt 34 b = true := by
  generalize h : b/8 = g
  have hg : g < 22 := by omega
  interval_cases g
  · exact useGroup (t := 34) (b := b) (g := 0) (len := 8) group34_0 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 1) (len := 8) group34_1 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 2) (len := 8) group34_2 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 3) (len := 8) group34_3 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 4) (len := 8) group34_4 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 5) (len := 8) group34_5 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 6) (len := 8) group34_6 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 7) (len := 8) group34_7 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 8) (len := 8) group34_8 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 9) (len := 8) group34_9 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 10) (len := 8) group34_10 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 11) (len := 8) group34_11 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 12) (len := 8) group34_12 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 13) (len := 8) group34_13 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 14) (len := 8) group34_14 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 15) (len := 8) group34_15 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 16) (len := 8) group34_16 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 17) (len := 8) group34_17 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 18) (len := 8) group34_18 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 19) (len := 8) group34_19 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 20) (len := 8) group34_20 h (by omega)
  · exact useGroup (t := 34) (b := b) (g := 21) (len := 3) group34_21 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_0 : ∀ i : Fin 8, goodAt 35 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_1 : ∀ i : Fin 8, goodAt 35 (8+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_2 : ∀ i : Fin 8, goodAt 35 (16+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_3 : ∀ i : Fin 8, goodAt 35 (24+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_4 : ∀ i : Fin 8, goodAt 35 (32+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_5 : ∀ i : Fin 8, goodAt 35 (40+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_6 : ∀ i : Fin 8, goodAt 35 (48+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_7 : ∀ i : Fin 8, goodAt 35 (56+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_8 : ∀ i : Fin 8, goodAt 35 (64+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_9 : ∀ i : Fin 8, goodAt 35 (72+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group35_10 : ∀ i : Fin 6, goodAt 35 (80+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level35 (b : ℕ) (hb : b < 86) : goodAt 35 b = true := by
  generalize h : b/8 = g
  have hg : g < 11 := by omega
  interval_cases g
  · exact useGroup (t := 35) (b := b) (g := 0) (len := 8) group35_0 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 1) (len := 8) group35_1 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 2) (len := 8) group35_2 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 3) (len := 8) group35_3 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 4) (len := 8) group35_4 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 5) (len := 8) group35_5 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 6) (len := 8) group35_6 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 7) (len := 8) group35_7 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 8) (len := 8) group35_8 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 9) (len := 8) group35_9 h (by omega)
  · exact useGroup (t := 35) (b := b) (g := 10) (len := 6) group35_10 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group37_0 : ∀ i : Fin 8, goodAt 37 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group37_1 : ∀ i : Fin 8, goodAt 37 (8+i.val) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group37_2 : ∀ i : Fin 6, goodAt 37 (16+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level37 (b : ℕ) (hb : b < 22) : goodAt 37 b = true := by
  generalize h : b/8 = g
  have hg : g < 3 := by omega
  interval_cases g
  · exact useGroup (t := 37) (b := b) (g := 0) (len := 8) group37_0 h (by omega)
  · exact useGroup (t := 37) (b := b) (g := 1) (len := 8) group37_1 h (by omega)
  · exact useGroup (t := 37) (b := b) (g := 2) (len := 6) group37_2 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group39_0 : ∀ i : Fin 6, goodAt 39 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level39 (b : ℕ) (hb : b < 6) : goodAt 39 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 39) (b := b) (g := 0) (len := 6) group39_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group40_0 : ∀ i : Fin 3, goodAt 40 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level40 (b : ℕ) (hb : b < 3) : goodAt 40 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 40) (b := b) (g := 0) (len := 3) group40_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group41_0 : ∀ i : Fin 2, goodAt 41 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level41 (b : ℕ) (hb : b < 2) : goodAt 41 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 41) (b := b) (g := 0) (len := 2) group41_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group42_0 : ∀ i : Fin 1, goodAt 42 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level42 (b : ℕ) (hb : b < 1) : goodAt 42 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 42) (b := b) (g := 0) (len := 1) group42_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group43_0 : ∀ i : Fin 1, goodAt 43 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level43 (b : ℕ) (hb : b < 1) : goodAt 43 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 43) (b := b) (g := 0) (len := 1) group43_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group44_0 : ∀ i : Fin 1, goodAt 44 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level44 (b : ℕ) (hb : b < 1) : goodAt 44 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 44) (b := b) (g := 0) (len := 1) group44_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group45_0 : ∀ i : Fin 1, goodAt 45 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level45 (b : ℕ) (hb : b < 1) : goodAt 45 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 45) (b := b) (g := 0) (len := 1) group45_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group46_0 : ∀ i : Fin 1, goodAt 46 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level46 (b : ℕ) (hb : b < 1) : goodAt 46 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 46) (b := b) (g := 0) (len := 1) group46_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group47_0 : ∀ i : Fin 1, goodAt 47 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level47 (b : ℕ) (hb : b < 1) : goodAt 47 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 47) (b := b) (g := 0) (len := 1) group47_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group48_0 : ∀ i : Fin 1, goodAt 48 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level48 (b : ℕ) (hb : b < 1) : goodAt 48 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 48) (b := b) (g := 0) (len := 1) group48_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group49_0 : ∀ i : Fin 1, goodAt 49 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level49 (b : ℕ) (hb : b < 1) : goodAt 49 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 49) (b := b) (g := 0) (len := 1) group49_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group50_0 : ∀ i : Fin 1, goodAt 50 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level50 (b : ℕ) (hb : b < 1) : goodAt 50 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 50) (b := b) (g := 0) (len := 1) group50_0 h (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 7000 in
private lemma group51_0 : ∀ i : Fin 1, goodAt 51 (0+i.val) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
private lemma level51 (b : ℕ) (hb : b < 1) : goodAt 51 b = true := by
  generalize h : b/8 = g
  have hg : g < 1 := by omega
  interval_cases g
  · exact useGroup (t := 51) (b := b) (g := 0) (len := 1) group51_0 h (by omega)

lemma good_levels {t b : ℕ} (ht1 : 33 ≤ t) (ht2 : t < 52) (ht36 : t ≠ 36) (ht38 : t ≠ 38)
    (hb : b < blockCount t) : goodAt t b = true := by
  interval_cases t
  · exact level33 b (by simpa [blockCount, candidateCount] using hb)
  · exact level34 b (by simpa [blockCount, candidateCount] using hb)
  · exact level35 b (by simpa [blockCount, candidateCount] using hb)
  · exact (ht36 rfl).elim
  · exact level37 b (by simpa [blockCount, candidateCount] using hb)
  · exact (ht38 rfl).elim
  · exact level39 b (by simpa [blockCount, candidateCount] using hb)
  · exact level40 b (by simpa [blockCount, candidateCount] using hb)
  · exact level41 b (by simpa [blockCount, candidateCount] using hb)
  · exact level42 b (by simpa [blockCount, candidateCount] using hb)
  · exact level43 b (by simpa [blockCount, candidateCount] using hb)
  · exact level44 b (by simpa [blockCount, candidateCount] using hb)
  · exact level45 b (by simpa [blockCount, candidateCount] using hb)
  · exact level46 b (by simpa [blockCount, candidateCount] using hb)
  · exact level47 b (by simpa [blockCount, candidateCount] using hb)
  · exact level48 b (by simpa [blockCount, candidateCount] using hb)
  · exact level49 b (by simpa [blockCount, candidateCount] using hb)
  · exact level50 b (by simpa [blockCount, candidateCount] using hb)
  · exact level51 b (by simpa [blockCount, candidateCount] using hb)

lemma index_excludes {t i : ℕ} (ht1 : 33 ≤ t) (ht2 : t < 52) (ht36 : t ≠ 36) (ht38 : t ≠ 38)
    (hi : i < candidateCount t) (hp : (candidate t i).Prime) :
    ¬ candidate t i ∣ 2 ^ (2 ^ t) + 1 := by
  let b := i / 512
  have hb : b < blockCount t := by unfold b blockCount; omega
  have hg := good_levels ht1 ht2 ht36 ht38 hb
  unfold goodAt at hg
  apply block_excludes hg (i := i) _ _ hp <;> dsimp [b] <;> omega

end OMA.Erdos1052HighFermatBlocks

namespace OMA.HighFermatArithmetic

open Finset
open OMA.Erdos1052HighFermatBlocks
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private lemma fermat_dvd_from_test {r t : ℕ} (h : powModFermat r t + 1 = r) :
    r ∣ 2 ^ (2 ^ t) + 1 := by
  rw [powModFermat_eq] at h
  have e := Nat.div_add_mod (2 ^ (2 ^ t)) r
  refine ⟨2 ^ (2 ^ t) / r + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

lemma fermat_dvd_seed {t u : ℕ} (hu : Odd u) : 2 ^ (2 ^ t) + 1 ∣ 2 ^ (2 ^ t * u) + 1 := by
  rw [pow_mul]
  simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2 ^ (2 ^ t)) 1

private lemma mod_three_prod : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := mod_three_prod l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

private lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra! hcon
  have hn0 : n ≠ 0 := by omega
  have key := mod_three_prod n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega

lemma fermat_prime {t : ℕ} (ht : 1 ≤ t) :
    ∃ r, r.Prime ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ r % 3 = 2 := by
  apply prime_two_mod_three
  obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
  have h1 : (2 : ℕ) ^ 2 ^ (j+1) % 3 = 1 := by
    rw [pow_succ', pow_mul, Nat.pow_mod]
    norm_num
  omega

-- The standard order argument, also used in the merged high-exponent reduction for z ≥ 7.
lemma two_pow_succ_dvd_pred {r t : ℕ} (hr : r.Prime) (h : r ∣ 2 ^ (2 ^ t) + 1) :
    2 ^ (t + 1) ∣ r - 1 := by
  have := Fact.mk hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 (by positivity))).mp h) (by norm_num)
  have hz : (2 : ZMod r) ^ 2 ^ t = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ 2 ^ t + 1) r).mpr h
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hn : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h0
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp h0'))
  have hnot : ¬ (2 : ZMod r) ^ 2 ^ t = 1 := by
    rw [hz]
    intro h11
    apply hn
    linear_combination (-1 : ZMod r) * h11
  have hfin : (2 : ZMod r) ^ 2 ^ (t + 1) = 1 := by
    rw [pow_succ, pow_mul, hz]
    norm_num
  have e : orderOf (2 : ZMod r) = 2 ^ (t + 1) := orderOf_eq_prime_pow hnot hfin
  rw [← e]
  exact ZMod.orderOf_dvd_card_sub_one hn

private lemma index_of_small_prime {r t : ℕ} (hr : r.Prime) (h3 : r % 3 = 2)
    (hlarge : r ≤ 2 ^ 53) (hD : 2 ^ (t+1) ∣ r-1) :
    ∃ i < candidateCount t, candidate t i = r := by
  let a := 2 ^ (t+1)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨k, hk⟩ := hD
  change r - 1 = a * k at hk
  have hrval : r = a * k + 1 := by have := hr.two_le; omega
  have hnot : a % 3 ≠ 0 := by
    intro h
    have hdiv : 3 ∣ (2 : ℕ) ^ (t+1) := Nat.dvd_of_mod_eq_zero h
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdiv)
  have hcon : (a % 3 * (k % 3) + 1) % 3 = 2 := by
    calc
      _ = ((a % 3 * (k % 3)) % 3 + 1) % 3 := (Nat.mod_add_mod _ _ _).symm
      _ = (a * k + 1) % 3 := by rw [← Nat.mul_mod, Nat.mod_add_mod]
      _ = 2 := hrval ▸ h3
  have hmod : k % 3 = a % 3 := by
    have check : ∀ x y : Fin 3, x.val ≠ 0 → (x.val * y.val + 1) % 3 = 2 → y.val = x.val := by decide
    exact check ⟨a%3, Nat.mod_lt _ (by decide)⟩ ⟨k%3, Nat.mod_lt _ (by decide)⟩ hnot hcon
  have hl : k ≤ 2 ^ 53 / a := (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega)
  refine ⟨k/3, ?_, ?_⟩
  · unfold candidateCount
    change k / 3 < (2 ^ 53 / a) / 3 + 1
    have := Nat.div_le_div_right hl (c := 3)
    omega
  · unfold candidate
    change a*(3*(k/3)+a%3)+1 = r
    rw [← hmod, Nat.div_add_mod, ← hrval]

lemma large_of_order_bound {r t : ℕ} (hr : r.Prime) (hmod : r % 3 = 2)
    (hdvd : r ∣ 2 ^ (2 ^ t) + 1) (h33 : 33 ≤ t) (h36 : t ≠ 36) (h38 : t ≠ 38)
    (hord : 2 ^ (t+1) ∣ r-1) : 2 ^ 53 + 1 ≤ r := by
  by_cases hbig : 52 ≤ t
  · have hpow : 53 ≤ t+1 := Nat.succ_le_succ hbig
    have hb : 2 ^ 53 ∣ r - 1 := (pow_dvd_pow 2 hpow).trans hord
    have hle : 2 ^ 53 ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hb
    exact (Nat.le_sub_iff_add_le (hr.one_lt.le)).mp hle
  · by_contra hc
    have hsmall : r ≤ 2 ^ 53 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hc)
    obtain ⟨j, hj, he⟩ := index_of_small_prime (t := t) hr hmod hsmall hord
    have hp : (candidate t j).Prime := he.symm ▸ hr
    have hd : candidate t j ∣ 2 ^ (2 ^ t) + 1 := he.symm ▸ hdvd
    have hlt : t < 52 := Nat.lt_of_not_ge hbig
    have hnone := index_excludes (t := t) (i := j) h33 hlt h36 h38 hj hp
    exact hnone hd

lemma large_fermat_prime {r t : ℕ} (hr : r.Prime) (hmod : r % 3 = 2)
    (hdvd : r ∣ 2 ^ (2 ^ t) + 1) (h33 : 33 ≤ t) (h36 : t ≠ 36) (h38 : t ≠ 38) :
    2 ^ 53 + 1 ≤ r :=
  large_of_order_bound (r := r) (t := t) hr hmod hdvd h33 h36 h38
    (two_pow_succ_dvd_pred (r := r) (t := t) hr hdvd)

-- Lucas certificates for two exceptional levels from @stubbi, PR #43324.
private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n-1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n)^(n-1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n)^((n-1)/x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

private theorem prime_2748779069441 : Nat.Prime 2748779069441 := by
  refine prime_of_lucas_list 2748779069441 3 [(2, 39), (5, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_1033434552359452673 : Nat.Prime 1033434552359452673 := by
  refine prime_of_lucas_list 1033434552359452673 3 [(2, 38), (11, 1), (13, 1), (61, 1), (431, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_2917004348489729 : Nat.Prime 2917004348489729 := by
  refine prime_of_lucas_list 2917004348489729 3 [(2, 40), (7, 1), (379, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  refine prime_of_lucas_list 6597069766657 5 [(2, 41), (3, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

private theorem prime_46004029 : Nat.Prime 46004029 := by
  refine prime_of_lucas_list 46004029 2 [(2, 2), (3, 1), (7, 1), (257, 1), (2131, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide +kernel⟩

lemma exclude36_38 {m t u : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hu : Odd u) (hm : m = 2 ^ t * u)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p) : t ≠ 36 ∧ t ≠ 38 := by
  obtain ⟨step, root, unique, -, -, -, -, -⟩ := facts (m := m) (K := 3 ^ 5) (K' := 1 + 3 ^ 5) (N := {3})
      hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have seed {r : ℕ} (hp : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
      (hd : r ∣ 2 ^ (2 ^ t) + 1) : r ∈ P :=
    root r hp h2 (Finset.notMem_singleton.mpr h3) (hd.trans (by rw [hm]; exact fermat_dvd_seed (t := t) hu))
  constructor
  · intro he
    subst t
    have p := seed prime_2748779069441 (by decide) (by decide) (fermat_dvd_from_test (r := 2748779069441) (t := 36) (by decide +kernel))
    have q := seed prime_1033434552359452673 (by decide) (by decide) (fermat_dvd_from_test (r := 1033434552359452673) (t := 36) (by decide +kernel))
    exact (by decide : 2748779069441 ≠ 1033434552359452673)
      (unique 23 (by decide) (by decide) (by decide) _ p _ q (by decide) (by decide))
  · intro he
    subst t
    have p := seed prime_2917004348489729 (by decide) (by decide) (fermat_dvd_from_test (r := 2917004348489729) (t := 38) (by decide +kernel))
    have q := seed prime_6597069766657 (by decide) (by decide) (fermat_dvd_from_test (r := 6597069766657) (t := 38) (by decide +kernel))
    have rr := step 46004029 prime_46004029 (by decide) (by decide) _ q (by decide)
    exact (by decide : 2917004348489729 ≠ 46004029)
      (unique 5 (by decide) (by decide) (by decide) _ p _ rr (by decide) (by decide))

end OMA.HighFermatArithmetic

/-! Removing a sufficiently large seed prime preserves the odd-case frontier bounds. -/

namespace OMA.FiveHighFrontier

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

def abund (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))

structure Bounds (Q : Finset ℕ) : Prop where
  prime : ∀ p ∈ Q, p.Prime ∧ p ≠ 2
  closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q
  unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ Q, ¬ c * c ∣ p + 1
  no61 : ∀ p ∈ Q, ¬ 61 ∣ p + 1
  budget : ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1)
  upper : (244 / 243) * abund Q < 2
  lower : 2 ≤ (1 + 1 / (2 : ℚ) ^ 52) * (244 / 243) * abund Q

private lemma balance_abund {P : Finset ℕ} {m : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * abund P = 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hE := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hE
  have hf : abund P = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    unfold abund
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    field_simp
  rw [hf]
  field_simp
  rw [pow_succ] at hE
  linarith

lemma erase_seed {m r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p)
    (hr : r.Prime) (hroot : r ∣ 2 ^ m + 1) (hr3 : 3 ∣ r + 1)
    (hrbig : 2 ^ 53 + 1 ≤ r) (hm : 53 ≤ m) : Bounds (P.erase r) := by
  classical
  have hr2 : r ≠ 2 := by omega
  have hrnot3 : r ≠ 3 := by omega
  have outside3 {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) := by simpa
  obtain ⟨step, seed, un, root_unique, _, sq, _, core_unique⟩ :=
    facts (m := m) (K := 3 ^ 5) (K' := 1 + 3 ^ 5) (N := {3})
      hP (prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have hrP := seed r hr hr2 (outside3 hrnot3) hroot
  have hnot : ∀ p ∈ P, ¬ r ∣ p + 1 := root_unique r hr hr2 (outside3 hrnot3) hroot
  have hQp : ∀ p ∈ P.erase r, p.Prime ∧ p ≠ 2 := fun p hp => hP p (mem_of_mem_erase hp)
  have hclosed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3)
      (p : ℕ) (hp : p ∈ P.erase r) (hd : c ∣ p + 1) : c ∈ P.erase r := by
    have hpP := mem_of_mem_erase hp
    exact mem_erase.mpr ⟨fun e => hnot p hpP (e ▸ hd), step c hc hc2 (outside3 hc3) p hpP hd⟩
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P.erase r, (p + 1) := by
    intro hd
    have hfull : 3 ^ (5 + 1) ∣ ∏ p ∈ P, (p + 1) := by
      rw [← mul_prod_erase P (fun p => p + 1) hrP, show 3 ^ (5 + 1) = 3 * 3 ^ 5 by decide]
      exact mul_dvd_mul hr3 hd
    exact budget_kernel3 (m := m) (e := 5) (S := P) hP h3 E (Subset.rfl) (hfull.mul_left _)
  have hab := balance_abund (m := m) hP E
  have hsplit : abund P = (1 + 1 / (r : ℚ)) * abund (P.erase r) := by
    unfold abund
    exact (mul_prod_erase _ _ hrP).symm
  rw [hsplit] at hab
  let correction := (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (r : ℚ))
  have hrpos : (0 : ℚ) < r := by exact_mod_cast hr.pos
  have heq : correction * ((244 / 243) * abund (P.erase r)) = 2 := by
    calc
      _ = (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ((1 + 1 / (r : ℚ)) * abund (P.erase r)) := by
        dsimp [correction]
        ring
      _ = 2 := hab
  have hcor : (1 : ℚ) < correction := by
    have hpow : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
    have hrecip : (0 : ℚ) < 1 / (r : ℚ) := by positivity
    exact one_lt_mul_of_lt_of_le (by linarith) (by linarith)
  have hs : (0 : ℚ) < (244 / 243) * abund (P.erase r) := by
    apply mul_pos (by norm_num)
    exact prod_pos fun p _ => by positivity
  have hu : (244 / 243) * abund (P.erase r) < 2 := by
    rw [← heq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hcor hs
  have hrQ : (2 : ℚ) ^ 53 + 1 ≤ r := by exact_mod_cast hrbig
  have hmQ : (2 : ℚ) ^ 53 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hcor' : correction ≤ 1 + 1 / (2 : ℚ) ^ 52 := calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 53) * (1 + 1 / ((2 : ℚ) ^ 53 + 1)) := by
      dsimp [correction]
      have h1 := one_div_le_one_div_of_le (by positivity) hmQ
      have h2 := one_div_le_one_div_of_le (by positivity) hrQ
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = _ := by norm_num
  refine ⟨hQp, hclosed,
    fun c hc hc2 hc3 p hp p' hp' => un c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp) p' (mem_of_mem_erase hp'),
    fun c hc hc2 hc3 p hp => sq c hc hc2 (outside3 hc3) p (mem_of_mem_erase hp),
    fun p hp => core_unique 61 (by decide) (by decide) (by decide) (by decide) p (mem_of_mem_erase hp),
    hled, hu, ?_⟩
  calc
    2 = correction * ((244 / 243) * abund (P.erase r)) := heq.symm
    _ ≤ (1 + 1 / (2 : ℚ) ^ 52) * ((244 / 243) * abund (P.erase r)) :=
      mul_le_mul_of_nonneg_right hcor' hs.le
    _ = _ := (mul_assoc _ _ _).symm


end OMA.FiveHighFrontier

/- The prime-support search with 5503 present and 367 absent.

The frontier soundness argument is from @aroth01 (PR #42246), using the arithmetic
and Graham path bounds of @adammcarter. This branch uses a new finite certificate.
The verifier uses early modular reduction and tests the lower bound at the next
live candidate as in @stubbi's optimization. Every certificate is kernel checked.
-/

namespace OMA.HighWith5503.Support

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let products := subProdsLe N t
    products ++ (products.map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 4 ^ f` (two bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e =>
    if e = 0 then 1 % v else (powMod v f b (e / 4)) ^ 4 * b ^ (e % 4) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def compOriginal (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 32 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 32 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 52 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 52 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  upper : (244 / 243 : ℚ) * (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2
  lower : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^52) * (244 / 243) * (∏ p ∈ P, (1 + 1 / (p : ℚ)))
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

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

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 4 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 4 < 4 ^ f := by
      rw [pow_succ] at h
      omega
    by_cases he : e = 0
    · subst e
      simp [powMod]
    · rw [powMod, if_neg he, powMod_eq v f b (e / 4) hlt]
      conv_rhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul']
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_compOriginal {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : compOriginal p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold compOriginal
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 4 ^ 32 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 32 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 32 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb


inductive Rejections where
  | nil
  | node (v divisor : ℕ) (l r : Rejections)

def properDivisor (p v : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p v && v % p == 0

lemma properDivisor_not_prime {p v : ℕ} (h : properDivisor p v = true) : ¬ v.Prime := by
  simp only [properDivisor, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  intro hp
  have hd : p ∣ v := Nat.dvd_of_mod_eq_zero h.2
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · omega
  · omega

def Rejections.valid : Rejections → Bool
  | .nil => true
  | .node v p l r => properDivisor p v && l.valid && r.valid

def Rejections.rejects (v : ℕ) : Rejections → Bool
  | .nil => false
  | .node q _ l r => if v == q then true else if Nat.blt v q then rejects v l else rejects v r

lemma Rejections.sound (v : ℕ) : ∀ t : Rejections,
    t.valid = true → t.rejects v = true → ¬ v.Prime
  | .nil, _, h => by simp [Rejections.rejects] at h
  | .node q p l r, hvalid, hreject => by
    simp only [Rejections.valid, Bool.and_eq_true] at hvalid
    simp only [Rejections.rejects] at hreject
    split at hreject
    · rename_i heq
      have e : v = q := beq_iff_eq.mp heq
      subst q
      exact properDivisor_not_prime hvalid.1.1
    · split at hreject
      · exact sound v l hvalid.1.2 hreject
      · exact sound v r hvalid.2 hreject

def rejected8 : Rejections := Rejections.node 8 2 (Rejections.nil) (Rejections.nil)
def rejected3551 : Rejections := Rejections.node 3551 53 (Rejections.nil) (Rejections.nil)
def rejected3481 : Rejections := Rejections.node 3481 59 (rejected8) (rejected3551)
def rejected12031 : Rejections := Rejections.node 12031 53 (Rejections.nil) (Rejections.nil)
def rejected13303 : Rejections := Rejections.node 13303 53 (Rejections.nil) (Rejections.nil)
def rejected12191 : Rejections := Rejections.node 12191 73 (rejected12031) (rejected13303)
def rejected9727 : Rejections := Rejections.node 9727 71 (rejected3481) (rejected12191)
def rejected17617 : Rejections := Rejections.node 17617 79 (Rejections.nil) (Rejections.nil)
def rejected19321 : Rejections := Rejections.node 19321 139 (Rejections.nil) (Rejections.nil)
def rejected19303 : Rejections := Rejections.node 19303 97 (rejected17617) (rejected19321)
def rejected26623 : Rejections := Rejections.node 26623 79 (Rejections.nil) (Rejections.nil)
def rejected32761 : Rejections := Rejections.node 32761 181 (rejected26623) (Rejections.nil)
def rejected24511 : Rejections := Rejections.node 24511 127 (rejected19303) (rejected32761)
def rejected17287 : Rejections := Rejections.node 17287 59 (rejected9727) (rejected24511)
def rejected38911 : Rejections := Rejections.node 38911 167 (Rejections.nil) (Rejections.nil)
def rejected48703 : Rejections := Rejections.node 48703 113 (Rejections.nil) (Rejections.nil)
def rejected47071 : Rejections := Rejections.node 47071 103 (rejected38911) (rejected48703)
def rejected55567 : Rejections := Rejections.node 55567 181 (Rejections.nil) (Rejections.nil)
def rejected78943 : Rejections := Rejections.node 78943 89 (rejected55567) (Rejections.nil)
def rejected54463 : Rejections := Rejections.node 54463 107 (rejected47071) (rejected78943)
def rejected104641 : Rejections := Rejections.node 104641 269 (Rejections.nil) (Rejections.nil)
def rejected105463 : Rejections := Rejections.node 105463 263 (Rejections.nil) (Rejections.nil)
def rejected104647 : Rejections := Rejections.node 104647 227 (rejected104641) (rejected105463)
def rejected121801 : Rejections := Rejections.node 121801 349 (Rejections.nil) (Rejections.nil)
def rejected136141 : Rejections := Rejections.node 136141 109 (rejected121801) (Rejections.nil)
def rejected108853 : Rejections := Rejections.node 108853 199 (rejected104647) (rejected136141)
def rejected96127 : Rejections := Rejections.node 96127 97 (rejected54463) (rejected108853)
def rejected33017 : Rejections := Rejections.node 33017 137 (rejected17287) (rejected96127)
def rejected155647 : Rejections := Rejections.node 155647 317 (Rejections.nil) (Rejections.nil)
def rejected186943 : Rejections := Rejections.node 186943 71 (Rejections.nil) (Rejections.nil)
def rejected182557 : Rejections := Rejections.node 182557 311 (rejected155647) (rejected186943)
def rejected195583 : Rejections := Rejections.node 195583 131 (Rejections.nil) (Rejections.nil)
def rejected209113 : Rejections := Rejections.node 209113 79 (Rejections.nil) (Rejections.nil)
def rejected196093 : Rejections := Rejections.node 196093 157 (rejected195583) (rejected209113)
def rejected194563 : Rejections := Rejections.node 194563 53 (rejected182557) (rejected196093)
def rejected309151 : Rejections := Rejections.node 309151 173 (Rejections.nil) (Rejections.nil)
def rejected350611 : Rejections := Rejections.node 350611 67 (Rejections.nil) (Rejections.nil)
def rejected320197 : Rejections := Rejections.node 320197 97 (rejected309151) (rejected350611)
def rejected392191 : Rejections := Rejections.node 392191 173 (Rejections.nil) (Rejections.nil)
def rejected418567 : Rejections := Rejections.node 418567 89 (rejected392191) (Rejections.nil)
def rejected389821 : Rejections := Rejections.node 389821 457 (rejected320197) (rejected418567)
def rejected308863 : Rejections := Rejections.node 308863 73 (rejected194563) (rejected389821)
def rejected492493 : Rejections := Rejections.node 492493 587 (Rejections.nil) (Rejections.nil)
def rejected730231 : Rejections := Rejections.node 730231 61 (Rejections.nil) (Rejections.nil)
def rejected544567 : Rejections := Rejections.node 544567 131 (rejected492493) (rejected730231)
def rejected836167 : Rejections := Rejections.node 836167 71 (Rejections.nil) (Rejections.nil)
def rejected975607 : Rejections := Rejections.node 975607 311 (rejected836167) (Rejections.nil)
def rejected814441 : Rejections := Rejections.node 814441 71 (rejected544567) (rejected975607)
def rejected1106431 : Rejections := Rejections.node 1106431 241 (Rejections.nil) (Rejections.nil)
def rejected1133617 : Rejections := Rejections.node 1133617 53 (Rejections.nil) (Rejections.nil)
def rejected1127551 : Rejections := Rejections.node 1127551 71 (rejected1106431) (rejected1133617)
def rejected1202911 : Rejections := Rejections.node 1202911 211 (Rejections.nil) (Rejections.nil)
def rejected1236607 : Rejections := Rejections.node 1236607 71 (rejected1202911) (Rejections.nil)
def rejected1195903 : Rejections := Rejections.node 1195903 331 (rejected1127551) (rejected1236607)
def rejected1105471 : Rejections := Rejections.node 1105471 151 (rejected814441) (rejected1195903)
def rejected450733 : Rejections := Rejections.node 450733 167 (rejected308863) (rejected1105471)
def rejected150361 : Rejections := Rejections.node 150361 53 (rejected33017) (rejected450733)
def rejected1559287 : Rejections := Rejections.node 1559287 113 (Rejections.nil) (Rejections.nil)
def rejected1800031 : Rejections := Rejections.node 1800031 59 (Rejections.nil) (Rejections.nil)
def rejected1674367 : Rejections := Rejections.node 1674367 547 (rejected1559287) (rejected1800031)
def rejected1969951 : Rejections := Rejections.node 1969951 59 (Rejections.nil) (Rejections.nil)
def rejected2080513 : Rejections := Rejections.node 2080513 71 (Rejections.nil) (Rejections.nil)
def rejected1970047 : Rejections := Rejections.node 1970047 139 (rejected1969951) (rejected2080513)
def rejected1948831 : Rejections := Rejections.node 1948831 257 (rejected1674367) (rejected1970047)
def rejected2289241 : Rejections := Rejections.node 2289241 337 (Rejections.nil) (Rejections.nil)
def rejected2607463 : Rejections := Rejections.node 2607463 577 (Rejections.nil) (Rejections.nil)
def rejected2405503 : Rejections := Rejections.node 2405503 97 (rejected2289241) (rejected2607463)
def rejected3014623 : Rejections := Rejections.node 3014623 641 (Rejections.nil) (Rejections.nil)
def rejected3257767 : Rejections := Rejections.node 3257767 523 (rejected3014623) (Rejections.nil)
def rejected2949607 : Rejections := Rejections.node 2949607 811 (rejected2405503) (rejected3257767)
def rejected2096767 : Rejections := Rejections.node 2096767 233 (rejected1948831) (rejected2949607)
def rejected3871561 : Rejections := Rejections.node 3871561 97 (Rejections.nil) (Rejections.nil)
def rejected4160773 : Rejections := Rejections.node 4160773 113 (Rejections.nil) (Rejections.nil)
def rejected3939967 : Rejections := Rejections.node 3939967 53 (rejected3871561) (rejected4160773)
def rejected4391143 : Rejections := Rejections.node 4391143 509 (Rejections.nil) (Rejections.nil)
def rejected4941823 : Rejections := Rejections.node 4941823 439 (rejected4391143) (Rejections.nil)
def rejected4390783 : Rejections := Rejections.node 4390783 83 (rejected3939967) (rejected4941823)
def rejected4980697 : Rejections := Rejections.node 4980697 1747 (Rejections.nil) (Rejections.nil)
def rejected6028207 : Rejections := Rejections.node 6028207 59 (Rejections.nil) (Rejections.nil)
def rejected5220967 : Rejections := Rejections.node 5220967 103 (rejected4980697) (rejected6028207)
def rejected6237151 : Rejections := Rejections.node 6237151 313 (Rejections.nil) (Rejections.nil)
def rejected7111231 : Rejections := Rejections.node 7111231 523 (rejected6237151) (Rejections.nil)
def rejected6029311 : Rejections := Rejections.node 6029311 103 (rejected5220967) (rejected7111231)
def rejected4946911 : Rejections := Rejections.node 4946911 151 (rejected4390783) (rejected6029311)
def rejected3348607 : Rejections := Rejections.node 3348607 709 (rejected2096767) (rejected4946911)
def rejected7795327 : Rejections := Rejections.node 7795327 373 (Rejections.nil) (Rejections.nil)
def rejected8015263 : Rejections := Rejections.node 8015263 107 (Rejections.nil) (Rejections.nil)
def rejected7879903 : Rejections := Rejections.node 7879903 1307 (rejected7795327) (rejected8015263)
def rejected8851327 : Rejections := Rejections.node 8851327 313 (Rejections.nil) (Rejections.nil)
def rejected9818623 : Rejections := Rejections.node 9818623 157 (Rejections.nil) (Rejections.nil)
def rejected8863741 : Rejections := Rejections.node 8863741 881 (rejected8851327) (rejected9818623)
def rejected8387551 : Rejections := Rejections.node 8387551 137 (rejected7879903) (rejected8863741)
def rejected12057151 : Rejections := Rejections.node 12057151 769 (Rejections.nil) (Rejections.nil)
def rejected13497943 : Rejections := Rejections.node 13497943 101 (Rejections.nil) (Rejections.nil)
def rejected12548611 : Rejections := Rejections.node 12548611 71 (rejected12057151) (rejected13497943)
def rejected13942633 : Rejections := Rejections.node 13942633 67 (Rejections.nil) (Rejections.nil)
def rejected14222371 : Rejections := Rejections.node 14222371 73 (rejected13942633) (Rejections.nil)
def rejected13832383 : Rejections := Rejections.node 13832383 1451 (rejected12548611) (rejected14222371)
def rejected9894727 : Rejections := Rejections.node 9894727 181 (rejected8387551) (rejected13832383)
def rejected14511103 : Rejections := Rejections.node 14511103 97 (Rejections.nil) (Rejections.nil)
def rejected16200823 : Rejections := Rejections.node 16200823 983 (Rejections.nil) (Rejections.nil)
def rejected15759871 : Rejections := Rejections.node 15759871 541 (rejected14511103) (rejected16200823)
def rejected16775071 : Rejections := Rejections.node 16775071 1447 (Rejections.nil) (Rejections.nil)
def rejected16775167 : Rejections := Rejections.node 16775167 1531 (rejected16775071) (Rejections.nil)
def rejected16646143 : Rejections := Rejections.node 16646143 113 (rejected15759871) (rejected16775167)
def rejected17702647 : Rejections := Rejections.node 17702647 1553 (Rejections.nil) (Rejections.nil)
def rejected18732211 : Rejections := Rejections.node 18732211 3581 (Rejections.nil) (Rejections.nil)
def rejected17727487 : Rejections := Rejections.node 17727487 457 (rejected17702647) (rejected18732211)
def rejected19246333 : Rejections := Rejections.node 19246333 1259 (Rejections.nil) (Rejections.nil)
def rejected19254127 : Rejections := Rejections.node 19254127 2099 (rejected19246333) (Rejections.nil)
def rejected19246321 : Rejections := Rejections.node 19246321 1571 (rejected17727487) (rejected19254127)
def rejected16777087 : Rejections := Rejections.node 16777087 71 (rejected16646143) (rejected19246321)
def rejected14396203 : Rejections := Rejections.node 14396203 1447 (rejected9894727) (rejected16777087)
def rejected7255543 : Rejections := Rejections.node 7255543 73 (rejected3348607) (rejected14396203)
def rejected1253233 : Rejections := Rejections.node 1253233 877 (rejected150361) (rejected7255543)
def rejected20883601 : Rejections := Rejections.node 20883601 557 (Rejections.nil) (Rejections.nil)
def rejected24112831 : Rejections := Rejections.node 24112831 67 (Rejections.nil) (Rejections.nil)
def rejected22436221 : Rejections := Rejections.node 22436221 859 (rejected20883601) (rejected24112831)
def rejected24948733 : Rejections := Rejections.node 24948733 941 (Rejections.nil) (Rejections.nil)
def rejected26968063 : Rejections := Rejections.node 26968063 643 (Rejections.nil) (Rejections.nil)
def rejected26557477 : Rejections := Rejections.node 26557477 241 (rejected24948733) (rejected26968063)
def rejected24608767 : Rejections := Rejections.node 24608767 89 (rejected22436221) (rejected26557477)
def rejected27666607 : Rejections := Rejections.node 27666607 1163 (Rejections.nil) (Rejections.nil)
def rejected28444903 : Rejections := Rejections.node 28444903 59 (Rejections.nil) (Rejections.nil)
def rejected27885271 : Rejections := Rejections.node 27885271 257 (rejected27666607) (rejected28444903)
def rejected31215607 : Rejections := Rejections.node 31215607 349 (Rejections.nil) (Rejections.nil)
def rejected31519231 : Rejections := Rejections.node 31519231 467 (rejected31215607) (Rejections.nil)
def rejected30972511 : Rejections := Rejections.node 30972511 53 (rejected27885271) (rejected31519231)
def rejected27000703 : Rejections := Rejections.node 27000703 157 (rejected24608767) (rejected30972511)
def rejected33062023 : Rejections := Rejections.node 33062023 877 (Rejections.nil) (Rejections.nil)
def rejected33550207 : Rejections := Rejections.node 33550207 761 (Rejections.nil) (Rejections.nil)
def rejected33288223 : Rejections := Rejections.node 33288223 887 (rejected33062023) (rejected33550207)
def rejected35450647 : Rejections := Rejections.node 35450647 953 (Rejections.nil) (Rejections.nil)
def rejected36231751 : Rejections := Rejections.node 36231751 5927 (rejected35450647) (Rejections.nil)
def rejected35405311 : Rejections := Rejections.node 35405311 617 (rejected33288223) (rejected36231751)
def rejected38492647 : Rejections := Rejections.node 38492647 61 (Rejections.nil) (Rejections.nil)
def rejected40414393 : Rejections := Rejections.node 40414393 193 (Rejections.nil) (Rejections.nil)
def rejected38797237 : Rejections := Rejections.node 38797237 73 (rejected38492647) (rejected40414393)
def rejected48195841 : Rejections := Rejections.node 48195841 73 (Rejections.nil) (Rejections.nil)
def rejected48234127 : Rejections := Rejections.node 48234127 6451 (rejected48195841) (Rejections.nil)
def rejected44872447 : Rejections := Rejections.node 44872447 1087 (rejected38797237) (rejected48234127)
def rejected38488063 : Rejections := Rejections.node 38488063 257 (rejected35405311) (rejected44872447)
def rejected32060983 : Rejections := Rejections.node 32060983 251 (rejected27000703) (rejected38488063)
def rejected49897213 : Rejections := Rejections.node 49897213 1499 (Rejections.nil) (Rejections.nil)
def rejected52124287 : Rejections := Rejections.node 52124287 359 (Rejections.nil) (Rejections.nil)
def rejected50200063 : Rejections := Rejections.node 50200063 53 (rejected49897213) (rejected52124287)
def rejected53514751 : Rejections := Rejections.node 53514751 61 (Rejections.nil) (Rejections.nil)
def rejected53576701 : Rejections := Rejections.node 53576701 3389 (Rejections.nil) (Rejections.nil)
def rejected53576671 : Rejections := Rejections.node 53576671 71 (rejected53514751) (rejected53576701)
def rejected53114917 : Rejections := Rejections.node 53114917 1283 (rejected50200063) (rejected53576671)
def rejected56463853 : Rejections := Rejections.node 56463853 109 (Rejections.nil) (Rejections.nil)
def rejected56889823 : Rejections := Rejections.node 56889823 863 (Rejections.nil) (Rejections.nil)
def rejected56889487 : Rejections := Rejections.node 56889487 3671 (rejected56463853) (rejected56889823)
def rejected66609001 : Rejections := Rejections.node 66609001 229 (Rejections.nil) (Rejections.nil)
def rejected67096573 : Rejections := Rejections.node 67096573 397 (rejected66609001) (Rejections.nil)
def rejected62431231 : Rejections := Rejections.node 62431231 101 (rejected56889487) (rejected67096573)
def rejected55326223 : Rejections := Rejections.node 55326223 53 (rejected53114917) (rejected62431231)
def rejected72163327 : Rejections := Rejections.node 72163327 599 (Rejections.nil) (Rejections.nil)
def rejected76975543 : Rejections := Rejections.node 76975543 211 (Rejections.nil) (Rejections.nil)
def rejected72551551 : Rejections := Rejections.node 72551551 229 (rejected72163327) (rejected76975543)
def rejected77016487 : Rejections := Rejections.node 77016487 3137 (Rejections.nil) (Rejections.nil)
def rejected77594623 : Rejections := Rejections.node 77594623 61 (rejected77016487) (Rejections.nil)
def rejected76986367 : Rejections := Rejections.node 76986367 163 (rejected72551551) (rejected77594623)
def rejected79069183 : Rejections := Rejections.node 79069183 4999 (Rejections.nil) (Rejections.nil)
def rejected80790727 : Rejections := Rejections.node 80790727 1733 (Rejections.nil) (Rejections.nil)
def rejected79142911 : Rejections := Rejections.node 79142911 79 (rejected79069183) (rejected80790727)
def rejected89456767 : Rejections := Rejections.node 89456767 1033 (Rejections.nil) (Rejections.nil)
def rejected96456847 : Rejections := Rejections.node 96456847 1013 (rejected89456767) (Rejections.nil)
def rejected89456701 : Rejections := Rejections.node 89456701 7951 (rejected79142911) (rejected96456847)
def rejected77621503 : Rejections := Rejections.node 77621503 4253 (rejected76986367) (rejected89456701)
def rejected70252543 : Rejections := Rejections.node 70252543 2609 (rejected55326223) (rejected77621503)
def rejected49808383 : Rejections := Rejections.node 49808383 83 (rejected32060983) (rejected70252543)
def rejected96468991 : Rejections := Rejections.node 96468991 83 (Rejections.nil) (Rejections.nil)
def rejected100401151 : Rejections := Rejections.node 100401151 131 (Rejections.nil) (Rejections.nil)
def rejected96951853 : Rejections := Rejections.node 96951853 113 (rejected96468991) (rejected100401151)
def rejected106229797 : Rejections := Rejections.node 106229797 487 (Rejections.nil) (Rejections.nil)
def rejected113767903 : Rejections := Rejections.node 113767903 193 (Rejections.nil) (Rejections.nil)
def rejected110592721 : Rejections := Rejections.node 110592721 283 (rejected106229797) (rejected113767903)
def rejected104248831 : Rejections := Rejections.node 104248831 977 (rejected96951853) (rejected110592721)
def rejected115177291 : Rejections := Rejections.node 115177291 3257 (Rejections.nil) (Rejections.nil)
def rejected123890047 : Rejections := Rejections.node 123890047 89 (Rejections.nil) (Rejections.nil)
def rejected116088757 : Rejections := Rejections.node 116088757 1181 (rejected115177291) (rejected123890047)
def rejected124847221 : Rejections := Rejections.node 124847221 577 (Rejections.nil) (Rejections.nil)
def rejected128244223 : Rejections := Rejections.node 128244223 3821 (rejected124847221) (Rejections.nil)
def rejected123896053 : Rejections := Rejections.node 123896053 373 (rejected116088757) (rejected128244223)
def rejected113779711 : Rejections := Rejections.node 113779711 53 (rejected104248831) (rejected123896053)
def rejected134216671 : Rejections := Rejections.node 134216671 229 (Rejections.nil) (Rejections.nil)
def rejected144326563 : Rejections := Rejections.node 144326563 229 (Rejections.nil) (Rejections.nil)
def rejected141621247 : Rejections := Rejections.node 141621247 53 (rejected134216671) (rejected144326563)
def rejected145092097 : Rejections := Rejections.node 145092097 6229 (Rejections.nil) (Rejections.nil)
def rejected153941653 : Rejections := Rejections.node 153941653 127 (rejected145092097) (Rejections.nil)
def rejected144326647 : Rejections := Rejections.node 144326647 9403 (rejected141621247) (rejected153941653)
def rejected155188063 : Rejections := Rejections.node 155188063 157 (Rejections.nil) (Rejections.nil)
def rejected159382297 : Rejections := Rejections.node 159382297 9967 (Rejections.nil) (Rejections.nil)
def rejected155188951 : Rejections := Rejections.node 155188951 67 (rejected155188063) (rejected159382297)
def rejected178913341 : Rejections := Rejections.node 178913341 617 (Rejections.nil) (Rejections.nil)
def rejected186805951 : Rejections := Rejections.node 186805951 127 (rejected178913341) (Rejections.nil)
def rejected166849783 : Rejections := Rejections.node 166849783 1583 (rejected155188951) (rejected186805951)
def rejected153951103 : Rejections := Rejections.node 153951103 829 (rejected144326647) (rejected166849783)
def rejected134193151 : Rejections := Rejections.node 134193151 1381 (rejected113779711) (rejected153951103)
def rejected192936511 : Rejections := Rejections.node 192936511 347 (Rejections.nil) (Rejections.nil)
def rejected214310911 : Rejections := Rejections.node 214310911 1531 (Rejections.nil) (Rejections.nil)
def rejected208497151 : Rejections := Rejections.node 208497151 619 (rejected192936511) (rejected214310911)
def rejected247779967 : Rejections := Rejections.node 247779967 101 (Rejections.nil) (Rejections.nil)
def rejected249724927 : Rejections := Rejections.node 249724927 1367 (rejected247779967) (Rejections.nil)
def rejected215744383 : Rejections := Rejections.node 215744383 101 (rejected208497151) (rejected249724927)
def rejected259213183 : Rejections := Rejections.node 259213183 2503 (Rejections.nil) (Rejections.nil)
def rejected266436007 : Rejections := Rejections.node 266436007 89 (Rejections.nil) (Rejections.nil)
def rejected266337541 : Rejections := Rejections.node 266337541 131 (rejected259213183) (rejected266436007)
def rejected288653311 : Rejections := Rejections.node 288653311 59 (Rejections.nil) (Rejections.nil)
def rejected290206141 : Rejections := Rejections.node 290206141 137 (rejected288653311) (Rejections.nil)
def rejected269779063 : Rejections := Rejections.node 269779063 53 (rejected266337541) (rejected290206141)
def rejected252522481 : Rejections := Rejections.node 252522481 6247 (rejected215744383) (rejected269779063)
def rejected308065951 : Rejections := Rejections.node 308065951 79 (Rejections.nil) (Rejections.nil)
def rejected333754207 : Rejections := Rejections.node 333754207 3301 (Rejections.nil) (Rejections.nil)
def rejected316601983 : Rejections := Rejections.node 316601983 127 (rejected308065951) (rejected333754207)
def rejected385805311 : Rejections := Rejections.node 385805311 2473 (Rejections.nil) (Rejections.nil)
def rejected385826647 : Rejections := Rejections.node 385826647 61 (rejected385805311) (Rejections.nil)
def rejected377538817 : Rejections := Rejections.node 377538817 59 (rejected316601983) (rejected385826647)
def rejected385872931 : Rejections := Rejections.node 385872931 233 (Rejections.nil) (Rejections.nil)
def rejected401604607 : Rejections := Rejections.node 401604607 127 (Rejections.nil) (Rejections.nil)
def rejected385875967 : Rejections := Rejections.node 385875967 263 (rejected385872931) (rejected401604607)
def rejected431980543 : Rejections := Rejections.node 431980543 71 (Rejections.nil) (Rejections.nil)
def rejected432012487 : Rejections := Rejections.node 432012487 53 (rejected431980543) (Rejections.nil)
def rejected424919647 : Rejections := Rejections.node 424919647 163 (rejected385875967) (rejected432012487)
def rejected385827391 : Rejections := Rejections.node 385827391 103 (rejected377538817) (rejected424919647)
def rejected299714647 : Rejections := Rejections.node 299714647 8923 (rejected252522481) (rejected385827391)
def rejected191430583 : Rejections := Rejections.node 191430583 401 (rejected134193151) (rejected299714647)
def rejected96468247 : Rejections := Rejections.node 96468247 1789 (rejected49808383) (rejected191430583)
def rejected19787623 : Rejections := Rejections.node 19787623 139 (rejected1253233) (rejected96468247)
def rejected455118847 : Rejections := Rejections.node 455118847 7247 (Rejections.nil) (Rejections.nil)
def rejected495496237 : Rejections := Rejections.node 495496237 2099 (Rejections.nil) (Rejections.nil)
def rejected464350591 : Rejections := Rejections.node 464350591 59 (rejected455118847) (rejected495496237)
def rejected536870911 : Rejections := Rejections.node 536870911 233 (Rejections.nil) (Rejections.nil)
def rejected566484991 : Rejections := Rejections.node 566484991 15541 (Rejections.nil) (Rejections.nil)
def rejected557629543 : Rejections := Rejections.node 557629543 67 (rejected536870911) (rejected566484991)
def rejected536803327 : Rejections := Rejections.node 536803327 5197 (rejected464350591) (rejected557629543)
def rejected577306591 : Rejections := Rejections.node 577306591 7121 (Rejections.nil) (Rejections.nil)
def rejected621012541 : Rejections := Rejections.node 621012541 89 (Rejections.nil) (Rejections.nil)
def rejected615841663 : Rejections := Rejections.node 615841663 1289 (rejected577306591) (rejected621012541)
def rejected628584493 : Rejections := Rejections.node 628584493 167 (Rejections.nil) (Rejections.nil)
def rejected633204223 : Rejections := Rejections.node 633204223 1723 (rejected628584493) (Rejections.nil)
def rejected623862571 : Rejections := Rejections.node 623862571 709 (rejected615841663) (rejected633204223)
def rejected577200913 : Rejections := Rejections.node 577200913 67 (rejected536803327) (rejected623862571)
def rejected637532383 : Rejections := Rejections.node 637532383 419 (Rejections.nil) (Rejections.nil)
def rejected771227647 : Rejections := Rejections.node 771227647 109 (Rejections.nil) (Rejections.nil)
def rejected637534207 : Rejections := Rejections.node 637534207 509 (rejected637532383) (rejected771227647)
def rejected787349503 : Rejections := Rejections.node 787349503 53 (Rejections.nil) (Rejections.nil)
def rejected803111167 : Rejections := Rejections.node 803111167 151 (rejected787349503) (Rejections.nil)
def rejected771656623 : Rejections := Rejections.node 771656623 233 (rejected637534207) (rejected803111167)
def rejected856530943 : Rejections := Rejections.node 856530943 17957 (Rejections.nil) (Rejections.nil)
def rejected904432897 : Rejections := Rejections.node 904432897 569 (Rejections.nil) (Rejections.nil)
def rejected864026623 : Rejections := Rejections.node 864026623 6091 (rejected856530943) (rejected904432897)
def rejected1036148863 : Rejections := Rejections.node 1036148863 151 (Rejections.nil) (Rejections.nil)
def rejected1057808671 : Rejections := Rejections.node 1057808671 2531 (rejected1036148863) (Rejections.nil)
def rejected910230703 : Rejections := Rejections.node 910230703 107 (rejected864026623) (rejected1057808671)
def rejected803207683 : Rejections := Rejections.node 803207683 83 (rejected771656623) (rejected910230703)
def rejected633208831 : Rejections := Rejections.node 633208831 1571 (rejected577200913) (rejected803207683)
def rejected1073733631 : Rejections := Rejections.node 1073733631 8941 (Rejections.nil) (Rejections.nil)
def rejected1154613247 : Rejections := Rejections.node 1154613247 3877 (Rejections.nil) (Rejections.nil)
def rejected1115259127 : Rejections := Rejections.node 1115259127 263 (rejected1073733631) (rejected1154613247)
def rejected1241511541 : Rejections := Rejections.node 1241511541 67 (Rejections.nil) (Rejections.nil)
def rejected1266286591 : Rejections := Rejections.node 1266286591 101 (Rejections.nil) (Rejections.nil)
def rejected1242025087 : Rejections := Rejections.node 1242025087 61 (rejected1241511541) (rejected1266286591)
def rejected1160824831 : Rejections := Rejections.node 1160824831 127 (rejected1115259127) (rejected1242025087)
def rejected1542267007 : Rejections := Rejections.node 1542267007 643 (Rejections.nil) (Rejections.nil)
def rejected1543491967 : Rejections := Rejections.node 1543491967 61 (Rejections.nil) (Rejections.nil)
def rejected1543306591 : Rejections := Rejections.node 1543306591 2341 (rejected1542267007) (rejected1543491967)
def rejected1606124287 : Rejections := Rejections.node 1606124287 157 (Rejections.nil) (Rejections.nil)
def rejected1606216207 : Rejections := Rejections.node 1606216207 1319 (rejected1606124287) (Rejections.nil)
def rejected1574506783 : Rejections := Rejections.node 1574506783 4603 (rejected1543306591) (rejected1606216207)
def rejected1275068383 : Rejections := Rejections.node 1275068383 113 (rejected1160824831) (rejected1574506783)
def rejected1714454263 : Rejections := Rejections.node 1714454263 181 (Rejections.nil) (Rejections.nil)
def rejected1728049951 : Rejections := Rejections.node 1728049951 131 (Rejections.nil) (Rejections.nil)
def rejected1714454527 : Rejections := Rejections.node 1714454527 827 (rejected1714454263) (rejected1728049951)
def rejected1857076063 : Rejections := Rejections.node 1857076063 53 (Rejections.nil) (Rejections.nil)
def rejected1857402103 : Rejections := Rejections.node 1857402103 71 (rejected1857076063) (Rejections.nil)
def rejected1770661807 : Rejections := Rejections.node 1770661807 197 (rejected1714454527) (rejected1857402103)
def rejected2115617311 : Rejections := Rejections.node 2115617311 61 (Rejections.nil) (Rejections.nil)
def rejected2147213311 : Rejections := Rejections.node 2147213311 71 (Rejections.nil) (Rejections.nil)
def rejected2147090431 : Rejections := Rejections.node 2147090431 7247 (rejected2115617311) (rejected2147213311)
def rejected2303379703 : Rejections := Rejections.node 2303379703 61 (Rejections.nil) (Rejections.nil)
def rejected2463529183 : Rejections := Rejections.node 2463529183 379 (rejected2303379703) (Rejections.nil)
def rejected2265525061 : Rejections := Rejections.node 2265525061 8069 (rejected2147090431) (rejected2463529183)
def rejected2036086783 : Rejections := Rejections.node 2036086783 20357 (rejected1770661807) (rejected2265525061)
def rejected1714140601 : Rejections := Rejections.node 1714140601 157 (rejected1275068383) (rejected2036086783)
def rejected1073545183 : Rejections := Rejections.node 1073545183 1483 (rejected633208831) (rejected1714140601)
def rejected2483008357 : Rejections := Rejections.node 2483008357 15601 (Rejections.nil) (Rejections.nil)
def rejected2670033661 : Rejections := Rejections.node 2670033661 149 (Rejections.nil) (Rejections.nil)
def rejected2648740333 : Rejections := Rejections.node 2648740333 36761 (rejected2483008357) (rejected2670033661)
def rejected3086613247 : Rejections := Rejections.node 3086613247 3461 (Rejections.nil) (Rejections.nil)
def rejected3212432407 : Rejections := Rejections.node 3212432407 5167 (Rejections.nil) (Rejections.nil)
def rejected3212215813 : Rejections := Rejections.node 3212215813 281 (rejected3086613247) (rejected3212432407)
def rejected2862616573 : Rejections := Rejections.node 2862616573 11393 (rejected2648740333) (rejected3212215813)
def rejected3455473663 : Rejections := Rejections.node 3455473663 269 (Rejections.nil) (Rejections.nil)
def rejected3617731591 : Rejections := Rejections.node 3617731591 73 (Rejections.nil) (Rejections.nil)
def rejected3541324351 : Rejections := Rejections.node 3541324351 58189 (rejected3455473663) (rejected3617731591)
def rejected3964479487 : Rejections := Rejections.node 3964479487 61 (Rejections.nil) (Rejections.nil)
def rejected4294443007 : Rejections := Rejections.node 4294443007 33601 (rejected3964479487) (Rejections.nil)
def rejected3716129503 : Rejections := Rejections.node 3716129503 53 (rejected3541324351) (rejected4294443007)
def rejected3428907007 : Rejections := Rejections.node 3428907007 359 (rejected2862616573) (rejected3716129503)
def rejected4294967293 : Rejections := Rejections.node 4294967293 9241 (Rejections.nil) (Rejections.nil)
def rejected4461036511 : Rejections := Rejections.node 4461036511 347 (Rejections.nil) (Rejections.nil)
def rejected4316421127 : Rejections := Rejections.node 4316421127 59671 (rejected4294967293) (rejected4461036511)
def rejected4927058911 : Rejections := Rejections.node 4927058911 18517 (Rejections.nil) (Rejections.nil)
def rejected4927059967 : Rejections := Rejections.node 4927059967 419 (rejected4927058911) (Rejections.nil)
def rejected4927058431 : Rejections := Rejections.node 4927058431 113 (rejected4316421127) (rejected4927059967)
def rejected4968100351 : Rejections := Rejections.node 4968100351 21061 (Rejections.nil) (Rejections.nil)
def rejected6173968291 : Rejections := Rejections.node 6173968291 66089 (Rejections.nil) (Rejections.nil)
def rejected6173967871 : Rejections := Rejections.node 6173967871 61129 (rejected4968100351) (rejected6173968291)
def rejected6425655343 : Rejections := Rejections.node 6425655343 193 (Rejections.nil) (Rejections.nil)
def rejected6425673343 : Rejections := Rejections.node 6425673343 5179 (rejected6425655343) (Rejections.nil)
def rejected6174015487 : Rejections := Rejections.node 6174015487 3673 (rejected6173967871) (rejected6425673343)
def rejected4966046167 : Rejections := Rejections.node 4966046167 677 (rejected4927058431) (rejected6174015487)
def rejected4294959103 : Rejections := Rejections.node 4294959103 59 (rejected3428907007) (rejected4966046167)
def rejected6857817853 : Rejections := Rejections.node 6857817853 3089 (Rejections.nil) (Rejections.nil)
def rejected7374329491 : Rejections := Rejections.node 7374329491 109 (Rejections.nil) (Rejections.nil)
def rejected6911688703 : Rejections := Rejections.node 6911688703 25097 (rejected6857817853) (rejected7374329491)
def rejected8294825983 : Rejections := Rejections.node 8294825983 173 (Rejections.nil) (Rejections.nil)
def rejected8462469247 : Rejections := Rejections.node 8462469247 97 (rejected8294825983) (Rejections.nil)
def rejected7929351007 : Rejections := Rejections.node 7929351007 131 (rejected6911688703) (rejected8462469247)
def rejected8589868927 : Rejections := Rejections.node 8589868927 761 (Rejections.nil) (Rejections.nil)
def rejected9236905471 : Rejections := Rejections.node 9236905471 21193 (Rejections.nil) (Rejections.nil)
def rejected9062100247 : Rejections := Rejections.node 9062100247 839 (rejected8589868927) (rejected9236905471)
def rejected9286596607 : Rejections := Rejections.node 9286596607 283 (Rejections.nil) (Rejections.nil)
def rejected9854117887 : Rejections := Rejections.node 9854117887 173 (rejected9286596607) (Rejections.nil)
def rejected9285894271 : Rejections := Rejections.node 9285894271 449 (rejected9062100247) (rejected9854117887)
def rejected8588296201 : Rejections := Rejections.node 8588296201 61 (rejected7929351007) (rejected9285894271)
def rejected9930292951 : Rejections := Rejections.node 9930292951 71 (Rejections.nil) (Rejections.nil)
def rejected10259937283 : Rejections := Rejections.node 10259937283 157 (Rejections.nil) (Rejections.nil)
def rejected10200547327 : Rejections := Rejections.node 10200547327 109 (rejected9930292951) (rejected10259937283)
def rejected11538514303 : Rejections := Rejections.node 11538514303 66697 (Rejections.nil) (Rejections.nil)
def rejected11540594437 : Rejections := Rejections.node 11540594437 59393 (rejected11538514303) (Rejections.nil)
def rejected11026999447 : Rejections := Rejections.node 11026999447 239 (rejected10200547327) (rejected11540594437)
def rejected12348007423 : Rejections := Rejections.node 12348007423 353 (Rejections.nil) (Rejections.nil)
def rejected12409837303 : Rejections := Rejections.node 12409837303 151 (Rejections.nil) (Rejections.nil)
def rejected12409793287 : Rejections := Rejections.node 12409793287 45427 (rejected12348007423) (rejected12409837303)
def rejected12851216383 : Rejections := Rejections.node 12851216383 97973 (Rejections.nil) (Rejections.nil)
def rejected12851346943 : Rejections := Rejections.node 12851346943 569 (rejected12851216383) (Rejections.nil)
def rejected12849705151 : Rejections := Rejections.node 12849705151 53 (rejected12409793287) (rejected12851346943)
def rejected12347899903 : Rejections := Rejections.node 12347899903 769 (rejected11026999447) (rejected12849705151)
def rejected9854119927 : Rejections := Rejections.node 9854119927 83857 (rejected8588296201) (rejected12347899903)
def rejected6670703581 : Rejections := Rejections.node 6670703581 839 (rejected4294959103) (rejected9854119927)
def rejected2463529213 : Rejections := Rejections.node 2463529213 151 (rejected1073545183) (rejected6670703581)
def rejected13823351041 : Rejections := Rejections.node 13823351041 647 (Rejections.nil) (Rejections.nil)
def rejected14165297407 : Rejections := Rejections.node 14165297407 37139 (Rejections.nil) (Rejections.nil)
def rejected13824425983 : Rejections := Rejections.node 13824425983 19571 (rejected13823351041) (rejected14165297407)
def rejected14563794943 : Rejections := Rejections.node 14563794943 5279 (Rejections.nil) (Rejections.nil)
def rejected17176690693 : Rejections := Rejections.node 17176690693 263 (Rejections.nil) (Rejections.nil)
def rejected15858701941 : Rejections := Rejections.node 15858701941 1171 (rejected14563794943) (rejected17176690693)
def rejected14165301823 : Rejections := Rejections.node 14165301823 1493 (rejected13824425983) (rejected15858701941)
def rejected17179737823 : Rejections := Rejections.node 17179737823 59 (Rejections.nil) (Rejections.nil)
def rejected17265684511 : Rejections := Rejections.node 17265684511 5591 (Rejections.nil) (Rejections.nil)
def rejected17179738111 : Rejections := Rejections.node 17179738111 61 (rejected17179737823) (rejected17265684511)
def rejected18573197311 : Rejections := Rejections.node 18573197311 463 (Rejections.nil) (Rejections.nil)
def rejected19872401407 : Rejections := Rejections.node 19872401407 4973 (rejected18573197311) (Rejections.nil)
def rejected18569796457 : Rejections := Rejections.node 18569796457 1171 (rejected17179738111) (rejected19872401407)
def rejected17177673727 : Rejections := Rejections.node 17177673727 73 (rejected14165301823) (rejected18569796457)
def rejected24692905981 : Rejections := Rejections.node 24692905981 733 (Rejections.nil) (Rejections.nil)
def rejected24695866903 : Rejections := Rejections.node 24695866903 401 (Rejections.nil) (Rejections.nil)
def rejected24695611393 : Rejections := Rejections.node 24695611393 7949 (rejected24692905981) (rejected24695866903)
def rejected26687635423 : Rejections := Rejections.node 26687635423 53 (Rejections.nil) (Rejections.nil)
def rejected28554518527 : Rejections := Rejections.node 28554518527 191 (rejected26687635423) (Rejections.nil)
def rejected25702694911 : Rejections := Rejections.node 25702694911 29959 (rejected24695611393) (rejected28554518527)
def rejected34353184807 : Rejections := Rejections.node 34353184807 89519 (Rejections.nil) (Rejections.nil)
def rejected34359670783 : Rejections := Rejections.node 34359670783 33773 (Rejections.nil) (Rejections.nil)
def rejected34355412991 : Rejections := Rejections.node 34355412991 131 (rejected34353184807) (rejected34359670783)
def rejected36946854913 : Rejections := Rejections.node 36946854913 997 (Rejections.nil) (Rejections.nil)
def rejected38363162953 : Rejections := Rejections.node 38363162953 653 (rejected36946854913) (Rejections.nil)
def rejected36854075263 : Rejections := Rejections.node 36854075263 127 (rejected34355412991) (rejected38363162953)
def rejected33178951711 : Rejections := Rejections.node 33178951711 719 (rejected25702694911) (rejected36854075263)
def rejected23078305303 : Rejections := Rejections.node 23078305303 59 (rejected17177673727) (rejected33178951711)
def rejected39416479741 : Rejections := Rejections.node 39416479741 4937 (Rejections.nil) (Rejections.nil)
def rejected39728369341 : Rejections := Rejections.node 39728369341 229 (Rejections.nil) (Rejections.nil)
def rejected39432445951 : Rejections := Rejections.node 39432445951 991 (rejected39416479741) (rejected39728369341)
def rejected41362110721 : Rejections := Rejections.node 41362110721 71249 (Rejections.nil) (Rejections.nil)
def rejected49385811967 : Rejections := Rejections.node 49385811967 607 (Rejections.nil) (Rejections.nil)
def rejected46162509823 : Rejections := Rejections.node 46162509823 857 (rejected41362110721) (rejected49385811967)
def rejected39927204607 : Rejections := Rejections.node 39927204607 9397 (rejected39432445951) (rejected46162509823)
def rejected54862544887 : Rejections := Rejections.node 54862544887 43133 (Rejections.nil) (Rejections.nil)
def rejected68706369631 : Rejections := Rejections.node 68706369631 139 (Rejections.nil) (Rejections.nil)
def rejected55297595167 : Rejections := Rejections.node 55297595167 2081 (rejected54862544887) (rejected68706369631)
def rejected69062738047 : Rejections := Rejections.node 69062738047 1783 (Rejections.nil) (Rejections.nil)
def rejected69063398407 : Rejections := Rejections.node 69063398407 79 (rejected69062738047) (Rejections.nil)
def rejected68719345663 : Rejections := Rejections.node 68719345663 20897 (rejected55297595167) (rejected69063398407)
def rejected53375270911 : Rejections := Rejections.node 53375270911 349 (rejected39927204607) (rejected68719345663)
def rejected79489605631 : Rejections := Rejections.node 79489605631 7193 (Rejections.nil) (Rejections.nil)
def rejected98784053503 : Rejections := Rejections.node 98784053503 79 (Rejections.nil) (Rejections.nil)
def rejected92324843551 : Rejections := Rejections.node 92324843551 349 (rejected79489605631) (rejected98784053503)
def rejected102809970751 : Rejections := Rejections.node 102809970751 29959 (Rejections.nil) (Rejections.nil)
def rejected102810779647 : Rejections := Rejections.node 102810779647 77617 (rejected102809970751) (Rejections.nil)
def rejected102791954431 : Rejections := Rejections.node 102791954431 173 (rejected92324843551) (rejected102810779647)
def rejected106787784127 : Rejections := Rejections.node 106787784127 89 (Rejections.nil) (Rejections.nil)
def rejected137438953471 : Rejections := Rejections.node 137438953471 223 (Rejections.nil) (Rejections.nil)
def rejected113322343843 : Rejections := Rejections.node 113322343843 53 (rejected106787784127) (rejected137438953471)
def rejected157665886207 : Rejections := Rejections.node 157665886207 2887 (Rejections.nil) (Rejections.nil)
def rejected157665918847 : Rejections := Rejections.node 157665918847 9377 (rejected157665886207) (Rejections.nil)
def rejected147790486903 : Rejections := Rejections.node 147790486903 79 (rejected113322343843) (rejected157665918847)
def rejected106730995213 : Rejections := Rejections.node 106730995213 52727 (rejected102791954431) (rejected147790486903)
def rejected73893709831 : Rejections := Rejections.node 73893709831 97 (rejected53375270911) (rejected106730995213)
def rejected39416471551 : Rejections := Rejections.node 39416471551 59 (rejected23078305303) (rejected73893709831)
def rejected164158916413 : Rejections := Rejections.node 164158916413 9173 (Rejections.nil) (Rejections.nil)
def rejected197543247871 : Rejections := Rejections.node 197543247871 2099 (Rejections.nil) (Rejections.nil)
def rejected184649676097 : Rejections := Rejections.node 184649676097 99089 (rejected164158916413) (rejected197543247871)
def rejected213461990431 : Rejections := Rejections.node 213461990431 21821 (Rejections.nil) (Rejections.nil)
def rejected221189128183 : Rejections := Rejections.node 221189128183 304961 (Rejections.nil) (Rejections.nil)
def rejected213501083647 : Rejections := Rejections.node 213501083647 211 (rejected213461990431) (rejected221189128183)
def rejected211825041943 : Rejections := Rejections.node 211825041943 97 (rejected184649676097) (rejected213501083647)
def rejected274827567103 : Rejections := Rejections.node 274827567103 677 (Rejections.nil) (Rejections.nil)
def rejected276253593631 : Rejections := Rejections.node 276253593631 2663 (Rejections.nil) (Rejections.nil)
def rejected274877120383 : Rejections := Rejections.node 274877120383 1511 (rejected274827567103) (rejected276253593631)
def rejected317958422527 : Rejections := Rejections.node 317958422527 11071 (Rejections.nil) (Rejections.nil)
def rejected330918821887 : Rejections := Rejections.node 330918821887 131 (rejected317958422527) (Rejections.nil)
def rejected315459510271 : Rejections := Rejections.node 315459510271 1277 (rejected274877120383) (rejected330918821887)
def rejected237705734143 : Rejections := Rejections.node 237705734143 42293 (rejected211825041943) (rejected315459510271)
def rejected438900359101 : Rejections := Rejections.node 438900359101 89 (Rejections.nil) (Rejections.nil)
def rejected549655150591 : Rejections := Rejections.node 549655150591 18719 (Rejections.nil) (Rejections.nil)
def rejected471761180353 : Rejections := Rejections.node 471761180353 389 (rejected438900359101) (rejected549655150591)
def rejected630663675391 : Rejections := Rejections.node 630663675391 449 (Rejections.nil) (Rejections.nil)
def rejected790129255423 : Rejections := Rejections.node 790129255423 1699 (rejected630663675391) (Rejections.nil)
def rejected594342313777 : Rejections := Rejections.node 594342313777 173431 (rejected471761180353) (rejected790129255423)
def rejected854358006583 : Rejections := Rejections.node 854358006583 521 (Rejections.nil) (Rejections.nil)
def rejected877800718303 : Rejections := Rejections.node 877800718303 433 (Rejections.nil) (Rejections.nil)
def rejected877800587263 : Rejections := Rejections.node 877800587263 71 (rejected854358006583) (rejected877800718303)
def rejected1061726455807 : Rejections := Rejections.node 1061726455807 331 (Rejections.nil) (Rejections.nil)
def rejected1099301914111 : Rejections := Rejections.node 1099301914111 19427 (rejected1061726455807) (Rejections.nil)
def rejected884601257983 : Rejections := Rejections.node 884601257983 12959 (rejected877800587263) (rejected1099301914111)
def rejected790267741183 : Rejections := Rejections.node 790267741183 357611 (rejected594342313777) (rejected884601257983)
def rejected369232446721 : Rejections := Rejections.node 369232446721 179 (rejected237705734143) (rejected790267741183)
def rejected1261838040823 : Rejections := Rejections.node 1261838040823 727241 (Rejections.nil) (Rejections.nil)
def rejected1580345982847 : Rejections := Rejections.node 1580345982847 59 (Rejections.nil) (Rejections.nil)
def rejected1323588368383 : Rejections := Rejections.node 1323588368383 283 (rejected1261838040823) (rejected1580345982847)
def rejected1644972474367 : Rejections := Rejections.node 1644972474367 571 (Rejections.nil) (Rejections.nil)
def rejected1708008669181 : Rejections := Rejections.node 1708008669181 1511 (rejected1644972474367) (Rejections.nil)
def rejected1644967768063 : Rejections := Rejections.node 1644967768063 5171 (rejected1323588368383) (rejected1708008669181)
def rejected2199023255551 : Rejections := Rejections.node 2199023255551 13367 (Rejections.nil) (Rejections.nil)
def rejected3415391846653 : Rejections := Rejections.node 3415391846653 61 (Rejections.nil) (Rejections.nil)
def rejected3415391846623 : Rejections := Rejections.node 3415391846623 281 (rejected2199023255551) (rejected3415391846653)
def rejected3539053051903 : Rejections := Rejections.node 3539053051903 2441 (Rejections.nil) (Rejections.nil)
def rejected3805526056141 : Rejections := Rejections.node 3805526056141 251 (rejected3539053051903) (Rejections.nil)
def rejected3416007565063 : Rejections := Rejections.node 3416007565063 293 (rejected3415391846623) (rejected3805526056141)
def rejected2199006478303 : Rejections := Rejections.node 2199006478303 26627 (rejected1644967768063) (rejected3416007565063)
def rejected4398012882943 : Rejections := Rejections.node 4398012882943 2297 (Rejections.nil) (Rejections.nil)
def rejected4729295863807 : Rejections := Rejections.node 4729295863807 317771 (Rejections.nil) (Rejections.nil)
def rejected4729282333183 : Rejections := Rejections.node 4729282333183 67189 (rejected4398012882943) (rejected4729295863807)
def rejected7551313841023 : Rejections := Rejections.node 7551313841023 1531 (Rejections.nil) (Rejections.nil)
def rejected8796093022207 : Rejections := Rejections.node 8796093022207 431 (rejected7551313841023) (Rejections.nil)
def rejected5454388930453 : Rejections := Rejections.node 5454388930453 109 (rejected4729282333183) (rejected8796093022207)
def rejected13157369775103 : Rejections := Rejections.node 13157369775103 723263 (Rejections.nil) (Rejections.nil)
def rejected14153620127743 : Rejections := Rejections.node 14153620127743 241 (Rejections.nil) (Rejections.nil)
def rejected14044809396223 : Rejections := Rejections.node 14044809396223 118163 (rejected13157369775103) (rejected14153620127743)
def rejected26319559589887 : Rejections := Rejections.node 26319559589887 83 (Rejections.nil) (Rejections.nil)
def rejected70355857178623 : Rejections := Rejections.node 70355857178623 269 (rejected26319559589887) (Rejections.nil)
def rejected15222104224567 : Rejections := Rejections.node 15222104224567 73 (rejected14044809396223) (rejected70355857178623)
def rejected9509477020447 : Rejections := Rejections.node 9509477020447 131 (rejected5454388930453) (rejected15222104224567)
def rejected4397241073663 : Rejections := Rejections.node 4397241073663 401 (rejected2199006478303) (rejected9509477020447)
def rejected1182323965951 : Rejections := Rejections.node 1182323965951 269 (rejected369232446721) (rejected4397241073663)
def rejected157665918967 : Rejections := Rejections.node 157665918967 619 (rejected39416471551) (rejected1182323965951)
def rejected13343817727 : Rejections := Rejections.node 13343817727 8219 (rejected2463529213) (rejected157665918967)
def rejected446164351 : Rejections := Rejections.node 446164351 223 (rejected19787623) (rejected13343817727)

def compCache := rejected446164351

set_option maxHeartbeats 0 in
lemma compCache_valid : compCache.valid = true := by decide +kernel

def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    compCache.rejects v

lemma not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have h := not_compOriginal hp hp2
  have hsmall := h
  unfold compOriginal at hsmall
  refine Bool.or_eq_false_iff.mpr ⟨(Bool.or_eq_false_iff.mp hsmall).1, ?_⟩
  by_contra hn
  rw [Bool.not_eq_false] at hn
  exact Rejections.sound p compCache compCache_valid hn hp

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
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

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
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
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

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

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun p hp => hXP p (List.mem_toFinset.mp hp)
  have hpos (p : ℕ) (hp : p ∈ X) : 0 < p := (C.hP p (hXP p hp)).1.pos
  have hPi : (0 : ℚ) < X.prod := by exact_mod_cast List.prod_pos hpos
  have hweight : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) = (succProd X : ℚ) / X.prod := by
    rw [List.prod_toFinset _ hXn, weight_list X hpos]
  have hnum : (2 : ℚ) ≤ (244 / 243) * ((succProd X : ℚ) / X.prod) := by
    have hq : (2 * 243 : ℚ) * (X.prod : ℚ) ≤ 244 * (succProd X : ℚ) := by exact_mod_cast hchk
    rw [← mul_div_assoc, le_div_iff₀ hPi]
    linarith only [hq]
  have hmono : (∏ p ∈ X.toFinset, (1 + 1 / (p : ℚ))) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hF (fun p _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))
  rw [hweight] at hmono
  exact (not_lt_of_ge (hnum.trans (mul_le_mul_of_nonneg_left hmono (by norm_num)))) C.upper

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 52 + 1) * 244 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 52 * 243 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 52) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 52) * (244 / 243) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 52 + 1) * 244 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 52 * 243 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 52 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 52 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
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
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := C.lower
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have h2 := mul_le_mul_of_nonneg_left hQle hSq
  apply (not_lt_of_ge hbal)
  calc
    _ ≤ (1 + 1 / (2 : ℚ) ^ 52) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
        ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)))) := by
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 + 1 / (2 : ℚ) ^ 52) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by ring
    _ < 2 := hfin

lemma advance_one {P : Finset ℕ} {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    (hN : N ∈ P → N ∈ X) : St P X Y (N + 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro p hp hlt
  by_cases he : p = N
  · subst p
    exact hN hp
  · exact h.2.2.2 p hp (by omega)

/-- Any additional prime below this floor would push the known product above the target. -/
def jumpFloor (S Pi : ℕ) : ℕ := 244 * S / (486 * Pi - 244 * S) + 1

lemma jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (hs : St P X Y N) : St P X Y (jumpFloor (succProd X) X.prod) := by
  refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
  intro p hp hpJ
  by_contra hx
  by_cases hu : upOk X = true
  · exact up_kill C hs hu
  have hb : 244 * succProd X < 486 * X.prod := by
    simp only [upOk, upOkA, Nat.ble_eq] at hu
    omega
  have hp' : p ≤ 244 * succProd X / (486 * X.prod - 244 * succProd X) := by
    unfold jumpFloor at hpJ
    omega
  have hm := (Nat.le_div_iff_mul_le (by omega : 0 < 486 * X.prod - 244 * succProd X)).mp hp'
  apply up_kill C (incl hs hp hx)
  simp only [upOk, upOkA, Nat.ble_eq, List.prod_cons, succProd, List.map_cons]
  calc
    2 * 243 * (p * X.prod) = p * (486 * X.prod) := by ring
    _ = p * (486 * X.prod - 244 * succProd X) + p * (244 * succProd X) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hb.le]
    _ ≤ 244 * succProd X + p * (244 * succProd X) := Nat.add_le_add_right hm _
    _ = 244 * ((p + 1) * succProd X) := by ring

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      if Nat.blt N (jumpFloor S Pi) then
        search holes f X Y (jumpFloor S Pi) O S Pi (candsA O S (jumpFloor S Pi))
      else
        match firstLive X Y (l.length + 1) l with
        | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
        | some (y, _) =>
          lowOkA O S Pi y || (search holes f (y :: X) Y (y + 1) (opensCons y X O) ((y + 1) * S) (y * Pi)
              (candsA (opensCons y X O) ((y + 1) * S) (y + 1)) &&
            search holes f X Y (y + 1) O S Pi (candsA O S (y + 1)))

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hjump
        have hlt : N < jumpFloor (succProd X) X.prod := Nat.blt_eq.mp hjump
        exact sound C holes hh f X Y _ _ _ _ _ rfl rfl rfl (by omega)
          (fun v hv _ => hv) (fun v hv => hv) h (jump_sound C hs)
      · split at h
        · rename_i hnone
          have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
          refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
            (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
          rw [hall v (hI v hv hd)] at hd
          exact absurd hd (by simp)
        · rename_i y r hsome
          obtain ⟨hymem, hyd, hymin, _, _⟩ := firstLive_some X Y _ _ y r hsome
          have hylt : y + 1 < 2 * N := by
            have hyc := hII y hymem
            unfold cands candsA at hyc
            have := (List.mem_filter.mp hyc).2
            rwa [Nat.blt_eq] at this
          have hyd' := hyd
          unfold dead at hyd'
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
          have hyX : y ∉ X := fun hm => by
            rw [(memB_iff y X).mpr hm] at hyd'
            exact absurd hyd'.1.2 (by simp)
          have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
          rw [Bool.or_eq_true] at h
          rcases h with h | h
          · exact low_kill C hs' h
          rw [Bool.and_eq_true] at h
          by_cases hy : y ∈ P
          · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) (y + 1) = cands (y :: X) (y + 1) := by
              unfold cands
              rw [opens_cons]
              rfl
            exact sound C holes hh f (y :: X) Y (y + 1) _ _ _ _ (opens_cons y X).symm rfl rfl (by omega)
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1
              (advance_one (incl hs' hy hyX) (fun _ => by simp))
          · exact sound C holes hh f X Y (y + 1) _ _ _ _ rfl rfl rfl (by omega)
              (fun v hv _ => hv) (fun v hv => hv) h.2
              (advance_one hs' (fun ht => (hy ht).elim))

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

def x0 : List ℕ := [127, 103, 67, 19, 17, 13, 7, 5, 11, 31, 43, 61, 5503]
def y0 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c0 : search []
    34 x0 y0 128 (opens x0) (succProd x0) x0.prod (cands x0 128) = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 128 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c0


def x1 : List ℕ := [19, 17, 13, 7, 5, 11, 31, 43, 61, 5503]
def y1 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c1 : search [(x0, y0, 128)]
    36 x1 y1 38 (opens x1) (succProd x1) x1.prod (cands x1 38) = true := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1 y1 38 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d0 C) _ _ _ _ (by norm_num) c1


def x2 : List ℕ := [131071, 94207, 9397, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y2 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c2 : search []
    32 x2 y2 210944 (opens x2) (succProd x2) x2.prod (cands x2 210944) = true := by
  decide +kernel

theorem d2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2 y2 210944 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c2


def x3 : List ℕ := [9397, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y3 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c3 : search []
    30 x3 y3 94208 (opens x3) (succProd x3) x3.prod (cands x3 94208) = true := by
  decide +kernel

theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 94208 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c3


def x4 : List ℕ := [2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y4 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c4 : search []
    35 x4 y4 2405792 (opens x4) (succProd x4) x4.prod (cands x4 2405792) = true := by
  decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 2405792 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c4


def x5 : List ℕ := [262111, 131071, 75181, 37591, 13183, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y5 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c5 : search [(x4, y4, 2405792)]
    27 x5 y5 262112 (opens x5) (succProd x5) x5.prod (cands x5 262112) = true := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 262112 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d4 C) _ _ _ _ (by norm_num) c5


def x6 : List ℕ := [75181, 37591, 13183, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y6 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c6 : search [(x5, y5, 262112)]
    28 x6 y6 75182 (opens x6) (succProd x6) x6.prod (cands x6 75182) = true := by
  decide +kernel

theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 75182 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5 C) _ _ _ _ (by norm_num) c6


def x7 : List ℕ := [1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y7 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c7 : search []
    37 x7 y7 1048574 (opens x7) (succProd x7) x7.prod (cands x7 1048574) = true := by
  decide +kernel

theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7 y7 1048574 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c7


def x8 : List ℕ := [131071, 52321, 26161, 16381, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y8 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c8 : search [(x7, y7, 1048574)]
    26 x8 y8 281888 (opens x8) (succProd x8) x8.prod (cands x8 281888) = true := by
  decide +kernel

theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 281888 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d7 C) _ _ _ _ (by norm_num) c8


def x9 : List ℕ := [52321, 26161, 16381, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y9 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c9 : search [(x8, y8, 281888)]
    35 x9 y9 94208 (opens x9) (succProd x9) x9.prod (cands x9 94208) = true := by
  decide +kernel

theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 94208 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d8 C) _ _ _ _ (by norm_num) c9


def x10 : List ℕ := [16381, 8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y10 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c10 : search []
    34 x10 y10 26162 (opens x10) (succProd x10) x10.prod (cands x10 26162) = true := by
  decide +kernel

theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10 y10 26162 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c10


def x11 : List ℕ := [8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y11 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c11 : search [(x9, y9, 94208), (x10, y10, 26162)]
    38 x11 y11 13184 (opens x11) (succProd x11) x11.prod (cands x11 13184) = true := by
  decide +kernel

theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 13184 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d9 C
    · exact d10 C) _ _ _ _ (by norm_num) c11


def x12 : List ℕ := [8191, 383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y12 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c12 : search [(x2, y2, 210944), (x3, y3, 94208), (x6, y6, 75182), (x11, y11, 13184)]
    32 x12 y12 8192 (opens x12) (succProd x12) x12.prod (cands x12 8192) = true := by
  decide +kernel

theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 8192 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d2 C
    · exact d3 C
    · exact d6 C
    · exact d11 C) _ _ _ _ (by norm_num) c12


def x13 : List ℕ := [127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y13 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c13 : search []
    39 x13 y13 618 (opens x13) (succProd x13) x13.prod (cands x13 618) = true := by
  decide +kernel

theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 y13 618 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c13


def x14 : List ℕ := [383, 127, 103, 37, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y14 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c14 : search [(x12, y12, 8192)]
    42 x14 y14 384 (opens x14) (succProd x14) x14.prod (cands x14 384) = true := by
  decide +kernel

theorem d14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14 y14 384 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d12 C) _ _ _ _ (by norm_num) c14


def x15 : List ℕ := [131071, 26161, 8191, 6007, 4831, 751, 151, 127, 103, 47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y15 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c15 : search []
    33 x15 y15 131072 (opens x15) (succProd x15) x15.prod (cands x15 131072) = true := by
  decide +kernel

theorem d15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15 y15 131072 → False :=
  chunk_sound C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c15


def x16 : List ℕ := [6007, 4831, 751, 151, 127, 103, 47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y16 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c16 : search [(x15, y15, 131072)]
    34 x16 y16 6008 (opens x16) (succProd x16) x16.prod (cands x16 6008) = true := by
  decide +kernel

theorem d16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16 y16 6008 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d15 C) _ _ _ _ (by norm_num) c16


def x17 : List ℕ := [127, 103, 47, 23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y17 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c17 : search [(x16, y16, 6008)]
    32 x17 y17 128 (opens x17) (succProd x17) x17.prod (cands x17 128) = true := by
  decide +kernel

theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 y17 128 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d16 C) _ _ _ _ (by norm_num) c17


def x18 : List ℕ := [23, 19, 13, 7, 5, 11, 31, 43, 61, 5503]
def y18 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c18 : search [(x13, y13, 618), (x14, y14, 384), (x17, y17, 128)]
    37 x18 y18 24 (opens x18) (succProd x18) x18.prod (cands x18 24) = true := by
  decide +kernel

theorem d18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18 y18 24 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d13 C
    · exact d14 C
    · exact d17 C) _ _ _ _ (by norm_num) c18


def x19 : List ℕ := [17, 13, 7, 5, 11, 31, 43, 61, 5503]
def y19 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c19 : search [(x1, y1, 38)]
    38 x19 y19 18 (opens x19) (succProd x19) x19.prod (cands x19 18) = true := by
  decide +kernel

theorem d19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19 y19 18 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d1 C) _ _ _ _ (by norm_num) c19


def x20 : List ℕ := [11, 31, 43, 61, 5503]
def y20 : List ℕ := [3, 367]

set_option maxHeartbeats 0 in
theorem c20 : search [(x18, y18, 24), (x19, y19, 18)]
    28 x20 y20 3 (opens x20) (succProd x20) x20.prod (cands x20 3) = true := by
  decide +kernel

theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 3 → False :=
  chunk_sound C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d18 C
    · exact d19 C) _ _ _ _ (by norm_num) c20


theorem support_impossible {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hX : ∀ p ∈ x20, p ∈ P) (hY : ∀ p ∈ y20, p ∉ P) : False := by
  refine d20 C ⟨hX, by decide +kernel, hY, ?_⟩
  intro p hp hsmall
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.HighWith5503.Support

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one two_dvd_of_isUnitaryPerfect)
open OMA.HighWith5503.Support

set_option maxRecDepth 4096 in
theorem p5_ancestor_main :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn hS he hd _ hAbsent hPresent _ _
  have hn0 := hn.2.ne'
  let m := padicValNat 2 n
  change 2 ^ 33 ∣ m at hd
  have hm0 : 0 < m := one_le_padicValNat_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)
  obtain ⟨t,u,hu,hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm0.ne'
  have hun : u ≠ 0 := by have := Nat.odd_iff.mp hu; omega
  have hune : ¬ 2 ∣ u := by have := Nat.odd_iff.mp hu; omega
  have hfm : m.factorization 2 = t := by
    rw [hmu, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hun, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hune, add_zero]
  have ht : 33 ≤ t := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hm0.ne').mp hd
    simpa only [hfm] using this
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hbad : ¬ 2 ≤ n.factorization p := by
      intro hf
      exact hp3 ((hS p).mp ⟨hprime,hp2,(hprime.pow_dvd_iff_le_factorization hn0).mpr hf⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hp3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hp3 (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2 ^ m + 1) * (1 + 3 ^ 5) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p at E
  have h3 : 3 ∉ P := by simp [P]
  obtain ⟨ht36,ht38⟩ := OMA.HighFermatArithmetic.exclude36_38 (m := m) (t := t) (u := u) hP hu hmu E
  obtain ⟨r,hr,hrF,hr3⟩ := OMA.HighFermatArithmetic.fermat_prime (t := t) (by omega : 1 ≤ t)
  have hrbig := OMA.HighFermatArithmetic.large_fermat_prime (r := r) (t := t) hr hr3 hrF ht ht36 ht38
  have hrseed : r ∣ 2 ^ m + 1 := by
    rw [hmu]
    exact hrF.trans (OMA.HighFermatArithmetic.fermat_dvd_seed (t := t) hu)
  have hr3d : 3 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hm53 : 53 ≤ m := by
    exact (by decide : 53 ≤ 2 ^ 33).trans (Nat.le_of_dvd hm0 hd)
  let Q := P.erase r
  have B := OMA.FiveHighFrontier.erase_seed (m := m) (r := r) hP h3 E hr hrseed hr3d hrbig hm53
  let C : Ctx Q m :=
    ⟨B.prime,B.upper,B.lower,B.closed,B.unique,B.square,B.no61,B.budget⟩
  have hKnown : ∀ p ∈ x20, p ∈ ({11, 31, 43, 61, 5503} : Finset ℕ) ∧
      p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≤ 5503 := by decide +kernel
  have hX : ∀ p ∈ x20, p ∈ Q := by
    intro p hp
    obtain ⟨hList, hPrime, hp2, hp3, hSmall⟩ := hKnown p hp
    exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_erase.mpr
      ⟨hp2, Nat.mem_primeFactors.mpr ⟨hPrime, hPresent p hList, hn0⟩⟩, notMem_singleton.mpr hp3⟩⟩
  have hY : ∀ p ∈ y20, p ∉ Q := by
    intro p hp hpQ
    simp only [y20, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h3 (mem_of_mem_erase hpQ)
    · exact hAbsent (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (mem_of_mem_erase hpQ)).1))
  exact (support_impossible C hX hY).elim

/-! ## Derivation of the step from the ancestor statement -/

theorem p5_sum_erase_le (Q : Finset ℕ) (p : ℕ) :
    ∑ q ∈ Q, (q+1).factorization 3 ≤ (∑ q ∈ Q.erase p, (q+1).factorization 3) + (p+1).factorization 3 := by
  by_cases hp : p ∈ Q
  · rw [← Finset.add_sum_erase Q (fun q => (q+1).factorization 3) hp]
    omega
  · rw [Finset.erase_eq_of_notMem hp]
    omega

theorem p5_fact_le (m k : ℕ) (hm : m ≠ 0) (h : ¬ 3 ^ (k+1) ∣ m) : m.factorization 3 ≤ k := by
  by_contra hc
  exact h ((Nat.prime_three.pow_dvd_iff_le_factorization hm).mpr (by omega))

theorem p5_core : ∃ A : ℕ, ∀ n R : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) ∧
  n.factorization 3 = 5 ∧ 2 ^ 33 ∣ padicValNat 2 n ∧
  padicValNat 2 n % (2 * 2 ^ 117) ≠ 2 ^ 117 ∧ ¬ 367 ∣ n ∧
  (∀ p ∈ ({5,7,11,31,43,61,5503} : Finset ℕ), p ∣ n) ∧
  (∀ p ∈ ((n.primeFactors.erase 2).erase 3), ¬ 61 ∣ p + 1 ∧ (p ≠ 61 → ¬ 31 ∣ p + 1)) ∧
  R ∈ ((n.primeFactors.erase 2).erase 3) ∧ R % 3 = 2 ∧ 2^34+1 ≤ R ∧ R ∣ 2^padicValNat 2 n + 1) →
    (∑ q ∈ (((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R}), (q+1).factorization 3) ≤ 3 →
    padicValNat 2 n ≤ A := by
  obtain ⟨A, hA⟩ := p5_ancestor_main
  refine ⟨A, fun n R hall hsum => ?_⟩
  obtain ⟨hn, hiff, he, h33, h117, h367, known, sat, hR, hmod, hr, hseed⟩ := hall
  refine hA n hn hiff he h33 h117 h367 (fun p hp => known p ?_) sat ⟨R, hR, hmod, hr, hseed, hsum⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  omega

theorem p5_f5 : (5+1).factorization 3 ≤ 1 := p5_fact_le _ _ (by norm_num) (by decide)
theorem p5_f17 : (17+1).factorization 3 ≤ 2 := p5_fact_le _ _ (by norm_num) (by decide)
theorem p5_f23 : (23+1).factorization 3 ≤ 1 := p5_fact_le _ _ (by norm_num) (by decide)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1.H2 := by
  obtain ⟨A, hA⟩ := p5_core
  refine ⟨A, fun n R u v hall _ _ _ _ hsum => hA n R hall ?_⟩
  have a := p5_sum_erase_le (((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R}) 5
  have b := p5_sum_erase_le ((((n.primeFactors.erase 2).erase 3) \ {11,31,43,61,5503,R}).erase 5) 23
  have c := p5_f5
  have d := p5_f23
  omega
