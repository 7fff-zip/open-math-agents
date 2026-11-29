import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5
import Mathlib

/-!
# Two further exponent exclusions in the sole-nineteen branch

New modular certificates exclude v_2(v_19(n)) = 56 and 63 whenever
v_2(n) = 2 (mod 4). They apply to both remaining cores of the parent.
This is partial progress: the uniform bound on v_2(n) remains unproved.

Credit: @iancbaer, assisted by Codex.
The finite-core balance and unique-source lemmas are existing results in the
ancestor reductions. The certificate checking helpers below are adapted from @AlfredMelson
(PR #55551), NineteenDepth in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H2.R1.
The two numerical witnesses and their applications here were found independently.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5)

private theorem cert_iter (q v : ℕ) (L : List ℕ)
    (cert : List.IsChain (fun x y : ℕ => x*x%q=y) (v::L)) :
    ((fun x : ℕ => x*x%q)^[L.length]) v=L.getLastD v := by
  induction L generalizing v with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨first,rest⟩ := List.isChain_cons_cons.mp cert
    rw [List.length_cons,Function.iterate_succ_apply, List.getLastD_cons]
    rw [first]; exact ih y rest

private theorem mod_witness (q k : ℕ) (hq : 1<q)
    (test : ((fun v : ℕ => v*v%q)^[k]) (19%q) = q-1) : q∣19^(2^k)+1 := by
  have h (j : ℕ) : ((fun v : ℕ => v*v%q)^[j]) (19%q) = 19^(2^j)%q := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ,pow_mul,pow_two]
      exact (Nat.mul_mod _ _ q).symm
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,←h k,test,Nat.mod_eq_of_lt hq]
  have : q-1+1=q := by omega
  simp [this]


/-- An odd divisor congruent to 2 modulo 3 forces a second source of 3. -/
theorem exclude_of_divisor {n k D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (hm : padicValNat 2 n % 4 = 2)
    (hD3 : D % 3 = 2) (hD2 : ¬ 2 ∣ D) (hD5 : ¬ 5 ∣ D)
    (hD : D ∣ 19 ^ (2 ^ k) + 1) :
    n.factorization 19 % (2 * 2 ^ k) ≠ 2 ^ k := by
  intro eq
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({19} : Finset ℕ))
  obtain ⟨hn19, thin⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19), hn19, hn.2.ne'⟩)
    (by decide) thin
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_, _, _, _, _, _, core, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 19)) E
  obtain ⟨_, _, _, unique3⟩ := setup5 hP (by norm_num : Nat.Prime 19) (by decide) E hm
  obtain ⟨r, rp, hd, rm⟩ := exists_prime_mod3 D hD3
  have r2 : r ≠ 2 := fun e => hD2 (e ▸ hd)
  have r19 : r ≠ 19 := by omega
  have r5 : r ≠ 5 := fun e => hD5 (e ▸ hd)
  have mem : r ∈ P := core r rp r2
    (by simpa only [Finset.mem_singleton] using r19)
    ((by simpa only [Nat.add_comm] using hd.trans hD : r ∣ 1 + 19 ^ (2 ^ k)).trans
      (one_add_pow_dvd_of_odd_mul eq))
  exact r5 (unique3 r mem (by omega))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem exclude {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (hm : padicValNat 2 n % 4 = 2) (hk : k ∈ ({56, 63} : Finset ℕ)) :
    n.factorization 19 % (2 * 2 ^ k) ≠ 2 ^ k := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · apply exclude_of_divisor hn hs hm (D := 542017222353293934593) (by decide) (by decide) (by decide)
    exact mod_witness 542017222353293934593 56 (by decide)
      (cert_iter 542017222353293934593 (19 % 542017222353293934593) [361, 130321, 16983563041, 288441413567621167681, 229011660781338543568, 150545941691213204908, 64973290701762997411, 453769650508342400320, 446931257176193371205, 448334071263994359566, 31334818643583240758, 123763726571960693800, 263865454705658073561, 28277552272830824054, 446139474333614877428, 536498288014415150318, 9366297719286385228, 27659612147774073275, 59612610727412881902, 24673596833094880693, 226154173138749443857, 535356465748728491254, 169550727658041785738, 499700730181438004436, 165883518825114847189, 536671899183023078545, 144837157398470778156, 348947383306727726119, 453638773579367269895, 346420976487691396206, 229432376799776116630, 322864792641527019715, 474028797849562262784, 208506696428889511494, 380597939980184916556, 489126533729413950797, 157806044184830615502, 336176323079924857870, 166963945633531977866, 325275707607248509500, 222079920942100677902, 138626087200018779737, 164832075181615537319, 321260403724018456317, 253940467724474223065, 539578245170454949603, 419260457096515133558, 539578680516251420216, 4487915105772234182, 196824108941132122278, 86107743067859194251, 289016344482420149626, 116826512094445502005, 171098596470337537911, 58411222509916285506, 542017222353293934592] (by decide +kernel))
  · apply exclude_of_divisor hn hs hm (D := 461168601842738790401) (by decide) (by decide) (by decide)
    exact mod_witness 461168601842738790401 63 (by decide)
      (cert_iter 461168601842738790401 (19 % 461168601842738790401) [361, 130321, 16983563041, 288441413567621167681, 455888424610151283370, 434832429419943321607, 140778116885438229709, 83777039428232998418, 138366144031325709560, 111312947157045220906, 168815023722601996829, 390907895753578686667, 121274822883819428917, 213375135652520048994, 39337108613135719460, 417781477871503700820, 191320122686676721904, 256150560470369675038, 194787365237144113664, 452192789720119727456, 213328885301647586761, 244946978437313232909, 67032624456367955902, 132403785934826948359, 223515359935956867375, 294146487240294514474, 391099376412728316297, 332763582189517216937, 132801705455157001177, 207801909564376319539, 57944412103009641632, 161525797015423982506, 88763773721581322456, 199780601131925982687, 100248668923274731151, 277064695133144314559, 3740365527385621164, 145215307292328996846, 323854295951926146079, 411555732157977143350, 252172980927632814290, 429825055588622377762, 277519342822654310068, 200896204355698600387, 362582478166716780982, 206118823443573295195, 363157327017467146192, 223013932561505402664, 189189151649842119214, 252936189121118145350, 207992844551375912942, 104676713415522245347, 702440300034184246, 316652453788671919892, 87135535978203207876, 320566167944822250923, 307817839152906739323, 55664937744874202720, 143580010349962962511, 314038302896635613250, 108217404828441438821, 21474836480, 461168601842738790400] (by decide +kernel))

/-- Remaining uniform bound for core 1, after the two proved exclusions. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ k ∈ ({56, 63} : Finset ℕ), n.factorization 19 % (2 * 2 ^ k) ≠ 2 ^ k) →
    (¬ 13 ∣ n ∧ 31 ∣ n ∧ 37 ∣ n) → padicValNat 2 n ≤ A

/-- Remaining uniform bound for core 2, after the two proved exclusions. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ k ∈ ({56, 63} : Finset ℕ), n.factorization 19 % (2 * 2 ^ k) ≠ 2 ^ k) →
    (13 ∣ n ∧ ¬ 31 ∣ n ∧ ¬ 103 ∣ n ∧ 127 ∣ n ∧ 151 ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5.H4 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hs he h20 h28 hm hc
  have exclusions : ∀ k ∈ ({56, 63} : Finset ℕ),
      n.factorization 19 % (2 * 2 ^ k) ≠ 2 ^ k :=
    fun k hk => exclude hn hs hm hk
  rcases hc with c₁ | c₂
  · exact (h₁ n hn hs he h20 h28 hm exclusions c₁).trans (le_max_left _ _)
  · exact (h₂ n hn hs he h20 h28 hm exclusions c₂).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2
