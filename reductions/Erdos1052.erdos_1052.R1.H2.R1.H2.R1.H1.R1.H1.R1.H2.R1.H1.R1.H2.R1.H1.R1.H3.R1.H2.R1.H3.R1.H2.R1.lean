import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Factorization.Basic

/-!
Jared Whalen (@CodeWhale44) directed the research. Codex derived and kernel-checked
the repeated-prime count and interval bounds. This is the left-member branch of
the fourteen-prime classification. H1 covers both choices and is proved privately;
H2 asks for bounds after fifty-two additional repeated primes in a fixed finite interval are specified.
The argument uses the starting table of AlfredMelson, the prime-chain work of sanchan and
mattdorman, DPS0340's branch, and the CodeWhale44 estimates of #55291, #56822 and #62870.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n→ ∀ S : Finset ℕ,
 (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)→
 {65537,2478250459649,9113387193240421672340993} ⊆ S→
 (∀ z ∈ S \ {65537,2478250459649,9113387193240421672340993}, 10^16 < z)→
 (∏ z ∈ S, (1 + 5/(z:ℚ))) ≤ 5001/5000→
 (∀ q ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), q ∣ n)→
 (∀ q : ℕ, q.Prime→ q ∣ n→ ¬q^2 ∣ n→ q < 41348→
   q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))→
 80 ≤ n.factorization 2→ 256 ≤ n.factorization 65537→
 32 ≤ n.factorization 2478250459649→ 32 ≤ n.factorization 9113387193240421672340993→
 (S \ {65537,2478250459649,9113387193240421672340993}).card ≤ 120→
 let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
 (({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023} : Finset ℕ) ⊆ W ∧ W ⊆ ({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,4398113619967,4398180729727,10427695949023,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} : Finset ℕ) ∧
   ((4398113619967 ∈ W ∧ 4398180729727 ∉ W) ∨
    (4398180729727 ∈ W ∧ 4398113619967 ∉ W)))→
 let E := S \ {65537,2478250459649,9113387193240421672340993}
 52≤E.card ∧ (474937752018943∉W→ 68≤E.card) ∧
 (E.card≤53→ ∀ q∈({474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087}:Finset ℕ), q∣n) ∧
 (E.card≤68→ 474937752018943∉W→ 4398113619967∈W) ∧
 ((51296/1000:ℚ)/10^16 < ∑ e∈E,(1:ℚ)/e) ∧
 17≤(E.filter (fun e => e≤3*10^16)).card ∧ 44≤(E.filter (fun e => e≤10*10^16)).card ∧
 51≤(E.filter (fun e => e≤80*10^16)).card ∧ 52≤(E.filter (fun e => e≤234*10^16)).card ∧
 (n.factorization 2%32=16→ 32∣n.factorization 2478250459649→ 32∣n.factorization 9113387193240421672340993→ 10^17513≤n)

def H2 : Prop :=
  ∀ T : Finset ℕ, T.card=52 → T ⊆ Finset.Icc (10^16+1) (234*10^16) →
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let v := n.factorization
    let P := 2478250459649
    let R := 9113387193240421672340993
    let K : Finset ℕ := {65537,P,R}
    let L : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
    let E := S \ K
    let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ L)
    let B : Finset ℕ := {131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}
    let well (T : Finset ℕ) := ∀ z ∈ T, 128 ≤ z ∧ T.card+3 ≤ z
    let cap (T : Finset ℕ) := ∏ z ∈ T, ((z:ℚ)+1)/((z:ℚ)-2-T.card) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) → well S → cap S → (∀ q∈L, q∣n) →
    (∀ T, S⊆T → (∀ z∈T, z.Prime) → well T → cap T →
      (∃ z∈T, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z∈T, z%3=2 → Even (v z)) →
    80≤a → (∏ z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ q : ℕ, q.Prime → q∣n → q<40422 → q∈insert 2 L) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2 ∣ n → q<41348 → q∈insert 2 L) →
    a%32=16 → (∀ d∈({3,7,17,31,41,43,73,83,109}:Finset ℕ), ¬ d∣a) →
    v 65537%512=256 → (∀ d∈({3,5,23,71}:Finset ℕ), ¬ d ∣ v 65537) →
    32 ∣ v P → 32 ∣ v R → K⊆S → (∀ z∈E, 10^16<z) → 10≤S.card →
    (6/(10:ℚ)^16 < ∑ z∈E, 1/(z:ℚ)) → (∃ z∈E, 6*z < 10^16*(S.card-3)) →
    4∣a → 16∣a → a%64≠32 → (∀ z∈S, z=65537 ∨ 40422≤z) →
    ¬7933∣n → ¬16381∣n → ¬(126943∣n ∧ ¬126943^2∣n ∧ 131071∣n ∧ ¬131071^2∣n ∧
      155383∣n ∧ ¬155383^2∣n ∧ 262111∣n ∧ ¬262111^2∣n) → 65537∈S → 4≤S.card →
    B⊆W → W⊆B ∪ {4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} →
    (4398113619967 ∈ W ∧ 4398180729727 ∉ W) → T⊆E → a≤A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  classical
  intro quantitative fixed
  let interval : Finset ℕ := Finset.Icc (10^16+1) (234*10^16)
  let domain := interval.powersetCard 52
  let bound (T : Finset ℕ) := if h : T∈domain then
    Classical.choose (fixed T (Finset.mem_powersetCard.mp h).2 (Finset.mem_powersetCard.mp h).1) else 0
  refine ⟨domain.sup bound,?_⟩
  intro n S
  dsimp only
  intro hn hns hS hf hprod seeds bigger h80 hthin small simple ha noA hz noZ ep er sub far ten mass wit four sixteen residue lower no7933 no16381 noJoint zmem s4 must allowed left
  let K : Finset ℕ := {65537,2478250459649,9113387193240421672340993}
  let W := n.primeFactors.filter (fun q => q≠2 ∧ ¬q^2 ∣ n ∧ q≤10^16 ∧ q∉({3,5,7,19,31,223,607,3967,8191,19423}:Finset ℕ))
  have positive {q : ℕ} (h : q ∈ K) : 0<n.factorization q := by
    obtain ⟨prime,_,sq⟩ := (hS q).mp (sub h)
    exact prime.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self q (by decide : 2≠0)).trans sq)
  have a : 80≤n.factorization 2 := by rw [n.factorization_def Nat.prime_two]; exact h80
  have z := Nat.mod_le (n.factorization 65537) 512
  rw [hz] at z
  have ecap := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.few_extra S sub (fun z h => (hf z h).2) hprod
  have list_eq : (({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}:Finset ℕ) ∪ ({4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087}:Finset ℕ)) = ({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,4398113619967,4398180729727,10427695949023,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087}:Finset ℕ) := by decide +kernel
  have listed := quantitative n hn S hS sub far hthin seeds simple a z
      (Nat.le_of_dvd (positive (show 2478250459649∈K by decide)) ep)
      (Nat.le_of_dvd (positive (show 9113387193240421672340993∈K by decide)) er) ecap
      ⟨must,list_eq ▸ allowed,Or.inl left⟩
  let E := S \ K
  let near := E.filter (fun e => e≤234*10^16)
  have many : 52≤near.card := listed.2.2.2.2.2.2.2.2.1
  obtain ⟨T,ts,tc⟩ := Finset.exists_subset_card_eq many
  have ti : T⊆interval := by
    intro e he
    obtain ⟨inE,upper⟩ := Finset.mem_filter.mp (ts he)
    exact Finset.mem_Icc.mpr ⟨far e inE,upper⟩
  have ht : T∈domain := Finset.mem_powersetCard.mpr ⟨ti,tc⟩
  have given := Classical.choose_spec (fixed T tc ti)
  have next := given n S hn hns hS hf hprod seeds bigger h80 hthin small simple ha noA hz noZ ep er sub far ten mass wit four sixteen residue lower no7933 no16381 noJoint zmem s4 must allowed left
    (fun _ h => (Finset.mem_filter.mp (ts h)).1)
  have selected : bound T = Classical.choose (fixed T tc ti) := by simp [bound,ht]
  exact next.trans (selected ▸ (Finset.le_sup ht : bound T ≤ domain.sup bound))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
