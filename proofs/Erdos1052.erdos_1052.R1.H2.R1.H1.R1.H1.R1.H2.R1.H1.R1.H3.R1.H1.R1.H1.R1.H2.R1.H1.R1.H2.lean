import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.

-- uses note #239737
-- Lucas certificate data from kaleidoKurt. Verifier adapted from FermatSuccessors.
namespace OMA.Window424
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert12437 : Nat.Prime 12437 := by
  apply prime_of_cert 12437 2 [2, 2, 3109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert14303 : Nat.Prime 14303 := by
  apply prime_of_cert 14303 5 [2, 7151] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert15809 : Nat.Prime 15809 := by
  apply prime_of_cert 15809 3 [2, 2, 2, 2, 2, 2, 13, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert19267 : Nat.Prime 19267 := by
  apply prime_of_cert 19267 3 [2, 3, 13, 13, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert21397 : Nat.Prime 21397 := by
  apply prime_of_cert 21397 2 [2, 2, 3, 1783] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert28607 : Nat.Prime 28607 := by
  apply prime_of_cert 28607 5 [2, 14303] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · norm_num
  · exact cert14303

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert77069 : Nat.Prime 77069 := by
  apply prime_of_cert 77069 2 [2, 2, 19267] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact cert19267

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert85819 : Nat.Prime 85819 := by
  apply prime_of_cert 85819 2 [2, 3, 14303] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact cert14303

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert214457 : Nat.Prime 214457 := by
  apply prime_of_cert 214457 6 [2, 2, 2, 11, 2437] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert647617 : Nat.Prime 647617 := by
  apply prime_of_cert 647617 15 [2, 2, 2, 2, 2, 2, 3, 3373] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert2054113 : Nat.Prime 2054113 := by
  apply prime_of_cert 2054113 5 [2, 2, 2, 2, 2, 3, 21397] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert21397

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert2371351 : Nat.Prime 2371351 := by
  apply prime_of_cert 2371351 3 [2, 3, 5, 5, 15809] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert15809

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert2690041 : Nat.Prime 2690041 := by
  apply prime_of_cert 2690041 11 [2, 2, 2, 3, 5, 29, 773] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert20597041 : Nat.Prime 20597041 := by
  apply prime_of_cert 20597041 7 [2, 2, 2, 2, 3, 3, 5, 28607] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert28607

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert24649357 : Nat.Prime 24649357 := by
  apply prime_of_cert 24649357 2 [2, 2, 3, 2054113] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact cert2054113

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert30237091 : Nat.Prime 30237091 := by
  apply prime_of_cert 30237091 2 [2, 3, 5, 13, 31, 41, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert59593691 : Nat.Prime 59593691 := by
  apply prime_of_cert 59593691 2 [2, 5, 13, 19, 23, 1049] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert212312431 : Nat.Prime 212312431 := by
  apply prime_of_cert 212312431 3 [2, 3, 3, 5, 11, 214457] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert214457

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert205719441953 : Nat.Prime 205719441953 := by
  apply prime_of_cert 205719441953 3 [2, 2, 2, 2, 2, 2711, 2371351] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert2371351

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert7070469846317 : Nat.Prime 7070469846317 := by
  apply prime_of_cert 7070469846317 2 [2, 2, 85819, 20597041] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact cert85819
  · exact cert20597041

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert195748758767437 : Nat.Prime 195748758767437 := by
  apply prime_of_cert 195748758767437 5 [2, 2, 3, 7, 30237091, 77069] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert30237091
  · exact cert77069

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert4382485688481880477 : Nat.Prime 4382485688481880477 := by
  apply prime_of_cert 4382485688481880477 5 [2, 2, 3, 7, 7, 7, 47, 97, 3919, 59593691] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert59593691

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert601209015715120237651 : Nat.Prime 601209015715120237651 := by
  apply prime_of_cert 601209015715120237651 3 [2, 3, 3, 5, 5, 127, 659, 647617, 24649357] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert647617
  · exact cert24649357

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  apply prime_of_cert 4664179543917902803696459 3 [2, 3, 3, 431, 601209015715120237651] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert601209015715120237651

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  apply prime_of_cert 6542463879821190980177083 2 [2, 3, 3, 197, 421, 4382485688481880477] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert4382485688481880477

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  apply prime_of_cert 143934205356066201563895827 2 [2, 11, 6542463879821190980177083] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact cert6542463879821190980177083

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  apply prime_of_cert 248411481702484405280107514962673 3 [2, 2, 2, 2, 31, 12437, 205719441953, 195748758767437] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert12437
  · exact cert205719441953
  · exact cert195748758767437

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  apply prime_of_cert 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 [2, 2, 2, 7, 5527, 7070469846317, 4664179543917902803696459, 143934205356066201563895827, 248411481702484405280107514962673] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert7070469846317
  · exact cert4664179543917902803696459
  · exact cert143934205356066201563895827
  · exact cert248411481702484405280107514962673

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem cert99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  apply prime_of_cert 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 [2, 2, 2, 2, 2, 53, 281, 2690041, 212312431, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact cert2690041
  · exact cert212312431
  · exact cert364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hc : padicValNat 2 n % 848 = 424) : False := by
  have hn0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun l => hr3 ((hiff r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn0).mpr l⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hp,E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^11 → c ∈ ({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,seed,unique,_⟩ := facts hp hK E
  have hd := two_pow_add_one_dvd_of_odd_mul (d:=424) hc
  have hq := seed 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 cert99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide) (by decide)
    ((by decide +kernel : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∣ (2:ℕ)^424+1).trans hd)
  have h1129 := child 1129 (by norm_num) (by decide) (by decide) _ hq (by decide)
  have h113 := child 113 (by norm_num) (by decide) (by decide) _ h1129 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) _ h113 (by decide)
  exact (by decide : (1129:ℕ) ≠ 19) (unique 5 (by decide) (by decide) (by decide) _ h1129 _ h19 (by decide) (by decide))

end OMA.Window424


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hiff he _ _ _ _ _ _ _ _ hc
  exact (OMA.Window424.impossible hn hiff he hc).elim
