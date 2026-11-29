import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3

/-! For the two classified simple primes, the repeated primes z and w that supply
them both have even exponents. Hence all odd prime divisors of either unitary
component are 1 modulo 4. A shared odd prime must be a third repeated prime at
least 117821. We separate this from disjoint odd prime support.
The classification and thin-product estimates below are by @jaredwilder. -/

-- uses note #225592
-- uses note #225604
-- uses note #225618
-- uses note #225631
-- uses note #225640
-- uses note #225658
-- uses note #225671

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

set_option maxHeartbeats 2000000 in
lemma no_trip : ∀ i : Fin 725, ¬ ((31012+i.val).Prime ∧ (2*(31012+i.val)-1).Prime ∧ (4*(31012+i.val)-3).Prime ∧ (31012+i.val)%3=1) := by
  intro i h
  rcases h with ⟨hz, ha, hb, hm⟩
  let z := 31012+i.val
  change z.Prime at hz
  change (2*z-1).Prime at ha
  change (4*z-3).Prime at hb
  change z%3=1 at hm
  have hodd := hz.eq_two_or_odd
  have hzl : 31012 ≤ z := by dsimp [z]; omega
  have hzh : z ≤ 31736 := by dsimp [z]; omega
  have hmod : z%6=1 := by rcases hodd with he | he <;> omega
  let k := (z-31015)/6
  have hk : k ≤ 120 := by dsimp [k]; omega
  have he : z = 31015+6*k := by dsimp [k]; omega
  clear_value k z
  rw [he] at hz ha hb
  clear * - hk hz ha hb
  interval_cases k <;> (try norm_num at hz) <;> (try norm_num at ha) <;> (try norm_num at hb)

lemma no_small_distinct {S : Finset ℕ} (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    {z w : ℕ} (hz : z ∈ S) (hw : w ∈ S) (hne : z ≠ w)
    (hz0 : 0 < z) (hw0 : 0 < w) (hzhi : z ≤ 31736) (hwhi : w ≤ 63472) : False := by
  have hsub : ({z,w} : Finset ℕ) ⊆ S := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> assumption
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => (1 + 5 / (z : ℚ))) hsub
    (fun i hi => by positivity) (fun i hi _ => by
      have hh : (0 : ℚ) ≤ 5 / (i : ℚ) := by positivity
      linarith)
  rw [Finset.prod_pair hne] at hprod
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz0
  have hwq : (0 : ℚ) < w := by exact_mod_cast hw0
  have hzle : (z : ℚ) ≤ 31736 := by exact_mod_cast hzhi
  have hwle : (w : ℚ) ≤ 63472 := by exact_mod_cast hwhi
  have h1 : (5 : ℚ)/31736 ≤ 5/(z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzq hzle
  have h2 : (5 : ℚ)/63472 ≤ 5/(w : ℚ) := div_le_div_of_nonneg_left (by norm_num) hwq hwle
  have hh := mul_le_mul (show (1 : ℚ)+5/31736 ≤ 1+5/(z : ℚ) by linarith)
    (show (1 : ℚ)+5/63472 ≤ 1+5/(w : ℚ) by linarith) (by norm_num) (by positivity)
  have hbad := hh.trans (hprod.trans hthin)
  norm_num at hbad
lemma chain_abundance {z a b : ℕ} (ha : a+1=2*z) (hb : b+3=4*z)
    (hz : z.Prime) (hap : a.Prime) (hbp : b.Prime) (hz3 : z%3=1)
    (hbhi : b<126943)
    (hab : (281474976710656 : ℚ)/140740892133313 * (1 + 1/(a : ℚ)) * (1 + 1/(b : ℚ)) < 2) : False := by
  have hzhi : z ≤ 31736 := by omega
  have hzlo : 31012 ≤ z := by
    by_contra! hn
    have ha1 : (0 : ℚ) < a := by exact_mod_cast hap.pos
    have hb1 : (0 : ℚ) < b := by exact_mod_cast hbp.pos
    have ha2 : (a : ℚ) ≤ 62021 := by exact_mod_cast (show a ≤ 62021 by omega)
    have hb2 : (b : ℚ) ≤ 124041 := by exact_mod_cast (show b ≤ 124041 by omega)
    have h1 : (1 : ℚ)/62021 ≤ 1/(a : ℚ) := div_le_div_of_nonneg_left (by norm_num) ha1 ha2
    have h2 : (1 : ℚ)/124041 ≤ 1/(b : ℚ) := div_le_div_of_nonneg_left (by norm_num) hb1 hb2
    have h3 := mul_le_mul_of_nonneg_left (show (1 : ℚ)+1/62021 ≤ 1+1/(a : ℚ) by linarith)
      (show (0 : ℚ) ≤ 281474976710656/140740892133313 by norm_num)
    have h4 := mul_le_mul h3 (show (1 : ℚ)+1/124041 ≤ 1+1/(b : ℚ) by linarith)
      (by norm_num) (by positivity)
    have hbad := lt_of_le_of_lt h4 hab
    norm_num at hbad
  let i : Fin 725 := ⟨z-31012, by omega⟩
  have he : 31012+i.val=z := by dsimp [i]; omega
  apply no_trip i
  rw [he]
  exact ⟨hz, by convert hap using 1; omega, by convert hbp using 1; omega, hz3⟩
lemma both_double {S : Finset ℕ} {a b : ℕ} {extra : ℕ → Prop}
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (ha : a.Prime) (hb : b.Prime) (hab : a<b) (hbhi : b<126943)
    (hex : ∀ c, extra c → c < 126943 → c=a ∨ c=b)
    (hca : ∃ z ∈ S, z ≤ 63472 ∧
      ((a+1=2*z ∧ z%3=1) ∨ (a+1=4*z ∧ z%3=2) ∨
        (a+3=4*z ∧ z%3=1 ∧ extra (2*z-1))))
    (hcb : ∃ z ∈ S, z ≤ 63472 ∧
      ((b+1=2*z ∧ z%3=1) ∨ (b+1=4*z ∧ z%3=2) ∨
        (b+3=4*z ∧ z%3=1 ∧ extra (2*z-1))))
    (hprod : (281474976710656 : ℚ)/140740892133313 * (1 + 1/(a : ℚ)) * (1 + 1/(b : ℚ)) < 2) :
    ∃ z ∈ S, ∃ w ∈ S, z<w ∧ a+1=2*z ∧ b+1=2*w ∧ z%3=1 ∧ w%3=1 := by
  obtain ⟨z,hz,hzhi,hza⟩ := hca
  obtain ⟨w,hw,hwhi,hwb⟩ := hcb
  have ⟨hzp,hzlo⟩ := hS z hz
  have ⟨hwp,hwlo⟩ := hS w hw
  have ha1 : (a+1=2*z ∧ z%3=1) ∨ (a+1=4*z ∧ z%3=2) := by
    rcases hza with h | h | ⟨h,h3,he⟩
    · exact Or.inl h
    · exact Or.inr h
    · have hh := hex (2*z-1) he (by omega)
      omega
  have hb1 : (b+1=2*w ∧ w%3=1) ∨ (b+1=4*w ∧ w%3=2) := by
    rcases hwb with h | h | ⟨h,h3,he⟩
    · exact Or.inl h
    · exact Or.inr h
    · have hh := hex (2*w-1) he (by omega)
      have hh1 : a+1=2*w := by omega
      exact False.elim (chain_abundance hh1 h hwp ha hb h3 hbhi hprod)
  rcases ha1 with ⟨hae,hz3⟩ | ⟨hae,hz3⟩
  · rcases hb1 with ⟨hbe,hw3⟩ | ⟨hbe,hw3⟩
    · exact ⟨z,hz,w,hw,by omega,hae,hbe,hz3,hw3⟩
    · exact False.elim (no_small_distinct hthin hw hz (by omega) hwp.pos hzp.pos (by omega) hzhi)
  · have hzw : z=w := by
      by_contra hne
      exact no_small_distinct hthin hz hw hne hzp.pos hwp.pos (by omega) hwhi
    subst w
    rcases hb1 with ⟨hbe,hw3⟩ | ⟨hbe,hw3⟩ <;> omega
set_option maxHeartbeats 2000000 in
lemma fixed_abundance {m K K' a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : 0 < K) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hf : ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) ⊆ P)
    (ha : a ∈ P) (hb : b ∈ P) (halo : 50000 < a) (hab : a<b) :
    (281474976710656 : ℚ)/140740892133313 * (1 + 1/(a : ℚ)) * (1 + 1/(b : ℚ)) < 2 := by
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  have hA : insert a (insert b F) ⊆ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ha
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hb
    exact hf hp
  have hbn : b ∉ F := by simp [F]; omega
  have han : a ∉ insert b F := by simp [F]; omega
  have hh := S_abund hP hK hKK E hA
  rw [Finset.prod_insert han,Finset.prod_insert hbn,Finset.prod_insert han,Finset.prod_insert hbn] at hh
  have hf1 : ∏ p ∈ F, (p+1) = 10566546700345005834240 := by decide
  have hf2 : ∏ p ∈ F, p = 5283401127708738688395 := by decide
  rw [hf1,hf2] at hh
  have hq : ((a:ℚ)+1)*(((b:ℚ)+1)*10566546700345005834240) < 2*((a:ℚ)*((b:ℚ)*5283401127708738688395)) := by exact_mod_cast hh
  have ha0 : (0:ℚ) < a := by exact_mod_cast (hP a ha).1.pos
  have hb0 : (0:ℚ) < b := by exact_mod_cast (hP b hb).1.pos
  have hane := ne_of_gt ha0
  have hbne := ne_of_gt hb0
  have hq' : (281474976710656:ℚ)*((a:ℚ)+1)*((b:ℚ)+1) < 2*(140740892133313*(a:ℚ)*(b:ℚ)) := by
    linear_combination hq / 37539915
  calc
    _ = (281474976710656:ℚ)*((a:ℚ)+1)*((b:ℚ)+1) / (140740892133313*(a:ℚ)*(b:ℚ)) := by field_simp
    _ < 2 := (div_lt_iff₀ (by positivity)).2 hq'
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma actual_both_double {n : ℕ} {S : Finset ℕ} {a b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlo : ∀ z ∈ S, 25000 ≤ z)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hf : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p ∣ n)
    (ha : a.Prime) (hb : b.Prime) (haN : a ∣ n) (hbN : b ∣ n)
    (has : ¬ a ^ 2 ∣ n) (hbs : ¬ b ^ 2 ∣ n)
    (halo : 50000 < a) (hab : a<b) (hbhi : b<126943)
    (hex : ∀ c : ℕ, 19423<c → c.Prime → c ∣ n → ¬ c^2 ∣ n → c<126943 → c=a ∨ c=b)
    (hca : ∃ z ∈ S, z ≤ 63472 ∧
      ((a+1=2*z ∧ z%3=1) ∨ (a+1=4*z ∧ z%3=2) ∨
        (a+3=4*z ∧ z%3=1 ∧ 19423<2*z-1 ∧ (2*z-1).Prime ∧ (2*z-1) ∣ n ∧ ¬ (2*z-1)^2 ∣ n)))
    (hcb : ∃ z ∈ S, z ≤ 63472 ∧
      ((b+1=2*z ∧ z%3=1) ∨ (b+1=4*z ∧ z%3=2) ∨
        (b+3=4*z ∧ z%3=1 ∧ 19423<2*z-1 ∧ (2*z-1).Prime ∧ (2*z-1) ∣ n ∧ ¬ (2*z-1)^2 ∣ n))) :
    ∃ z ∈ S, ∃ w ∈ S, z<w ∧ a+1=2*z ∧ b+1=2*w ∧ z%3=1 ∧ w%3=1 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrN
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrN ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance h h2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
  let T := (n.primeFactors.erase 2).filter (fun r => r ∈ S)
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hh := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hh), Finset.ne_of_mem_erase hh⟩
  have hmem : ∀ p, p.Prime → p ≠ 2 → p ∣ n → p ∉ S → p ∈ P := by
    intro p hp hne hd hns
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩⟩,hns⟩
  have hK : 0 < ∏ z ∈ T, z ^ n.factorization z := by
    apply Finset.prod_pos
    intro z hz
    have hzp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1)
    exact pow_pos hzp.pos _
  have hKK : (∏ z ∈ T, z ^ n.factorization z) ≤ ∏ z ∈ T, (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  have hfP : ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) ⊆ P := by
    intro p hpf
    have hcert : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p.Prime ∧ p ≠ 2 ∧ p<25000 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨hpp,hne,hl⟩ := hcert p hpf
    exact hmem p hpp hne (hf p hpf) (fun hpS => by have := hlo p hpS; omega)
  have haP := hmem a ha (by omega) haN (fun hm => has ((hS a).mp hm).2.2)
  have hbP := hmem b hb (by omega) hbN (fun hm => hbs ((hS b).mp hm).2.2)
  have hprod := fixed_abundance hp hK hKK E hfP haP hbP halo hab
  exact both_double hthin (fun z hz => ⟨((hS z).mp hz).1,hlo z hz⟩) ha hb hab hbhi
    (extra := fun c => 19423<c ∧ c.Prime ∧ c ∣ n ∧ ¬ c^2 ∣ n)
    (fun c hc hhi => hex c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hhi) hca hcb hprod
lemma thin_third_bound {S : Finset ℕ} {z w r : ℕ}
    (hthin : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000)
    (hz : z ∈ S) (hw : w ∈ S) (hr : r ∈ S)
    (hzw : z ≠ w) (hzr : z ≠ r) (hwr : w ≠ r)
    (hz0 : 0 < z) (hw0 : 0 < w) (hr0 : 0 < r)
    (hzhi : z ≤ 63472) (hwhi : w ≤ 63472) : 117821 ≤ r := by
  by_contra! h
  have hsub : ({z,w,r} : Finset ℕ) ⊆ S := by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => (1 + 5 / (z : ℚ))) hsub
    (fun i hi => by positivity) (fun i hi _ => by
      have hh : (0 : ℚ) ≤ 5 / (i : ℚ) := by positivity
      linarith)
  have hne : z ∉ ({w,r} : Finset ℕ) := by simp [hzw,hzr]
  rw [Finset.prod_insert hne,Finset.prod_pair hwr] at hprod
  have bound (x c : ℕ) (hx : 0<x) (hxc : x≤c) : (1:ℚ)+5/(c:ℚ) ≤ 1+5/(x:ℚ) := by
    have hxq : (0:ℚ)<x := by exact_mod_cast hx
    have hcq : (x:ℚ)≤c := by exact_mod_cast hxc
    have hh := div_le_div_of_nonneg_left (show (0:ℚ)≤5 by norm_num) hxq hcq
    linarith
  have h1 := bound z 63472 hz0 hzhi
  have h2 := bound w 63472 hw0 hwhi
  have h3 := bound r 117820 hr0 (by omega)
  norm_num only [Nat.cast_ofNat] at h1 h2 h3
  have hh := mul_le_mul h1 (mul_le_mul h2 h3 (by norm_num) (by positivity)) (by positivity) (by positivity)
  have hbad := hh.trans (hprod.trans hthin)
  norm_num at hbad
lemma thin_pair_bound {S : Finset ℕ} {z w : ℕ}
    (hthin : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000)
    (hz : z ∈ S) (hw : w ∈ S) (hne : z ≠ w)
    (hz0 : 0 < z) (hw0 : 0 < w) (hwhi : w ≤ 63472) : 41249 ≤ z := by
  by_contra! h
  have hsub : ({z,w} : Finset ℕ) ⊆ S := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> assumption
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => (1 + 5 / (z : ℚ))) hsub
    (fun i hi => by positivity) (fun i hi _ => by
      have hh : (0 : ℚ) ≤ 5 / (i : ℚ) := by positivity
      linarith)
  rw [Finset.prod_pair hne] at hprod
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz0
  have hwq : (0 : ℚ) < w := by exact_mod_cast hw0
  have hzle : (z : ℚ) ≤ 41248 := by exact_mod_cast (show z≤41248 by omega)
  have hwle : (w : ℚ) ≤ 63472 := by exact_mod_cast hwhi
  have h1 : (5 : ℚ)/41248 ≤ 5/(z : ℚ) := div_le_div_of_nonneg_left (by norm_num) hzq hzle
  have h2 : (5 : ℚ)/63472 ≤ 5/(w : ℚ) := div_le_div_of_nonneg_left (by norm_num) hwq hwle
  have hh := mul_le_mul (show (1 : ℚ)+5/41248 ≤ 1+5/(z : ℚ) by linarith)
    (show (1 : ℚ)+5/63472 ≤ 1+5/(w : ℚ) by linarith) (by norm_num) (by positivity)
  have hbad := hh.trans (hprod.trans hthin)
  norm_num at hbad



private theorem arithmetic {z : ℕ} (lo : 41249 ≤ z) (hi : z ≤ 63472)
    (hp : z.Prime) (hq : (2*z-1).Prime) (res : z%3=1) : ¬ z+1 ∣ (2^16 * ∏ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p) := by
  have odd := hp.odd_of_ne_two (by omega)
  have mod6 : z%6=1 := by obtain ⟨t,ht⟩ := odd; omega
  let k := (z-41251)/6
  have kz : z=41251+6*k := by dsimp [k]; omega
  have hk : k<3704 := by dsimp [k]; omega
  let pass := fun k : ℕ =>
    let x := 41251+6*k
    (346252976305519898682654720 % (x+1) != 0) || [42559,47119,48559,49951,55303,55537,57343,59317,63487].contains x
  have batches (i : Fin 58) : (List.range 64).all (fun j => pass (64*i.val+j)) = true := by
    fin_cases i <;> decide +kernel
  have hiq : k / 64 < 58 := by omega
  have entry := List.all_eq_true.mp (batches ⟨k/64,hiq⟩) (k%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have split : 64*(k/64)+k%64=k := by omega
  dsimp only at entry
  rw [split] at entry
  dsimp only [pass] at entry
  rw [← kz] at entry
  intro dvd
  have zero : 346252976305519898682654720 % (z+1)=0 := Nat.mod_eq_zero_of_dvd (by simpa only [show (2^16 * ∏ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p)=346252976305519898682654720 by decide] using dvd)
  rw [zero] at entry
  change [42559,47119,48559,49951,55303,55537,57343,59317,63487].contains z = true at entry
  have mem := List.contains_iff_mem.mp entry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.not_prime_of_mul_eq (by decide : 11*3869=42559) (by decide) (by decide) hp
  · exact Nat.not_prime_of_mul_eq (by decide : 11*8567=94237) (by decide) (by decide) hq
  · exact Nat.not_prime_of_mul_eq (by decide : 7*6937=48559) (by decide) (by decide) hp
  · exact Nat.not_prime_of_mul_eq (by decide : 11*4541=49951) (by decide) (by decide) hp
  · exact Nat.not_prime_of_mul_eq (by decide : 29*1907=55303) (by decide) (by decide) hp
  · exact Nat.not_prime_of_mul_eq (by decide : 19*2923=55537) (by decide) (by decide) hp
  · exact Nat.not_prime_of_mul_eq (by decide : 11*5213=57343) (by decide) (by decide) hp
  · exact Nat.not_prime_of_mul_eq (by decide : 23*2579=59317) (by decide) (by decide) hp
  · omega

theorem even_of_window {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : 41249 ≤ z) (hi : z ≤ 63472) (hp : z.Prime) (hq : (2*z-1).Prime)
    (res : z%3=1) (divn : z∣n)
    (small : ∀ p, p.Prime → p ≠ 2 → p ≤ 31736 → p ∣ n → p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) ∧ ¬ p^2 ∣ n) :
    Even (n.factorization z) := by
  by_contra odd
  have odd' := Nat.not_even_iff_odd.mp odd
  have zcomp : z+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,divn,hn.2.ne'⟩))
    simpa only [one_pow, Nat.add_comm 1] using odd'.nat_add_dvd_pow_add_pow z 1
  apply arithmetic lo hi hp hq res
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k pp pk
  rcases k with _ | k
  · simp
  by_cases two : p=2
  · subst p
    have bound : k+1 ≤ 16 := by
      by_contra! h
      have aux := Nat.le_of_dvd (Nat.succ_pos z) ((pow_dvd_pow 2 h).trans pk)
      change 131072 ≤ z+1 at aux
      omega
    exact (pow_dvd_pow 2 bound).trans (dvd_mul_right _ _)
  have cop := Nat.coprime_two_right.mpr (pp.odd_of_ne_two two)
  have divN := (cop.pow_left (k+1)).dvd_of_dvd_mul_left (pk.trans zcomp)
  have ppow := dvd_pow_self p (by omega : k+1 ≠ 0)
  have den : p ∣ z+1 := ppow.trans pk
  have zop := hp.odd_of_ne_two (by omega)
  have dbl : z+1 = 2*((z+1)/2) := by obtain ⟨t,ht⟩ := zop; omega
  rw [dbl] at den
  have le := Nat.le_of_dvd (show 0 < (z+1)/2 by omega) (cop.dvd_of_dvd_mul_left den)
  obtain ⟨mem,nsq⟩ := small p pp two (by omega) (ppow.trans divN)
  have ke : k=0 := by
    by_contra dif
    exact nsq ((pow_dvd_pow p (by omega : 2 ≤ k+1)).trans divN)
  subst k
  simpa only [Nat.zero_add, pow_one] using
    (show p ∣ (2^16 * ∏ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p) from (Finset.dvd_prod_of_mem id mem).trans (dvd_mul_left _ _))


private theorem mod_four {z e q : ℕ} (he : Even e) (hp : q.Prime) (ho : q ≠ 2)
    (h : q ∣ z^e+1) : q%4=1 := by
  obtain ⟨t,ht⟩ := he
  have hd : q ∣ (z^t)^(2^1)+1 := by simpa only [pow_one, ←pow_mul, Nat.mul_two, ←ht] using h
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp ho hd
  omega

private theorem shared_square {n z w q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hw : w ∈ n.primeFactors) (hne : z ≠ w)
    (hs : (q.Prime ∧ q ≠ 2 ∧ q ∣ z ^ n.factorization z + 1 ∧ q ∣ w ^ n.factorization w + 1)) : q^2 ∣ n := by
  obtain ⟨hp,ho,hzq,hwq⟩ := hs
  have sub : ({z,w} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p^n.factorization p) sub
  rw [Finset.prod_pair hne, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at pair
  apply ((Nat.coprime_two_right.mpr (hp.odd_of_ne_two ho)).pow_left 2).dvd_of_dvd_mul_left
  rw [pow_two]
  exact (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hzq)
    (by simpa only [Nat.add_comm] using hwq)).trans pair

private theorem not_self {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) : ¬ p ∣ p^e+1 := by
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p he)).mp h)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    64 ∣ padicValNat 2 n →
    ∀ z w, (z ∈ S ∧ w ∈ S ∧ 41249 ≤ z ∧ z < w ∧ w ≤ 63472 ∧
  z % 3 = 1 ∧ w % 3 = 1 ∧ Even (n.factorization z) ∧ Even (n.factorization w) ∧
  (∀ q, q.Prime → q ≠ 2 → q ∣ z ^ n.factorization z + 1 → q % 4 = 1) ∧
  (∀ q, q.Prime → q ≠ 2 → q ∣ w ^ n.factorization w + 1 → q % 4 = 1)) → (let a := 2*z-1
  let b := 2*w-1
  a.Prime ∧ a ∣ n ∧ ¬ a^2 ∣ n ∧ b.Prime ∧ b ∣ n ∧ ¬ b^2 ∣ n ∧
  50000 < a ∧ 100000 ≤ b ∧ b < 126943 ∧
  ∀ c, 19423 < c → c.Prime → c∣n → ¬c^2∣n → c<126943 → c=a ∨ c=b) →
    (∀ q, ¬ (q.Prime ∧ q ≠ 2 ∧ q ∣ z ^ n.factorization z + 1 ∧ q ∣ w ^ n.factorization w + 1)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    64 ∣ padicValNat 2 n →
    ∀ z w, (z ∈ S ∧ w ∈ S ∧ 41249 ≤ z ∧ z < w ∧ w ≤ 63472 ∧
  z % 3 = 1 ∧ w % 3 = 1 ∧ Even (n.factorization z) ∧ Even (n.factorization w) ∧
  (∀ q, q.Prime → q ≠ 2 → q ∣ z ^ n.factorization z + 1 → q % 4 = 1) ∧
  (∀ q, q.Prime → q ≠ 2 → q ∣ w ^ n.factorization w + 1 → q % 4 = 1)) → (let a := 2*z-1
  let b := 2*w-1
  a.Prime ∧ a ∣ n ∧ ¬ a^2 ∣ n ∧ b.Prime ∧ b ∣ n ∧ ¬ b^2 ∣ n ∧
  50000 < a ∧ 100000 ≤ b ∧ b < 126943 ∧
  ∀ c, 19423 < c → c.Prime → c∣n → ¬c^2∣n → c<126943 → c=a ∨ c=b) →
    ∀ q, (q.Prime ∧ q ≠ 2 ∧ q ∣ z ^ n.factorization z + 1 ∧ q ∣ w ^ n.factorization w + 1) → q ∈ S → 117821 ≤ q → q % 4 = 1 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hsize hbudget h4 h3 h5 h7 h19 hall h16 hn32 h31 h223 h607 h3967
    h48 hthin loS h8191 hn7933 hn16381 h19423 small h64
  dsimp only
  intro configuration
  have h2 : 2 ∣ n := by
    by_contra hd
    rw [padicValNat.eq_zero_of_not_dvd hd] at h48
    exact (by decide : ¬ (48 : ℕ) ≤ 0) h48
  have hf : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h19423
  obtain ⟨a,b,ha,hb,hab,bigb,uniq⟩ := configuration
  obtain ⟨⟨⟨_,hap,had,has⟩,hahi⟩,halo,ca⟩ := ha
  obtain ⟨⟨⟨_,hbp,hbd,hbs⟩,hbhi⟩,_,cb⟩ := hb
  have control (c : ℕ) (hc : 19423<c) (hp : c.Prime) (hd : c∣n)
      (hs : ¬c^2∣n) (hi : c<126943) : c=a ∨ c=b :=
    uniq c ⟨⟨hc,hp,hd,hs⟩,hi⟩
  obtain ⟨z,hz,w,hw,ltzw,az,bw,rz,rw'⟩ :=
    actual_both_double hn h2 hS loS hthin hf hap hbp had hbd has hbs halo hab hbhi control ca cb
  have zhi : z ≤ 63472 := by clear * - az hahi; omega
  have whi : w ≤ 63472 := by clear * - bw hbhi; omega
  obtain ⟨zp,_,zsq⟩ := (hS z).mp hz
  obtain ⟨wp,_,wsq⟩ := (hS w).mp hw
  have zm := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zsq,hn.2.ne'⟩
  have wm := Nat.mem_primeFactors.mpr ⟨wp,(dvd_pow_self w (by decide : 2≠0)).trans wsq,hn.2.ne'⟩
  have zlo := thin_pair_bound hthin hz hw ltzw.ne zp.pos wp.pos whi
  have wlo : 41249 ≤ w := le_trans zlo ltzw.le
  have small' (p : ℕ) (pp : p.Prime) (p2 : p≠2) (pl : p≤31736) (pd : p∣n) :
      p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) ∧ ¬p^2 ∣ n := by
    have nsq : ¬p^2∣n := by
      intro sq
      have pm := (hS p).mpr ⟨pp,p2,sq⟩
      have huge := thin_third_bound hthin hz hw pm ltzw.ne (by clear * - zlo pl; omega) (by clear * - wlo pl; omega)
        zp.pos wp.pos pp.pos zhi whi
      clear * - huge pl
      omega
    refine ⟨?_,nsq⟩
    have choices := small p pp pd nsq (by clear * - pl; omega)
    simpa only [ Finset.mem_insert, Finset.mem_singleton] using choices.resolve_left p2
  have ap : (2*z-1).Prime := by simpa only [show 2*z-1=a by clear * - az; omega] using hap
  have bp : (2*w-1).Prime := by simpa only [show 2*w-1=b by clear * - bw; omega] using hbp
  have ze := even_of_window hn zlo zhi zp ap rz (Nat.dvd_of_mem_primeFactors zm) small'
  have we := even_of_window hn wlo whi wp bp rw' (Nat.dvd_of_mem_primeFactors wm) small'
  have info : (z ∈ S ∧ w ∈ S ∧ 41249 ≤ z ∧ z < w ∧ w ≤ 63472 ∧
  z % 3 = 1 ∧ w % 3 = 1 ∧ Even (n.factorization z) ∧ Even (n.factorization w) ∧
  (∀ q, q.Prime → q ≠ 2 → q ∣ z ^ n.factorization z + 1 → q % 4 = 1) ∧
  (∀ q, q.Prime → q ≠ 2 → q ∣ w ^ n.factorization w + 1 → q % 4 = 1)) := ⟨hz,hw,zlo,ltzw,whi,rz,rw',ze,we,
    fun _ => mod_four ze, fun _ => mod_four we⟩
  have abase := hA n hn hns S hS hsize hbudget h4 h3 h5 h7 h19 hall h16 hn32 h31 h223 h607
    h3967 h48 hthin loS h8191 hn7933 hn16381 h19423 small h64
  have bbase := hB n hn hns S hS hsize hbudget h4 h3 h5 h7 h19 hall h16 hn32 h31 h223 h607
    h3967 h48 hthin loS h8191 hn7933 hn16381 h19423 small h64
  have pairExtra : (let a := 2*z-1
  let b := 2*w-1
  a.Prime ∧ a ∣ n ∧ ¬ a^2 ∣ n ∧ b.Prime ∧ b ∣ n ∧ ¬ b^2 ∣ n ∧
  50000 < a ∧ 100000 ≤ b ∧ b < 126943 ∧
  ∀ c, 19423 < c → c.Prime → c∣n → ¬c^2∣n → c<126943 → c=a ∨ c=b) := by
    dsimp only
    rw [show 2*z-1=a by clear * - az; omega,show 2*w-1=b by clear * - bw; omega]
    exact ⟨hap,had,has,hbp,hbd,hbs,halo,bigb,hbhi,control⟩
  by_cases shared : ∃ q, (q.Prime ∧ q ≠ 2 ∧ q ∣ z ^ n.factorization z + 1 ∧ q ∣ w ^ n.factorization w + 1)
  · obtain ⟨q,hq⟩ := shared
    obtain ⟨qp,q2,dz,dw⟩ := hq
    have sq := shared_square hn zm wm ltzw.ne ⟨qp,q2,dz,dw⟩
    have qm := (hS q).mpr ⟨qp,q2,sq⟩
    have nz : z≠q := by
      rintro rfl
      exact not_self zp (zp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors zm)).ne' dz
    have nw : w≠q := by
      rintro rfl
      exact not_self wp (wp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors wm)).ne' dw
    have huge := thin_third_bound hthin hz hw qm ltzw.ne nz nw zp.pos wp.pos qp.pos zhi whi
    exact le_trans (bbase z w info pairExtra q ⟨qp,q2,dz,dw⟩ qm huge (mod_four ze qp q2 dz)) (le_max_right _ _)
  · exact le_trans (abase z w info pairExtra (fun q h => shared ⟨q,h⟩)) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H3_R1
