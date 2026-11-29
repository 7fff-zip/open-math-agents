import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Three repeated prime factors and the parity of their contributions to the unitary divisor sum.
The numerical factors occur in the Cunningham tables for 458L, 458M and 2290M. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem prime_from_list (p g : ℕ) (fs : List ℕ)
    (prod : fs.prod = p - 1) (pr : ∀ r ∈ fs, r.Prime)
    (unit : (g : ZMod p) ^ (p - 1) = 1)
    (proper : ∀ r ∈ fs, (g : ZMod p) ^ ((p - 1) / r) ≠ 1) : p.Prime := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [← prod] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hq (pr r hr)).mp hqr).symm ▸ proper r hr

private theorem prime_7221449 : Nat.Prime 7221449 := by
  apply prime_from_list 7221449 3 [2, 2, 2, 13, 23, 3019] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 7221449) ^ (7221448 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 7221449) ^ (3610724 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 7221449) ^ (3610724 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 7221449) ^ (3610724 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 7221449) ^ (555496 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 7221449) ^ (313976 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 7221449) ^ (2392 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_33074236421 : Nat.Prime 33074236421 := by
  apply prime_from_list 33074236421 10 [2, 2, 5, 229, 7221449] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7221449
  · change (10 : ZMod 33074236421) ^ (33074236420 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 33074236421) ^ (16537118210 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 33074236421) ^ (16537118210 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 33074236421) ^ (6614847284 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 33074236421) ^ (144428980 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (10 : ZMod 33074236421) ^ (4580 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_84948746297 : Nat.Prime 84948746297 := by
  apply prime_from_list 84948746297 3 [2, 2, 2, 23, 101, 229, 19961] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 84948746297) ^ (84948746296 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 84948746297) ^ (42474373148 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 84948746297) ^ (42474373148 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 84948746297) ^ (42474373148 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 84948746297) ^ (3693423752 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 84948746297) ^ (841076696 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 84948746297) ^ (370955224 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 84948746297) ^ (4255736 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_15389779989125473 : Nat.Prime 15389779989125473 := by
  apply prime_from_list 15389779989125473 20 [2, 2, 2, 2, 2, 3, 7, 19, 101, 163, 2017, 36299] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (20 : ZMod 15389779989125473) ^ (15389779989125472 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (20 : ZMod 15389779989125473) ^ (7694889994562736 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (7694889994562736 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (7694889994562736 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (7694889994562736 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (7694889994562736 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (5129926663041824 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (2198539998446496 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (809988420480288 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (152374059298272 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (94415828154144 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (7630034699616 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (20 : ZMod 15389779989125473) ^ (423972560928 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_62450477 : Nat.Prime 62450477 := by
  apply prime_from_list 62450477 2 [2, 2, 11, 139, 10211] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 62450477) ^ (62450476 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 62450477) ^ (31225238 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 62450477) ^ (31225238 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 62450477) ^ (5677316 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 62450477) ^ (449284 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 62450477) ^ (6116 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_748933 : Nat.Prime 748933 := by
  apply prime_from_list 748933 2 [2, 2, 3, 139, 449] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 748933) ^ (748932 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 748933) ^ (374466 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 748933) ^ (374466 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 748933) ^ (249644 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 748933) ^ (5388 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 748933) ^ (1668 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_8987197 : Nat.Prime 8987197 := by
  apply prime_from_list 8987197 5 [2, 2, 3, 748933] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_748933
  · change (5 : ZMod 8987197) ^ (8987196 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · change (5 : ZMod 8987197) ^ (4493598 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 8987197) ^ (4493598 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 8987197) ^ (2995732 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 8987197) ^ (12 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_35948789 : Nat.Prime 35948789 := by
  apply prime_from_list 35948789 2 [2, 2, 8987197] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8987197
  · change (2 : ZMod 35948789) ^ (35948788 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · change (2 : ZMod 35948789) ^ (17974394 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 35948789) ^ (17974394 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 35948789) ^ (4 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_406846836955224055367 : Nat.Prime 406846836955224055367 := by
  apply prime_from_list 406846836955224055367 5 [2, 19, 19, 251, 35948789, 62450477] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_35948789
    · exact prime_62450477
  · change (5 : ZMod 406846836955224055367) ^ (406846836955224055366 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 406846836955224055367) ^ (203423418477612027683 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 406846836955224055367) ^ (21412991418696002914 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 406846836955224055367) ^ (21412991418696002914 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 406846836955224055367) ^ (1620903732889338866 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 406846836955224055367) ^ (11317400342894 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 406846836955224055367) ^ (6514711440158 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_2441081021731344332203 : Nat.Prime 2441081021731344332203 := by
  apply prime_from_list 2441081021731344332203 2 [2, 3, 406846836955224055367] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_406846836955224055367
  · change (2 : ZMod 2441081021731344332203) ^ (2441081021731344332202 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · change (2 : ZMod 2441081021731344332203) ^ (1220540510865672166101 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 2441081021731344332203) ^ (813693673910448110734 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 2441081021731344332203) ^ (6 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_286553 : Nat.Prime 286553 := by
  apply prime_from_list 286553 3 [2, 2, 2, 7, 7, 17, 43] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 286553) ^ (286552 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 286553) ^ (143276 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 286553) ^ (143276 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 286553) ^ (143276 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 286553) ^ (40936 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 286553) ^ (40936 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 286553) ^ (16856 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 286553) ^ (6664 : ℕ) ≠ 1
      reduce_mod_char
      decide

private theorem prime_9514847808507361230737323841865127257466051227182921 : Nat.Prime 9514847808507361230737323841865127257466051227182921 := by
  apply prime_from_list 9514847808507361230737323841865127257466051227182921 3 [2, 2, 2, 5, 47, 229, 2053, 286553, 15389779989125473, 2441081021731344332203] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_286553
    · exact prime_15389779989125473
    · exact prime_2441081021731344332203
  · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (9514847808507361230737323841865127257466051227182920 : ℕ) = 1
    reduce_mod_char
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (4757423904253680615368661920932563628733025613591460 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (4757423904253680615368661920932563628733025613591460 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (4757423904253680615368661920932563628733025613591460 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (1902969561701472246147464768373025451493210245436584 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (202443570393773643207177103018406962924809600578360 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (41549553748940442055621501492860817718192363437480 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (4634606823432713702258803624873418050397492073640 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (33204495533138237012829472529916375879736213640 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (618257558927458335872771446810068040 : ℕ) ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (3897800902060565663199094791640 : ℕ) ≠ 1
      reduce_mod_char
      decide

/-- The exponent of p in the factor supplied by 2. -/
private theorem two_source_val {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (div1 : p ∣ 2^2290 + 1) (div2 : ¬ p^2 ∣ 2^2290 + 1)
    (ha : a % 4580 = 2290) (low : ¬ p ∣ a / 2290) :
    (1 + 2^a).factorization p = 1 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let k := a / 2290
  have hmul : a = 2290*k := by dsimp [k]; omega
  have odd : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have nz : (2:ℕ)^2290 + 1 ≠ 0 := by positivity
  have hv : padicValNat p (2^2290+1) = 1 := by
    have lo := (padicValNat_dvd_iff_le (n:=1) nz).mp (by simpa only [pow_one] using div1)
    have hi := mt (padicValNat_dvd_iff_le (n:=2) nz).mpr div2
    omega
  have hx : ¬p ∣ (2:ℕ)^2290 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have lte := padicValNat.pow_add_pow (p:=p) (x:=(2:ℕ)^2290) (y:=1) (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)) div1 hx odd
  rw [one_pow,hv,padicValNat.eq_zero_of_not_dvd (show ¬p ∣ k from low),add_zero] at lte
  rw [Nat.factorization_def _ hp,hmul,pow_mul,add_comm]
  exact lte

/-- An odd contribution from 2 to an even total needs another odd contribution. -/
private theorem odd_supplier {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (ev : n.factorization p % 2 = 0)
    (one : (1+2^n.factorization 2).factorization p = 1) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ Odd ((1+q^n.factorization q).factorization p) := by
  classical
  let f := fun q => (1+q^n.factorization q).factorization p
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have pn : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have bal : n.factorization p = 1 + ∑ q ∈ n.primeFactors.erase 2, f q := by
    have eqn : n.factorization p = (2*n).factorization p := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.coe_add,Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd pn,zero_add]
    rw [eqn,← prod_eq_two_mul hn,Nat.factorization_prod (g:=fun q => 1+q^n.factorization q)
      (S:=n.primeFactors) (fun q _ => Nat.ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _)),Finsupp.finsetSum_apply]
    change ∑ q ∈ n.primeFactors, f q = _
    rw [← Finset.add_sum_erase _ _ m2,show f 2 = 1 from one]
  have odd : Odd (∑ q ∈ n.primeFactors.erase 2, f q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨hmem,ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨q2,qm⟩ := Finset.mem_erase.mp hmem
  refine ⟨q,qm,q2,?_,ho⟩
  rintro rfl
  have hd : q ∣ 1+q^n.factorization q := by
    by_contra h
    exact ho.pos.ne' (Nat.factorization_eq_zero_of_not_dvd h)
  have ep := fact_pos qm
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self _ (show n.factorization q ≠ 0 by omega))).mpr hd)

/-- An odd power of 25 cannot supply any of these primes through the 5-component. -/
private theorem no_five {p e : ℕ} (hp : p ∈ ([33074236421, 84948746297, 9514847808507361230737323841865127257466051227182921] : List ℕ))
    (he : e % 20 = 10) : ¬p ∣ 1 + 5^e := by
  intro hd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at z
  let u := e / 2
  have em : e = 2*u := by dsimp [u]; omega
  have ou : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have eq : ((5 : ZMod p)^2)^u = -1 := by
    rw [← pow_mul, ← em]
    linear_combination z
  have swap (t : ℕ) : (((5 : ZMod p)^2)^t)^u = (-1 : ZMod p)^t := by
    rw [←pow_mul, Nat.mul_comm t u, pow_mul, eq]
  have cert : (∃ t : ℕ, Odd t ∧ ((5 : ZMod p)^2)^t = 1) ∨
      (∃ t : ℕ, Even t ∧ ((5 : ZMod p)^2)^t = -1) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine Or.inl ⟨8268559105, by decide, ?_⟩
      change (25 : ZMod 33074236421) ^ (8268559105 : ℕ) = 1
      reduce_mod_char
    · refine Or.inr ⟨21237186574, by decide, ?_⟩
      change (25 : ZMod 84948746297) ^ (21237186574 : ℕ) = -1
      reduce_mod_char
    · refine Or.inl ⟨1189355976063420153842165480233140907183256403397865, by decide, ?_⟩
      change (25 : ZMod 9514847808507361230737323841865127257466051227182921) ^ (1189355976063420153842165480233140907183256403397865 : ℕ) = 1
      reduce_mod_char
  have ne : (1 : ZMod p) ≠ -1 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  rcases cert with ⟨t,ht,h⟩ | ⟨t,ht,h⟩
  · exact ne (by simpa only [h,one_pow,ht.neg_one_pow] using swap t)
  · exact ne (by simpa only [h,ou.neg_one_pow,ht.neg_one_pow] using (swap t).symm)

private theorem data_for_prime {p : ℕ} (h : p ∈ ([33074236421, 84948746297, 9514847808507361230737323841865127257466051227182921] : List ℕ)) :
    p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 2^2290+1 ∧ ¬p^2 ∣ 2^2290+1 := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨prime_33074236421, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨prime_84948746297, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · exact ⟨prime_9514847808507361230737323841865127257466051227182921, by decide, by decide, by decide +kernel, by decide +kernel⟩

/-- All three primes divide the odd multiplier of 2290. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a%4580=2290 → 2749 ∣ n → 5523481 ∣ n → (2749 ∈ S ∨ 11 ∈ S) →
    (∀ p ∈ ([33074236421, 84948746297, 9514847808507361230737323841865127257466051227182921] : List ℕ), p ∈ S) →
    26733058351890201308799787948138405729340192010044232222444664578618411077 ∣ a / 2290 → a ≤ A

/-- Every missing divisor of the multiplier needs an odd contribution from another component. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let v := n.factorization
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ a →
    (∀ p ∈ n.primeFactors, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → v q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ a + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    a % 20 = 10 → 5 ∈ S → 41 ∈ S →
    a % 820 ≠ 410 →
    41 ∣ 1+5^v 5 → v 5 % 20 = 10 →
    13 ∣ n → 9161 ∈ S →
    ¬9161 ∣ v 5 → a%4580=2290 → 2749 ∣ n → 5523481 ∣ n → (2749 ∈ S ∨ 11 ∈ S) →
    (∀ p ∈ ([33074236421, 84948746297, 9514847808507361230737323841865127257466051227182921] : List ℕ), p ∈ S) →
    (∃ p ∈ ([33074236421, 84948746297, 9514847808507361230737323841865127257466051227182921] : List ℕ), ¬ p ∣ a / 2290) →
    (∀ p ∈ ([33074236421, 84948746297, 9514847808507361230737323841865127257466051227182921] : List ℕ), ¬ p ∣ a / 2290 →
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 5 ∧ q ≠ p ∧ Odd ((1+q^v q).factorization p)) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n
  dsimp only
  intro hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 low idx d1 d2 alt
  let T : List ℕ := [33074236421, 84948746297, 9514847808507361230737323841865127257466051227182921]
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have mem (p : ℕ) (h : p ∈ T) : p ∈ n.primeFactors := by
    obtain ⟨hp,hp2,_,hd,_⟩ := data_for_prime h
    have block := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2290) idx
    have pow_dvd := (show p ∣ 1+2^2290 by simpa [add_comm] using hd).trans block
    rw [← fact2_eq] at pow_dvd
    exact Nat.mem_primeFactors.mpr ⟨hp,dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src hn m2 pow_dvd),hn.2.ne'⟩
  have repeated (p : ℕ) (h : p ∈ T) : p ∈ S := by
    obtain ⟨hp,hp2,h3,_,_⟩ := data_for_prime h
    have pos := fact_pos (mem p h)
    have ev := par p (mem p h) h3
    exact (hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  by_cases all_p : ∀ p ∈ T, p ∣ padicValNat 2 n / 2290
  · have hprod := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 33074236421 84948746297 by decide)
        (all_p 33074236421 (by decide)) (all_p 84948746297 (by decide))
    have hall := Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime (33074236421*84948746297) 9514847808507361230737323841865127257466051227182921 by decide)
        hprod (all_p 9514847808507361230737323841865127257466051227182921 (by decide))
    exact (hA n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 low idx d1 d2 alt repeated hall).trans (le_max_left _ _)
  · push_neg at all_p
    apply (le_max_right A B).trans' (hB n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 w41 e10 h13 h9161 low idx d1 d2 alt repeated all_p ?_)
    intro p h hlow
    obtain ⟨hp,hp2,h3,hd1,hd2⟩ := data_for_prime h
    have val : (1+2^n.factorization 2).factorization p = 1 := by
      rw [fact2_eq]
      exact two_source_val hp hp2 hd1 hd2 idx hlow
    obtain ⟨q,hq,q2,qp,ho⟩ := odd_supplier hn hp hp2 (par p (mem p h) h3) val
    refine ⟨q,hq,q2,?_,qp,ho⟩
    rintro rfl
    exact ho.pos.ne' (Nat.factorization_eq_zero_of_not_dvd (no_five h e10))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R2
