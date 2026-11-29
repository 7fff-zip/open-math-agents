import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H2_R1

/-! In the prime-487 branch of Erdős 1052, the required simple prime factors fix several successor edges. For the other edges we bound the weight at the next prime divisor, check short multipliers, and apply a geometric tail to primes of the form two to a power times seventeen to a power minus one. The fiber decomposition follows the parent reduction. -/

namespace Seventeen487
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts fiber_bound kernel_balance_one master_gen one_add_le_B prime_dvd_prime_pow
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (far_step kk_le lower_kill table_close)

private def leafWitnesses : ℕ → ℕ
  | 0 => 0x300000003000000030007000300000003001700030007000300000003000000030000000000000000
  | 1 => 0x300df000300b30003000d0003001300030000000300000003000000030002
  | 2 => 0x300070003004f000300470003000700030000000300000002
  | 3 => 0x9d0003000d000300000003002b00030002
  | 4 => 0x300a7000300070002
  | _ => 0

set_option maxRecDepth 20000 in
/-- Following the fiber decomposition in the parent reduction, bound the
leaves beyond the finite list by the exponent of 17 in their successors. -/
private lemma leaf_product {L : Finset ℕ} {w : ℕ → ℚ}
    (hp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hl : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17)
    (hw : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ ((x : ℚ) + 1) / (x - 1))
    (hr : ∀ x ∈ ({3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607, 131071, 524287, 1114111} : Finset ℕ), 1 ≤ w x) :
    ∏ x ∈ L, w x ≤
      (∏ x ∈ ({3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607, 131071, 524287, 1114111} : Finset ℕ), w x) *
        ((51564829552625297932342759692173312 / 51564283393650621499432797196601745)) := by
  classical
  let roots : Finset ℕ := {3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607, 131071, 524287, 1114111}
  let cut (j : ℕ) := 20 - 4 * j
  let tailPart (j : ℕ) : ℚ :=
    if j < 5 then
      let u : ℚ := 2 ^ cut j * 17 ^ j
      u / (u - 2)
    else 17 ^ 5 / (17 ^ 5 - 3)
  have short_leaf {k j q : ℕ} (hj : j < 5) (hk : 1 ≤ k) (hcut : k ≤ cut j)
      (hprime : q.Prime) (eq : q + 1 = 2 ^ k * 17 ^ j) : q ∈ roots := by
    have hq : q = 2 ^ k * 17 ^ j - 1 := by omega
    let witness (v t : ℕ) := (leafWitnesses v >>> (16*t)) % 65536
    have cert : ∀ v : Fin 5, ∀ t : Fin 21, 1 ≤ t.val → t.val ≤ cut v.val →
        let x := 2^t.val * 17^v.val - 1
        let b := witness v.val t.val
        x∈roots ∨ x≤1 ∨ (1<b ∧ b<x ∧ b∣x) := by decide +kernel
    have hk20 : k ≤ 20 := le_trans hcut (Nat.sub_le _ _)
    have check := cert ⟨j,hj⟩ ⟨k,by omega⟩ hk hcut
    change 2^k*17^j-1∈roots ∨ 2^k*17^j-1≤1 ∨
      (1<witness j k ∧ witness j k<2^k*17^j-1 ∧ witness j k∣2^k*17^j-1) at check
    rw [←hq] at check
    rcases check with done | tiny | ⟨lo,hi,dv⟩
    · exact done
    · have := hprime.two_le; omega
    · rcases (Nat.dvd_prime hprime).mp dv with h | h <;> omega
  have representation (x : ℕ) (hx : x ∈ L) : ∃ k j : ℕ, 1 ≤ k ∧ x + 1 = 2 ^ k * 17 ^ j := by
    obtain ⟨k, j, h⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : x + 1 ≠ 0) (hl x hx)
    refine ⟨k, j, ?_, h⟩
    by_contra! small
    have hk : k = 0 := by omega
    simp only [hk, pow_zero, one_mul] at h
    have hodd := (hp x hx).1.odd_of_ne_two (hp x hx).2
    have ho : Odd (17 ^ j : ℕ) := (by decide : Odd (17 : ℕ)).pow
    rw [← h] at ho
    rw [Nat.odd_iff] at hodd ho
    omega
  choose! K J H using representation
  let S := L.filter (fun x => x ∉ roots)
  have hs (x : ℕ) (hx : x ∈ S) := Finset.mem_filter.mp hx
  have fiber (j : ℕ) (hj : j ∈ Finset.range 6) :
      ∏ x ∈ S.filter (fun x => min (J x) 5 = j), w x ≤ tailPart j := by
    let T := S.filter (fun x => min (J x) 5 = j)
    have ht (x : ℕ) (hx : x ∈ T) := Finset.mem_filter.mp hx
    have major := Finset.prod_le_prod (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).1)
      (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).2)
    apply major.trans
    by_cases low : j < 5
    · let u := 2 ^ cut j * 17 ^ j
      have hu : 3 ≤ u := by dsimp [u]; interval_cases j <;> decide
      have b := fiber_bound hu T (fun x hx => by
        obtain ⟨hS, hj'⟩ := ht x hx
        have hxL := (hs x hS).1
        have hxJ : J x = j := by omega
        obtain ⟨hk, eq⟩ := H x hxL
        rw [hxJ] at eq
        have wide : cut j < K x := by
          by_contra! small
          exact (hs x hS).2 (short_leaf low hk small (hp x hxL).1 eq)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt wide)
        refine ⟨d, by omega, ?_⟩
        rw [eq, hd, pow_add]
        dsimp [u]
        ring)
      simpa [u, tailPart, low] using b
    · have hj4 : j = 5 := by have := Finset.mem_range.mp hj; omega
      have b := zleaf_bound (z := 17) (by decide) 5 (by decide) T (fun x hx => by
        obtain ⟨hS, hj'⟩ := ht x hx
        obtain ⟨hk, eq⟩ := H x (hs x hS).1
        exact ⟨K x, J x, hk, by omega, eq⟩)
      simpa [tailPart, low] using b
  have small : ∏ x ∈ L.filter (fun x => x ∈ roots), w x ≤ ∏ x ∈ roots, w x :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => (hw x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => hr x hx)
  have tail : ∏ x ∈ S, w x ≤ ∏ j ∈ Finset.range 6, tailPart j := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun x => min (J x) 5) (t := Finset.range 6)
      (fun x _ => Finset.mem_range.mpr (by omega))]
    exact Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun x hx =>
      (hw x (hs x (Finset.mem_filter.mp hx).1).1).1) fiber
  have total := mul_le_mul small tail
    (Finset.prod_nonneg fun x hx => (hw x (hs x hx).1).1)
    (Finset.prod_nonneg fun x hx => zero_le_one.trans (hr x hx))
  have htail : (∏ j ∈ Finset.range 6, tailPart j) =
      (51564829552625297932342759692173312 / 51564283393650621499432797196601745) := by
    norm_num [Finset.prod_range_succ, tailPart, cut]
  rw [htail] at total
  simpa only [S, Finset.prod_filter_mul_prod_filter_not] using total

private def core : Finset ℕ := {3, 7, 11, 13, 31, 43, 61, 67, 103, 127, 487, 26161}
private def fixed : Finset ℕ := {3, 7, 11, 13, 31, 61, 103}
private def flex : Finset ℕ := {43, 67, 487, 577, 1087, 1153, 2143, 2311, 4621, 5503, 8191, 9241, 15583, 16381, 18481, 26161, 52321, 78607}
private def smallWitnesses : Finset ℕ := {3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131}
private def blocked : Finset ℕ := {47, 53, 59, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113}
private def receiver : ℕ → ℕ
  | 3 => 11
  | 7 => 13
  | 11 => 43
  | 13 => 103
  | 31 => 61
  | 61 => 487
  | 103 => 26161
  | 127 => 26161
  | _ => 0

private def cutoff : ℕ → ℕ
  | 43 => 249
  | 67 => 63
  | 487 => 63
  | 577 => 4
  | 1087 => 272
  | 1153 => 128
  | 2143 => 68
  | 2311 => 3
  | 4621 => 3
  | 5503 => 68
  | 8191 => 4
  | 9241 => 4
  | 15583 => 65
  | 16381 => 62
  | 18481 => 32
  | 26161 => 4
  | 52321 => 20
  | 78607 => 13
  | _ => 1

private def step (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
private def value : ℕ → ℚ
  | 3 => (255861807267681 / 171875000000000)
  | 7 => (500029624885161 / 402343750000000)
  | 11 => (767585421803043 / 687500000000000)
  | 13 => (3500207374196127 / 3218750000000000)
  | 31 => (250529917777939 / 238281250000000)
  | 43 => (255861807267681 / 250000000000000)
  | 61 => (7766427451116109 / 7625000000000000)
  | 67 => (507706454772817 / 500000000000000)
  | 103 => (6500385123507093 / 6437500000000000)
  | 127 => (128 / 127)
  | 487 => (250529917777939 / 250000000000000)
  | 577 => (1002615495144581 / 1000000000000000)
  | 1087 => (1000926733934609 / 1000000000000000)
  | 1153 => (10008808662593 / 10000000000000)
  | 2143 => (250120091688421 / 250000000000000)
  | 2311 => (250203757256869 / 250000000000000)
  | 4621 => (500191075276863 / 500000000000000)
  | 5503 => (200037412953487 / 200000000000000)
  | 8191 => (250046277157653 / 250000000000000)
  | 9241 => (20003314226327 / 20000000000000)
  | 15583 => (1000066147190607 / 1000000000000000)
  | 16381 => (1000063015720847 / 1000000000000000)
  | 18481 => (1000057491697163 / 1000000000000000)
  | 26161 => (500029624885161 / 500000000000000)
  | 52321 => (1000021024127179 / 1000000000000000)
  | 78607 => (50000733936049 / 50000000000000)
  | _ => 1

private def weight (p : ℕ) : ℚ := if p=271 then 1 else if p ∈ insert 127 (fixed ∪ flex) then value p else B p

private def edgeWitnesses : ℕ → ℕ
  | 43 => 0x7e0036000e0016000d000e002e0009000e0009001e000e00ef0016000e00090076000e00160009000e000901c7000e001e0009000e00360016000e01b7001e000e001601af000e00d70009000e002e0036000e00450016000e001e0197000e00160009000e0009001e000e01870009000e00090016000e00bf002e000e0016005e000e001e0009000e00090167000e002e0016000e00090004000e00160036000e0009014f000e00a60009000e001e0016000e013f0009000e0016001e000e004e0009000e00090096000e01270016000e002e011f000e00160009000e0009000d000e001d001e000e00090016000e00000009000e0016007e000e0015002e000e001e00ef000e00760016000e01c7001e000e001601b7000e01af00d7000e00360009000e01970016000e001e0187000e001600bf000e005e001e000e0167002e000e00040016000e014f00a6000e0016013f000e001e004e000e00960127000e011f0016000e00950009000e0016000d000e007e0009000e00ef0076000e001e0016000e00d70036000e0016001e000e00bf005e000e002e0004000e00a60016000e004e0096000e0016000d000e0015007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e001d001e000e0016000d000e001500090000
  | 67 => 0x7e00f6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e0000007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e0015001e000e0016000d000e001d00090000
  | 487 => 0x7e00f6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e0000007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e0015001e000e0016000d000e001d00090000
  | 577 => 0xe000000090000
  | 1087 => 0x9000e0009010e000e001e0016000e0009020e000e0016001e000e0009000d000e01fe002e000e00090016000e007e0036000e001600f6000e002e0009000e0009001e000e00ee0016000e00090076000e00160009000e000901c6000e001e0009000e00360016000e01b6001e000e001601ae000e00d60009000e002e0036000e019e0016000e001e0196000e00160009000e0009001e000e01860009000e00090016000e00be002e000e0016005e000e001e0009000e00090166000e002e0016000e000900ae000e00160036000e0009014e000e00a60009000e001e0016000e013e0009000e0016001e000e004e0009000e00090096000e01260016000e002e011e000e00160009000e0009000d000e010e001e000e020e0016000e001501fe000e0016007e000e00f6002e000e001e00ee000e00760016000e01c6001e000e001601b6000e01ae00d6000e0036019e000e01960016000e001e0186000e001600be000e005e001e000e0166002e000e00ae0016000e014e00a6000e0016013e000e001e004e000e00960126000e011e0016000e0015010e000e0016000d000e007e00f6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e001d007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e0015001e000e0016000d000e00a500090000
  | 1153 => 0x1fe000e0016007e000e00f6002e000e001e00ee000e00760016000e01c6001e000e001601b6000e01ae00d6000e0036019e000e01960016000e001e0186000e001600be000e005e001e000e0166002e000e00ae0016000e014e00a6000e0016013e000e001e004e000e00960126000e011e0016000e0035010e000e0016000d000e007e00f6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e0015007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e005d001e000e0016000d000e001500090000
  | 2143 => 0x10e000e0016000d000e007e00f6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e0015007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e001d001e000e0016000d000e001500090000
  | 2311 => 0x90000
  | 4621 => 0x90000
  | 5503 => 0x10e000e0016000d000e007e00f6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e0015007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e001d001e000e0016000d000e001500090000
  | 8191 => 0xe000000090000
  | 9241 => 0xe000000090000
  | 15583 => 0xd000e007e00f6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e0015007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e001d001e000e0016000d000e001500090000
  | 16381 => 0xf6000e00ee0076000e001e0016000e00d60036000e0016001e000e00be005e000e002e00ae000e00a60016000e004e0096000e0016000d000e004d007e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e001d001e000e0016000d000e02d500090000
  | 18481 => 0x7e000e0076001e000e00360016000e005e002e000e0016004e000e0009000d000e001e0036000e002e0016000e001d001e000e0016000d000e005d00090000
  | 26161 => 0xe000000090000
  | 52321 => 0x4e000e0009000d000e001e0036000e002e0016000e0165001e000e0016000d000e043500090000
  | 78607 => 0xe002e0016000e0015001e000e0016000d000e001d00090000
  | _ => 0

private def checkedEdge (c k : ℕ) : Prop :=
  let p := c*k-1
  let code := ((edgeWitnesses c) >>> (16*k)) % 65536
  let t := code/4
  if k=0 then True else if code=0 then step c * weight p ≤ weight c
  else if code=4 then c ∣ k
  else if code%4=1 then 1<t ∧ t<p ∧ t∣p
  else if code%4=2 then t∈smallWitnesses ∧ t<c ∧ t∣k
  else t∈blocked ∧ t∣k

private instance (c k : ℕ) : Decidable (checkedEdge c k) := by unfold checkedEdge; infer_instance
private theorem row43 : ∀ k : Fin 249, checkedEdge 43 k.val := by decide +kernel
private theorem row5503 : ∀ k : Fin 68, checkedEdge 5503 k.val := by decide +kernel
private theorem row26161 : ∀ k : Fin 4, checkedEdge 26161 k.val := by decide +kernel
private theorem row52321 : ∀ k : Fin 20, checkedEdge 52321 k.val := by decide +kernel
private theorem row487 : ∀ k : Fin 63, checkedEdge 487 k.val := by decide +kernel
private theorem row15583 : ∀ k : Fin 65, checkedEdge 15583 k.val := by decide +kernel
private theorem row8191 : ∀ k : Fin 4, checkedEdge 8191 k.val := by decide +kernel
private theorem row16381 : ∀ k : Fin 62, checkedEdge 16381 k.val := by decide +kernel
private theorem row67 : ∀ k : Fin 63, checkedEdge 67 k.val := by decide +kernel
private theorem row2143 : ∀ k : Fin 68, checkedEdge 2143 k.val := by decide +kernel
private theorem row1087 : ∀ k : Fin 272, checkedEdge 1087 k.val := by decide +kernel
private theorem row577 : ∀ k : Fin 4, checkedEdge 577 k.val := by decide +kernel
private theorem row1153 : ∀ k : Fin 128, checkedEdge 1153 k.val := by decide +kernel
private theorem row2311 : ∀ k : Fin 3, checkedEdge 2311 k.val := by decide +kernel
private theorem row4621 : ∀ k : Fin 3, checkedEdge 4621 k.val := by decide +kernel
private theorem row9241 : ∀ k : Fin 4, checkedEdge 9241 k.val := by decide +kernel
private theorem row18481 : ∀ k : Fin 32, checkedEdge 18481 k.val := by decide +kernel
private theorem row78607 : ∀ k : Fin 13, checkedEdge 78607 k.val := by decide +kernel

private theorem smallEdges (c : ℕ) (hc : c∈flex) : ∀ k : Fin (cutoff c), checkedEdge c k.val := by
  simp only [flex, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row43
  · exact row67
  · exact row487
  · exact row577
  · exact row1087
  · exact row1153
  · exact row2143
  · exact row2311
  · exact row4621
  · exact row5503
  · exact row8191
  · exact row9241
  · exact row15583
  · exact row16381
  · exact row18481
  · exact row26161
  · exact row52321
  · exact row78607

private theorem tableSmall : ∀ d∈smallWitnesses, d.Prime ∧ d≠2 ∧ d≠17 := by decide +kernel
private theorem blockedTable : ∀ d∈blocked, d.Prime ∧ d≠2 ∧ d≠17 ∧
    (2:ℚ) ≤ ∏ p∈insert d core, step p := by decide +kernel
private theorem base : ∀ c∈insert 127 (fixed ∪ flex), step c ≤ value c ∧ value c ≤ B c := by decide +kernel
private theorem fixedBound : ∀ c∈fixed, step c * weight (receiver c) ≤ weight c := by decide +kernel
private theorem far : ∀ c∈flex, 2 ≤ c * cutoff c - 1 ∧ step c * B (c * cutoff c - 1) ≤ weight c := by decide +kernel
private theorem reservedTable : ∀ c∈insert 127 fixed, c.Prime ∧ c≠2 ∧ c≠17 ∧
    receiver c∈core ∧ c ∣ receiver c+1 := by decide +kernel

private theorem exclusion {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*∏ p∈P,(p+1) = 2^(a+1)*17^e*∏ p∈P,p)
    (ha : 30 ≤ a) (he : 10 ≤ e) (coreIn : core ⊆ P) (no271 : 271 ∉ P) : False := by
  classical
  have h17 : Nat.Prime 17 := by decide
  have hK := prime_dvd_prime_pow (e := e) h17
  obtain ⟨close, _, unique, _, _, square, _, _⟩ := facts hP hK E
  have bounds (p : ℕ) (hp : p∈P) : step p ≤ weight p ∧ weight p ≤ B p := by
    have hn : p≠271 := fun eq => no271 (eq ▸ hp)
    by_cases h : p∈insert 127 (fixed ∪ flex)
    · simpa only [weight, if_neg hn, if_pos h] using base p h
    · simp only [weight, if_neg hn, if_neg h]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have out (d : ℕ) (hd : d∈blocked) (mem : d∈P) : False :=
    lower_kill hP h17 E (Finset.insert_subset mem coreIn) (blockedTable d hd).2.2.2
  have fixedEdge (c : ℕ) (hc : c∈insert 127 fixed) (p : ℕ) (hp : p∈P) (dv : c∣p+1) :
      p=receiver c := by
    obtain ⟨cp,c2,c17,rc,dr⟩ := reservedTable c hc
    exact unique c cp c2 (by simpa using c17) p hp _ (coreIn rc) dv dr
  have edge : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({17}:Finset ℕ) → d∣p+1 → c≤d) →
      weight c ≠ B c → step c * weight p ≤ weight c := by
    intro p hp c hc dv least changed
    by_cases fixedC : c∈fixed
    · rw [fixedEdge c (Finset.mem_insert_of_mem fixedC) p hp dv]
      exact fixedBound c fixedC
    by_cases exceptional : c=127
    · subst c
      have eq := fixedEdge 127 (Finset.mem_insert_self 127 fixed) p hp dv
      change p=26161 at eq
      subst p
      have := least 103 (by decide) (by decide) (by decide) (by decide)
      omega
    have hcFlex : c∈flex := by
      by_contra hn
      exact changed (by simp [weight, fixedC, hn, exceptional, show c≠271 from fun eq => no271 (eq ▸ hc)])
    obtain ⟨k,hk⟩ := dv
    by_cases farK : cutoff c ≤ k
    · have hle := Nat.mul_le_mul_left c farK
      exact far_step (far c hcFlex).1 (by omega) (bounds p hp).2 (far c hcFlex).2
    have cert := smallEdges c hcFlex ⟨k,by omega⟩
    let code := ((edgeWitnesses c) >>> (16*k)) % 65536
    let t := code/4
    have hpk : c*k-1=p := by omega
    have hk0 : k≠0 := by rintro rfl; simp at hk
    have hdv {q : ℕ} (h : q∣k) : q∣p+1 := hk ▸ dvd_mul_of_dvd_right h c
    change (if k=0 then True else if code=0 then step c * weight (c*k-1) ≤ weight c
      else if code=4 then c∣k else if code%4=1 then 1<t ∧ t<c*k-1 ∧ t∣c*k-1
      else if code%4=2 then t∈smallWitnesses ∧ t<c ∧ t∣k else t∈blocked ∧ t∣k) at cert
    rw [if_neg hk0, hpk] at cert
    split at cert
    · exact cert
    split at cert
    · have c17 : c≠17 := by
        have ht : ∀ u∈flex, u≠17 := by decide +kernel
        exact ht c hcFlex
      exact False.elim (square c (hP c hc).1 (hP c hc).2 (by simpa using c17) p hp
        (hk ▸ Nat.mul_dvd_mul_left c cert))
    split at cert
    · obtain ⟨t1,tp,td⟩ := cert
      rcases (Nat.dvd_prime (hP p hp).1).mp td with h | h <;> omega
    split at cert
    · obtain ⟨hm,ht,hd⟩ := cert
      obtain ⟨pr,n2,n17⟩ := tableSmall t hm
      exact False.elim ((Nat.not_le_of_lt ht) (least t pr n2 (by simpa using n17) (hdv hd)))
    · obtain ⟨hm,hd⟩ := cert
      obtain ⟨pr,n2,n17,_⟩ := blockedTable t hm
      exact False.elim (out t hm (close t pr n2 (by simpa using n17) p hp (hdv hd)))
  obtain ⟨L, sub, hl, hmaster⟩ := master_gen hP hK (by positivity) E weight bounds edge
  let roots : Finset ℕ := {3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607, 131071, 524287, 1114111}
  have rootOK : ∀ x∈roots, 1 ≤ weight x := by decide +kernel
  have hleaves := leaf_product (fun p hp => hP p (sub hp))
    (fun p hp c cp c2 hd => Finset.mem_singleton.mp (hl p hp c cp c2 hd))
    (fun p hp => ⟨(show 0 ≤ step p by unfold step; positivity).trans (bounds p (sub hp)).1,
      (bounds p (sub hp)).2⟩) rootOK
  have htotal := hmaster.trans (mul_le_mul_of_nonneg_left hleaves (by positivity))
  exact table_close ha htotal (by positivity) (kk_le (by decide : 1 ≤ 17) (le_rfl : 17 ≤ 17) he)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (rootOK p hp))
    (by norm_num) le_rfl (by decide +kernel)

end Seventeen487
open Seventeen487

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts fiber_bound kernel_balance_one master_gen one_add_le_B prime_dvd_prime_pow
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (far_step kk_le lower_kill table_close)

private def leafWitnesses : ℕ → ℕ
  | 0 => 0x300000003000000030007000300000003001700030007000300000003000000030000000000000000
  | 1 => 0x300df000300b30003000d0003001300030000000300000003000000030002
  | 2 => 0x300070003004f000300470003000700030000000300000002
  | 3 => 0x9d0003000d000300000003002b00030002
  | 4 => 0x300a7000300070002
  | _ => 0


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H2_R1.H2 := by
  refine ⟨29, ?_⟩
  intro n h rep he _ _ hcore h26161 _ d487 d271
  by_contra! large
  have h17 : Nat.Prime 17 := by decide
  have he2 := (h17.pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  obtain ⟨h17n, simple⟩ := simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨h17, h17n, h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  let smallCore : Finset ℕ := {3, 7, 11, 13, 31, 43, 61, 67, 103, 127}
  let pinned := insert 26161 smallCore
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using h17⟩
  have corePrimes : ∀ p ∈ smallCore, p.Prime ∧ p ≠ 2 ∧ p ≠ 17 := by
    intro p hp
    simp only [smallCore, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have smallSub : smallCore ⊆ P := by
    intro p hp
    obtain ⟨prime, h2, hne17⟩ := corePrimes p hp
    exact mem_of_dvd p prime h2 hne17 (hcore p hp)
  have sub : pinned ⊆ P :=
    Finset.insert_subset (mem_of_dvd 26161 (by norm_num) (by decide) (by decide) h26161) smallSub

  have h487 := mem_of_dvd 487 (by norm_num) (by decide) (by decide) d487
  have hc : Seventeen487.core ⊆ P := by
    have incl : Seventeen487.core ⊆ insert 487 pinned := by decide +kernel
    exact incl.trans (Finset.insert_subset h487 sub)
  exact Seventeen487.exclusion hP E (by omega) (by omega) hc (fun h271 => d271 (dvd_of_mem 271 h271))
