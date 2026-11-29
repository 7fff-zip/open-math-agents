import OMAReductions.R_OeisA227923_conjecture_2_R1

-- Reduction OeisA227923.conjecture_2.R1.H2.R1 of step OeisA227923.conjecture_2.R1.H2
-- Credit: @7fff-zip

/-!
# OeisA227923.conjecture_2.R1.H2: range extension to `3000` and mod-5 channel forcing

1. **Finite range extension (`cover_1005_to_3000`)**: extends the unconditional kernel-verified range
   from `n ≤ 1004` up to `n ≤ 3000` using bitmasks of valid `x` and `y` candidates together with a
   bit-packed witness table checked in the Lean kernel.
2. **Exact mod-5 residue forcing (`mod5_residues`, `channel_mod5_eq_one`, `channel_mod5_eq_three`)**:
   for `1 < x` and `1 < y`, primality of `6x - 1` and `12x - 1` forces `x % 5 ∈ {0, 2, 4}`, while
   primality of `6y - 1` and `6y + 1` forces `y % 5 ∈ {0, 2, 3}`. Consequently:
   - when `n ≡ 1 (mod 5)`, any representation `x + y = n` is forced into the unique residue channel
     `(x, y) = (5u + 4, 5v + 2)`, where `1 < x`, `1 < y`, and `x ≠ y` hold automatically (`H1`);
   - when `n ≡ 3 (mod 5)`, any representation `x + y = n` is forced into the unique residue channel
     `(x, y) = (5u + 5, 5v + 3)`, where `1 < x`, `1 < y`, and `x ≠ y` again hold automatically (`H2`).
   The multi-channel residue classes `n % 5 ∈ {0, 2}` and `n % 5 = 4` above `3000` form `H3` and `H4`.
-/

namespace OMA.R_OeisA227923_conjecture_2_R1_H2_R1

lemma beq_false_ne {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  rintro rfl
  rw [Nat.beq_eq.mpr rfl] at h
  cases h

lemma zipIdx_exists {α : Type*} (p : α × ℕ → Bool) :
    ∀ (xs : List α) (i j : ℕ), j < xs.length → (xs.zipIdx i).all p = true →
      ∃ a : α, p (a, i + j) = true
  | [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | x :: xs, i, 0, _, h => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at h
    exact ⟨x, by simpa only [Nat.add_zero] using h.1⟩
  | x :: xs, i, j + 1, hj, h => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at h
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    have hij : i + 1 + j = i + (j + 1) := by omega
    rw [← hij]
    exact zipIdx_exists p xs (i + 1) j hj' h.2

/-- Soundness of odd trial division up to `135` for odd `p` with `3 ≤ p < 137 ^ 2 = 18769`. -/
lemma prime_of_odd_check (p : ℕ)
    (h : (Nat.ble 3 (p) && Nat.blt (p) 18769 && !Nat.beq ((p) % 2) 0 && (List.range 67).all (fun i => Nat.blt (p) ((2 * i + 3) * (2 * i + 3)) || !Nat.beq ((p) % (2 * i + 3)) 0)) = true) :
    p.Prime := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h3, hlt⟩, hodd⟩, hall⟩ := h
  by_contra hp
  have hp1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hp1
  have hge2 : 2 ≤ p.minFac := hmp.two_le
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_odd : p.minFac % 2 = 1 := by
    by_contra heven
    have h2dvd : 2 ∣ p.minFac := ⟨p.minFac / 2, by omega⟩
    exact beq_false_ne hodd (Nat.mod_eq_zero_of_dvd (dvd_trans h2dvd hdvd))
  have hsq : p.minFac * p.minFac ≤ p := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega) hp
  have hm137 : p.minFac < 137 := by
    by_contra hge
    have hle : 137 ≤ p.minFac := by omega
    have hmul : 137 * 137 ≤ p.minFac * p.minFac := Nat.mul_le_mul hle hle
    omega
  rw [List.all_eq_true] at hall
  have hmem := hall ((p.minFac - 3) / 2) (List.mem_range.mpr (by omega))
  have hd : 2 * ((p.minFac - 3) / 2) + 3 = p.minFac := by omega
  rw [hd] at hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at hmem
  rcases hmem with hbad | hmod
  · omega
  · exact beq_false_ne hmod (Nat.mod_eq_zero_of_dvd hdvd)

lemma range_cert :
    ∃ (maskX maskY : ℕ) (chunks : List ℕ),
      chunks.length = 8 ∧
      ((List.range 1050).all (fun x =>
        !Nat.beq ((maskX >>> x) % 2) 1 ||
          (Nat.blt 1 x && ((Nat.ble 3 (6 * x - 1) && Nat.blt (6 * x - 1) 18769 && !Nat.beq ((6 * x - 1) % 2) 0 && (List.range 67).all (fun i => Nat.blt (6 * x - 1) ((2 * i + 3) * (2 * i + 3)) || !Nat.beq ((6 * x - 1) % (2 * i + 3)) 0)) && (Nat.ble 3 (12 * x - 1) && Nat.blt (12 * x - 1) 18769 && !Nat.beq ((12 * x - 1) % 2) 0 && (List.range 67).all (fun i => Nat.blt (12 * x - 1) ((2 * i + 3) * (2 * i + 3)) || !Nat.beq ((12 * x - 1) % (2 * i + 3)) 0)))))) = true ∧
      ((List.range 3055).all (fun y =>
        !Nat.beq ((maskY >>> y) % 2) 1 ||
          (Nat.blt 1 y && ((Nat.ble 3 (6 * y - 1) && Nat.blt (6 * y - 1) 18769 && !Nat.beq ((6 * y - 1) % 2) 0 && (List.range 67).all (fun i => Nat.blt (6 * y - 1) ((2 * i + 3) * (2 * i + 3)) || !Nat.beq ((6 * y - 1) % (2 * i + 3)) 0)) && (Nat.ble 3 (6 * y + 1) && Nat.blt (6 * y + 1) 18769 && !Nat.beq ((6 * y + 1) % 2) 0 && (List.range 67).all (fun i => Nat.blt (6 * y + 1) ((2 * i + 3) * (2 * i + 3)) || !Nat.beq ((6 * y + 1) % (2 * i + 3)) 0)))))) = true ∧
      (chunks.zipIdx 0).all (fun (pack, r) =>
        (List.range 256).all (fun c =>
          let n := 1005 + 256 * r + c
          let x := (pack >>> (16 * c)) % 65536
          let y := n - x
          !Nat.beq x y && Nat.beq (x + y) n &&
          Nat.blt x 1050 && Nat.blt y 3055 &&
          Nat.beq ((maskX >>> x) % 2) 1 && Nat.beq ((maskY >>> y) % 2) 1)) = true := by
  refine ⟨0x20000000000000000000000000000000000000000000000004000000000000000000000000000000000000008000000000000000000080400000000000000000000000801000400806000003000401800008000020031042000800000200000910148508000080300001009600810000809104680800240540100285816048c2b4, 0x1040000500580420a002020400880240008008400040012000000404002002000004090000000400080000204040060004001000000c001802000000001081200000800000000004000000000410a0001004008008000000800a00422020020a50000000000020080000800000001800200020000000040040000008000050008041080084000100802400000200800001000000050202800008084000002000000084084000421000004044210008008001010202000000234002008100000000850800022400000004200800020400040140000100080200200002000000214010800024400040010000001400204148028400090000800100420020040800000001480002000c0000022088000010000000000001040000040080000000008000008010000000000080000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, [
    0x20063000f0009007c0007001d00050004001d0002002f00050004007200020013005500280013000f000e00cd000f000e002f0009000f0007000900050004002800020004000700020005000400130002004a001e000f000e0046005200eb004a000900160007004600050004002f0002000f000e004a002800270028000901210007003100050004004a0002001d001e001d018f0028002700cd0016003100160013002800130031000f000e000f000e002700200009001e000700270005000400050002001d0002000e00d70013001d00280009000f000700130005000400aa0002000e0007000e0005000400090002000700eb0005000400050002019a00020004000f000200d700200009000f00070190000500040005000200550002009f00050004008700020013000f000e00cd000f000e001e00090046000700090005000400780002000400780002003c002000b8000f000e006e002a00a90028000900aa0007007c0005000400870002009f000f000e002800160031007f000900f00007006d00050004001e00020027000f000901040007006300050004006e0002001d00050004000f0002014e001e001600d7000900130007005200050004000e00020013007800980009000f0007005500050004002f0002006e000700720005000400280002004a00280027004600200108001e001d001e001d0031001e,
    0x9000f0007002800050004000f000200460005000400050002001e000202a700050004003c000200130016007c003c000f000e00550013000f000e0009000f0007003c00050004000700020005000401580002000400280002006300200063001e001d010800200052001e001d01490016007c003c0013004a00160031000f000e014e01540072000f0009004a000700270005000401e4000200720005000401580002001d0055000900310007002f0005000400cc00020013006e00280027000f000e00460013012100ac0009000f0007001d00050004003c000200b8000700160005000400130002001d0055000f000e002f0016008700160009002a0007002800050004000f00020046002f000900200007001e0005000400050002003c000200a90016006d006e00130158001e001d000f000e009f002f0063006e00090108000700130005000401490002000e013b0016007c00200009001e0007018f000500040078000200720016000900280007006d00050004000f0002007c00200063001e000900630007009f0005000400720002003100460013006d00550031000f000e018f00280027003c000900630007002700050004004a0002001d00870020009f001e001d001e0016009f002a00130028001601cb000f000e001e0013004a000f0009000f0007003100050004006e0002025700050004000500020027,
    0x160031000f000e001e001d0031000f000900550007002700050004000f0002002700050004000f0002001d0007002000050004001d0002001600050004001300020016003c000f000e006b0016003c000f000900280007003c00050004002f0002006e00050004001e0002002800050004002a000200280016001d00200013001e001d009f000f000e001e001d001300160009001e0007000e00050004000f0002000900160007000f000500040007000200050004006d0002004a000500040063000200130005000400630002000e00280027006d0016000900f00007007200050004000f00020063002a003100280009004a0007001d00050004004a00020027000f000e04050046001300cd0009009f0007000e00050004004a00020009000f0007003100050004024e000200310007000e000500040027000200090028000700270005000400870002001d00200020001e001d001d001e001600af00280013001600160078000f000e00780013000f000e0009000f0007006e00050004000700020005000400040002000200870002000e001e00160087003c00090046000700d700050004003c00020055007c0009000f0007007800050004007f0002006e0007002700050004004600020027002800200190001e001d00280020003c001e001d001e001600d700200013001e00160055000f000e002f00130055000f,
    0xaf0009000e0007001d0005000400090002000700af0005000400aa0002003c00050004000f0002015400520072000f000900280007001d0005000400af000201a800050004001e00020013002800270087000f000e0016007c001e00130009001e0007000f000500040016000200780009006d0007001300050004004a0002000e006e000900630007000900050004017b00020004006e0002017b006b010b00cd00160108001e0013007800520031000f000e00550016004a00520009006e00070027000500040055000200cc0048000900460007001d0005000400af000200cc00460016003c007f001300ac002f0055000f000e003c002a003c002800090028000701a900050004002a00020028001e001d001e001d00d7002a00a900200016001e00160013004600130087000f000e000f000e001e00130009002f0007000f00050004000500020028000201210007000e00050004017b00020009001e000700a90005000400050002007c0002001d00aa0013007c001e001d000f000e00720055001300cd0009006d0007000e00050004006d000200090055000700630005000400af0002006300050004004600020063003c007f00460016007c007f0013003c002f0257000f000e003c002a004a0028000900780007004a00050004006e0002004a001e001d002800200063001e001d0028001600cc00200013001e,
    0x2003c00020072002f00fc006e004a006d002a006b0028002700a9002f00f200cd006300630020007f001e001d007c006b00a900f0007802a700160098001e00130072002f0052000f000e006d0016006b00280009004a00070048000500040063000201a8001e000900cc0007007f00050004007c000200b8004600130149010b0052000f000e0031002f002f003c0009004a0007002a0005000400270002007200f00031006300200020001e001d001d002a00980028002700b80016001600aa001300130020002f000f000e000e0165002a00d7000900090007000700050004000400020002000f000e001d00aa004a0154000901c100070016000500040013000200720087000f000e003c002f0055006b00090052000701900005000400d700020078002f006d004800200046001e001d00280027006e0055006300550016003c00200013001e001d01c2000f000e00780048010400160009002f000701ef00050004000f000200280027004a003c000900870007007c00050004001e000200310048002f0046002f004a0016002a00780013002700280027000f000e003100550020006e0009001d0007001d00050004002700020016006e00160013002a00130028000f000e000f000e013b0028000900200007001e000500040005000201900002000e0016002000550013000900280007000f0005000400280002,
    0xcd006b000f000e006d006e006b008700090063000700f2000500040063000200630055007200cc002a00ac0028002700a9006b00520159004a007c00200052001e001d004a006b004800aa0046004a00160048003c0013006d0046006b000f000e00a90052007200af000900630007006d0005000400310002002f00280027003100aa002a00f0002800270020002a001e001d00270028002000aa001e001d00160020003c0013001d001e0016000f000e0013002a001600280009000e0007001300050004000900020007001e00050004003c000200780005000400050002001e0002002700780031000f000e004a0016002000550009001d0007002700050004007c0002001600af000900130007001d00050004000e00020052005500160009003c0007003c00050004000f000200eb00280027004800090046000700630005000400550002001d0028002700280027003100550016008700200013001e001d001e000f000e002f002a00870016000900160007002800050004000f0002000f000e001d00200009001e000700130005000400050002000e0002001d0028000f0009006b0007000f0005000400200002001e000500040007000200050004001d00020009006e0007001d00050004000f000200130048001300460009000e0007000e00050004000900020007003c00050004000500020055000200040005,
    0xe00ac001300aa00720009000f0007006e00050004006b00020055000700090005000400aa000200040046000200fa001e001d0048002a004600280027003c001600550048001300460020003c000f000e006b003100cd002f0009003c0007004600050004002800020078000f000e002a0031002800200009001e000700550005000400200002001e00160031002f001300af00200063000f000e002800130027006b0009000f0007003100050004001e0002001d0007000e0005000400270002000900af0007001300050004000f0002000e002a00520028000900090007000700050004000400020002001e000f000e0078007200eb0031000900160007003c00050004002a0002000f000e002700eb0063006e000900310007002000050004001d0002002a0028002700270016001600780013001300200020000f000e000e0104004a0055000900090007000700050004000400020002000f000e000e003c00160046000900090007000700050004000400020002003c002f0009003c000700cd00050004002800020078002a00a90028002700460020009f001e001d00280020009f001e001d003c0016010800200013001e00160121000f000e0087003100b8000f000900aa0007018f00050004000f000201a80005000400780002007c0007000900050004007c00020004004600020072001600a900870013006d,
    0x4000900020007002800050004002f0002004600160013001e0013001e000f000e000f000e00280016000900160007001e0005000400050002000f0002000e00160009003c000700090005000400050002000400020002000f000900130007001300050004000e0002000e00050004000900020007003c0005000400050002000f00020027002a00130028000900630007000e00050004001d00020009000f00070342000500040046000200130007003100050004000e0002001d000f000e000900160007005500050004000700020005000400cc0002000e00280009007c0007000900050004014900020004001e00020031000f000e001e001d006d0016000900550007002700050004000f00020063002f0020000f0009001d0007007f00050004007c0002001600050004001300020052001e000f000e001e001d00d7006e00090016000700f000050004002f0002000f000e0063000f000e0028000901c10007000900050004006300020004001e00020031003c002f00d7002000b80016001d00eb0013002700f70031000f000e006d0098001300aa0009001d0007000e0005000400630002000900d7000700130005000400870002000e0098002f00cd001600090078000700af00050004000f00020078002a004a0028000900870007001d00050004006e000200b8001e001601d6001e0013006e00480078000f
  ], rfl, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Every `n` in `[1005, 3000]` satisfies the representation property. -/
lemma cover_1005_to_3000 (n : ℕ) (hlo : 1004 < n) (hhi : n ≤ 3000) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  obtain ⟨maskX, maskY, chunks, hlen, hx_all, hy_all, hchunks⟩ := range_cert
  let idx := n - 1005
  have hr : idx / 256 < chunks.length := by omega
  obtain ⟨pack, hpack⟩ := zipIdx_exists _ chunks 0 (idx / 256) hr hchunks
  rw [Nat.zero_add, List.all_eq_true] at hpack
  have hc : idx % 256 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have hcell := hpack (idx % 256) hc
  dsimp only at hcell
  have hn_eq : 1005 + 256 * (idx / 256) + idx % 256 = n := by omega
  rw [hn_eq] at hcell
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq] at hcell
  obtain ⟨⟨⟨⟨⟨hxy, hsum⟩, hx_lt⟩, hy_lt⟩, hmx⟩, hmy⟩ := hcell
  let x := (pack >>> (16 * (idx % 256))) % 65536
  let y := n - x
  rw [List.all_eq_true] at hx_all hy_all
  have hx_cell := hx_all x (List.mem_range.mpr hx_lt)
  rw [Bool.or_eq_true] at hx_cell
  rcases hx_cell with hbadx | hx_ok
  · rw [Bool.not_eq_true'] at hbadx
    exact absurd hmx (beq_false_ne hbadx)
  have hy_cell := hy_all y (List.mem_range.mpr hy_lt)
  rw [Bool.or_eq_true] at hy_cell
  rcases hy_cell with hbady | hy_ok
  · rw [Bool.not_eq_true'] at hbady
    exact absurd hmy (beq_false_ne hbady)
  rw [Bool.and_eq_true] at hx_ok hy_ok
  obtain ⟨hx1, hp12⟩ := hx_ok
  obtain ⟨hy1, hq12⟩ := hy_ok
  rw [Nat.blt_eq] at hx1 hy1
  rw [Bool.and_eq_true] at hp12 hq12
  exact ⟨x, y, hx1, hy1, beq_false_ne hxy, hsum,
    prime_of_odd_check (6 * x - 1) hp12.1,
    prime_of_odd_check (12 * x - 1) hp12.2,
    prime_of_odd_check (6 * y - 1) hq12.1,
    prime_of_odd_check (6 * y + 1) hq12.2⟩

/-- Primality mod 5 restricts `x % 5 ∈ {0, 2, 4}` and `y % 5 ∈ {0, 2, 3}` for `1 < x, y`. -/
lemma mod5_residues {x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp1 : (6 * x - 1).Prime) (hp2 : (12 * x - 1).Prime)
    (hq1 : (6 * y - 1).Prime) (hq2 : (6 * y + 1).Prime) :
    (x % 5 = 0 ∨ x % 5 = 2 ∨ x % 5 = 4) ∧ (y % 5 = 0 ∨ y % 5 = 2 ∨ y % 5 = 3) := by
  have hx1 : x % 5 ≠ 1 := by
    intro h
    have hdvd : 5 ∣ 6 * x - 1 := ⟨(6 * x - 1) / 5, by omega⟩
    rcases hp1.eq_one_or_self_of_dvd 5 hdvd with h5 | h5 <;> omega
  have hx3 : x % 5 ≠ 3 := by
    intro h
    have hdvd : 5 ∣ 12 * x - 1 := ⟨(12 * x - 1) / 5, by omega⟩
    rcases hp2.eq_one_or_self_of_dvd 5 hdvd with h5 | h5 <;> omega
  have hy1 : y % 5 ≠ 1 := by
    intro h
    have hdvd : 5 ∣ 6 * y - 1 := ⟨(6 * y - 1) / 5, by omega⟩
    rcases hq1.eq_one_or_self_of_dvd 5 hdvd with h5 | h5 <;> omega
  have hy4 : y % 5 ≠ 4 := by
    intro h
    have hdvd : 5 ∣ 6 * y + 1 := ⟨(6 * y + 1) / 5, by omega⟩
    rcases hq2.eq_one_or_self_of_dvd 5 hdvd with h5 | h5 <;> omega
  omega

/-- Exact single-channel characterization for `n = 5 * m + 1`: `x = 5 * u + 4`, `y = 5 * v + 2`. -/
lemma channel_mod5_eq_one (m : ℕ) :
    (∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 5 * m + 1 ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime) ↔
    ∃ u v : ℕ, u + v + 1 = m ∧
      (30 * u + 23).Prime ∧ (60 * u + 47).Prime ∧ (30 * v + 11).Prime ∧ (30 * v + 13).Prime := by
  constructor
  · rintro ⟨x, y, hx, hy, _, hsum, hp1, hp2, hq1, hq2⟩
    have hmod := mod5_residues hx hy hp1 hp2 hq1 hq2
    have hx4 : x % 5 = 4 := by omega
    have hy2 : y % 5 = 2 := by omega
    refine ⟨x / 5, y / 5, by omega, ?_, ?_, ?_, ?_⟩
    · rwa [show 30 * (x / 5) + 23 = 6 * x - 1 by omega]
    · rwa [show 60 * (x / 5) + 47 = 12 * x - 1 by omega]
    · rwa [show 30 * (y / 5) + 11 = 6 * y - 1 by omega]
    · rwa [show 30 * (y / 5) + 13 = 6 * y + 1 by omega]
  · rintro ⟨u, v, huv, hp1, hp2, hq1, hq2⟩
    refine ⟨5 * u + 4, 5 * v + 2, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rwa [show 6 * (5 * u + 4) - 1 = 30 * u + 23 by omega]
    · rwa [show 12 * (5 * u + 4) - 1 = 60 * u + 47 by omega]
    · rwa [show 6 * (5 * v + 2) - 1 = 30 * v + 11 by omega]
    · rwa [show 6 * (5 * v + 2) + 1 = 30 * v + 13 by omega]

/-- Exact single-channel characterization for `n = 5 * m + 3`: `x = 5 * u + 5`, `y = 5 * v + 3`. -/
lemma channel_mod5_eq_three (m : ℕ) :
    (∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 5 * m + 3 ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime) ↔
    ∃ u v : ℕ, u + v + 1 = m ∧
      (30 * u + 29).Prime ∧ (60 * u + 59).Prime ∧ (30 * v + 17).Prime ∧ (30 * v + 19).Prime := by
  constructor
  · rintro ⟨x, y, hx, hy, _, hsum, hp1, hp2, hq1, hq2⟩
    have hmod := mod5_residues hx hy hp1 hp2 hq1 hq2
    have hx0 : x % 5 = 0 := by omega
    have hy3 : y % 5 = 3 := by omega
    refine ⟨x / 5 - 1, y / 5, by omega, ?_, ?_, ?_, ?_⟩
    · rwa [show 30 * (x / 5 - 1) + 29 = 6 * x - 1 by omega]
    · rwa [show 60 * (x / 5 - 1) + 59 = 12 * x - 1 by omega]
    · rwa [show 30 * (y / 5) + 17 = 6 * y - 1 by omega]
    · rwa [show 30 * (y / 5) + 19 = 6 * y + 1 by omega]
  · rintro ⟨u, v, huv, hp1, hp2, hq1, hq2⟩
    refine ⟨5 * u + 5, 5 * v + 3, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rwa [show 6 * (5 * u + 5) - 1 = 30 * u + 29 by omega]
    · rwa [show 12 * (5 * u + 5) - 1 = 60 * u + 59 by omega]
    · rwa [show 6 * (5 * v + 3) - 1 = 30 * v + 17 by omega]
    · rwa [show 6 * (5 * v + 3) + 1 = 30 * v + 19 by omega]

/-- Single-channel residue class `n ≡ 1 (mod 5)` for `3000 < n` (`n = 5 * m + 1`, `600 ≤ m`). -/
def H1 : Prop :=
  ∀ m : ℕ, 600 ≤ m →
    ∃ u v : ℕ, u + v + 1 = m ∧
      (30 * u + 23).Prime ∧ (60 * u + 47).Prime ∧ (30 * v + 11).Prime ∧ (30 * v + 13).Prime

/-- Single-channel residue class `n ≡ 3 (mod 5)` for `3000 < n` (`n = 5 * m + 3`, `600 ≤ m`). -/
def H2 : Prop :=
  ∀ m : ℕ, 600 ≤ m →
    ∃ u v : ℕ, u + v + 1 = m ∧
      (30 * u + 29).Prime ∧ (60 * u + 59).Prime ∧ (30 * v + 17).Prime ∧ (30 * v + 19).Prime

/-- Multi-channel residue classes `n ≡ 0, 2 (mod 5)` for `3000 < n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3000 < n → (n % 5 = 0 ∨ n % 5 = 2) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

/-- Multi-channel residue class `n ≡ 4 (mod 5)` for `3000 < n`. -/
def H4 : Prop :=
  ∀ n : ℕ, 3000 < n → n % 5 = 4 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA227923_conjecture_2_R1.H2 := by
  intro h1 h2 h3 h4 n _ _ h1004
  by_cases hle : n ≤ 3000
  · exact cover_1005_to_3000 n h1004 hle
  · have h3000 : 3000 < n := by omega
    rcases (show n % 5 = 1 ∨ n % 5 = 3 ∨ (n % 5 = 0 ∨ n % 5 = 2) ∨ n % 5 = 4 by omega) with
      hm1 | hm3 | hm02 | hm4
    · have hn : n = 5 * (n / 5) + 1 := by omega
      rw [hn]
      exact (channel_mod5_eq_one (n / 5)).mpr (h1 (n / 5) (by omega))
    · have hn : n = 5 * (n / 5) + 3 := by omega
      rw [hn]
      exact (channel_mod5_eq_three (n / 5)).mpr (h2 (n / 5) (by omega))
    · exact h3 n h3000 hm02
    · exact h4 n h3000 hm4

end OMA.R_OeisA227923_conjecture_2_R1_H2_R1
