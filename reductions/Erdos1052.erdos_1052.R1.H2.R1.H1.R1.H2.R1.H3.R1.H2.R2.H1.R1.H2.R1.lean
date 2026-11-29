import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1

/-!
# Exterior suppliers and exponent restrictions in the deep odd branch

Credit: @manolosake. The fifteen compulsory primes were established in
PR 58465. The order argument specializes @futurum-dev's PR 50885.
@jeongminl's desk note 309207 identified the remaining exponent question.
-/

namespace OddDeepSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem square_seed_residue {p j : ℕ} {v w : ZMod p}
    (previous : (5:ZMod p)^(2^j)=v) (square : v^2=w) :
    (5:ZMod p)^(2^(j+1))=w := by
  rw [pow_succ,pow_mul,previous,square]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_9 : 19457 ∣ 1+5^(2^9) := by
  have h0 : (5:ZMod 19457)^(2^0)=5 := by simp
  have h1 : (5:ZMod 19457)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 19457)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 19457)^(2^3)=1485 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 19457)^(2^4)=6584 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 19457)^(2^5)=18317 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 19457)^(2^6)=15438 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 19457)^(2^7)=3051 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 19457)^(2^8)=8155 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 19457)^(2^9)=19456 :=
    square_seed_residue h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^9)) 19457).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 19457)+5^(2^9)=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_11 : 1503233 ∣ 1+5^(2^11) := by
  have h0 : (5:ZMod 1503233)^(2^0)=5 := by simp
  have h1 : (5:ZMod 1503233)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 1503233)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 1503233)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 1503233)^(2^4)=721727 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 1503233)^(2^5)=86000 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 1503233)^(2^6)=93640 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 1503233)^(2^7)=91511 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 1503233)^(2^8)=1255311 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 1503233)^(2^9)=1127180 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 1503233)^(2^10)=717567 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 1503233)^(2^11)=1503232 :=
    square_seed_residue h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^11)) 1503233).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1503233)+5^(2^11)=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_13 : 163841 ∣ 1+5^(2^13) := by
  have h0 : (5:ZMod 163841)^(2^0)=5 := by simp
  have h1 : (5:ZMod 163841)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 163841)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 163841)^(2^3)=62943 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 163841)^(2^4)=145869 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 163841)^(2^5)=62173 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 163841)^(2^6)=145057 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 163841)^(2^7)=88983 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 163841)^(2^8)=30282 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 163841)^(2^9)=145288 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 163841)^(2^10)=147709 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 163841)^(2^11)=61916 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 163841)^(2^12)=39338 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 163841)^(2^13)=163840 :=
    square_seed_residue h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^13)) 163841).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 163841)+5^(2^13)=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_15 : 65537 ∣ 1+5^(2^15) := by
  have h0 : (5:ZMod 65537)^(2^0)=5 := by simp
  have h1 : (5:ZMod 65537)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 65537)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 65537)^(2^3)=62940 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 65537)^(2^4)=59635 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 65537)^(2^5)=33457 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 65537)^(2^6)=64426 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 65537)^(2^7)=54655 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 65537)^(2^8)=58102 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 65537)^(2^9)=31534 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 65537)^(2^10)=255 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 65537)^(2^11)=65025 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 65537)^(2^12)=65533 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 65537)^(2^13)=16 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 65537)^(2^14)=256 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 65537)^(2^15)=65536 :=
    square_seed_residue h14 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^15)) 65537).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 65537)+5^(2^15)=0
  rw [h15]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_16 : 39714817 ∣ 1+5^(2^16) := by
  have h0 : (5:ZMod 39714817)^(2^0)=5 := by simp
  have h1 : (5:ZMod 39714817)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 39714817)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 39714817)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 39714817)^(2^4)=3563711 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 39714817)^(2^5)=31911261 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 39714817)^(2^6)=2757513 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 39714817)^(2^7)=39367532 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 39714817)^(2^8)=32686813 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 39714817)^(2^9)=38613737 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 39714817)^(2^10)=2947841 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 39714817)^(2^11)=5742413 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 39714817)^(2^12)=15077835 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 39714817)^(2^13)=32456262 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 39714817)^(2^14)=31015034 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 39714817)^(2^15)=29467875 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 39714817)^(2^16)=39714816 :=
    square_seed_residue h15 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^16)) 39714817).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 39714817)+5^(2^16)=0
  rw [h16]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_17 : 786433 ∣ 1+5^(2^17) := by
  have h0 : (5:ZMod 786433)^(2^0)=5 := by simp
  have h1 : (5:ZMod 786433)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 786433)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 786433)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 786433)^(2^4)=227800 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 786433)^(2^5)=58495 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 786433)^(2^6)=681475 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 786433)^(2^7)=614733 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 786433)^(2^8)=662562 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 786433)^(2^9)=716811 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 786433)^(2^10)=436305 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 786433)^(2^11)=440344 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 786433)^(2^12)=704289 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 786433)^(2^13)=41596 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 786433)^(2^14)=74616 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 786433)^(2^15)=388249 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 786433)^(2^16)=100025 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 786433)^(2^17)=786432 :=
    square_seed_residue h16 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^17)) 786433).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 786433)+5^(2^17)=0
  rw [h17]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_18 : 14155777 ∣ 1+5^(2^18) := by
  have h0 : (5:ZMod 14155777)^(2^0)=5 := by simp
  have h1 : (5:ZMod 14155777)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 14155777)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 14155777)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 14155777)^(2^4)=2770342 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 14155777)^(2^5)=13803982 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 14155777)^(2^6)=9919491 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 14155777)^(2^7)=5380053 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 14155777)^(2^8)=1885167 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 14155777)^(2^9)=4334708 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 14155777)^(2^10)=8688537 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 14155777)^(2^11)=11514365 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 14155777)^(2^12)=453315 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 14155777)^(2^13)=9230293 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 14155777)^(2^14)=9675001 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 14155777)^(2^15)=2706421 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 14155777)^(2^16)=6001469 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 14155777)^(2^17)=10897809 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 14155777)^(2^18)=14155776 :=
    square_seed_residue h17 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^18)) 14155777).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 14155777)+5^(2^18)=0
  rw [h18]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_19 : 7340033 ∣ 1+5^(2^19) := by
  have h0 : (5:ZMod 7340033)^(2^0)=5 := by simp
  have h1 : (5:ZMod 7340033)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 7340033)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 7340033)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 7340033)^(2^4)=3284621 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 7340033)^(2^5)=2288657 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 7340033)^(2^6)=554387 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 7340033)^(2^7)=3083993 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 7340033)^(2^8)=3583573 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 7340033)^(2^9)=5830123 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 7340033)^(2^10)=6618267 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 7340033)^(2^11)=1996647 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 7340033)^(2^12)=7119319 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 7340033)^(2^13)=6210808 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 7340033)^(2^14)=1867700 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 7340033)^(2^15)=3986981 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 7340033)^(2^16)=1627581 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 7340033)^(2^17)=2001861 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 7340033)^(2^18)=2306278 :=
    square_seed_residue h17 (by decide +kernel)
  have h19 : (5:ZMod 7340033)^(2^19)=7340032 :=
    square_seed_residue h18 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^19)) 7340033).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 7340033)+5^(2^19)=0
  rw [h19]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_23 : 167772161 ∣ 1+5^(2^23) := by
  have h0 : (5:ZMod 167772161)^(2^0)=5 := by simp
  have h1 : (5:ZMod 167772161)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 167772161)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 167772161)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 167772161)^(2^4)=82996276 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 167772161)^(2^5)=161049582 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 167772161)^(2^6)=113630510 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 167772161)^(2^7)=156114903 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 167772161)^(2^8)=72428267 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 167772161)^(2^9)=67819564 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 167772161)^(2^10)=5764420 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 167772161)^(2^11)=87045223 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 167772161)^(2^12)=44623020 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 167772161)^(2^13)=122534401 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 167772161)^(2^14)=141156419 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 167772161)^(2^15)=72819545 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 167772161)^(2^16)=24981033 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 167772161)^(2^17)=136577210 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 167772161)^(2^18)=128975965 :=
    square_seed_residue h17 (by decide +kernel)
  have h19 : (5:ZMod 167772161)^(2^19)=34217134 :=
    square_seed_residue h18 (by decide +kernel)
  have h20 : (5:ZMod 167772161)^(2^20)=140773932 :=
    square_seed_residue h19 (by decide +kernel)
  have h21 : (5:ZMod 167772161)^(2^21)=96278553 :=
    square_seed_residue h20 (by decide +kernel)
  have h22 : (5:ZMod 167772161)^(2^22)=65249968 :=
    square_seed_residue h21 (by decide +kernel)
  have h23 : (5:ZMod 167772161)^(2^23)=167772160 :=
    square_seed_residue h22 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^23)) 167772161).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 167772161)+5^(2^23)=0
  rw [h23]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_witness_24 : 2483027969 ∣ 1+5^(2^24) := by
  have h0 : (5:ZMod 2483027969)^(2^0)=5 := by simp
  have h1 : (5:ZMod 2483027969)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 2483027969)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 2483027969)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 2483027969)^(2^4)=1123184516 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 2483027969)^(2^5)=735789337 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 2483027969)^(2^6)=508871394 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 2483027969)^(2^7)=309592166 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 2483027969)^(2^8)=1243817874 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 2483027969)^(2^9)=1055301465 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 2483027969)^(2^10)=1080031083 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 2483027969)^(2^11)=1888055276 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 2483027969)^(2^12)=435438537 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 2483027969)^(2^13)=2257430097 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 2483027969)^(2^14)=1525880563 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 2483027969)^(2^15)=595371400 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 2483027969)^(2^16)=440815535 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 2483027969)^(2^17)=1071077352 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 2483027969)^(2^18)=1314236313 :=
    square_seed_residue h17 (by decide +kernel)
  have h19 : (5:ZMod 2483027969)^(2^19)=2212286983 :=
    square_seed_residue h18 (by decide +kernel)
  have h20 : (5:ZMod 2483027969)^(2^20)=2430297338 :=
    square_seed_residue h19 (by decide +kernel)
  have h21 : (5:ZMod 2483027969)^(2^21)=2378720240 :=
    square_seed_residue h20 (by decide +kernel)
  have h22 : (5:ZMod 2483027969)^(2^22)=170908869 :=
    square_seed_residue h21 (by decide +kernel)
  have h23 : (5:ZMod 2483027969)^(2^23)=2047192899 :=
    square_seed_residue h22 (by decide +kernel)
  have h24 : (5:ZMod 2483027969)^(2^24)=2483027968 :=
    square_seed_residue h23 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^24)) 2483027969).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2483027969)+5^(2^24)=0
  rw [h24]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_deep_excluded_valuations {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2)
    (h13 : 13∈P) (h103 : 103∈P) :
    ∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j) ≠ 2^j := by
  obtain ⟨close,_,unique,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have source {r j : ℕ} (witness : r∣1+5^(2^j)) (exp : e%(2*2^j)=2^j) : r∣1+5^e :=
    witness.trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2^j) exp)
  have badMod {r : ℕ} (odd : ¬2∣r) (five : ¬5∣r) (mod3 : r%3=2) (seed : r∣1+5^e) : False := by
    obtain ⟨c,cp,cd,c3⟩ := exists_prime_mod3 r mod3
    have c2 : c≠2 := fun h => odd (h ▸ cd)
    have c5 : c∉({5}:Finset ℕ) := fun h => five (Finset.mem_singleton.mp h ▸ cd)
    exact no2mod3 c (fromFive c cp c2 c5 (cd.trans seed)) c3
  have occupied {r c t : ℕ} (rp : r.Prime) (r2 : r≠2) (r5 : r∉({5}:Finset ℕ))
      (cp : c.Prime) (c2 : c≠2) (c5 : c∉({5}:Finset ℕ))
      (ht : t∈P) (old : c∣t+1) (new : c∣r+1) (diff : r≠t) (seed : r∣1+5^e) : False :=
    diff (unique c cp c2 c5 r (fromFive r rp r2 r5 seed) t ht new old)
  intro j member exp
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_9 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_11 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_13 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_15 exp)
  · exact occupied (r:=39714817) (c:=13) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h103 (by decide) (by decide) (by decide)
      (source five_witness_16 exp)
  · have mem := fromFive 786433 (by norm_num) (by decide) (by decide) (source five_witness_17 exp)
    exact no2mod3 11 (close 11 (by decide) (by decide) (by decide) 786433 mem (by decide)) (by decide)
  · exact occupied (r:=14155777) (c:=7) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h13 (by decide) (by decide) (by decide)
      (source five_witness_18 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_19 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_23 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_24 exp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ D, (p+1)) < 2*(∏ p ∈ D, p) := by
  let T := P \ D
  have hs : (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) = ∏ p ∈ P, (p+1) := Finset.prod_sdiff sub
  have hp : (∏ p ∈ T, p)*(∏ p ∈ D, p) = ∏ p ∈ P, p := Finset.prod_sdiff sub
  have hle : (∏ p ∈ T, p) ≤ ∏ p ∈ T, (p+1) := Finset.prod_le_prod' fun p _ => by omega
  have hpos : 0 < (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  by_contra! bad
  have upper : 2*(∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) := by
    calc
      _ = (∏ p ∈ T, p)*(2*(∏ p ∈ D, p)) := by rw [←hp]; ring
      _ ≤ (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := Nat.mul_le_mul hle bad
      _ = _ := hs
  have strict : 2^a*5^e < (2^a+1)*(1+5^e) := by
    calc
      2^a*5^e < (2^a+1)*5^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(1+5^e) := Nat.mul_le_mul_left _ (by omega)
  have contra : 2^(a+1)*5^e*(∏ p ∈ P, p) < (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    calc
      _ = (2^a*5^e)*(2*(∏ p ∈ P, p)) := by rw [pow_succ]; ring
      _ ≤ (2^a*5^e)*(∏ p ∈ P, (p+1)) := Nat.mul_le_mul_left _ upper
      _ < _ := Nat.mul_lt_mul_of_pos_right strict (hs ▸ hpos)
  exact (Nat.lt_irrefl _) (balance ▸ contra)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_core_small_primes {a e : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P) :
    ∀ p ≤ 85, p ∈ P ↔ p ∈ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) := by
  intro p small
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  change p ∈ P ↔ p ∈ D
  refine ⟨fun hp => ?_,fun h => core h⟩
  by_contra absent
  have grew : insert p D ⊆ P := Finset.insert_subset hp core
  have bound := simple_product_lt grew balance
  rw [Finset.prod_insert absent,Finset.prod_insert absent,
    show (∏ q ∈ D, (q+1)) = 264110109208461967360000000 by decide +kernel,
    show (∏ q ∈ D, q) = 133597401152914293061087803 by decide +kernel] at bound
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_odd_shift_exclusions {a e r k q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (size : 313 < r) (eq : r+1=q*k) :
    ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), ¬c∣k := by
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have candidates : ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), c.Prime ∧ c≠2 ∧ c≠5 ∧
      ((∃ t∈D, t ≤ 313 ∧ c∣t+1) ∨ (c ≤ 85 ∧ c∉D) ∨ c%3=2) := by decide +kernel
  intro c hc div
  obtain ⟨cp,c2,c5,obs⟩ := candidates c hc
  have p5 : c∉({5}:Finset ℕ) := fun h => c5 (Finset.mem_singleton.mp h)
  have supplies : c∣r+1 := eq ▸ dvd_mul_of_dvd_right div q
  rcases obs with ⟨t,ht,small,old⟩|⟨small,absent⟩|bad
  · have same := unique c cp c2 p5 r hr t (core ht) supplies old
    omega
  · exact absent ((five_odd_core_small_primes balance core c small).mp (close c cp c2 p5 r hr supplies))
  · exact no2mod3 c (close c cp c2 p5 r hr supplies) bad

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem certified_cofactor {p k cutoff first : ℕ} {D C : Finset ℕ}
    (kp : (p*k-1).Prime) (rem : k%6=2) (excluded : ∀ d∈D, ¬d∣k)
    (certificate : ∀ i : Fin cutoff, i.val%6=2 → (∀ d∈D, ¬d∣i.val) →
      i.val=first ∨ ∃ d∈C, 1<d ∧ d<p*i.val-1 ∧ d∣p*i.val-1) :
    k=first ∨ cutoff≤k := by
  by_cases small : k<cutoff
  · rcases certificate ⟨k,small⟩ rem excluded with hit|⟨d,_,lo,hi,div⟩
    · exact Or.inl hit
    · change d < p*k-1 at hi
      change d ∣ p*k-1 at div
      rcases (Nat.dvd_prime kp).mp div with one | all <;> omega
  · exact Or.inr (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem table_499 {k : ℕ} (kp : (499*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=2 ∨ 206≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,7,11,13,17,23,61}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem table_313 {k : ℕ} (kp : (313*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=8 ∨ 50≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,11}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem table_997 {k : ℕ} (kp : (997*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=2 ∨ 122≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,47,61,79,127}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem table_2503 {k : ℕ} (kp : (2503*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=0 ∨ 8≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5}) kp m out
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_deep_two_gaps {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (shift : r+1=q*k) (m : k%6=2) :
    (q=499 → r=997 ∨ 102793≤r) ∧ (q=313 → r=2503 ∨ 15649≤r) := by
  have rp : (q*k-1).Prime := (show r=q*k-1 by omega) ▸ (prime r hr).1
  have lower := Nat.mul_le_mul_left q (show 2≤k by omega)
  constructor
  · intro h
    subst q
    have exc := five_odd_shift_exclusions prime balance no2mod3 core hr (by omega) shift
    rcases table_499 rp m exc with eq|large <;> omega
  · intro h
    subst q
    have exc := five_odd_shift_exclusions prime balance no2mod3 core hr (by omega) shift
    rcases table_313 rp m exc with eq|large <;> omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem five_power_order_divisor {q b a v : ℕ} (prime : q.Prime) (odd : q≠2)
    (factor : q ∣ b^a+1) (div : 2^v ∣ a) : 2^(v+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have neg_one_ne : (-1:ZMod q) ≠ 1 := by
    intro eq
    have zero : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have zero := (ZMod.natCast_eq_zero_iff (b^a+1) q).mpr factor
  push_cast at zero
  obtain ⟨m,hm⟩ := div
  have hx : ((b:ZMod q)^m)^(2^v) = -1 := by
    rw [← pow_mul,mul_comm,←hm]
    linear_combination zero
  have hx0 : (b:ZMod q)^m ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by norm_num))] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have h1 : ¬ ((b:ZMod q)^m)^(2^v)=1 := by rw [hx]; exact neg_one_ne
  have h2 : ((b:ZMod q)^m)^(2^(v+1))=1 := by rw [pow_succ,pow_mul,hx]; norm_num
  rw [← orderOf_eq_prime_pow h1 h2]
  exact ZMod.orderOf_dvd_card_sub_one hx0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem odd_deep_neither_seed {a e p : ℕ} (odd : Odd a) (deep : 2^9∣e)
    (fixed : p=997 ∨ p=2503) : ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  have tail : p.Prime ∧ p≠2 ∧ ¬2^10∣p-1 := by
    rcases fixed with rfl|rfl <;> decide +kernel
  obtain ⟨pp,p2,small⟩ := tail
  refine ⟨?_,fun h => small (five_power_order_divisor pp p2
    (by simpa only [Nat.add_comm 1 (5^e)] using h : p∣5^e+1) deep)⟩
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  rcases fixed with rfl|rfl
  · have eq : ((2:ZMod 997)^a)^166 = ((2:ZMod 997)^166)^a := by
      rw [←pow_mul,←pow_mul,mul_comm]
    rw [neg,(show Even (166:ℕ) by decide).neg_one_pow,
      (show (2:ZMod 997)^166=-1 by decide +kernel),odd.neg_one_pow] at eq
    exact (by decide : (1:ZMod 997)≠ -1) eq
  · have eq : ((2:ZMod 2503)^a)^1251 = ((2:ZMod 2503)^1251)^a := by
      rw [←pow_mul,←pow_mul,mul_comm]
    rw [neg,(show Odd (1251:ℕ) by decide).neg_one_pow,
      (show (2:ZMod 2503)^1251=1 by decide +kernel),one_pow] at eq
    exact (by decide : (-1:ZMod 2503)≠ 1) eq

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_deep_next_for_small_supplier {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (deep : 2^9∣e) (hp : p∈P) (fixed : p=997 ∨ p=2503) :
    ∃ r ∈ P, ∃ k : ℕ, r+1=p*k ∧ k%6=2 ∧
      (p=997 → r=1993 ∨ 121633≤r) ∧ (p=2503 → 20023≤r) := by
  obtain ⟨noTwo,noFive⟩ := odd_deep_neither_seed odd deep fixed
  have pp := (prime p hp).1
  have rhs : p ∣ 2^(a+1)*5^e*(∏ s ∈ P, s) :=
    (Finset.dvd_prod_of_mem (fun s => s) hp).mul_left _
  rw [←balance] at rhs
  rcases pp.dvd_mul.mp rhs with d|d
  · rcases pp.dvd_mul.mp d with bin|five
    · exact (noTwo bin).elim
    · exact (noFive five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp d
  have pmin : 313<p := by rcases fixed with h|h <;> omega
  have lo := Nat.le_of_dvd (by omega : 0<r+1) rd
  obtain ⟨k,eq⟩ := rd
  have rc := (prime r hr).1
  have r3 : r%3≠0 := fun h => by
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rc).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have mod3 : r%3=1 := by have := no2mod3 r hr; omega
  have oddR := Nat.odd_iff.mp (rc.odd_of_ne_two (prime r hr).2)
  have residues : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have r6 := residues ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans oddR)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans mod3)
  change r%6=1 at r6
  have p6 : p%6=1 := by rcases fixed with rfl|rfl <;> decide
  have collect : (p%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (eq ▸ rfl)
  rw [p6] at collect
  have km : k%6=2 := by omega
  have large : 313<r := by rcases fixed with h|h <;> omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr large eq
  have rprime : (p*k-1).Prime := (show r=p*k-1 by omega) ▸ rc
  refine ⟨r,hr,k,eq,km,?_,?_⟩
  · intro h
    subst p
    rcases table_997 rprime km exc with first|more <;> omega
  · intro h
    subst p
    rcases table_2503 rprime km exc with first|more <;> omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem odd_binary_blocked_by_period {p a m : ℕ} (period : (2:ZMod p)^m=1)
    (odd : Odd m) (different : (-1:ZMod p)≠1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,odd.neg_one_pow,period,one_pow] at eq
  exact different eq

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem odd_binary_blocked_by_negative_even_power {p a m : ℕ} (period : (2:ZMod p)^m= -1)
    (even : Even m) (odd : Odd a) (different : (1:ZMod p)≠ -1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,even.neg_one_pow,period,odd.neg_one_pow] at eq
  exact different eq

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_deep_required_exterior {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (deep : 2^9∣e) :
    ∀ c ∈ ({61,73,103,127,199}:Finset ℕ), ∃ r ∈ P, r ∉ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ∧
      c∣r+1 ∧ (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r) := by
  let E : Finset ℕ := {61,73,103,127,199}
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  have data : ∀ c∈E, c∈D ∧ c.Prime ∧ c≠2 ∧ 61 ≤ c ∧ c ≤ 199 ∧ c%6=1 := by decide +kernel
  have outside : ∀ r∈D, ∀ c∈E, ¬c∣r+1 := by decide +kernel
  have noBinary : ∀ c∈E, ¬c∣2^a+1 := by
    intro c mem
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact odd_binary_blocked_by_negative_even_power (m:=30) (by decide +kernel) (by decide) odd (by decide)
    · exact odd_binary_blocked_by_period (m:=9) (by decide +kernel) (by decide) (by decide)
    · exact odd_binary_blocked_by_period (m:=51) (by decide +kernel) (by decide) (by decide)
    · exact odd_binary_blocked_by_period (m:=7) (by decide +kernel) (by decide) (by decide)
    · exact odd_binary_blocked_by_period (m:=99) (by decide +kernel) (by decide) (by decide)
  intro c mem
  obtain ⟨cD,cp,c2,lo,hi,c6⟩ := data c mem
  have noFive : ¬c∣1+5^e := fun div => by
    have order : 1024∣c-1 := five_power_order_divisor cp c2
      (by simpa only [Nat.add_comm 1 (5^e)] using div : c∣5^e+1) deep
    have low := Nat.le_of_dvd (by omega : 0<c-1) order
    omega
  have rhs : c ∣ 2^(a+1)*5^e*(∏ s ∈ P, s) :=
    (Finset.dvd_prod_of_mem (fun s => s) (core cD)).mul_left _
  rw [←balance] at rhs
  rcases cp.dvd_mul.mp rhs with d|d
  · rcases cp.dvd_mul.mp d with bin|five
    · exact (noBinary c mem bin).elim
    · exact (noFive five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff cp.prime _).mp d
  have external : r∉D := fun h => outside r h c mem rd
  have rp := (prime r hr).1
  have cr := Nat.le_of_dvd (by omega : 0<r+1) rd
  obtain ⟨k,eq⟩ := rd
  have mod3 : r%3=1 := by
    have neq : r%3≠0 := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have := no2mod3 r hr
    omega
  have oddR := Nat.odd_iff.mp (rp.odd_of_ne_two (prime r hr).2)
  have residues : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have r6 := residues ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans oddR)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans mod3)
  change r%6=1 at r6
  have collect : (c%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (eq ▸ rfl)
  rw [c6] at collect
  have km : k%6=2 := by omega
  have rp' : (c*k-1).Prime := (show r=c*k-1 by omega) ▸ rp
  have smallValid : ∀ c∈E, (c*2-1).Prime → 313<c*2-1 := by decide +kernel
  have largeR : 313 < r := by
    by_cases h : k=2
    · subst k
      have big := smallValid c mem rp'
      omega
    · have big := Nat.mul_le_mul lo (show 8≤k by omega)
      omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr largeR eq
  have check : ∀ c∈E, ∀ i : Fin 20, i.val%6=2 →
      (∀ d∈({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣i.val) → (c*i.val-1).Prime →
      (c=61 → 8 ≤ i.val) ∧ (c=73 → 20 ≤ i.val) ∧ (c=103 → 8 ≤ i.val) ∧
      (c=127 → 20 ≤ i.val) ∧ (c=199 → 2 ≤ i.val) := by decide +kernel
  refine ⟨r,hr,external,⟨k,eq⟩,?_,?_,?_,?_,?_⟩
  all_goals
    intro h
    by_cases small : k < 20
    · obtain ⟨b61,b73,b103,b127,b199⟩ := check c mem ⟨k,small⟩ km exc rp'
      first
      | have lb : 8≤k := b61 h; subst c; omega
      | have lb : 20≤k := b73 h; subst c; omega
      | have lb : 8≤k := b103 h; subst c; omega
      | have lb : 20≤k := b127 h; subst c; omega
      | have lb : 2≤k := b199 h; subst c; omega
    · subst c
      omega

end OddDeepSources

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1

-- The small supplier of 499 must itself have a simple supplier.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 512∣e →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j)≠2^j) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    (∃ p∈P, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ (p=2503 ∨ 15649≤p) ∧
      (p=2503 → ∃ r∈P, ∃ j : ℕ, r+1=2503*j ∧ j%6=2 ∧ 20023≤r)) →
    997∈P → (∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ (r=1993 ∨ 121633≤r)) → a≤A

-- The simple supplier of 499 is at least 102793.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 512∣e →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j)≠2^j) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    (∃ p∈P, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ (p=2503 ∨ 15649≤p) ∧
      (p=2503 → ∃ r∈P, ∃ j : ℕ, r+1=2503*j ∧ j%6=2 ∧ 20023≤r)) →
    (∃ p∈P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ 102793≤p) → a≤A

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn repeated _emin _even _esieve adiv a14 _asieve _three odd no2mod3 core h499 deep h313
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  have simpleMem (p : ℕ) (p2 : p≠2) (p5 : p≠5) (hp : p∈n.primeFactors) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,hp⟩,fun h => p5 (Finset.mem_singleton.mp h)⟩
  have mandatory : D ⊆ P := by
    have data : ∀ c∈D, c≠2 ∧ c≠5 := by decide +kernel
    intro x hx
    exact simpleMem x (data x hx).1 (data x hx).2 (core hx)
  have boundSmall := OddDeepSources.five_odd_core_small_primes balance mandatory
  have exponents := OddDeepSources.five_odd_deep_excluded_valuations prime balance no2mod3
    (mandatory (by decide : 13∈D)) (mandatory (by decide : 103∈D))
  have exterior := OddDeepSources.five_odd_deep_required_exterior prime balance no2mod3 mandatory odd deep
  obtain ⟨p3,hp3,k3,eq3,k3mod,big3⟩ := h313
  have p3P := simpleMem p3 (by omega) (by omega) hp3
  have gap3 := (OddDeepSources.five_odd_deep_two_gaps prime balance no2mod3 mandatory p3P eq3 k3mod).2 rfl
  have path3 : p3=2503 →
      ∃ r∈P, ∃ j : ℕ, r+1=2503*j ∧ j%6=2 ∧ 20023≤r := by
    intro h
    subst p3
    obtain ⟨r,hr,j,eq,jm,_,low⟩ := OddDeepSources.five_odd_deep_next_for_small_supplier
      prime balance no2mod3 mandatory odd deep p3P (Or.inr rfl)
    exact ⟨r,hr,j,eq,jm,low rfl⟩
  obtain ⟨p4,hp4,k4,eq4,k4mod,big4⟩ := h499
  have p4lo : 996<p4 := by omega
  have p4P := simpleMem p4 (by omega) (by omega) hp4
  rcases (OddDeepSources.five_odd_deep_two_gaps prime balance no2mod3 mandatory p4P eq4 k4mod).1 rfl
    with exact997 | large499
  · subst p4
    obtain ⟨r,hr,j,eq,jm,low,_⟩ := OddDeepSources.five_odd_deep_next_for_small_supplier
      prime balance no2mod3 mandatory odd deep p4P (Or.inl rfl)
    exact (hA n hn repeated odd (adiv odd) a14 deep no2mod3 mandatory boundSmall exponents exterior
      ⟨p3,p3P,k3,eq3,k3mod,gap3,path3⟩ p4P ⟨r,hr,j,eq,jm,low rfl⟩).trans (le_max_left A B)
  · exact (hB n hn repeated odd (adiv odd) a14 deep no2mod3 mandatory boundSmall exponents exterior
      ⟨p3,p3P,k3,eq3,k3mod,gap3,path3⟩ ⟨p4,p4P,k4,eq4,k4mod,large499⟩).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1
