import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1

/-!
# Exterior suppliers and exponent restrictions in the four-modulo-eight branch

Credit: @manolosake. PR 58465 established the fifteen compulsory primes.
The power-order argument specializes @futurum-dev's PR 50885. The
four-modulo-eight analysis uses @defvs's observations in note 300353.
-/

namespace OddFourSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem square_append_digit {p n bit : ℕ} {x y : ZMod p}
    (old : (5:ZMod p)^n=x) (next : x^2*(5:ZMod p)^bit=y) :
    (5:ZMod p)^(2*n+bit)=y := by
  rw [pow_add,mul_comm 2 n,pow_mul,old,next]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_73 : 38907833 ∣ 1+5^(4*73) := by
  have h0 : (5:ZMod 38907833)^1=5 := by simp
  have h1 : (5:ZMod 38907833)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 38907833)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 38907833)^9=1953125 :=
    square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 38907833)^18=17686973 :=
    square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 38907833)^36=37269648 :=
    square_append_digit (n:=18) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 38907833)^73=28288749 :=
    square_append_digit (n:=36) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 38907833)^146=6744142 :=
    square_append_digit (n:=73) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 38907833)^292=38907832 :=
    square_append_digit (n:=146) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*73)) 38907833).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 38907833)+5^292=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_97 : 2558473 ∣ 1+5^(4*97) := by
  have h0 : (5:ZMod 2558473)^1=5 := by simp
  have h1 : (5:ZMod 2558473)^3=125 :=
    square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 2558473)^6=15625 :=
    square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 2558473)^12=1085690 :=
    square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 2558473)^24=1004851 :=
    square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 2558473)^48=1136494 :=
    square_append_digit (n:=24) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 2558473)^97=630526 :=
    square_append_digit (n:=48) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 2558473)^194=1917206 :=
    square_append_digit (n:=97) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 2558473)^388=2558472 :=
    square_append_digit (n:=194) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*97)) 2558473).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2558473)+5^388=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_107 : 857 ∣ 1+5^(4*107) := by
  have h0 : (5:ZMod 857)^1=5 := by simp
  have h1 : (5:ZMod 857)^3=125 :=
    square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 857)^6=199 :=
    square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 857)^13=38 :=
    square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 857)^26=587 :=
    square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 857)^53=275 :=
    square_append_digit (n:=26) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 857)^107=188 :=
    square_append_digit (n:=53) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 857)^214=207 :=
    square_append_digit (n:=107) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 857)^428=856 :=
    square_append_digit (n:=214) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*107)) 857).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 857)+5^428=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_109 : 464777 ∣ 1+5^(4*109) := by
  have h0 : (5:ZMod 464777)^1=5 := by simp
  have h1 : (5:ZMod 464777)^3=125 :=
    square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 464777)^6=15625 :=
    square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 464777)^13=198723 :=
    square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 464777)^27=152073 :=
    square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 464777)^54=288140 :=
    square_append_digit (n:=27) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 464777)^109=284018 :=
    square_append_digit (n:=54) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 464777)^218=457758 :=
    square_append_digit (n:=109) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 464777)^436=464776 :=
    square_append_digit (n:=218) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*109)) 464777).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 464777)+5^436=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_137 : 1097 ∣ 1+5^(4*137) := by
  have h0 : (5:ZMod 1097)^1=5 := by simp
  have h1 : (5:ZMod 1097)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1097)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 1097)^8=93 :=
    square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 1097)^17=462 :=
    square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 1097)^34=626 :=
    square_append_digit (n:=17) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 1097)^68=247 :=
    square_append_digit (n:=34) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 1097)^137=79 :=
    square_append_digit (n:=68) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1097)^274=756 :=
    square_append_digit (n:=137) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1097)^548=1096 :=
    square_append_digit (n:=274) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*137)) 1097).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1097)+5^548=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_149 : 1193 ∣ 1+5^(4*149) := by
  have h0 : (5:ZMod 1193)^1=5 := by simp
  have h1 : (5:ZMod 1193)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1193)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 1193)^9=184 :=
    square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 1193)^18=452 :=
    square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 1193)^37=312 :=
    square_append_digit (n:=18) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 1193)^74=711 :=
    square_append_digit (n:=37) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 1193)^149=831 :=
    square_append_digit (n:=74) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1193)^298=1007 :=
    square_append_digit (n:=149) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1193)^596=1192 :=
    square_append_digit (n:=298) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*149)) 1193).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1193)+5^596=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_151 : 110455897 ∣ 1+5^(4*151) := by
  have h0 : (5:ZMod 110455897)^1=5 := by simp
  have h1 : (5:ZMod 110455897)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 110455897)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 110455897)^9=1953125 :=
    square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 110455897)^18=102862730 :=
    square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 110455897)^37=91662999 :=
    square_append_digit (n:=18) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 110455897)^75=23499200 :=
    square_append_digit (n:=37) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 110455897)^151=32759189 :=
    square_append_digit (n:=75) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 110455897)^302=42174340 :=
    square_append_digit (n:=151) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 110455897)^604=110455896 :=
    square_append_digit (n:=302) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*151)) 110455897).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 110455897)+5^604=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_163 : 51524953 ∣ 1+5^(4*163) := by
  have h0 : (5:ZMod 51524953)^1=5 := by simp
  have h1 : (5:ZMod 51524953)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 51524953)^5=3125 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 51524953)^10=9765625 :=
    square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 51524953)^20=50707784 :=
    square_append_digit (n:=10) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 51524953)^40=1783681 :=
    square_append_digit (n:=20) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 51524953)^81=33184350 :=
    square_append_digit (n:=40) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 51524953)^163=49852103 :=
    square_append_digit (n:=81) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 51524953)^326=3875164 :=
    square_append_digit (n:=163) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 51524953)^652=51524952 :=
    square_append_digit (n:=326) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*163)) 51524953).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 51524953)+5^652=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_173 : 13841 ∣ 1+5^(4*173) := by
  have h0 : (5:ZMod 13841)^1=5 := by simp
  have h1 : (5:ZMod 13841)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 13841)^5=3125 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 13841)^10=7720 :=
    square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 13841)^21=9111 :=
    square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 13841)^43=1538 :=
    square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 13841)^86=12474 :=
    square_append_digit (n:=43) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 13841)^173=770 :=
    square_append_digit (n:=86) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 13841)^346=11578 :=
    square_append_digit (n:=173) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 13841)^692=13840 :=
    square_append_digit (n:=346) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*173)) 13841).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 13841)+5^692=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_179 : 1433 ∣ 1+5^(4*179) := by
  have h0 : (5:ZMod 1433)^1=5 := by simp
  have h1 : (5:ZMod 1433)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1433)^5=259 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 1433)^11=83 :=
    square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 1433)^22=1157 :=
    square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 1433)^44=227 :=
    square_append_digit (n:=22) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 1433)^89=1138 :=
    square_append_digit (n:=44) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 1433)^179=926 :=
    square_append_digit (n:=89) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1433)^358=542 :=
    square_append_digit (n:=179) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1433)^716=1432 :=
    square_append_digit (n:=358) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*179)) 1433).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1433)+5^716=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem witness_exp_181 : 8689 ∣ 1+5^(4*181) := by
  have h0 : (5:ZMod 8689)^1=5 := by simp
  have h1 : (5:ZMod 8689)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 8689)^5=3125 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 8689)^11=4634 :=
    square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 8689)^22=3437 :=
    square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 8689)^45=5712 :=
    square_append_digit (n:=22) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 8689)^90=8438 :=
    square_append_digit (n:=45) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 8689)^181=2201 :=
    square_append_digit (n:=90) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 8689)^362=4628 :=
    square_append_digit (n:=181) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 8689)^724=8688 :=
    square_append_digit (n:=362) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*181)) 8689).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 8689)+5^724=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem exponent_four_odd_level {e d : ℕ} (level : e%8=4) (odd : Odd d)
    (dvd : d∣e) : e%(2*(4*d))=4*d := by
  have e4 : e=4*(e/4) := by omega
  have d2 : ¬2∣d := by have := Nat.odd_iff.mp odd; omega
  have cop2 := Nat.prime_two.coprime_iff_not_dvd.mpr d2
  have cop4 : Nat.Coprime 4 d := cop2.pow_left 2
  have dh : d∣e/4 := cop4.symm.dvd_of_dvd_mul_left (e4 ▸ dvd)
  obtain ⟨k,hk⟩ := dh
  have oddK : k%2=1 := by
    have m : e/4%2=1 := by omega
    rw [hk,Nat.mul_mod,Nat.odd_iff.mp odd] at m
    omega
  have krep : k=2*(k/2)+1 := by omega
  have repr : e=4*d+(2*(4*d))*(k/2) := by
    calc
      e = 4*(d*k) := by rw [←hk,←e4]
      _ = 4*(d*(2*(k/2)+1)) := by rw [←krep]
      _ = _ := by ring
  have positive := odd.pos
  rw [repr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 4*d<2*(4*d))]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_four_exponent_sieve {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (h13 : 13∈P) (h103 : 103∈P) (level : e%8=4) :
    ∀ d ∈ ({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ), ¬d∣e := by
  obtain ⟨close,_,unique,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have source {r d : ℕ} (witness : r∣1+5^(4*d)) (odd : Odd d) (de : d∣e) : r∣1+5^e :=
    witness.trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4*d) (exponent_four_odd_level level odd de))
  have badMod {r : ℕ} (odd : ¬2∣r) (five : ¬5∣r) (mod3 : r%3=2) (seed : r∣1+5^e) : False := by
    obtain ⟨c,cp,cd,c3⟩ := exists_prime_mod3 r mod3
    have c2 : c≠2 := fun h => odd (h ▸ cd)
    have c5 : c∉({5}:Finset ℕ) := fun h => five (Finset.mem_singleton.mp h ▸ cd)
    exact no2mod3 c (fromFive c cp c2 c5 (cd.trans seed)) c3
  have blocked {r c t : ℕ} (rp : r.Prime) (r2 : r≠2) (r5 : r∉({5}:Finset ℕ))
      (cp : c.Prime) (c2 : c≠2) (c5 : c∉({5}:Finset ℕ))
      (ht : t∈P) (old : c∣t+1) (new : c∣r+1) (diff : r≠t) (seed : r∣1+5^e) : False :=
    diff (unique c cp c2 c5 r (fromFive r rp r2 r5 seed) t ht new old)
  intro d hd div
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact badMod (by decide) (by decide) (by decide) (source (d:=73) witness_exp_73 (by decide) div)
  · have mem := fromFive 2558473 (by norm_num) (by decide) (by decide)
      (source (d:=97) witness_exp_97 (by decide) div)
    exact no2mod3 23 (close 23 (by decide) (by decide) (by decide) 2558473 mem (by decide)) (by decide)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=107) witness_exp_107 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=109) witness_exp_109 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=137) witness_exp_137 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=149) witness_exp_149 (by decide) div)
  · exact blocked (r:=110455897) (c:=7) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h13 (by decide) (by decide) (by decide)
      (source (d:=151) witness_exp_151 (by decide) div)
  · exact blocked (r:=51524953) (c:=13) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h103 (by decide) (by decide) (by decide)
      (source (d:=163) witness_exp_163 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=173) witness_exp_173 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=179) witness_exp_179 (by decide) div)
  · have mem := fromFive 8689 (by norm_num) (by decide) (by decide)
      (source (d:=181) witness_exp_181 (by decide) div)
    exact no2mod3 11 (close 11 (by decide) (by decide) (by decide) 8689 mem (by decide)) (by decide)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_shift_exclusions {a e r k q : ℕ} {P : Finset ℕ}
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem certified_cofactor {p k cutoff first : ℕ} {D C : Finset ℕ}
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem table_499 {k : ℕ} (kp : (499*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=2 ∨ 206≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,7,11,13,17,23,61}) kp m out
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem table_313 {k : ℕ} (kp : (313*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=8 ∨ 50≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,11}) kp m out
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem table_997 {k : ℕ} (kp : (997*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=2 ∨ 122≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,47,61,79,127}) kp m out
  decide +kernel

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem five_power_order_divisor {q b a v : ℕ} (prime : q.Prime) (odd : q≠2)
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem odd_binary_blocked_by_period {p a m : ℕ} (period : (2:ZMod p)^m=1)
    (odd : Odd m) (different : (-1:ZMod p)≠1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,odd.neg_one_pow,period,one_pow] at eq
  exact different eq

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem odd_binary_blocked_by_negative_even_power {p a m : ℕ} (period : (2:ZMod p)^m= -1)
    (even : Even m) (odd : Odd a) (different : (1:ZMod p)≠ -1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,even.neg_one_pow,period,odd.neg_one_pow] at eq
  exact different eq

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_exterior_of_seed_exclusion {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (noFive : ∀ c∈({61,73,103,127,199}:Finset ℕ), ¬c∣1+5^e) :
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
  have rhs : c ∣ 2^(a+1)*5^e*(∏ s ∈ P, s) :=
    (Finset.dvd_prod_of_mem (fun s => s) (core cD)).mul_left _
  rw [←balance] at rhs
  rcases cp.dvd_mul.mp rhs with d|d
  · rcases cp.dvd_mul.mp d with bin|five
    · exact (noBinary c mem bin).elim
    · exact (noFive c mem five).elim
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem five_seed_blocked_by_three {p m e : ℕ} (different : (5:ZMod p)^m ≠ 1)
    (cube : ((5:ZMod p)^m)^3 = 1) (noThree : ¬3∣e) : ¬p∣1+5^e := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have order : orderOf ((5:ZMod p)^m) = 3 := by
    simpa using (orderOf_eq_prime_pow (p:=3) (n:=0) (x:=(5:ZMod p)^m)
      (by simpa using different) (by simpa using cube))
  intro div
  have cast := (ZMod.natCast_eq_zero_iff (1+5^e) p).mpr div
  push_cast at cast
  have neg : (5:ZMod p)^e = -1 := by linear_combination cast
  have even : (5:ZMod p)^(2*e)=1 := by rw [mul_comm,pow_mul,neg]; norm_num
  have raised : ((5:ZMod p)^m)^(2*e)=1 := by
    rw [←pow_mul,mul_comm,pow_mul,even,one_pow]
  have divides := orderOf_dvd_of_pow_eq_one raised
  rw [order] at divides
  exact noThree (by omega)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem five_seed_blocked_by_four {p e : ℕ} (pp : p.Prime) (p2 : p≠2)
    (small : ¬8∣p-1) (four : 4∣e) : ¬p∣1+5^e :=
  fun div => small (five_power_order_divisor (v:=2) pp p2
    (by simpa only [Nat.add_comm 1 (5^e)] using div : p∣5^e+1) four)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem five_odd_simple_supplier {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*5^e*(∏ q ∈ P, q))
    (no2mod3 : ∀ q∈P, q%3≠2) (hp : p∈P) (pmin : 313<p) (pmod : p%6=1)
    (noTwo : ¬p∣2^a+1) (noFive : ¬p∣1+5^e) :
    ∃ r∈P, ∃ k : ℕ, r+1=p*k ∧ k%6=2 := by
  have pp := (prime p hp).1
  have rhs : p ∣ 2^(a+1)*5^e*(∏ q ∈ P, q) :=
    (Finset.dvd_prod_of_mem (fun q => q) hp).mul_left _
  rw [←balance] at rhs
  rcases pp.dvd_mul.mp rhs with d|d
  · rcases pp.dvd_mul.mp d with bin|five
    · exact (noTwo bin).elim
    · exact (noFive five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp d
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
  have collect : (p%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (eq ▸ rfl)
  rw [pmod] at collect
  exact ⟨r,hr,k,eq,by omega⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_four_required_exterior {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (four : 4∣e) (noThree : ¬3∣e) :
    ∀ c ∈ ({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ∧
      c∣r+1 ∧ (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r) := by
  apply five_odd_exterior_of_seed_exclusion prime balance no2mod3 core odd
  intro c hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four
  · exact five_seed_blocked_by_three (m:=24) (by decide +kernel) (by decide +kernel) noThree
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_four_next_997 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (four : 4∣e) (hp : 997∈P) :
    ∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ (r=1993 ∨ 121633≤r) := by
  have noTwo : ¬997∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=166) (by decide +kernel) (by decide) odd (by decide)
  have noFive : ¬997∣1+5^e :=
    five_seed_blocked_by_four (by decide +kernel) (by decide) (by decide) four
  obtain ⟨r,hr,k,shift,mod6⟩ :=
    five_odd_simple_supplier prime balance no2mod3 hp (by decide) (by decide) noTwo noFive
  have lowK : 2≤k := by omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr (by omega) shift
  have rp : (997*k-1).Prime := (show r=997*k-1 by omega) ▸ (prime r hr).1
  refine ⟨r,hr,k,shift,mod6,?_⟩
  rcases table_997 rp mod6 exc with first|large <;> omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem five_odd_four_excludes_97 {a e : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (hp : 997∈P) (hq : 1993∈P) : 97∉P := by
  intro h
  have sub : ({97,1993,997,3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P :=
    Finset.insert_subset h (Finset.insert_subset hq (Finset.insert_subset hp core))
  have bound := simple_product_lt sub balance
  exact (by decide +kernel : ¬(∏ p ∈ ({97,1993,997,3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ), (p+1)) <
    2*(∏ p ∈ ({97,1993,997,3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ), p)) bound

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem table_1993 {k : ℕ} (kp : (1993*k-1).Prime) (m : k%6=2)
    (out : ∀ d∈({97,7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) :
    k=326 ∨ 386≤k := by
  apply certified_cofactor (D:={97,7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197})
    (C:={5,7,11,13,17,23,41,71,107,109,157,491}) kp m out
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_four_next_1993 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (noThree : ¬3∣e) (hp : 997∈P) (hq : 1993∈P) :
    ∃ r∈P, ∃ k : ℕ, r+1=1993*k ∧ k%6=2 ∧ (r=649717 ∨ 769297≤r) := by
  have noTwo : ¬1993∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=498) (by decide +kernel) (by decide) odd (by decide)
  have noFive : ¬1993∣1+5^e :=
    five_seed_blocked_by_three (m:=664) (by decide +kernel) (by decide +kernel) noThree
  obtain ⟨r,hr,k,shift,mod6⟩ :=
    five_odd_simple_supplier prime balance no2mod3 hq (by decide) (by decide) noTwo noFive
  have lowK : 2≤k := by omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr (by omega) shift
  have rp : (1993*k-1).Prime := (show r=1993*k-1 by omega) ▸ (prime r hr).1
  have no97 : ¬97∣k := by
    intro div
    have factor : 97∣r+1 := shift ▸ dvd_mul_of_dvd_right div 1993
    obtain ⟨close,_,_,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) balance
    exact five_odd_four_excludes_97 balance core hp hq (close 97 (by decide) (by decide) (by decide) r hr factor)
  refine ⟨r,hr,k,shift,mod6,?_⟩
  have all := table_1993 rp mod6 (by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl|mem
    · exact no97
    · exact exc d mem)
  rcases all with first|large <;> omega

end OddFourSources

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1

-- An exterior prime at least 102793 supplies 499.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 283<e → e%8=4 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p≤85, p∈P ↔ p∈D) → (∀ p∈P, ¬313∣p+1) →
    (∀ d, (3≤d ∧ d≤70 ∧ Odd d) ∨ d∈({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ) → ¬d∣e) →
    (∀ c∈({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r)) →
    (∃ p∈P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ 102793≤p) → a≤A

-- 997 supplies 499 and an exterior prime at least 121633 supplies 997.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 283<e → e%8=4 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p≤85, p∈P ↔ p∈D) → (∀ p∈P, ¬313∣p+1) →
    (∀ d, (3≤d ∧ d≤70 ∧ Odd d) ∨ d∈({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ) → ¬d∣e) →
    (∀ c∈({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r)) →
    997∈P → (∃ p∈P, ∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p) → a≤A

-- The chain starts with 499, 997 and 1993.
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 283<e → e%8=4 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p≤85, p∈P ↔ p∈D) → (∀ p∈P, ¬313∣p+1) →
    (∀ d, (3≤d ∧ d≤70 ∧ Odd d) ∨ d∈({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ) → ¬d∣e) →
    (∀ c∈({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r)) →
    997∈P → 1993∈P →
    (∃ p∈P, ∃ k : ℕ, p+1=1993*k ∧ k%6=2 ∧ (p=649717 ∨ 769297≤p)) → a≤A

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn repeated emin _even esieve adiv a14 _asieve _three odd no2mod3 core h499 level no313
  let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  obtain ⟨prime,_,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  have simpleMem (p : ℕ) (p2 : p≠2) (p5 : p≠5) (hp : p∈n.primeFactors) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p2,hp⟩,fun h => p5 (Finset.mem_singleton.mp h)⟩
  have mandatory : D ⊆ P := by
    have data : ∀ c∈D, c≠2 ∧ c≠5 := by decide +kernel
    intro x hx
    exact simpleMem x (data x hx).1 (data x hx).2 (core hx)
  have boundSmall := OddFourSources.five_odd_core_small_primes balance mandatory
  have extraE := OddFourSources.five_odd_four_exponent_sieve prime balance no2mod3
    (mandatory (by decide : 13∈D)) (mandatory (by decide : 103∈D)) level
  have blockedE : ∀ d, (3≤d ∧ d≤70 ∧ Odd d) ∨ d∈({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ) →
      ¬d∣n.factorization 5 := by
    intro d branch
    rcases branch with ⟨lo,hi,dodd⟩|listed
    · intro div
      exact (esieve (4*d) (by omega) (by omega) (by omega))
        (OddFourSources.exponent_four_odd_level level dodd div)
    · exact extraE d listed
  have noThree := blockedE 3 (Or.inl ⟨by decide,by decide,by decide⟩)
  have four : 4∣n.factorization 5 := by omega
  have exterior := OddFourSources.five_odd_four_required_exterior prime balance no2mod3 mandatory odd four noThree
  obtain ⟨p,hp,k,eq,mod6,floor⟩ := h499
  have pP := simpleMem p (by omega) (by omega) hp
  have sharper := (OddFourSources.five_odd_deep_two_gaps prime balance no2mod3 mandatory pP eq mod6).1 rfl
  rcases sharper with exact997 | large499
  · subst p
    obtain ⟨q,hq,j,shift,rem,gap⟩ :=
      OddFourSources.five_odd_four_next_997 prime balance no2mod3 mandatory odd four pP
    rcases gap with exact1993 | large997
    · subst q
      have third := OddFourSources.five_odd_four_next_1993 prime balance no2mod3 mandatory odd noThree pP hq
      exact (hC n hn repeated odd (adiv odd) a14 emin level no2mod3 mandatory boundSmall no313
        blockedE exterior pP hq third).trans ((le_max_right B C).trans (le_max_right A (max B C)))
    · exact (hB n hn repeated odd (adiv odd) a14 emin level no2mod3 mandatory boundSmall no313
        blockedE exterior pP ⟨q,hq,j,shift,rem,large997⟩).trans
          ((le_max_left B C).trans (le_max_right A (max B C)))
  · exact (hA n hn repeated odd (adiv odd) a14 emin level no2mod3 mandatory boundSmall no313
      blockedE exterior ⟨p,pP,k,eq,mod6,large499⟩).trans (le_max_left A (max B C))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H1_R1
