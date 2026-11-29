import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-!
# The exponent-thirteen branch with 23 and 31 absent

The search uses the simple-prime frontier method of @aroth01, PR 42246,
and the ancestral graph and abundance bounds. When all thirteen factors of
three have been spent, a suitable binary prime must already be present. This
gives a single search for both odd and even binary exponents.
-/

namespace FrontierTrial

def trial (v : ℕ) : Bool :=
  if Nat.blt 47 v then Nat.blt 1 (Nat.gcd v 307444891294245705)
  else [3,5,7,11,13,17,19,23,29,31,37,41,43,47].any (fun q => v%q == 0 && Nat.blt q v)

theorem trial_prime {p : ℕ} (hp : p.Prime) : trial p = false := by
  unfold trial
  split
  next h =>
    have large : 47 < p := Nat.blt_eq.mp h
    have hnd : ¬ p ∣ 307444891294245705 := by
      rw [show (307444891294245705 : ℕ) = 3*5*7*11*13*17*19*23*29*31*37*41*43*47 by decide]
      intro hd
      simp only [hp.dvd_mul,or_assoc] at hd
      rcases hd with h3 | h5 | h7 | h11 | h13 | h17 | h19 | h23 | h29 | h31 | h37 | h41 | h43 | h47
      · exact (Nat.not_le_of_lt (by omega : 3<p)) (Nat.le_of_dvd (by decide : 0<3) h3)
      · exact (Nat.not_le_of_lt (by omega : 5<p)) (Nat.le_of_dvd (by decide : 0<5) h5)
      · exact (Nat.not_le_of_lt (by omega : 7<p)) (Nat.le_of_dvd (by decide : 0<7) h7)
      · exact (Nat.not_le_of_lt (by omega : 11<p)) (Nat.le_of_dvd (by decide : 0<11) h11)
      · exact (Nat.not_le_of_lt (by omega : 13<p)) (Nat.le_of_dvd (by decide : 0<13) h13)
      · exact (Nat.not_le_of_lt (by omega : 17<p)) (Nat.le_of_dvd (by decide : 0<17) h17)
      · exact (Nat.not_le_of_lt (by omega : 19<p)) (Nat.le_of_dvd (by decide : 0<19) h19)
      · exact (Nat.not_le_of_lt (by omega : 23<p)) (Nat.le_of_dvd (by decide : 0<23) h23)
      · exact (Nat.not_le_of_lt (by omega : 29<p)) (Nat.le_of_dvd (by decide : 0<29) h29)
      · exact (Nat.not_le_of_lt (by omega : 31<p)) (Nat.le_of_dvd (by decide : 0<31) h31)
      · exact (Nat.not_le_of_lt (by omega : 37<p)) (Nat.le_of_dvd (by decide : 0<37) h37)
      · exact (Nat.not_le_of_lt (by omega : 41<p)) (Nat.le_of_dvd (by decide : 0<41) h41)
      · exact (Nat.not_le_of_lt (by omega : 43<p)) (Nat.le_of_dvd (by decide : 0<43) h43)
      · exact (Nat.not_le_of_lt (by omega : 47<p)) (Nat.le_of_dvd (by decide : 0<47) h47)
    rw [((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).gcd_eq_one]
    decide
  next =>
    rw [List.any_eq_false]
    intro q hq hc
    have lower : ∀ q ∈ [3,5,7,11,13,17,19,23,29,31,37,41,43,47], 1 < q := by decide
    have hq1 := lower q hq
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega

end FrontierTrial

namespace OMA.ThirteenFrontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- The cap on successor factors of three, the base primes that can still divide a successor,
and a finite test refuting impossible states. -/
class Cfg where
  cap : ℕ
  keep : ℕ → Bool
  reject : List ℕ → ℕ → Bool

def uniformCfg : Cfg where
  cap := 13
  keep := fun q => q != 398581
  reject := fun X S => S % (3^13) == 0 &&
    !(X.any fun q => q % 3 == 2 && q % 256 == 1 && X.all (fun x => (x+1)%q != 0))

variable [F : Cfg]

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def factorBucket0 (v : ℕ) : ℕ :=
  let i := v % 31
  (if Nat.blt i 15 then (if Nat.blt i 7 then (if Nat.blt i 3 then (if Nat.blt i 1 then 0x1 else (if Nat.blt i 2 then 0x98a6cdc20ab3c7c14da6b7a1e0a28804fd7a840a385472cc0acd3e889935e8e004082b732bfca9538ae675d66634e5666d80191086772265cdbe2d4c4346e49cd9fe60170d46e84f70a7 else 0x6a3fd52641b5be0d84c1734835369d38aaa5ec7850551afce050a0f36e249025d775cb5a7a7fe7b15f711279d044a252e97b6c6425a392577fb36493c86dcf66d4a104ab6604b7b43869bdf4b76120217ecdd4daed0694db150646785f8c111d8454f1b5)) else (if Nat.blt i 5 then (if Nat.blt i 4 then 0x18b295016d0cfe7d0f87cd071b3a8052882aca3071fb7d64190ca48ae60eda4b70d734f7be8c27c08a676bcf568f0dddf09125253bd07556c6280b3f59d39e5bd684c37417ad216db07c3347a07e30a4048630e8ccd46c8c2d4ab7895b4e32cf9323f19d else 0x12ba95b98c638ccae59584f9e24a0d48fa709cda66f80627db8beabaec617fc07e629f9c19ad8e4acb3ea26defdfe702bd949c8ded899f21c33359d2df1e9536972ec8c893d23bd1cde6edcb28c17c0fef02e81a99a5bf15) else (if Nat.blt i 6 then 0x397c77bf010867bbc098900bb8629277cac61f2f48b07d5a8142406cb39d17ac16927d6a4bf78b3b59235d824684b6b76821af9955baf89662d29e11c0bfecf0db1a0d583b015e7f1f9aabf0bb6a557f391968d8bbae15498c291e91374863bf else 0x4454d115e4e4cae59dae84fb823e1b8294229d9438b7f3ca7f2cd1a6cc56b3e9aed5f5cbb8cc6cb52df6ff0e79761fae6bcac1ca47a4930790e339eb0c5e4a9d44e261af033d6bfdd50e2c014663f4c435d2f9b4fccbdcfcd))) else (if Nat.blt i 11 then (if Nat.blt i 9 then (if Nat.blt i 8 then 0x5c3e6929447918f5f727cdd1200396e44d64f882ad321b241878b7cf000049ee983e33007086cbd7698c028c1cd9dc92a078758c20fc76635c096eadf6267dc5601f621a4deaa5f4664620af95ea586519f24550d5db63e34e927784abb10b70088081915cfadeb else 0xae14477e5bf7719b6cd38f3dc999d62c9806b3cfac8ab422dfdb7f317d93a2b453f95cd11b03b164cf1315c13227f1100c689737f88cd72b187cb643af26b401080858b29acaedbb35779eaa015979cf18a85645244c886092335d2ed35c722fc0bebf149bfb3f418f) else (if Nat.blt i 10 then 0xcdaf7a59779f073eb77862e369402c733cf225be8396a2725a9d6e40971c7d235522189e3b9130e9ce2c431f18f2ff2ed12098bb08c57ecac4642cafd7733c516d2cf2d98998cf59ca69384d593b9c48ca05096a5449cd47831eaa428451b00e9e58ad else 0x62c143eca382c56e64620d243041edf3657c80e931c139ded201f5818ecaed5ba80ed4055b3d4e734719073e5da3d47fd637e147f94d14473e21fc5f6b83f43f47f755f74f8b463d9c5e0679ca57f4276e46b4b07c59e02557b24d51e7b7a2353)) else (if Nat.blt i 13 then (if Nat.blt i 12 then 0x29924d957a3cd60753d829a15c93a5e4b4deae591b2daf7713744a7194c56397656a5df112390ee8d38a0ec7399f372a46227e9b8a42234c366246962097b6235396c91826305af938c6fe751b6fed9327d7e3d5133230c22bf80cd18d35fc7d87ac18a5d9f620509 else 0x103698bd00900034489d8a7d919b3feb8359e1c43e9f979234bb6d099d6ca847adc087abe3e53ed67df32088b61e8d5f00d4a4a1aff5a3a8547f8bf41fc47e2a8f469160b55ba78a8dbc5e1a7775e6a0f49f0d326cfcd) else (if Nat.blt i 14 then 0x4c443b7d0a3353005a0216d3e6d62a59e2960325d0bc369ce198e17a43883763c1914522bbfd364d26e869de441638615d2efa6e7bf017506c0124857e77a5ea64159c3062f92807f98173f2c516429c3d53de02fbb407caece6fc87053615d else 0x64b4c7ce8977e609c1e46ef3e7a3a471caa41ad61b942d6e20a510c4d625f0b018aa7eac3e89296f46c7828801734e1632ec55c7ff3a97cf7d4f86fbdac1c53ebb33c5da264388628b09e90a9ef5c15b)))) else (if Nat.blt i 23 then (if Nat.blt i 19 then (if Nat.blt i 17 then (if Nat.blt i 16 then 0xc5e379421f0c94b823392795210608d5c7fa889f82a0621101fe45d1b57f011fce3cac4fc130e7d66183cf5801b9a42251cc0b1a3a59159431ba96508779e716ee9e78178f6a9074ff3da6893d7b1f5f1678d5af6c6c0bf8641d0eee65b6709872f6a69cc13e66719693cf else 0x2210ddc3232b44806160873355aa707bc2e4550d45b180e69fe5530f5df9107645e545f78a4848d248def7a51c29932fafde2d68533a10e45e15996b848b74f887a7bfcc12ce91b34e18159aa278fedc1258a57) else (if Nat.blt i 18 then 0x86e5079a2e1671386f6435037282e47fc3cb04718743cc6b06a0be4c6327d286c93e01771ec97beeaf635aa8306095199be40d7e709c8fda6b70c30c36316217800209234c32c7e69b4622cfac6d60d4111b0a9e158fbd0ca73163fb12d0c343e6de58c3a29f else 0x296505aed78a73ba467b2d4f6bf34be90dc3a4ce1a5407b803b046f0b1a6719b251b9e85e1a67c0e73cf76af841e71e70c0938073c0a2c607c32dfd511ac911998de2ad8673a37ab625e34bff4dc86b4ce8b2d53c81)) else (if Nat.blt i 21 then (if Nat.blt i 20 then 0x446711caaf2834019dab5ac1800c18c2f37f9ddc6035712cd334a89afd0d17e85377fedcadfc19ccbab144b1bec8272552a8719a28b7c2ac997527bf712ed04206605094ee78a42434b15e0f04e962e89a71b9cd99223a8e20bc8a3868bdf77b1ed58db42824508357cf5d else 0x765d895ecc289bef02bc5a52d3f9633b3d1b4fbe879fa225c015f547c36c9d73a3458a84ad33758bb47f5b75996f02e85ec3d4efd61caff3c28ba7317648a93faab06fd9b117624524447f5c8ccf7eb58348916eee6762e9e6e286ac6567) else (if Nat.blt i 22 then 0x6219e4d7bcf4c33fff769c222a57b9d8e42318f8696b44ddbc7ecdc2b8623fda530e03ada51fe9182191f4bc8ffa4c5f1cd43d6bf2acec4d542fcf49b885dbb5b5def0e83e78d463e6623812693781284308239be41b0ca4a906c59c051c0dcbe7b0ce1979949c3bce6bc595 else 0x15551689b4ee99772be6689cd2ff9333d67f394d1eaa5fdf07d0f268c5efdc6122ab2c4cef49b0726fc6eb86b1f28b5969092aaa6cbfcc8541d3157b246bec83b2e5a77fcd57b39721adc384e5f72edea16935))) else (if Nat.blt i 27 then (if Nat.blt i 25 then (if Nat.blt i 24 then 0x18cec4b33968e38c49a0d26a578351c68bc57578bfa4001be1440b3291a69b036cab3e025affcda89b8380fd452fb193e36bd58a4dac9ba3d2424f1386412dd929d3d47f28b6fde9792fb22dd8f494afb673034dbe958590a0f2233922b9a7d7444bd10413 else 0x33503835bdb9781589f26d0a982070c9fa82361385752ab7b94f9e2f531904994409b3a1461b4113f48cc0437c02f740e77d301e1df274b6efd0e562065ebe176aba6bf5a6ae5cc19c2897aca4d09a9fc245df93d8bf3baba4dbcfa6ccb2ce926f2cd234658b5d) else (if Nat.blt i 26 then 0x519eb7f7b62d86fb49ae8e94b5667884960b5d89072825f0963ef8f3eecad8fd5fc0844496426e9e158525c997483f3975f173f5fa7833f09352f59667d85315f5699e93a360253f9aaac94b736ba6e60f003848af086856b796d1bd6a889bba49713e6b68b17380c8fdb51e5b9e4682118b30efb3 else 0x12cbc70a694668a852b7cc948888aad1be19a2916644f6687cb496a1a19f0f9e7d75ff687daf4e57083917d3fec9f6e9532a2a733963b619d14c3f96549cf010bcafbf874d6ca99110404d5b00ccc5721d5d3b1d84c3331aff)) else (if Nat.blt i 29 then (if Nat.blt i 28 then 0x5c3449aeb389aea93b42d372a5d97490c491d478519bae4ac210a9e1d5ea56778a67d3c6838b0e00e0baabc5344a1e4e29d83d6fb0a054b48a9bdbcb5099a99882d0de388fde12f5136e3c8bc9e57a37be08699bd7209214be22debaeebc224809aa7de226afa4750720d else 0x8722c4cd0daa453366f267ac4599c368631379bc95e4fd290e244cb2fa681096d84bc75bf5bb53216e2665e07370d70a881911512f9fe6507ea1fd1a2d2a7481cbcbf78f01f6242314ff2c5c015a1693765a722f57ff9ce5) else (if Nat.blt i 30 then 0x660197da7275f4742702e47c115b068edee99efcb66681ae6df30b69ac778b48a2253ad3cd9cc07b8293cb0ea36461d053896e81d2b84b4dfa34d66182eae6604b311d10828b027990cc4679f19dd else 0x1)))))

def factorBucket1 (v : ℕ) : ℕ :=
  let i := v % 19
  (if Nat.blt i 9 then (if Nat.blt i 4 then (if Nat.blt i 2 then (if Nat.blt i 1 then 0x1 else 0x7f) else (if Nat.blt i 3 then 0x1483 else 0x14a45d)) else (if Nat.blt i 6 then (if Nat.blt i 5 then 0x35 else 0x1) else (if Nat.blt i 7 then 0x2749 else (if Nat.blt i 8 then 0xe9 else 0x3451)))) else (if Nat.blt i 14 then (if Nat.blt i 11 then (if Nat.blt i 10 then 0x15b63 else 0x8b) else (if Nat.blt i 12 then 0xc1 else (if Nat.blt i 13 then 0x1 else 0x1))) else (if Nat.blt i 16 then (if Nat.blt i 15 then 0x47 else 0x43) else (if Nat.blt i 17 then 0x1 else (if Nat.blt i 18 then 0xf491 else 0x1)))))

def witness (v b : ℕ) : Bool :=
  let d := Nat.gcd v b
  Nat.blt 1 d && Nat.blt d v

def hard (v : ℕ) : Bool := witness v (factorBucket0 v) || witness v (factorBucket1 v)

theorem hard_prime {p : ℕ} (hp : p.Prime) : hard p = false := by
  have hw (b : ℕ) : witness p b = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [witness, Bool.and_eq_true, Nat.blt_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p b) with e | e <;> omega
  simp only [hard, hw, Bool.or_false]

def comp (v : ℕ) : Bool := FrontierTrial.trial v || hard v

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => F.keep c && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if F.keep y && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- Eleven fixed factors of three leave at most two further factors when the total cap is thirteen. -/
def scanCap (S : ℕ) : ℕ :=
  if F.cap = 13 ∧ S % 177147 = 0 then 2 else F.cap

theorem le_scanCap {S j : ℕ} (h : ¬ 3^(F.cap+1) ∣ 3^j*S) : j ≤ scanCap S := by
  by_cases ht : F.cap = 13 ∧ S % 177147 = 0
  · rw [scanCap, if_pos ht]
    have hcap := ht.1
    have hpaid : (3 : ℕ)^11 ∣ S := Nat.dvd_of_mod_eq_zero ht.2
    by_contra hj
    have ha : (3 : ℕ)^3 ∣ 3^j := pow_dvd_pow 3 (by omega)
    rw [hcap] at h
    have hd : (3 : ℕ)^3 * 3^11 ∣ 3^j*S := Nat.mul_dvd_mul ha hpaid
    rw [show (3 : ℕ)^(13+1) = 3^3 * 3^11 by decide] at h
    exact h hd
  · rw [scanCap, if_neg ht]
    by_contra hj
    exact h ((pow_dvd_pow 3 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hj))).trans (dvd_mul_right _ _))

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range (scanCap S + 1)).filter (fun j => (3 ^ j * S) % 3 ^ (F.cap + 1) != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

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

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 1594323 * Pi) (1594324 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def remaining (M S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (3^(k+1)*S) % M == 0 then remaining M S k else k+1

theorem le_remaining {M S j k : ℕ} (hj : j ≤ k) (h : ¬ M ∣ 3^j*S) :
    j ≤ remaining M S k := by
  induction k with
  | zero => simpa [remaining] using hj
  | succ k ih =>
    unfold remaining
    split
    next hval =>
      have ne : j ≠ k + 1 := by
        rintro rfl
        exact h (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hval))
      exact ih (by omega)
    next => exact hj

def ledgerLeftA (S : ℕ) : ℕ := remaining (3^(F.cap+1)) S (scanCap S)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (O.length + ledgerLeftA S + 1))
      (2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 1594324 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  keep : ∀ c p : ℕ, p ∈ P → c ∣ p + 1 → F.keep c = true
  seed : ∀ X : List ℕ, (∀ x ∈ X, x ∈ P) → X.Nodup → F.reject X (succProd X) = false
  led : ¬ 3 ^ (F.cap + 1) ∣ ∏ p ∈ P, (p + 1)
  hm : 512 ≤ m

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

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  simp [comp, hard_prime hp, FrontierTrial.trial_prime hp]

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

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : F.keep c = true)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => F.keep c && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (F.keep c && X.all (fun x => (x + 1) % c != 0))) X := by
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

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ (F.cap + 1) ∣ 3 ^ a * s) : 3 ^ (F.cap + 1) ∣ 3 ^ b * s :=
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
    refine mem_opens hcX (C.keep c p hp hcp) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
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
  have hled : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ j * succProd X := fun h2 => by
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
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (le_scanCap hled)), ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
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

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 1594323 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 1594323 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (1594324 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 1594324 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 1594324 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 1594323 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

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

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 512 + 1) * 1594324 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 512 * 1594323 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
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
  have e : (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 512 + 1) * 1594324 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 512 * 1594323 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 512 + 1) * 1594324 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
    2 * 2 ^ 512 * 1594323 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3) at hnum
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
    refine mem_opens hcX (C.keep _ q hqP (hg q).1)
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
  have hledB : ¬ 3 ^ (F.cap + 1) ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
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
    exact le_remaining (le_scanCap hledB) hledB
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
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 512 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (1594324 / 1594323) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 512) * (1594324 / 1594323) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
theorem uniform_reject_false {X : List ℕ}
    (h : 3^13 ∣ succProd X →
      ∃ q ∈ X, q % 3 = 2 ∧ q % 256 = 1 ∧ ∀ x ∈ X, ¬q ∣ x+1) :
    uniformCfg.reject X (succProd X) = false := by
  change ((succProd X % (3^13) == 0) && !(X.any fun q =>
    q % 3 == 2 && q % 256 == 1 && X.all (fun x => (x+1)%q != 0))) = false
  by_cases hd : 3^13 ∣ succProd X
  · obtain ⟨q,hq,h3,h256,hc⟩ := h hd
    have ha : (X.any fun r => r % 3 == 2 && r % 256 == 1 && X.all (fun x => (x+1)%r != 0)) = true := by
      refine List.any_eq_true.mpr ⟨q,hq,?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne]
      exact ⟨⟨h3,h256⟩, fun x hx hx0 => hc x hx (Nat.dvd_of_mod_eq_zero hx0)⟩
    simp [ha]
  · have hz : succProd X % (3^13) ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    rw [show (succProd X % (3^13) == 0) = false from beq_eq_false_iff_ne.mpr hz]
    rfl

end OMA.ThirteenFrontier

/-! A saturated ternary ledger forces an unused binary prime. -/
namespace ThirteenSeed

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow exists_prime_mod3 three_dvd_two_pow_add_one)

theorem exponent_cases {m : ℕ} (h2 : m%4≠2) (h4 : m%8≠4) (h16 : m%32≠16)
    (h32 : m%64≠32) (h64 : m%128≠64) (hm : m%2=0) : m%16=8 ∨ 128∣m := by omega

theorem forced {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : m%2=0 → m%16=8 ∨ 128∣m)
    (hfull : 3^13 ∣ ∏p∈P,(p+1)) :
    ∃ q∈P, q%3=2 ∧ q%256=1 ∧ ∀ p∈P, ¬q∣p+1 := by
  have no3 : ¬3∣2^(m+1)*(∏p∈P,p) := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with ht|ht
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow ht)
    · obtain ⟨p,hp,ht⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp ht
      exact h3P ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp ht ▸ hp)
  have ev : m%2=0 := by
    by_contra odd
    have ht := three_dvd_two_pow_add_one (m:=m) (by omega)
    have hbad : 3^13*3 ∣ 3^13*(2^(m+1)*(∏p∈P,p)) := by
      rw [show 3^13*(2^(m+1)*(∏p∈P,p))=2^(m+1)*3^13*(∏p∈P,p) by ring, ←E]
      rw [show (2^m+1)*(1+3^13)*(∏p∈P,(p+1))= (1+3^13)*((∏p∈P,(p+1))*(2^m+1)) by ring]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hfull ht) _
    exact no3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) hbad)
  obtain ⟨_,sin,_,sout,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (z:=3) (e:=13) (by norm_num)) E
  rcases hshape ev with h8|hi
  · have ht : Odd (m/8) := Nat.odd_iff.mpr (by omega)
    have h257 : 257∣2^m+1 := by
      rw [show m=8*(m/8) by omega,pow_mul, ← (by decide : (2:ℕ)^8+1=257)]
      simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2^8) 1
    exact ⟨257,sin 257 (by norm_num) (by decide) (by decide) h257,by decide,by decide,
      sout 257 (by norm_num) (by decide) (by decide) h257⟩
  · have mm : (2^m+1)%3=2 := by
      have eq : m=2*(m/2) := by omega
      rw [eq,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    obtain ⟨q,hq,hb,hmod⟩ := exists_prime_mod3 _ mm
    have hq2 : q≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 hm.ne')).mp hb)
    have hn3 : q∉({3}:Finset ℕ) := by simpa using (show q≠3 by omega)
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨t,ht⟩ := hi
    have zz := (ZMod.natCast_eq_zero_iff (2^m+1) q).mpr hb
    push_cast at zz
    have hz : ((2:ZMod q)^t)^(2^7) = -1 := by
      rw [←pow_mul,show t*2^7=m by omega]; exact eq_neg_of_add_eq_zero_left zz
    have dv : 256∣q-1 := dyadic_order hq2 hz
    have hpos := hq.two_le
    exact ⟨q,sin q hq hq2 hn3 hb,hmod,by omega,sout q hq hq2 hn3 hb⟩

theorem state {P : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2^m+1)*(1+3^13)*(∏p∈P,(p+1))=2^(m+1)*3^13*(∏p∈P,p))
    (hshape : m%2=0 → m%16=8 ∨ 128∣m) (hcap : ¬3^14 ∣ ∏p∈P,(p+1))
    (X : List ℕ) (hX : ∀q∈X,q∈P) (hn : X.Nodup)
    (hfull : 3^13 ∣ (X.map (fun p => p+1)).prod) :
    ∃ q∈X, q%3=2 ∧ q%256=1 ∧ ∀ p∈X, ¬q∣p+1 := by
  have sub : X.toFinset ⊆ P := fun q h => hX q (List.mem_toFinset.mp h)
  have hpart : 3^13 ∣ ∏p∈X.toFinset,(p+1) := by
    rw [List.prod_toFinset (fun p : ℕ => p+1) hn]; exact hfull
  have htotal := hpart.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p:ℕ => p+1) sub)
  obtain ⟨q,hq,hr3,hr256,unused⟩ := forced hm hP h3P E hshape htotal
  have hx : q∈X := by
    by_contra hout
    have hrest : 3∣∏p∈P\X.toFinset,(p+1) := (show 3∣q+1 by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => p+1)
        (Finset.mem_sdiff.mpr ⟨hq,fun h => hout (List.mem_toFinset.mp h)⟩))
    apply hcap
    rw [← Finset.prod_sdiff sub, show (3:ℕ)^14=3*3^13 by decide]
    exact Nat.mul_dvd_mul hrest hpart
  exact ⟨q,hx,hr3,hr256,fun p hp => unused p (hX p hp)⟩

end ThirteenSeed

namespace ThirteenBridge

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts)

theorem levels (a : ℕ) (h2 : a % 4 ≠ 2) (h4 : a % 8 ≠ 4) (h16 : a % 32 ≠ 16)
    (h32 : a % 64 ≠ 32) (h64 : a % 128 ≠ 64) :
    2 ∣ a → a % 16 = 8 ∨ 128 ∣ a := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem solve (A : ℕ)
    (finish : ∀ (P : Finset ℕ) (a : ℕ),
      A < a →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      ((2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P, p)) →
      (∀ x ∈ [398581,617,103,71,53,47,43,19,17,13,11,7,5], x ∈ P) →
      (∀ x ∈ [3,23,31], x ∉ P) →
      (2 ∣ a → a % 16 = 8 ∨ 128 ∣ a) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 := by
  classical
  refine ⟨A, fun n hn unique he large small _ d11 nd23 nd31 d43 d47 d53 d71 _ _ _ => ?_⟩
  by_contra! hlarge
  have hn0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small' : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge small')) pos
  have d3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; decide)
  have m3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn m3 (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun x => x ∉ ({3} : Finset ℕ))
  have member (p : ℕ) (prime : p.Prime) (ne2 : p ≠ 2) (ne3 : p ≠ 3) (d : p ∣ n) : p ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨ne2, Nat.mem_primeFactors.mpr ⟨prime,d,hn0⟩⟩,
      fun h => ne3 (mem_singleton.mp h)⟩
  have absent (p : ℕ) (d : ¬ p ∣ n) : p ∉ P :=
    fun hm => d (Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hm).1).2)
  have n3 : 3 ∉ P := fun hm => (mem_filter.mp hm).2 (mem_singleton_self 3)
  have p11 := member 11 (by decide) (by decide) (by decide) d11
  have p43 := member 43 (by decide) (by decide) (by decide) d43
  have p47 := member 47 (by decide) (by decide) (by decide) d47
  have p53 := member 53 (by decide) (by decide) (by decide) d53
  have p71 := member 71 (by decide) (by decide) (by decide) d71
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=13) Nat.prime_three) E
  have p398581 : 398581 ∈ P := seed 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 : 17 ∈ P := child 17 (by decide) (by decide) (by decide) _ p398581 (by decide)
  have p19 : 19 ∈ P := child 19 (by decide) (by decide) (by decide) _ p398581 (by decide)
  have p617 : 617 ∈ P := child 617 (by decide) (by decide) (by decide) _ p398581 (by decide)
  have p103 : 103 ∈ P := child 103 (by decide) (by decide) (by decide) _ p617 (by decide)
  have p13 : 13 ∈ P := child 13 (by decide) (by decide) (by decide) _ p103 (by decide)
  have p7 : 7 ∈ P := child 7 (by decide) (by decide) (by decide) _ p13 (by decide)
  have p5 : 5 ∈ P := child 5 (by decide) (by decide) (by decide) _ p19 (by decide)
  apply finish P (padicValNat 2 n) hlarge hP E
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact n3
    · exact absent _ nd23
    · exact absent _ nd31
  · have h2 := small 2 (by decide)
    have h4 := small 4 (by decide)
    have h16 := small 16 (by decide)
    have h32 := large 32 (by decide)
    have h64 := large 64 (by decide)
    exact levels _ h2 h4 h16 h32 h64

end ThirteenBridge
namespace OMA.ThirteenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

section

local instance : Cfg := uniformCfg

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem finish_h2
    (cert : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m →
      St P [398581,617,103,71,53,47,43,19,17,13,11,7,5] [3,23,31] 3 → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 := by
  apply ThirteenBridge.solve 511
  intro P m hm hP E incl excl parity
  have h3P := excl 3 (by decide)
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, _, S6, _, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 13) Nat.prime_three) E
  have hled : ¬ 3 ^ 14 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 14 ∣ (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) := Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 13 * 3 ∣ 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      rw [show 3 ^ 13 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p by ring]
      exact h1
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (3:ℕ)^13) h2
    rcases Nat.prime_three.dvd_mul.mp h3 with h4 | h4
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h4)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h4
      exact h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hpd) ▸ hp)
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hcz => S1 c hc hc2 (hn3 hcz)
      s3 := fun c hc hc2 hcz => S3 c hc hc2 (hn3 hcz)
      s6 := fun c hc hc2 hcz => S6 c hc hc2 (hn3 hcz)
      keep := by
        intro c p hp hd
        change (c != 398581) = true
        apply bne_iff_ne.mpr
        rintro rfl
        exact S8 398581 (by norm_num) (by decide) (by decide) (by decide) p hp hd
      seed := fun X hX hN => uniform_reject_false (ThirteenSeed.state (by omega) hP h3P E
        (fun h => parity (Nat.dvd_of_mod_eq_zero h)) hled X hX hN)
      led := hled
      hm := hm }
  apply cert C
  refine ⟨incl, by decide, excl, ?_⟩
  intro p hp plt
  have hpp := (hP p hp).1.two_le
  exact False.elim ((hP p hp).2 (by omega))

end


end OMA.ThirteenFrontier

namespace OMA.ThirteenFrontier
section

variable [K : Cfg]

/-- In each window a child treats its prime as the least support member missing
from the prefix. The empty-window branch keeps the prefix and moves the floor. -/
def multi (holes : List (List ℕ × ℕ)) (Y : List ℕ) :
    ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, X, N, O, S, Pi =>
    K.reject X S || upOkA Pi S || lowOkA O S Pi N ||
      holes.any (fun h => h.1 == X && h.2 == N) ||
      ((candsA O S N).all (fun q =>
        dead X Y q || lowOkA O S Pi q ||
          multi holes Y f (q :: X) (q+1) (opensCons q X O) ((q+1)*S) (q*Pi)) &&
        multi holes Y f X (2*N-1) O S Pi)

theorem multi_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False) :
    ∀ f X N O S Pi, O = opens X → S = succProd X → Pi = X.prod →
      multi holes Y f X N O S Pi = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, chk, _ => by simp [multi] at chk
  | f+1, X, N, O, S, Pi, hO, hS, hPi, chk, h => by
    classical
    subst hO hS hPi
    unfold multi at chk
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at chk
    rcases chk with (((hf|hu)|hl)|hhole)|both
    · exact Bool.noConfusion ((C.seed X h.1 h.2.1).symm.trans hf)
    · exact up_kill C h hu
    · exact low_kill C h hl
    · rw [List.any_eq_true] at hhole
      obtain ⟨⟨x,n⟩, hm, he⟩ := hhole
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact hh _ _ hm h
    rw [Bool.and_eq_true] at both
    by_cases noMissing : ∀ p ∈ P, p < 2*N-1 → p ∈ X
    · exact multi_sound C holes Y hh f X (2*N-1) _ _ _ rfl rfl rfl both.2
        ⟨h.1,h.2.1,h.2.2.1,noMissing⟩
    push Not at noMissing
    obtain ⟨w,hwP,hwLess,hwX⟩ := noMissing
    have existsMissing : ∃ q : ℕ, q ∈ P ∧ q ∉ X := ⟨w,hwP,hwX⟩
    let q := Nat.find existsMissing
    have spec : q ∈ P ∧ q ∉ X := Nat.find_spec existsMissing
    have minimal : ∀ p ∈ P, p ∉ X → q ≤ p := fun p hp hx =>
      Nat.find_min' existsMissing (show p ∈ P ∧ p ∉ X from ⟨hp,hx⟩)
    have hqFloor : ¬ q < N := fun lt => spec.2 (h.2.2.2 _ spec.1 lt)
    have hqw := minimal w hwP hwX
    have hqSt : St P X Y q := by
      refine ⟨h.1,h.2.1,h.2.2.1,fun p hp hlt => ?_⟩
      by_contra hn
      exact (Nat.not_le_of_lt hlt) (minimal p hp hn)
    obtain ⟨mCand,live⟩ := cand_mem C h spec.1 hqFloor (by omega) spec.2
    have hcase := List.all_eq_true.mp both.1 q mCand
    rw [Bool.or_eq_true, Bool.or_eq_true] at hcase
    rcases hcase with (no|low)|next
    · simp [live] at no
    · exact low_kill C hqSt low
    · have hi := incl hqSt spec.1 spec.2
      refine multi_sound C holes Y hh f (q::X) (q+1) _ _ _ (opens_cons q X).symm
        rfl rfl next ⟨hi.1,hi.2.1,hi.2.2.1,fun p hp hlt => ?_⟩
      by_cases he : p=q
      · simp [he]
      · exact List.mem_cons_of_mem _ (hqSt.2.2.2 p hp (by omega))

theorem multi_chunk {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (Y : List ℕ)
    (hh : ∀ X N, (X,N) ∈ holes → St P X Y N → False)
    (f : ℕ) (X : List ℕ) (N : ℕ)
    (chk : multi holes Y f X N (opens X) (succProd X) X.prod = true) : St P X Y N → False :=
  multi_sound C holes Y hh f X N _ _ _ rfl rfl rfl chk


end

namespace Side44

local instance : Cfg := uniformCfg

def yB : List ℕ := [3, 23, 31]

def x680 : List ℕ := [421, 257, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c680 : multi [] yB 100000 x680 843 (opens x680) (succProd x680) x680.prod = true := by decide +kernel
theorem d680 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x680 yB 843 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c680

def x1580 : List ℕ := [131071, 53887, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c1580 : multi [] yB 100000 x1580 1048569 (opens x1580) (succProd x1580) x1580.prod = true := by decide +kernel
theorem d1580 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x1580 yB 1048569 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c1580

def x2401 : List ℕ := [53887, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c2401 : multi [] yB 100000 x2401 215549 (opens x2401) (succProd x2401) x2401.prod = true := by decide +kernel
theorem d2401 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x2401 yB 215549 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c2401

def x3007 : List ℕ := [524287, 143743, 131071, 119563, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c3007 : multi [] yB 100000 x3007 524288 (opens x3007) (succProd x3007) x3007.prod = true := by decide +kernel
theorem d3007 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x3007 yB 524288 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c3007

def x2989 : List ℕ := [131071, 119563, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c2989 : multi [(x3007, 524288)] yB 100000 x2989 131072 (opens x2989) (succProd x2989) x2989.prod = true := by decide +kernel
theorem d2989 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x2989 yB 131072 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d3007 C
  ) _ _ _ c2989

def x2988 : List ℕ := [119563, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c2988 : multi [(x2989, 131072)] yB 100000 x2988 119564 (opens x2988) (succProd x2988) x2988.prod = true := by decide +kernel
theorem d2988 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x2988 yB 119564 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d2989 C
  ) _ _ _ c2988

def x5521 : List ℕ := [524287, 144271, 143743, 131071, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c5521 : multi [] yB 100000 x5521 524288 (opens x5521) (succProd x5521) x5521.prod = true := by decide +kernel
theorem d5521 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x5521 yB 524288 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c5521

def x6222 : List ℕ := [1048573, 862207, 524287, 524221, 262111, 143743, 131071, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c6222 : multi [] yB 100000 x6222 1048574 (opens x6222) (succProd x6222) x6222.prod = true := by decide +kernel
theorem d6222 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x6222 yB 1048574 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c6222

def x6220 : List ℕ := [524287, 524221, 262111, 143743, 131071, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c6220 : multi [(x6222, 1048574)] yB 100000 x6220 524288 (opens x6220) (succProd x6220) x6220.prod = true := by decide +kernel
theorem d6220 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x6220 yB 524288 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d6222 C
  ) _ _ _ c6220

def x7724 : List ℕ := [524287, 262111, 143743, 131071, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c7724 : multi [] yB 100000 x7724 524288 (opens x7724) (succProd x7724) x7724.prod = true := by decide +kernel
theorem d7724 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x7724 yB 524288 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c7724

def x8289 : List ℕ := [143743, 131071, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c8289 : multi [] yB 100000 x8289 287487 (opens x8289) (succProd x8289) x8289.prod = true := by decide +kernel
theorem d8289 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x8289 yB 287487 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c8289

def x5327 : List ℕ := [143743, 131071, 8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c5327 : multi [(x5521, 524288), (x6220, 524288), (x7724, 524288), (x8289, 287487)] yB 100000 x5327 143744 (opens x5327) (succProd x5327) x5327.prod = true := by decide +kernel
theorem d5327 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x5327 yB 143744 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d5521 C
    · exact d6220 C
    · exact d7724 C
    · exact d8289 C
  ) _ _ _ c5327

def x5325 : List ℕ := [8191, 5503, 1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c5325 : multi [(x5327, 143744)] yB 100000 x5325 131057 (opens x5325) (succProd x5325) x5325.prod = true := by decide +kernel
theorem d5325 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x5325 yB 131057 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d5327 C
  ) _ _ _ c5325

def x1519 : List ℕ := [1123, 421, 281, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c1519 : multi [(x1580, 1048569), (x2401, 215549), (x2988, 119564), (x5325, 131057)] yB 100000 x1519 4493 (opens x1519) (succProd x1519) x1519.prod = true := by decide +kernel
theorem d1519 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x1519 yB 4493 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d1580 C
    · exact d2401 C
    · exact d2988 C
    · exact d5325 C
  ) _ _ _ c1519

def x10511 : List ℕ := [3061, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c10511 : multi [] yB 100000 x10511 48977 (opens x10511) (succProd x10511) x10511.prod = true := by decide +kernel
theorem d10511 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x10511 yB 48977 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c10511

def x11457 : List ℕ := [262111, 48991, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c11457 : multi [] yB 100000 x11457 262112 (opens x11457) (succProd x11457) x11457.prod = true := by decide +kernel
theorem d11457 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x11457 yB 262112 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c11457

def x12272 : List ℕ := [48991, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c12272 : multi [] yB 100000 x12272 391929 (opens x12272) (succProd x12272) x12272.prod = true := by decide +kernel
theorem d12272 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x12272 yB 391929 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c12272

def x12786 : List ℕ := [131071, 71881, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c12786 : multi [] yB 100000 x12786 131072 (opens x12786) (succProd x12786) x12786.prod = true := by decide +kernel
theorem d12786 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x12786 yB 131072 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c12786

def x13515 : List ℕ := [524287, 195967, 131071, 79333, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c13515 : multi [] yB 100000 x13515 524288 (opens x13515) (succProd x13515) x13515.prod = true := by decide +kernel
theorem d13515 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x13515 yB 524288 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c13515

def x14324 : List ℕ := [524221, 262111, 131071, 79333, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c14324 : multi [] yB 100000 x14324 524222 (opens x14324) (succProd x14324) x14324.prod = true := by decide +kernel
theorem d14324 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x14324 yB 524222 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c14324

def x15104 : List ℕ := [579583, 524287, 262111, 131071, 79333, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c15104 : multi [] yB 100000 x15104 579584 (opens x15104) (succProd x15104) x15104.prod = true := by decide +kernel
theorem d15104 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x15104 yB 579584 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c15104

def x16003 : List ℕ := [524287, 131071, 79333, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c16003 : multi [] yB 100000 x16003 524288 (opens x16003) (succProd x16003) x16003.prod = true := by decide +kernel
theorem d16003 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x16003 yB 524288 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c16003

def x13474 : List ℕ := [131071, 79333, 39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c13474 : multi [(x13515, 524288), (x14324, 524222), (x15104, 579584), (x16003, 524288)] yB 100000 x13474 131072 (opens x13474) (succProd x13474) x13474.prod = true := by decide +kernel
theorem d13474 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x13474 yB 131072 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d13515 C
    · exact d14324 C
    · exact d15104 C
    · exact d16003 C
  ) _ _ _ c13474

def x11060 : List ℕ := [39667, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c11060 : multi [(x11457, 262112), (x12272, 391929), (x12786, 131072), (x13474, 131072)] yB 100000 x11060 39668 (opens x11060) (succProd x11060) x11060.prod = true := by decide +kernel
theorem d11060 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x11060 yB 39668 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d11457 C
    · exact d12272 C
    · exact d12786 C
    · exact d13474 C
  ) _ _ _ c11060

def x17437 : List ℕ := [524287, 524221, 262111, 131071, 53593, 48991, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c17437 : multi [] yB 100000 x17437 8388593 (opens x17437) (succProd x17437) x17437.prod = true := by decide +kernel
theorem d17437 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x17437 yB 8388593 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c17437

def x18522 : List ℕ := [109758463, 16777183, 4636663, 579583, 524287, 262111, 131071, 53593, 48991, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c18522 : multi [] yB 100000 x18522 1756135409 (opens x18522) (succProd x18522) x18522.prod = true := by decide +kernel
theorem d18522 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x18522 yB 1756135409 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c18522

def x18304 : List ℕ := [579583, 524287, 262111, 131071, 53593, 48991, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c18304 : multi [(x18522, 1756135409)] yB 100000 x18304 2318333 (opens x18304) (succProd x18304) x18304.prod = true := by decide +kernel
theorem d18304 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x18304 yB 2318333 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d18522 C
  ) _ _ _ c18304

def x17431 : List ℕ := [262111, 131071, 53593, 48991, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c17431 : multi [(x17437, 8388593), (x18304, 2318333)] yB 100000 x17431 262112 (opens x17431) (succProd x17431) x17431.prod = true := by decide +kernel
theorem d17431 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x17431 yB 262112 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d17437 C
    · exact d18304 C
  ) _ _ _ c17431

def x17429 : List ℕ := [53593, 48991, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c17429 : multi [(x17431, 262112)] yB 100000 x17429 107187 (opens x17429) (succProd x17429) x17429.prod = true := by decide +kernel
theorem d17429 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x17429 yB 107187 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d17431 C
  ) _ _ _ c17429

def x17427 : List ℕ := [48991, 8191, 5503, 1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c17427 : multi [(x17429, 107187)] yB 100000 x17427 48992 (opens x17427) (succProd x17427) x17427.prod = true := by decide +kernel
theorem d17427 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x17427 yB 48992 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d17429 C
  ) _ _ _ c17427

def x11055 : List ℕ := [1531, 383, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c11055 : multi [(x11060, 39668), (x17427, 48992)] yB 100000 x11055 3063 (opens x11055) (succProd x11055) x11055.prod = true := by decide +kernel
theorem d11055 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x11055 yB 3063 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d11060 C
    · exact d17427 C
  ) _ _ _ c11055

def x21243 : List ℕ := [421, 283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c21243 : multi [] yB 100000 x21243 843 (opens x21243) (succProd x21243) x21243.prod = true := by decide +kernel
theorem d21243 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x21243 yB 843 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c21243

def x10266 : List ℕ := [283, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c10266 : multi [(x10511, 48977), (x11055, 3063), (x21243, 843)] yB 100000 x10266 284 (opens x10266) (succProd x10266) x10266.prod = true := by decide +kernel
theorem d10266 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x10266 yB 284 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d10511 C
    · exact d11055 C
    · exact d21243 C
  ) _ _ _ c10266

def x22473 : List ℕ := [781567, 524287, 195967, 131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c22473 : multi [] yB 100000 x22473 1563135 (opens x22473) (succProd x22473) x22473.prod = true := by decide +kernel
theorem d22473 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22473 yB 1563135 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c22473

def x22926 : List ℕ := [862207, 524287, 195967, 131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c22926 : multi [] yB 100000 x22926 6897657 (opens x22926) (succProd x22926) x22926.prod = true := by decide +kernel
theorem d22926 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22926 yB 6897657 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c22926

def x23778 : List ℕ := [3448831, 1048573, 524287, 195967, 131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c23778 : multi [] yB 100000 x23778 27590649 (opens x23778) (succProd x23778) x23778.prod = true := by decide +kernel
theorem d23778 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x23778 yB 27590649 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c23778

def x24457 : List ℕ := [4194271, 1048573, 524287, 195967, 131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c24457 : multi [] yB 100000 x24457 8388543 (opens x24457) (succProd x24457) x24457.prod = true := by decide +kernel
theorem d24457 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x24457 yB 8388543 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c24457

def x25795 : List ℕ := [4194271, 1163263, 524287, 195967, 131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c25795 : multi [] yB 100000 x25795 8388543 (opens x25795) (succProd x25795) x25795.prod = true := by decide +kernel
theorem d25795 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x25795 yB 8388543 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c25795

def x25426 : List ℕ := [1163263, 524287, 195967, 131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c25426 : multi [(x25795, 8388543)] yB 100000 x25426 2326527 (opens x25426) (succProd x25426) x25426.prod = true := by decide +kernel
theorem d25426 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x25426 yB 2326527 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d25795 C
  ) _ _ _ c25426

def x22471 : List ℕ := [524287, 195967, 131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c22471 : multi [(x22473, 1563135), (x22926, 6897657), (x23778, 27590649), (x24457, 8388543), (x25426, 2326527)] yB 100000 x22471 524288 (opens x22471) (succProd x22471) x22471.prod = true := by decide +kernel
theorem d22471 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22471 yB 524288 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d22473 C
    · exact d22926 C
    · exact d23778 C
    · exact d24457 C
    · exact d25426 C
  ) _ _ _ c22471

def x27371 : List ℕ := [131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c27371 : multi [] yB 100000 x27371 524285 (opens x27371) (succProd x27371) x27371.prod = true := by decide +kernel
theorem d27371 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x27371 yB 524285 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c27371

def x22416 : List ℕ := [131071, 6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c22416 : multi [(x22471, 524288), (x27371, 524285)] yB 100000 x22416 131072 (opens x22416) (succProd x22416) x22416.prod = true := by decide +kernel
theorem d22416 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22416 yB 131072 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d22471 C
    · exact d27371 C
  ) _ _ _ c22416

def x22271 : List ℕ := [6007, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c22271 : multi [(x22416, 131072)] yB 100000 x22271 96113 (opens x22271) (succProd x22271) x22271.prod = true := by decide +kernel
theorem d22271 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22271 yB 96113 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d22416 C
  ) _ _ _ c22271

def x28172 : List ℕ := [4194271, 2529367, 262111, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c28172 : multi [] yB 100000 x28172 16777085 (opens x28172) (succProd x28172) x28172.prod = true := by decide +kernel
theorem d28172 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28172 yB 16777085 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c28172

def x29049 : List ℕ := [33554167, 6152191, 4194271, 3448831, 262111, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c29049 : multi [] yB 100000 x29049 33554168 (opens x29049) (succProd x29049) x29049.prod = true := by decide +kernel
theorem d29049 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x29049 yB 33554168 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c29049

def x28967 : List ℕ := [3448831, 262111, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c28967 : multi [(x29049, 33554168)] yB 100000 x28967 3448832 (opens x28967) (succProd x28967) x28967.prod = true := by decide +kernel
theorem d28967 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28967 yB 3448832 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d29049 C
  ) _ _ _ c28967

def x28156 : List ℕ := [262111, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c28156 : multi [(x28172, 16777085), (x28967, 3448832)] yB 100000 x28156 2096889 (opens x28156) (succProd x28156) x28156.prod = true := by decide +kernel
theorem d28156 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28156 yB 2096889 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d28172 C
    · exact d28967 C
  ) _ _ _ c28156

def x30250 : List ℕ := [2096893, 1048447, 862207, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c30250 : multi [] yB 100000 x30250 16775145 (opens x30250) (succProd x30250) x30250.prod = true := by decide +kernel
theorem d30250 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x30250 yB 16775145 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c30250

def x30979 : List ℕ := [25083391, 16777183, 6152191, 4194271, 1048447, 862207, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c30979 : multi [] yB 100000 x30979 25083392 (opens x30979) (succProd x30979) x30979.prod = true := by decide +kernel
theorem d30979 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x30979 yB 25083392 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c30979

def x30746 : List ℕ := [6152191, 4194271, 1048447, 862207, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c30746 : multi [(x30979, 25083392)] yB 100000 x30746 12304383 (opens x30746) (succProd x30746) x30746.prod = true := by decide +kernel
theorem d30746 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x30746 yB 12304383 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d30979 C
  ) _ _ _ c30746

def x32604 : List ℕ := [6152191, 4194271, 1048573, 862207, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c32604 : multi [] yB 100000 x32604 12304383 (opens x32604) (succProd x32604) x32604.prod = true := by decide +kernel
theorem d32604 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x32604 yB 12304383 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c32604

def x30245 : List ℕ := [862207, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c30245 : multi [(x30250, 16775145), (x30746, 12304383), (x32604, 12304383)] yB 100000 x30245 862208 (opens x30245) (succProd x30245) x30245.prod = true := by decide +kernel
theorem d30245 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x30245 yB 862208 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d30250 C
    · exact d30746 C
    · exact d32604 C
  ) _ _ _ c30245

def x34154 : List ℕ := [220725247, 49628191, 4194271, 2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c34154 : multi [] yB 100000 x34154 882900989 (opens x34154) (succProd x34154) x34154.prod = true := by decide +kernel
theorem d34154 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x34154 yB 882900989 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c34154

def x35832 : List ℕ := [18466303, 6152191, 2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c35832 : multi [] yB 100000 x35832 36932607 (opens x35832) (succProd x35832) x35832.prod = true := by decide +kernel
theorem d35832 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x35832 yB 36932607 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c35832

def x36563 : List ℕ := [67108351, 49628191, 49217527, 25083391, 6152191, 2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c36563 : multi [] yB 100000 x36563 134216703 (opens x36563) (succProd x36563) x36563.prod = true := by decide +kernel
theorem d36563 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x36563 yB 134216703 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c36563

def x36400 : List ℕ := [49217527, 25083391, 6152191, 2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c36400 : multi [(x36563, 134216703)] yB 100000 x36400 49217528 (opens x36400) (succProd x36400) x36400.prod = true := by decide +kernel
theorem d36400 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x36400 yB 49217528 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d36563 C
  ) _ _ _ c36400

def x37743 : List ℕ := [67108351, 55181311, 49628191, 25083391, 6152191, 2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c37743 : multi [] yB 100000 x37743 134216703 (opens x37743) (succProd x37743) x37743.prod = true := by decide +kernel
theorem d37743 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x37743 yB 134216703 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c37743

def x36398 : List ℕ := [6152191, 2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c36398 : multi [(x36400, 49217528), (x37743, 134216703)] yB 100000 x36398 24608765 (opens x36398) (succProd x36398) x36398.prod = true := by decide +kernel
theorem d36398 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x36398 yB 24608765 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d36400 C
    · exact d37743 C
  ) _ _ _ c36398

def x35066 : List ℕ := [6152191, 2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c35066 : multi [(x35832, 36932607), (x36398, 24608765)] yB 100000 x35066 12304383 (opens x35066) (succProd x35066) x35066.prod = true := by decide +kernel
theorem d35066 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x35066 yB 12304383 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d35832 C
    · exact d36398 C
  ) _ _ _ c35066

def x34101 : List ℕ := [2096893, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c34101 : multi [(x34154, 882900989), (x35066, 12304383)] yB 100000 x34101 4193787 (opens x34101) (succProd x34101) x34101.prod = true := by decide +kernel
theorem d34101 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x34101 yB 4193787 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d34154 C
    · exact d35066 C
  ) _ _ _ c34101

def x38990 : List ℕ := [802668511, 80939743, 25083391, 18466303, 4194271, 2529367, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c38990 : multi [] yB 100000 x38990 1605337023 (opens x38990) (succProd x38990) x38990.prod = true := by decide +kernel
theorem d38990 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x38990 yB 1605337023 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c38990

def x39610 : List ℕ := [80939743, 49628191, 33554167, 25083391, 4194271, 2529367, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c39610 : multi [] yB 100000 x39610 323758973 (opens x39610) (succProd x39610) x39610.prod = true := by decide +kernel
theorem d39610 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x39610 yB 323758973 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c39610

def x40595 : List ℕ := [49217527, 33554167, 6152191, 4194271, 3448831, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c40595 : multi [] yB 100000 x40595 787480433 (opens x40595) (succProd x40595) x40595.prod = true := by decide +kernel
theorem d40595 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x40595 yB 787480433 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c40595

def x40427 : List ℕ := [6152191, 4194271, 3448831, 1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c40427 : multi [(x40595, 787480433)] yB 100000 x40427 24608765 (opens x40427) (succProd x40427) x40427.prod = true := by decide +kernel
theorem d40427 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x40427 yB 24608765 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d40595 C
  ) _ _ _ c40427

def x38965 : List ℕ := [1048573, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c38965 : multi [(x38990, 1605337023), (x39610, 323758973), (x40427, 24608765)] yB 100000 x38965 2097147 (opens x38965) (succProd x38965) x38965.prod = true := by decide +kernel
theorem d38965 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x38965 yB 2097147 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d38990 C
    · exact d39610 C
    · exact d40427 C
  ) _ _ _ c38965

def x42483 : List ℕ := [2096893, 1048447, 524287, 131071, 48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c42483 : multi [] yB 100000 x42483 2096894 (opens x42483) (succProd x42483) x42483.prod = true := by decide +kernel
theorem d42483 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x42483 yB 2096894 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c42483

def x28151 : List ℕ := [48991, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c28151 : multi [(x28156, 2096889), (x30245, 862208), (x34101, 4193787), (x38965, 2097147), (x42483, 2096894)] yB 100000 x28151 97983 (opens x28151) (succProd x28151) x28151.prod = true := by decide +kernel
theorem d28151 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28151 yB 97983 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d28156 C
    · exact d30245 C
    · exact d34101 C
    · exact d38965 C
    · exact d42483 C
  ) _ _ _ c28151

def x43885 : List ℕ := [195967, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c43885 : multi [] yB 100000 x43885 783869 (opens x43885) (succProd x43885) x43885.prod = true := by decide +kernel
theorem d43885 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x43885 yB 783869 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c43885

def x44362 : List ℕ := [3135487, 524221, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c44362 : multi [] yB 100000 x44362 3135488 (opens x44362) (succProd x44362) x44362.prod = true := by decide +kernel
theorem d44362 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x44362 yB 3135488 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c44362

def x44952 : List ℕ := [524221, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c44952 : multi [] yB 100000 x44952 4193769 (opens x44952) (succProd x44952) x44952.prod = true := by decide +kernel
theorem d44952 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x44952 yB 4193769 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c44952

def x45500 : List ℕ := [16777183, 4194271, 3135487, 524287, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c45500 : multi [] yB 100000 x45500 16777184 (opens x45500) (succProd x45500) x45500.prod = true := by decide +kernel
theorem d45500 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x45500 yB 16777184 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c45500

def x46737 : List ℕ := [16777183, 6152191, 3135487, 524287, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c46737 : multi [] yB 100000 x46737 16777184 (opens x46737) (succProd x46737) x46737.prod = true := by decide +kernel
theorem d46737 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x46737 yB 16777184 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c46737

def x46468 : List ℕ := [6152191, 3135487, 524287, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c46468 : multi [(x46737, 16777184)] yB 100000 x46468 12304383 (opens x46468) (succProd x46468) x46468.prod = true := by decide +kernel
theorem d46468 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x46468 yB 12304383 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d46737 C
  ) _ _ _ c46468

def x45421 : List ℕ := [3135487, 524287, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c45421 : multi [(x45500, 16777184), (x46468, 12304383)] yB 100000 x45421 3135488 (opens x45421) (succProd x45421) x45421.prod = true := by decide +kernel
theorem d45421 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x45421 yB 3135488 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d45500 C
    · exact d46468 C
  ) _ _ _ c45421

def x47546 : List ℕ := [4634281, 4194271, 524287, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c47546 : multi [] yB 100000 x47546 4634282 (opens x47546) (succProd x47546) x47546.prod = true := by decide +kernel
theorem d47546 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x47546 yB 4634282 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c47546

def x45420 : List ℕ := [524287, 262111, 131071, 53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c45420 : multi [(x45421, 3135488), (x47546, 4634282)] yB 100000 x45420 2097149 (opens x45420) (succProd x45420) x45420.prod = true := by decide +kernel
theorem d45420 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x45420 yB 2097149 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d45421 C
    · exact d47546 C
  ) _ _ _ c45420

def x43881 : List ℕ := [53887, 36067, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c43881 : multi [(x43885, 783869), (x44362, 3135488), (x44952, 4193769), (x45420, 2097149)] yB 100000 x43881 107775 (opens x43881) (succProd x43881) x43881.prod = true := by decide +kernel
theorem d43881 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x43881 yB 107775 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d43885 C
    · exact d44362 C
    · exact d44952 C
    · exact d45420 C
  ) _ _ _ c43881

def x49238 : List ℕ := [131071, 48991, 48847, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c49238 : multi [] yB 100000 x49238 131072 (opens x49238) (succProd x49238) x49238.prod = true := by decide +kernel
theorem d49238 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x49238 yB 131072 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c49238

def x50289 : List ℕ := [1048573, 1048447, 524287, 131071, 107773, 53887, 48847, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c50289 : multi [] yB 100000 x50289 2097147 (opens x50289) (succProd x50289) x50289.prod = true := by decide +kernel
theorem d50289 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x50289 yB 2097147 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c50289

def x49957 : List ℕ := [131071, 107773, 53887, 48847, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c49957 : multi [(x50289, 2097147)] yB 100000 x49957 131072 (opens x49957) (succProd x49957) x49957.prod = true := by decide +kernel
theorem d49957 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x49957 yB 131072 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d50289 C
  ) _ _ _ c49957

def x51283 : List ℕ := [53887, 48847, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c51283 : multi [] yB 100000 x51283 107775 (opens x51283) (succProd x51283) x51283.prod = true := by decide +kernel
theorem d51283 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x51283 yB 107775 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c51283

def x49221 : List ℕ := [48847, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c49221 : multi [(x49238, 131072), (x49957, 131072), (x51283, 107775)] yB 100000 x49221 48848 (opens x49221) (succProd x49221) x49221.prod = true := by decide +kernel
theorem d49221 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x49221 yB 48848 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d49238 C
    · exact d49957 C
    · exact d51283 C
  ) _ _ _ c49221

def x51972 : List ℕ := [6152191, 4194271, 262111, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c51972 : multi [] yB 100000 x51972 6152192 (opens x51972) (succProd x51972) x51972.prod = true := by decide +kernel
theorem d51972 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x51972 yB 6152192 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c51972

def x53188 : List ℕ := [6152191, 1163263, 699007, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c53188 : multi [] yB 100000 x53188 12304383 (opens x53188) (succProd x53188) x53188.prod = true := by decide +kernel
theorem d53188 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x53188 yB 12304383 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c53188

def x52716 : List ℕ := [699007, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c52716 : multi [(x53188, 12304383)] yB 100000 x52716 699008 (opens x52716) (succProd x52716) x52716.prod = true := by decide +kernel
theorem d52716 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x52716 yB 699008 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d53188 C
  ) _ _ _ c52716

def x54049 : List ℕ := [6152191, 1048447, 781567, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c54049 : multi [] yB 100000 x54049 12304383 (opens x54049) (succProd x54049) x54049.prod = true := by decide +kernel
theorem d54049 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x54049 yB 12304383 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c54049

def x53997 : List ℕ := [781567, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c53997 : multi [(x54049, 12304383)] yB 100000 x53997 781568 (opens x53997) (succProd x53997) x53997.prod = true := by decide +kernel
theorem d53997 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x53997 yB 781568 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d54049 C
  ) _ _ _ c53997

def x54975 : List ℕ := [2096893, 1048573, 1048447, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c54975 : multi [] yB 100000 x54975 8387573 (opens x54975) (succProd x54975) x54975.prod = true := by decide +kernel
theorem d54975 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x54975 yB 8387573 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c54975

def x55524 : List ℕ := [22368253, 11184127, 6152191, 4194271, 1048573, 1048447, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c55524 : multi [] yB 100000 x55524 22368254 (opens x55524) (succProd x55524) x55524.prod = true := by decide +kernel
theorem d55524 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x55524 yB 22368254 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c55524

def x55459 : List ℕ := [1048573, 1048447, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c55459 : multi [(x55524, 22368254)] yB 100000 x55459 2097147 (opens x55459) (succProd x55459) x55459.prod = true := by decide +kernel
theorem d55459 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x55459 yB 2097147 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d55524 C
  ) _ _ _ c55459

def x57077 : List ℕ := [67108351, 49217527, 25083391, 6152191, 2096893, 1163263, 1048447, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c57077 : multi [] yB 100000 x57077 67108352 (opens x57077) (succProd x57077) x57077.prod = true := by decide +kernel
theorem d57077 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x57077 yB 67108352 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c57077

def x56559 : List ℕ := [6152191, 2096893, 1163263, 1048447, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c56559 : multi [(x57077, 67108352)] yB 100000 x56559 12304383 (opens x56559) (succProd x56559) x56559.prod = true := by decide +kernel
theorem d56559 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x56559 yB 12304383 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d57077 C
  ) _ _ _ c56559

def x58295 : List ℕ := [1163263, 1048447, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c58295 : multi [] yB 100000 x58295 2326527 (opens x58295) (succProd x58295) x58295.prod = true := by decide +kernel
theorem d58295 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x58295 yB 2326527 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c58295

def x54971 : List ℕ := [1048447, 524287, 131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c54971 : multi [(x54975, 8387573), (x55459, 2097147), (x56559, 12304383), (x58295, 2326527)] yB 100000 x54971 1048448 (opens x54971) (succProd x54971) x54971.prod = true := by decide +kernel
theorem d54971 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x54971 yB 1048448 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d54975 C
    · exact d55459 C
    · exact d56559 C
    · exact d58295 C
  ) _ _ _ c54971

def x52714 : List ℕ := [131071, 107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c52714 : multi [(x52716, 699008), (x53997, 781568), (x54971, 1048448)] yB 100000 x52714 524285 (opens x52714) (succProd x52714) x52714.prod = true := by decide +kernel
theorem d52714 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x52714 yB 524285 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d52716 C
    · exact d53997 C
    · exact d54971 C
  ) _ _ _ c52714

def x51964 : List ℕ := [107773, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c51964 : multi [(x51972, 6152192), (x52714, 524285)] yB 100000 x51964 107774 (opens x51964) (succProd x51964) x51964.prod = true := by decide +kernel
theorem d51964 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x51964 yB 107774 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d51972 C
    · exact d52714 C
  ) _ _ _ c51964

def x60108 : List ℕ := [131071, 53887, 48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c60108 : multi [] yB 100000 x60108 131072 (opens x60108) (succProd x60108) x60108.prod = true := by decide +kernel
theorem d60108 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x60108 yB 131072 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c60108

def x51962 : List ℕ := [48991, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c51962 : multi [(x51964, 107774), (x60108, 131072)] yB 100000 x51962 48992 (opens x51962) (succProd x51962) x51962.prod = true := by decide +kernel
theorem d51962 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x51962 yB 48992 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d51964 C
    · exact d60108 C
  ) _ _ _ c51962

def x61653 : List ℕ := [131071, 107773, 53887, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c61653 : multi [] yB 100000 x61653 131072 (opens x61653) (succProd x61653) x61653.prod = true := by decide +kernel
theorem d61653 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x61653 yB 131072 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c61653

def x61651 : List ℕ := [53887, 8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c61651 : multi [(x61653, 131072)] yB 100000 x61651 53888 (opens x61651) (succProd x61651) x61651.prod = true := by decide +kernel
theorem d61651 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x61651 yB 53888 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d61653 C
  ) _ _ _ c61651

def x28148 : List ℕ := [8191, 1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c28148 : multi [(x28151, 97983), (x43881, 107775), (x49221, 48848), (x51962, 48992), (x61651, 53888)] yB 100000 x28148 32765 (opens x28148) (succProd x28148) x28148.prod = true := by decide +kernel
theorem d28148 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28148 yB 32765 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d28151 C
    · exact d43881 C
    · exact d49221 C
    · exact d51962 C
    · exact d61651 C
  ) _ _ _ c28148

def x28145 : List ℕ := [1531, 751, 421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c28145 : multi [(x28148, 32765)] yB 100000 x28145 6125 (opens x28145) (succProd x28145) x28145.prod = true := by decide +kernel
theorem d28145 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x28145 yB 6125 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d28148 C
  ) _ _ _ c28145

def x22064 : List ℕ := [421, 383, 211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c22064 : multi [(x22271, 96113), (x28145, 6125)] yB 100000 x22064 422 (opens x22064) (succProd x22064) x22064.prod = true := by decide +kernel
theorem d22064 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x22064 yB 422 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d22271 C
    · exact d28145 C
  ) _ _ _ c22064

def x394 : List ℕ := [211, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c394 : multi [(x680, 843), (x1519, 4493), (x10266, 284), (x22064, 422)] yB 100000 x394 212 (opens x394) (succProd x394) x394.prod = true := by decide +kernel
theorem d394 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x394 yB 212 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d680 C
    · exact d1519 C
    · exact d10266 C
    · exact d22064 C
  ) _ _ _ c394

def x63767 : List ℕ := [1123, 283, 281, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c63767 : multi [] yB 100000 x63767 71873 (opens x63767) (succProd x63767) x63767.prod = true := by decide +kernel
theorem d63767 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x63767 yB 71873 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c63767

def x64581 : List ℕ := [1568767, 524287, 131071, 27127, 16381, 8191, 3391, 751, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c64581 : multi [] yB 100000 x64581 12550137 (opens x64581) (succProd x64581) x64581.prod = true := by decide +kernel
theorem d64581 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x64581 yB 12550137 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c64581

def x65192 : List ℕ := [6152191, 4600447, 4194271, 524287, 131071, 27127, 16381, 8191, 3391, 751, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c65192 : multi [] yB 100000 x65192 12304383 (opens x65192) (succProd x65192) x65192.prod = true := by decide +kernel
theorem d65192 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x65192 yB 12304383 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c65192

def x65189 : List ℕ := [4194271, 524287, 131071, 27127, 16381, 8191, 3391, 751, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c65189 : multi [(x65192, 12304383)] yB 100000 x65189 4194272 (opens x65189) (succProd x65189) x65189.prod = true := by decide +kernel
theorem d65189 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x65189 yB 4194272 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d65192 C
  ) _ _ _ c65189

def x67049 : List ℕ := [1568767, 579583, 131071, 27127, 16381, 8191, 3391, 751, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c67049 : multi [] yB 100000 x67049 3137535 (opens x67049) (succProd x67049) x67049.prod = true := by decide +kernel
theorem d67049 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x67049 yB 3137535 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c67049

def x66687 : List ℕ := [579583, 131071, 27127, 16381, 8191, 3391, 751, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c66687 : multi [(x67049, 3137535)] yB 100000 x66687 579584 (opens x66687) (succProd x66687) x66687.prod = true := by decide +kernel
theorem d66687 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x66687 yB 579584 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d67049 C
  ) _ _ _ c66687

def x64497 : List ℕ := [27127, 16381, 8191, 3391, 751, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c64497 : multi [(x64581, 12550137), (x65189, 4194272), (x66687, 579584)] yB 100000 x64497 54255 (opens x64497) (succProd x64497) x64497.prod = true := by decide +kernel
theorem d64497 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x64497 yB 54255 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d64581 C
    · exact d65189 C
    · exact d66687 C
  ) _ _ _ c64497

def x64280 : List ℕ := [751, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c64280 : multi [(x64497, 54255)] yB 100000 x64280 3005 (opens x64280) (succProd x64280) x64280.prod = true := by decide +kernel
theorem d64280 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x64280 yB 3005 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d64497 C
  ) _ _ _ c64280

def x68342 : List ℕ := [391711, 16381, 12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c68342 : multi [] yB 100000 x68342 391712 (opens x68342) (succProd x68342) x68342.prod = true := by decide +kernel
theorem d68342 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x68342 yB 391712 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c68342

def x68826 : List ℕ := [579583, 524287, 16381, 12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c68826 : multi [] yB 100000 x68826 579584 (opens x68826) (succProd x68826) x68826.prod = true := by decide +kernel
theorem d68826 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x68826 yB 579584 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c68826

def x69557 : List ℕ := [131071, 71881, 24481, 12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c69557 : multi [] yB 100000 x69557 131072 (opens x69557) (succProd x69557) x69557.prod = true := by decide +kernel
theorem d69557 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x69557 yB 131072 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c69557

def x70056 : List ℕ := [216991, 71881, 24481, 12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c70056 : multi [] yB 100000 x70056 216992 (opens x70056) (succProd x70056) x70056.prod = true := by decide +kernel
theorem d70056 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x70056 yB 216992 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c70056

def x70653 : List ℕ := [524287, 524221, 433981, 262111, 216991, 131071, 24481, 12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c70653 : multi [] yB 100000 x70653 524288 (opens x70653) (succProd x70653) x70653.prod = true := by decide +kernel
theorem d70653 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x70653 yB 524288 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c70653

def x70649 : List ℕ := [216991, 131071, 24481, 12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c70649 : multi [(x70653, 524288)] yB 100000 x70649 216992 (opens x70649) (succProd x70649) x70649.prod = true := by decide +kernel
theorem d70649 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x70649 yB 216992 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    · exact d70653 C
  ) _ _ _ c70649

def x69555 : List ℕ := [24481, 12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c69555 : multi [(x69557, 131072), (x70056, 216992), (x70649, 216992)] yB 100000 x69555 48963 (opens x69555) (succProd x69555) x69555.prod = true := by decide +kernel
theorem d69555 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x69555 yB 48963 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d69557 C
    · exact d70056 C
    · exact d70649 C
  ) _ _ _ c69555

def x68159 : List ℕ := [12241, 8191, 6781, 6121, 3391, 3061, 1531, 383, 283, 257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c68159 : multi [(x68342, 391712), (x68826, 579584), (x69555, 48963)] yB 100000 x68159 12242 (opens x68159) (succProd x68159) x68159.prod = true := by decide +kernel
theorem d68159 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x68159 yB 12242 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d68342 C
    · exact d68826 C
    · exact d69555 C
  ) _ _ _ c68159

def x63757 : List ℕ := [257, 127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c63757 : multi [(x63767, 71873), (x64280, 3005), (x68159, 12242)] yB 100000 x63757 258 (opens x63757) (succProd x63757) x63757.prod = true := by decide +kernel
theorem d63757 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x63757 yB 258 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d63767 C
    · exact d64280 C
    · exact d68159 C
  ) _ _ _ c63757

def x6 : List ℕ := [127, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c6 : multi [(x394, 212), (x63757, 258)] yB 100000 x6 128 (opens x6) (succProd x6) x6.prod = true := by decide +kernel
theorem d6 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x6 yB 128 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d394 C
    · exact d63757 C
  ) _ _ _ c6

def x73228 : List ℕ := [8191, 6121, 3061, 1531, 751, 421, 383, 283, 257, 211, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c73228 : multi [] yB 100000 x73228 524225 (opens x73228) (succProd x73228) x73228.prod = true := by decide +kernel
theorem d73228 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x73228 yB 524225 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c73228

def x73718 : List ℕ := [24481, 12241, 6121, 3061, 1531, 751, 421, 383, 283, 257, 211, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c73718 : multi [] yB 100000 x73718 391697 (opens x73718) (succProd x73718) x73718.prod = true := by decide +kernel
theorem d73718 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x73718 yB 391697 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c73718

def x74402 : List ℕ := [107773, 53887, 12241, 6121, 3061, 1531, 751, 421, 383, 283, 257, 211, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c74402 : multi [] yB 100000 x74402 107774 (opens x74402) (succProd x74402) x74402.prod = true := by decide +kernel
theorem d74402 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x74402 yB 107774 → False :=
  multi_chunk C _ yB (fun _ _ h => absurd h List.not_mem_nil) _ _ _ c74402

def x73199 : List ℕ := [283, 257, 211, 398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c73199 : multi [(x73228, 524225), (x73718, 391697), (x74402, 107774)] yB 100000 x73199 284 (opens x73199) (succProd x73199) x73199.prod = true := by decide +kernel
theorem d73199 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x73199 yB 284 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d73228 C
    · exact d73718 C
    · exact d74402 C
  ) _ _ _ c73199

def x0 : List ℕ := [398581, 617, 103, 71, 53, 47, 43, 19, 17, 13, 11, 7, 5]
set_option maxHeartbeats 0 in
theorem c0 : multi [(x6, 128), (x73199, 284)] yB 100000 x0 3 (opens x0) (succProd x0) x0.prod = true := by decide +kernel
theorem d0 {P : Finset ℕ} {m : ℕ} (C : Ctx P m) : St P x0 yB 3 → False :=
  multi_chunk C _ yB (fun X N hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact d6 C
    · exact d73199 C
  ) _ _ _ c0

end Side44

end OMA.ThirteenFrontier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 :=
  OMA.ThirteenFrontier.finish_h2 (fun C => OMA.ThirteenFrontier.Side44.d0 C)
