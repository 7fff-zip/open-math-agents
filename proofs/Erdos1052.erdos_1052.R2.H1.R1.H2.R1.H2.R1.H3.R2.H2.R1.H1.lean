import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H3.R2.H2.R1
-- Credit: @ChristFollower873461

/-!
# Unitary perfect numbers with at most thirteen factors of two

Write a unitary perfect number as `n = 2 ^ a * q₁ ⋯ q_k` with its odd unitary prime-power parts
`q_i`. They are pairwise coprime prime powers, at least `3`, and
`(∏ (1 + q_i)) * (2 ^ a + 1) = (2 * 2 ^ a) * ∏ q_i`.
For `a < 5` the classification is in the reduction of the problem. For `5 ≤ a ≤ 13` a certified
kernel enumeration of the sorted odd parts, with the power of two fixed first, shows that the only
solution is `87360`.

A state of the enumeration is `(P, m, N, D)` with `r` parts left: the parts chosen so far have
product `P`, the remaining parts are at least `m`, and their shifted product over their product
must be `N / D`. The rules at a state:

* the 2-adic budget (every `1 + q_i` is even) and the linear equation for the last part;
* demand: the reduced denominator `d` of `N / D` divides the product of the remaining parts. Its
  primes below `10000` and its cofactor `c` coprime to them each need a part of their own, so
  there are at most `r` of them; with exactly `r`, every part is a power of a demanded prime or
  a multiple of `c`;
* one free part: with `r - 1` demanded primes and `c = 1`, the smallest part `x` is a power of a
  demanded prime, or every other part is; then `x + 1` divides the reduced numerator times a
  product of powers of demanded primes, so `x + 1` is enumerated from `2`, the demanded primes
  and the primes of the numerator;
* otherwise a plain loop over the smallest part, with cheap tests that every prime power passes.

To keep every kernel computation small, the enumeration is cut into pieces: a level of the search
is sound for any sound function making the recursive calls (`step_sound`), so heavy child states
are proved separately and looked up (`ihT`), and a long plain loop is cut into ranges
(`range_good`).

The fuel loop and the reduced-denominator lemma follow the certified search in the merged proof
of the step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1 (pull request 52887).
-/

namespace OMA.W9Exp3

theorem stop_false (k N D q x : ℕ) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hx : N * x ^ k ≤ (x + 1) ^ k * D) : Nat.blt ((q + 1) ^ k * D) (N * q ^ k) = false := by
  cases hh : Nat.blt ((q + 1) ^ k * D) (N * q ^ k)
  · rfl
  · exfalso
    rw [Nat.blt_eq] at hh
    have h1 : (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) k
    have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
    have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
    have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
      calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
        _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
        _ = (q + 1) ^ k * D * x ^ k := by ring
    have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
      Nat.mul_lt_mul_of_pos_right hh hxk
    have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
    omega

/-- Loop over `q = top - n` for `n = fuel - 1, ..., 0`, so `q` increases by one each step: stops
with `true` once `(q + 1) ^ k * D < N * q ^ k`, otherwise requires `f q`. The current `q` is
computed from the fuel counter, which keeps every step of the kernel evaluation small. -/
def lpT (k N D : ℕ) (f : ℕ → Bool) (top : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun n ih => cond (Nat.blt ((top - n + 1) ^ k * D) (N * (top - n) ^ k)) true
      (f (top - n) && ih))

theorem lpT_succ (k N D : ℕ) (f : ℕ → Bool) (top n : ℕ) :
    lpT k N D f top (n + 1) =
      cond (Nat.blt ((top - n + 1) ^ k * D) (N * (top - n) ^ k)) true
        (f (top - n) && lpT k N D f top n) := rfl

theorem lpT_sound (k N D : ℕ) (f : ℕ → Bool) (top : ℕ) : ∀ fuel,
    lpT k N D f top fuel = true → fuel ≤ top →
    ∀ x, top + 1 - fuel ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro h; exact absurd h (by simp [lpT])
  | succ n ih =>
    intro h hle x hqx hx
    rw [lpT_succ] at h
    have hq1 : 1 ≤ top - n := by omega
    have hqx' : top - n ≤ x := by omega
    rw [stop_false k N D (top - n) x hq1 hqx' hx, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hqx' with heq | hlt
    · rw [← heq]
      exact h.1
    · exact ih h.2 (by omega) x (by omega) hx

/-- Loop over `q = m, m + 1, ...` with fuel. -/
def lp (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) (m : ℕ) : Bool :=
  lpT k N D f (m + fuel - 1) fuel

theorem lp_sound (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    lp k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel q h hq x hqx hx
  unfold lp at h
  exact lpT_sound k N D f (q + fuel - 1) fuel h (by omega) x (by omega) hx

theorem blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

/-- If `R1 * D = N * R0`, the reduced denominator `D / gcd D N` divides `R0`. -/
theorem red_dvd (D N R0 R1 : ℕ) (hD : 0 < D) (h : R1 * D = N * R0) :
    D / Nat.gcd D N ∣ R0 := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * R0) = Nat.gcd D N * (a * R1) := by
    calc Nat.gcd D N * (b * R0) = (Nat.gcd D N * b) * R0 := by ring
      _ = N * R0 := by rw [← hb]
      _ = R1 * D := h.symm
      _ = R1 * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * R1) := by ring
  have h3 : b * R0 = a * R1 := Nat.eq_of_mul_eq_mul_left hg h2
  have h4 : a ∣ b * R0 := ⟨R1, h3⟩
  exact h1.dvd_of_dvd_mul_left h4

/-- Last part `e = D / (N - D)`, from the linear equation `(1 + e) D = N e`: fails only if it is
at least `m`, coprime to `P`, and the full product `P * e` is not `X`. -/
def last (X P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)) &&
      Nat.beq (Nat.gcd (D / (N - D)) P) 1)
    (Nat.beq (P * (D / (N - D))) X) true

theorem last_sound (X P m N D : ℕ) (hL : last X P m N D = true) (hD : 0 < D) (e : ℕ)
    (hme : m ≤ e) (h : (1 + e) * D = N * e) (hc : Nat.Coprime e P) : P * e = X := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold last at hL
  rw [hs, hdiv, hmod, blt_true hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  have hfin : Nat.beq (P * e) X = true := by simpa using hL
  exact Nat.eq_of_beq_eq_true hfin

/-- Loop over `q, s * q, s ^ 2 * q, ...` with fuel: stops with `true` once
`(q + 1) ^ k * D < N * q ^ k`, otherwise requires `f q`. -/
def gl (k N D s : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (s * q))) fuel

theorem gl_succ (k N D s : ℕ) (f : ℕ → Bool) (fuel q : ℕ) :
    gl k N D s f (fuel + 1) q =
      cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && gl k N D s f fuel (s * q)) := rfl

theorem gl_sound (k N D s : ℕ) (f : ℕ → Bool) (hs : 1 ≤ s) : ∀ fuel q,
    gl k N D s f fuel q = true → 1 ≤ q →
    ∀ j, N * (q * s ^ j) ^ k ≤ (q * s ^ j + 1) ^ k * D → f (q * s ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [gl])
  | succ fuel ih =>
    intro q h hq j hx
    rw [gl_succ] at h
    have hqx : q ≤ q * s ^ j := Nat.le_mul_of_pos_right q (Nat.pow_pos (by omega))
    rw [stop_false k N D q (q * s ^ j) hq hqx hx, cond_false, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e : s * q * s ^ j = q * s ^ (j + 1) := by ring
      have h2 := ih (s * q) h.2 (Nat.mul_pos (by omega) (by omega)) j (by rw [e]; exact hx)
      rw [e] at h2
      exact h2

/-- Trial-division primality test for numbers below `10000`. -/
def isP (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.blt p 10000 &&
    (List.range 100).all (fun m => Nat.blt m 2 || Nat.blt p (m * m) || !(Nat.beq (p % m) 0))

theorem isP_sound (p : ℕ) (h : isP p = true) : p.Prime := by
  unfold isP at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  have h2' : 2 ≤ p := Nat.le_of_ble_eq_true h2
  have hlt' : p < 10000 := by
    rw [Nat.blt_eq] at hlt
    exact hlt
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2', fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm100 : m < 100 := by
    by_contra hc
    have hc' : 100 ≤ m := by omega
    have hsq := Nat.mul_le_mul hc' hc'
    omega
  have hchk := hall m (List.mem_range.mpr hm100)
  have hb1 : Nat.blt m 2 = false := by
    cases hh : Nat.blt m 2
    · rfl
    · rw [Nat.blt_eq] at hh; omega
  have hb2 : Nat.blt p (m * m) = false := by
    cases hh : Nat.blt p (m * m)
    · rfl
    · rw [Nat.blt_eq] at hh; omega
  have hmod : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hb1, hb2, hmod] at hchk
  simp at hchk


/-- Strictly increasing above `lo`. -/
def incrFrom (lo : ℕ) : List ℕ → Bool
  | [] => true
  | a :: l => Nat.blt lo a && incrFrom a l

theorem incrFrom_spec : ∀ (l : List ℕ) (lo : ℕ), incrFrom lo l = true →
    (∀ x ∈ l, lo < x) ∧ l.Nodup := by
  intro l
  induction l with
  | nil =>
    intro lo _
    exact ⟨fun x hx => by simp at hx, List.nodup_nil⟩
  | cons a l ih =>
    intro lo h
    simp only [incrFrom, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hlo : lo < a := by
      rw [Nat.blt_eq] at h1
      exact h1
    obtain ⟨hall, hnd⟩ := ih a h2
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlo
      · exact lt_trans hlo (hall x hx')
    · exact lt_irrefl a (hall a hmem)


/-- The odd primes below `10000`, in blocks, each with the product of its block. -/
def CH : List (ℕ × List ℕ) := [
  (112659767495915588664445118114496000675342581681178272045955,
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151]),
  (409755803441720335806747871040123167431499432548230971720145969659987441500342654571,
    [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353]),
  (1641156693284734075992109551311508615053533629196942347994896964182503960049806615273811704599,
    [359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577]),
  (2028232638247933773952507883160108849945894321858750200866518065010721311215889729594663861188426771,
    [587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811]),
  (78686598718096975055527492629864525707095742775390639366342443747310944109272691674313674358730424622461,
    [821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049]),
  (272284090281818954575128705191361237467105578317884597271385166043066940715650649689609044464538728550697109,
    [1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]),
  (309678316506666124877117189428992964670620780721762122416575064939324479043929344399004461366943982923730307451,
    [1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559]),
  (85144075213508581130204899734912176008281030894902346026081846066864234628233668528668819065607924207467182903799,
    [1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823]),
  (18806296273430071516472351063344618578461833318854062283270526118576031224205630987442384198553590928549164004511749,
    [1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089]),
  (1723055935102719366246658648011839534664610328609984930916775233125337347326070714982262982199052199036796153508329887,
    [2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371]),
  (98483153515182717420155794561645218843446679063183565125326063413621745021630239458961019330352406009413807496175832967,
    [2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663]),
  (3380535965937935724757469087505137561787569905783683156792179816428758413735377790132012835628195456150463314410113715931,
    [2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909]),
  (114005081064700348257260779573242546429962434097627328276186523508855101827341719190651576836825211408056100153860490711587,
    [2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221]),
  (2955223361990711316401043659270094761473263776220610759201386191809176350026189255583815737537200628226861066128929386611863,
    [3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]),
  (44398666516120936044344266935961271243305070904870355188745595506191024056550139446015210296483039768226767889456308840940001,
    [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779]),
  (629152755047024559003244868342518378488913701361272967368262992593952251490318343414081996156359441213554702935009389580808993,
    [3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073]),
  (7631915740185130460913659165259133782930130205611279668999642000703240960844323449672267170343407195483691600610429065812118719,
    [4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363]),
  (89677238622608071027692838792910780206034000846122099675589013207507118544564191716555538048345213228147987741109822670870860837,
    [4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663]),
  (882302320972854065305664210557313169096775517437371785077167482619203420691149891845177359387781479684836293783944811233191658307,
    [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973]),
  (6919001473792286244411878493399186469515097238210692153738356636796355722527483142689454207233253598954534765255594781374691749999,
    [4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281]),
  (56131782154601115633894976730902770899879074485510190972748734968993652420702578786345173961201911589875053278452989208538322115159,
    [5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573]),
  (350721186276904337296556720572836600439150731102850881463504749592694241804054800274214090455333114495265148418738865133085231580783,
    [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861]),
  (2108267076162521978108752039855250679282214910975695801966011544915243529615490739376770859454924349251880716803525576569320248108531,
    [5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199]),
  (11364468698546962792499515533278454659834907289327198936011426016960064716660597188570063787515913221577801847315760044777012270487967,
    [6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481]),
  (65052621431197909951525470818165859907392157320270583615301486362854490470426655246209383855699484480923056474838395715529413575818191,
    [6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803]),
  (300044777523474008532688881108964614821663906745733927605071716317371686034523545340573886517421733613325384394729748091944682038786509,
    [6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109]),
  (1541690701823007054882872163191992833044578719726218971563973234402478878852539014379329840033011688479617635842017431050204885007262313,
    [7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477]),
  (6700004794831703341984458574001016338734636973776225855498320879562953926246209856779056847427843826186556222318786716010071068761020989,
    [7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727]),
  (27531514906434622179375124115749041616266446850916960756443512547571484439103824537954315847580751998463977347874585358569595006973919333,
    [7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087]),
  (114059507884185518153684255233682475816272500450701747412972261381240478386529439477270069525477418003410147936614058722502615284902394881,
    [8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389]),
  (457161109975104610801180811326972934733549796745210042175194200399887646173395775736373765557208852072923852200845408263357938188634084847,
    [8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713]),
  (1482784042140401765443282487736303959947668284662684431887484043849572716350953352077877654835410005073867326980393433733615477655164423049,
    [8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]),
  (5140067594854149563641851365358503639150272907941439140062772393526031169987221638133223990389272151755218340325259601684698006223908996637,
    [9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341]),
  (15904250959193833901029719088369383274486971254056442610814334372494673300998021725724068892490703631533903835742059941414030373338465166013,
    [9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643]),
  (49359660340009358630028717249768223652842966532238970977868596890025612377973564371836051828914407191457191996528721052338696828830740337681,
    [9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941]),
  (988939464559,
    [9949, 9967, 9973])]

/-- All primes of the table. -/
def PLc : List ℕ := CH.flatMap (fun ch => ch.2)

theorem PLc_isP : PLc.all isP = true := by decide +kernel

theorem PLc_incr : incrFrom 0 PLc = true := by decide +kernel

theorem PLc_nodup : PLc.Nodup := (incrFrom_spec PLc 0 PLc_incr).2

/-- The primes of the table dividing `d`: only the blocks whose product is not coprime to `d` are
scanned. -/
def units (d : ℕ) : List ℕ :=
  CH.flatMap (fun ch =>
    cond (Nat.beq (Nat.gcd d ch.1) 1) [] (ch.2.filter (fun p => Nat.beq (d % p) 0)))

theorem units_sub (d : ℕ) : ∀ l : List (ℕ × List ℕ),
    (l.flatMap (fun ch =>
      cond (Nat.beq (Nat.gcd d ch.1) 1) [] (ch.2.filter (fun p => Nat.beq (d % p) 0)))).Sublist
      (l.flatMap (fun ch => ch.2)) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine List.Sublist.append ?_ ih
    cases Nat.beq (Nat.gcd d a.1) 1
    · simp only [cond_false]
      exact List.filter_sublist
    · simp only [cond_true]
      exact List.nil_sublist _

theorem units_nodup (d : ℕ) : (units d).Nodup := PLc_nodup.sublist (units_sub d CH)

theorem units_spec (d p : ℕ) (hp : p ∈ units d) : p.Prime ∧ p ∣ d := by
  have hmem : p ∈ PLc := (units_sub d CH).subset hp
  refine ⟨isP_sound p (List.all_eq_true.mp PLc_isP p hmem), ?_⟩
  unfold units at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨ch, _, hch⟩ := hp
  cases hb : Nat.beq (Nat.gcd d ch.1) 1
  · rw [hb, cond_false, List.mem_filter] at hch
    exact Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hch.2)
  · rw [hb, cond_true] at hch
    simp at hch

theorem card_primeFactors_prod (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) :
    (∏ x ∈ S, x).primeFactors.card = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcop : Nat.Coprime a (∏ x ∈ s, x) :=
      Nat.coprime_prod_right_iff.mpr (fun y hy =>
        hpair a (Finset.mem_insert_self a s) y (Finset.mem_insert_of_mem hy)
          (fun h => ha (h ▸ hy)))
    have ih' := ih (fun x hx => hpp x (Finset.mem_insert_of_mem hx))
      (fun x hx y hy hxy =>
        hpair x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff a).mp (hpp a (Finset.mem_insert_self a s))
    have ha1 : a.primeFactors.card = 1 := by
      rw [← hpk, Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton]
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.Coprime.primeFactors_mul hcop,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), ih', ha1]
    omega

/-- The demand rule: distinct primes dividing a divisor `d` of the product of `S.card` pairwise
coprime prime powers are at most `S.card` many, and if there are `S.card` of them every part is
a power of one of them. -/
theorem demand (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℕ) (hd : d ∣ ∏ x ∈ S, x) (L : List ℕ) (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p.Prime ∧ p ∣ d) :
    L.length ≤ S.card ∧ (L.length = S.card → ∀ x ∈ S, ∃ p ∈ L, ∃ k : ℕ, x = p ^ k) := by
  classical
  have hprod0 : (∏ x ∈ S, x) ≠ 0 := (Finset.prod_pos hpos).ne'
  have hsub : L.toFinset ⊆ (∏ x ∈ S, x).primeFactors := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact Nat.mem_primeFactors.mpr ⟨(hLp p hp).1, (hLp p hp).2.trans hd, hprod0⟩
  have hcardL : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL
  have hcard := card_primeFactors_prod S hpp hpair
  have hle : L.toFinset.card ≤ (∏ x ∈ S, x).primeFactors.card := Finset.card_le_card hsub
  refine ⟨by omega, fun heq x hx => ?_⟩
  have hEq : L.toFinset = (∏ x ∈ S, x).primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff x).mp (hpp x hx)
  have hpx : p ∣ x := by
    rw [← hpk]
    exact dvd_pow_self p hk.ne'
  have hpmem : p ∈ (∏ y ∈ S, y).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpx.trans (Finset.dvd_prod_of_mem (fun y => y) hx), hprod0⟩
  rw [← hEq, List.mem_toFinset] at hpmem
  exact ⟨p, hpmem, k, hpk.symm⟩


theorem mem_of_dvd_prod (L : List ℕ) (hL : ∀ s ∈ L, s.Prime) (p : ℕ) (hp : p.Prime)
    (h : p ∣ L.prod) : p ∈ L := by
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp h
  have he : p = a := (Nat.prime_dvd_prime_iff_eq hp (hL a ha)).mp hpa
  rw [he]
  exact ha

/-- The part of `d` coprime to the primes of `us` (or `1` when that part is not coprime to them). -/
def cof (d : ℕ) (us : List ℕ) : ℕ :=
  cond (Nat.beq (Nat.gcd (d / Nat.gcd d (us.prod ^ 64)) us.prod) 1)
    (d / Nat.gcd d (us.prod ^ 64)) 1

theorem cof_dvd (d : ℕ) (us : List ℕ) : cof d us ∣ d := by
  unfold cof
  cases Nat.beq (Nat.gcd (d / Nat.gcd d (us.prod ^ 64)) us.prod) 1
  · simp only [cond_false]
    exact one_dvd d
  · simp only [cond_true]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d _)

theorem cof_cop (d : ℕ) (us : List ℕ) : Nat.Coprime (cof d us) us.prod := by
  unfold cof
  cases h : Nat.beq (Nat.gcd (d / Nat.gcd d (us.prod ^ 64)) us.prod) 1
  · simp only [cond_false]
    exact Nat.coprime_one_left _
  · simp only [cond_true]
    exact Nat.eq_of_beq_eq_true h

/-- The odd primes below `100`. -/
def SPL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97]

/-- The product of the odd primes below `100`. -/
def SPP : ℕ := 1152783981972759212376551073665878035

theorem SPL_isP : SPL.all isP = true := by decide +kernel

theorem SPP_eq : SPP = SPL.prod := by decide +kernel

theorem SPL_prime : ∀ s ∈ SPL, s.Prime := fun s hs =>
  isP_sound s (List.all_eq_true.mp SPL_isP s hs)

theorem pow_dvd_log (p k s : ℕ) (hp : p.Prime) (hs : p ∣ s) :
    p ^ k ∣ s ^ Nat.log2 (p ^ k) := by
  have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
  have hne : p ^ k ≠ 0 := (pow_pos hp.pos k).ne'
  have hle : k ≤ Nat.log2 (p ^ k) := (Nat.le_log2 hne).mpr h2
  exact (pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd hs _)

theorem prime_of_dvd_pow (π p k : ℕ) (hπ : π.Prime) (hp : p.Prime) (h : π ∣ p ^ k) : π = p :=
  (Nat.prime_dvd_prime_iff_eq hπ hp).mp (hπ.dvd_of_dvd_pow h)

/-- A test passed by every prime power: its part built from the primes below `100` is trivial, or
it is a power of one of these primes. -/
def ppf (q : ℕ) : Bool :=
  Nat.beq (Nat.gcd q SPP) 1 ||
    (Nat.beq (Nat.gcd q SPP ^ Nat.log2 q % q) 0 &&
      SPL.any (fun s => Nat.beq (s ^ Nat.log2 q % q) 0))

theorem ppf_sound (q : ℕ) (hq : IsPrimePow q) : ppf q = true := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  unfold ppf
  by_cases h1 : Nat.gcd (p ^ k) SPP = 1
  · rw [h1]
    rfl
  · obtain ⟨π, hπ, hπd⟩ := Nat.exists_prime_and_dvd h1
    have hπp : π = p := prime_of_dvd_pow π p k hπ hp (hπd.trans (Nat.gcd_dvd_left _ _))
    subst hπp
    have hmem : π ∈ SPL :=
      mem_of_dvd_prod SPL SPL_prime π hπ (SPP_eq ▸ hπd.trans (Nat.gcd_dvd_right _ _))
    have ha : Nat.beq (Nat.gcd (π ^ k) SPP ^ Nat.log2 (π ^ k) % π ^ k) 0 = true := by
      rw [Nat.mod_eq_zero_of_dvd (pow_dvd_log π k _ hπ hπd)]
      rfl
    have hb : SPL.any (fun s => Nat.beq (s ^ Nat.log2 (π ^ k) % π ^ k) 0) = true := by
      rw [List.any_eq_true]
      refine ⟨π, hmem, ?_⟩
      rw [Nat.mod_eq_zero_of_dvd (pow_dvd_log π k π hπ dvd_rfl)]
      rfl
    rw [ha, hb]
    simp

/-- A test passed by every prime power: if it shares a prime with `us` it is a power of that
prime, and if it shares a prime with `c` it divides a power of `c`. -/
def pf (us : List ℕ) (c q : ℕ) : Bool :=
  (Nat.beq (Nat.gcd q us.prod) 1 || us.any (fun s => Nat.beq (s ^ Nat.log2 q % q) 0)) &&
    (Nat.beq (Nat.gcd q c) 1 || Nat.beq (c ^ Nat.log2 q % q) 0)

theorem pf_sound (us : List ℕ) (c q : ℕ) (hus : ∀ s ∈ us, s.Prime) (hq : IsPrimePow q) :
    pf us c q = true := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  unfold pf
  have h1 : (Nat.beq (Nat.gcd (p ^ k) us.prod) 1 ||
      us.any (fun s => Nat.beq (s ^ Nat.log2 (p ^ k) % p ^ k) 0)) = true := by
    by_cases h : Nat.gcd (p ^ k) us.prod = 1
    · rw [h]
      rfl
    · obtain ⟨π, hπ, hπd⟩ := Nat.exists_prime_and_dvd h
      have hπp : π = p := prime_of_dvd_pow π p k hπ hp (hπd.trans (Nat.gcd_dvd_left _ _))
      subst hπp
      have hmem : π ∈ us := mem_of_dvd_prod us hus π hπ (hπd.trans (Nat.gcd_dvd_right _ _))
      have hb : us.any (fun s => Nat.beq (s ^ Nat.log2 (π ^ k) % π ^ k) 0) = true := by
        rw [List.any_eq_true]
        refine ⟨π, hmem, ?_⟩
        rw [Nat.mod_eq_zero_of_dvd (pow_dvd_log π k π hπ dvd_rfl)]
        rfl
      rw [hb]
      simp
  have h2 : (Nat.beq (Nat.gcd (p ^ k) c) 1 || Nat.beq (c ^ Nat.log2 (p ^ k) % p ^ k) 0) = true := by
    by_cases h : Nat.gcd (p ^ k) c = 1
    · rw [h]
      rfl
    · obtain ⟨π, hπ, hπd⟩ := Nat.exists_prime_and_dvd h
      have hπp : π = p := prime_of_dvd_pow π p k hπ hp (hπd.trans (Nat.gcd_dvd_left _ _))
      subst hπp
      rw [Nat.mod_eq_zero_of_dvd (pow_dvd_log π k c hπ (hπd.trans (Nat.gcd_dvd_right _ _)))]
      simp
  rw [h1, h2]
  rfl

theorem bnd_mono (k N D a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (h : N * (b - 1) ^ k ≤ b ^ k * D) :
    N * (a - 1) ^ k ≤ a ^ k * D := by
  have hx : N * (b - 1) ^ k ≤ (b - 1 + 1) ^ k * D := by
    rwa [Nat.sub_add_cancel (by omega)]
  have hf := stop_false k N D (a - 1) (b - 1) (by omega) (by omega) hx
  rw [Nat.sub_add_cancel (by omega)] at hf
  by_contra hcon
  rw [blt_true (Nat.lt_of_not_le hcon)] at hf
  exact Bool.noConfusion hf

/-- Loop over `v, s * v, s ^ 2 * v, ...` with fuel, for the candidates `v - 1`: stops with `true`
once `v ^ k * D < N * (v - 1) ^ k`, otherwise requires `f v`. -/
def gy (k N D s : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih v => cond (Nat.blt (v ^ k * D) (N * (v - 1) ^ k)) true (f v && ih (s * v))) fuel

theorem gy_succ (k N D s : ℕ) (f : ℕ → Bool) (fuel v : ℕ) :
    gy k N D s f (fuel + 1) v =
      cond (Nat.blt (v ^ k * D) (N * (v - 1) ^ k)) true (f v && gy k N D s f fuel (s * v)) := rfl

theorem gy_sound (k N D s : ℕ) (f : ℕ → Bool) (hs : 1 ≤ s) : ∀ fuel v,
    gy k N D s f fuel v = true → 2 ≤ v →
    ∀ j, N * (v * s ^ j - 1) ^ k ≤ (v * s ^ j) ^ k * D → f (v * s ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro v h; exact absurd h (by simp [gy])
  | succ fuel ih =>
    intro v h hv j hx
    rw [gy_succ] at h
    have hvx : v ≤ v * s ^ j := Nat.le_mul_of_pos_right v (Nat.pow_pos (by omega))
    have hb := bnd_mono k N D v (v * s ^ j) hv hvx hx
    have hfalse : Nat.blt (v ^ k * D) (N * (v - 1) ^ k) = false := by
      cases hh : Nat.blt (v ^ k * D) (N * (v - 1) ^ k)
      · rfl
      · rw [Nat.blt_eq] at hh
        exact absurd hh (Nat.not_lt.mpr hb)
    rw [hfalse, cond_false, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have e : s * v * s ^ j = v * s ^ (j + 1) := by ring
      have hsv : 2 ≤ s * v := le_trans hv (Nat.le_mul_of_pos_left v (by omega))
      have h2 := ih (s * v) h.2 hsv j (by rw [e]; exact hx)
      rw [e] at h2
      exact h2

/-- Nested loops over the numbers `v * ∏ b ^ e_b` with `b` in the list: every such number `Y`
whose candidate `Y - 1` is not too large must pass `f`. -/
def sm (F k N D : ℕ) (f : ℕ → Bool) (bs : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun v => f v)
    (fun b _ ih v => gy k N D b ih F v) bs

theorem sm_cons (F k N D : ℕ) (f : ℕ → Bool) (b : ℕ) (bs : List ℕ) (v : ℕ) :
    sm F k N D f (b :: bs) v = gy k N D b (sm F k N D f bs) F v := rfl

theorem sm_sound (F k N D : ℕ) (f : ℕ → Bool) : ∀ (bs : List ℕ) (v Y : ℕ),
    sm F k N D f bs v = true → (∀ b ∈ bs, b.Prime) → 2 ≤ v → v ∣ Y → 0 < Y →
    (∀ π : ℕ, π.Prime → π ∣ Y / v → π ∈ bs) → N * (Y - 1) ^ k ≤ Y ^ k * D → f Y = true := by
  intro bs
  induction bs with
  | nil =>
    intro v Y h _ _ hvY _ hpr _
    have h1 : Y / v = 1 :=
      Nat.eq_one_iff_not_exists_prime_dvd.mpr (fun π hπ hd => by simpa using hpr π hπ hd)
    have hY : Y = v := by
      have h2 := Nat.div_mul_cancel hvY
      rw [h1, one_mul] at h2
      exact h2.symm
    rw [hY]
    exact h
  | cons b bs ih =>
    intro v Y h hbs hv hvY hY hpr hbnd
    rw [sm_cons] at h
    have hb : b.Prime := hbs b List.mem_cons_self
    have hv0 : 0 < v := by omega
    have hn0 : Y / v ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hY hvY) hv0).ne'
    have hdec : b ^ (Y / v).factorization b * (Y / v / b ^ (Y / v).factorization b) = Y / v :=
      Nat.ordProj_mul_ordCompl_eq_self (Y / v) b
    have hYv : v * (Y / v) = Y := Nat.mul_div_cancel' hvY
    have hYe : Y = v * b ^ (Y / v).factorization b * (Y / v / b ^ (Y / v).factorization b) := by
      rw [mul_assoc, hdec, hYv]
    have hv'Y : v * b ^ (Y / v).factorization b ∣ Y := ⟨_, hYe⟩
    have hv'le : v * b ^ (Y / v).factorization b ≤ Y := Nat.le_of_dvd hY hv'Y
    have hv' : 2 ≤ v * b ^ (Y / v).factorization b :=
      le_trans hv (Nat.le_mul_of_pos_right v (pow_pos hb.pos _))
    have hbnd' := bnd_mono k N D _ Y hv' hv'le hbnd
    have hg := gy_sound k N D b (sm F k N D f bs) hb.one_lt.le F v h hv
      ((Y / v).factorization b) hbnd'
    have hq : Y / (v * b ^ (Y / v).factorization b) = Y / v / b ^ (Y / v).factorization b := by
      rw [Nat.div_div_eq_div_mul]
    refine ih (v * b ^ (Y / v).factorization b) Y hg
      (fun c hc => hbs c (List.mem_cons_of_mem _ hc)) hv' hv'Y hY ?_ hbnd
    intro π hπ hd
    rw [hq] at hd
    have hd2 : π ∣ Y / v := hd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (Y / v) b))
    rcases List.mem_cons.mp (hpr π hπ hd2) with hπb | hmem
    · rw [hπb] at hd
      exact absurd hd (Nat.not_dvd_ordCompl hb hn0)
    · exact hmem

/-- Loop over the multiples `c * t` for `t = top - n`, `n = fuel - 1, ..., 0`. -/
def lpcT (k N D c : ℕ) (f : ℕ → Bool) (top : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) false
    (fun n ih => cond (Nat.blt ((c * (top - n) + 1) ^ k * D) (N * (c * (top - n)) ^ k)) true
      (f (c * (top - n)) && ih))

theorem lpcT_succ (k N D c : ℕ) (f : ℕ → Bool) (top n : ℕ) :
    lpcT k N D c f top (n + 1) =
      cond (Nat.blt ((c * (top - n) + 1) ^ k * D) (N * (c * (top - n)) ^ k)) true
        (f (c * (top - n)) && lpcT k N D c f top n) := rfl

theorem lpcT_sound (k N D c : ℕ) (f : ℕ → Bool) (top : ℕ) (hc : 1 ≤ c) : ∀ fuel,
    lpcT k N D c f top fuel = true → fuel ≤ top →
    ∀ t, top + 1 - fuel ≤ t → N * (c * t) ^ k ≤ (c * t + 1) ^ k * D → f (c * t) = true := by
  intro fuel
  induction fuel with
  | zero => intro h; exact absurd h (by simp [lpcT])
  | succ n ih =>
    intro h hle t hqt hx
    rw [lpcT_succ] at h
    have hq1 : 1 ≤ c * (top - n) := Nat.mul_pos (by omega) (by omega)
    have hqt' : top - n ≤ t := by omega
    have hqx : c * (top - n) ≤ c * t := Nat.mul_le_mul_left c hqt'
    rw [stop_false k N D (c * (top - n)) (c * t) hq1 hqx hx, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hqt' with heq | hlt
    · rw [← heq]
      exact h.1
    · exact ih h.2 (by omega) t (by omega) hx

theorem pow_of_dvd (x p : ℕ) (hx : IsPrimePow x) (hp : p.Prime) (h : p ∣ x) :
    ∃ j : ℕ, x = p ^ j := by
  obtain ⟨q, j, hq, _, rfl⟩ := (isPrimePow_nat_iff x).mp hx
  have he : p = q := prime_of_dvd_pow p q j hp hq h
  exact ⟨j, by rw [he]⟩

/-- The demand rule with a cofactor `c` coprime to the listed primes: it accounts for one more
part, and when all parts are accounted for the remaining one is a multiple of `c`. -/
theorem demand_cof (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℕ) (hd : d ∣ ∏ x ∈ S, x) (L : List ℕ) (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p.Prime ∧ p ∣ d) (c : ℕ) (hc : c ∣ d) (hcop : Nat.Coprime c L.prod)
    (hc1 : c ≠ 1) :
    L.length + 1 ≤ S.card ∧
      (L.length + 1 = S.card → ∀ x ∈ S, (∃ p ∈ L, ∃ k : ℕ, x = p ^ k) ∨ c ∣ x) := by
  classical
  obtain ⟨π, hπ, hπc⟩ := Nat.exists_prime_and_dvd hc1
  have hπL : π ∉ L := by
    intro hmem
    have h2 : π ∣ Nat.gcd c L.prod := Nat.dvd_gcd hπc (List.dvd_prod hmem)
    rw [hcop] at h2
    exact hπ.one_lt.ne' (Nat.dvd_one.mp h2)
  obtain ⟨hlen, hfull⟩ := demand S hpp hpair hpos d hd (π :: L)
    (List.nodup_cons.mpr ⟨hπL, hL⟩)
    (fun p hp => by
      rcases List.mem_cons.mp hp with hpe | hp'
      · rw [hpe]
        exact ⟨hπ, hπc.trans hc⟩
      · exact hLp p hp')
  simp only [List.length_cons] at hlen hfull
  refine ⟨hlen, fun heq x hx => ?_⟩
  obtain ⟨p, hpm, k, hxk⟩ := hfull heq x hx
  rcases List.mem_cons.mp hpm with hpe | hp'
  · right
    have hk : k ≠ 0 := by
      rintro rfl
      have h1 := hpp x hx
      rw [hxk, pow_zero] at h1
      exact not_isPrimePow_one h1
    have hπx : π ∣ x := by
      rw [hxk, hpe]
      exact dvd_pow_self π hk
    have hcopE : Nat.Coprime c (∏ y ∈ S.erase x, y) := by
      refine Nat.coprime_prod_right_iff.mpr (fun y hy => ?_)
      have hyS := Finset.mem_of_mem_erase hy
      obtain ⟨q, hqm, j, hyj⟩ := hfull heq y hyS
      rcases List.mem_cons.mp hqm with hqe | hq'
      · exfalso
        have hj : j ≠ 0 := by
          rintro rfl
          have h1 := hpp y hyS
          rw [hyj, pow_zero] at h1
          exact not_isPrimePow_one h1
        have hπy : π ∣ y := by
          rw [hyj, hqe]
          exact dvd_pow_self π hj
        have h3 : π ∣ Nat.gcd y x := Nat.dvd_gcd hπy hπx
        rw [hpair y hyS x hx (Finset.ne_of_mem_erase hy)] at h3
        exact hπ.one_lt.ne' (Nat.dvd_one.mp h3)
      · rw [hyj]
        exact Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right (List.dvd_prod hq') hcop)
    have hcS : c ∣ x * ∏ y ∈ S.erase x, y := by
      rw [Finset.mul_prod_erase S (fun y => y) hx]
      exact hc.trans hd
    exact hcopE.dvd_of_dvd_mul_right hcS
  · left
    exact ⟨p, hp', k, hxk⟩

/-- With one prime fewer than parts, a part divisible by none of the listed primes leaves only
powers of the listed primes. -/
theorem demand_one (S : Finset ℕ) (hpp : ∀ x ∈ S, IsPrimePow x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpos : ∀ x ∈ S, 0 < x)
    (d : ℕ) (hd : d ∣ ∏ x ∈ S, x) (L : List ℕ) (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p.Prime ∧ p ∣ d) (hlen : L.length + 1 = S.card) (x : ℕ) (hx : x ∈ S)
    (hxn : ∀ p ∈ L, ¬ p ∣ x) : ∀ y ∈ S.erase x, ∃ p ∈ L, ∃ k : ℕ, y = p ^ k := by
  classical
  have hcardE : (S.erase x).card = L.length := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨_, hfull⟩ := demand (S.erase x) (fun y hy => hpp y (Finset.mem_of_mem_erase hy))
    (fun y hy z hz hyz => hpair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
    (fun y hy => hpos y (Finset.mem_of_mem_erase hy)) (∏ y ∈ S.erase x, y) dvd_rfl L hL
    (fun p hp => by
      refine ⟨(hLp p hp).1, ?_⟩
      have h1 : p ∣ x * ∏ y ∈ S.erase x, y := by
        rw [Finset.mul_prod_erase S (fun y => y) hx]
        exact (hLp p hp).2.trans hd
      rcases ((hLp p hp).1.dvd_mul).mp h1 with h2 | h2
      · exact absurd h2 (hxn p hp)
      · exact h2)
  exact hfull hcardE.symm

/-- One block of a plain loop: `q = top - n` for `n = fuel - 1, ..., 0`; an exhausted block is
accepted, the next block continues. -/
def blk (k N D : ℕ) (f : ℕ → Bool) (top : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun n ih => cond (Nat.blt ((top - n + 1) ^ k * D) (N * (top - n) ^ k)) true
      (f (top - n) && ih))

theorem blk_succ (k N D : ℕ) (f : ℕ → Bool) (top n : ℕ) :
    blk k N D f top (n + 1) =
      cond (Nat.blt ((top - n + 1) ^ k * D) (N * (top - n) ^ k)) true
        (f (top - n) && blk k N D f top n) := rfl

theorem blk_sound (k N D : ℕ) (f : ℕ → Bool) (top : ℕ) : ∀ fuel,
    blk k N D f top fuel = true → fuel ≤ top →
    ∀ x, top + 1 - fuel ≤ x → x ≤ top → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ x h1 h2
    omega
  | succ n ih =>
    intro h hle x hqx hxt hx
    rw [blk_succ] at h
    have hq1 : 1 ≤ top - n := by omega
    have hqx' : top - n ≤ x := by omega
    rw [stop_false k N D (top - n) x hq1 hqx' hx, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hqx' with heq | hlt
    · rw [← heq]
      exact h.1
    · exact ih h.2 (by omega) x (by omega) hxt hx

/-- Plain loop over `q = m, m + 1, ...` in `nb` blocks of `512`; the stop test is also applied to
the first value of each block, so the evaluation never nests deeper than a block plus the number
of blocks. When the blocks are exhausted the result is `e`: `false` for a complete loop, `true`
for a loop over the range `[m, m + 512 * nb)` only. -/
def lpB (e : Bool) (k N D : ℕ) (f : ℕ → Bool) (m nb : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) e
    (fun n ih =>
      cond (Nat.blt ((m + 512 * (nb - 1 - n) + 1) ^ k * D) (N * (m + 512 * (nb - 1 - n)) ^ k)) true
        (blk k N D f (m + 512 * (nb - 1 - n) + 511) 512 && ih))

theorem lpB_zero (e : Bool) (k N D : ℕ) (f : ℕ → Bool) (m nb : ℕ) :
    lpB e k N D f m nb 0 = e := rfl

theorem lpB_succ (e : Bool) (k N D : ℕ) (f : ℕ → Bool) (m nb n : ℕ) :
    lpB e k N D f m nb (n + 1) =
      cond (Nat.blt ((m + 512 * (nb - 1 - n) + 1) ^ k * D) (N * (m + 512 * (nb - 1 - n)) ^ k)) true
        (blk k N D f (m + 512 * (nb - 1 - n) + 511) 512 && lpB e k N D f m nb n) := rfl

theorem lpB_sound (e : Bool) (k N D : ℕ) (f : ℕ → Bool) (m nb : ℕ) (hm : 1 ≤ m) : ∀ n, n ≤ nb →
    lpB e k N D f m nb n = true →
    ∀ x, m + 512 * (nb - n) ≤ x → (e = true → x < m + 512 * nb) →
      N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro n
  induction n with
  | zero =>
    intro _ h x hqx hcap _
    rw [lpB_zero] at h
    have h1 := hcap h
    omega
  | succ n ih =>
    intro hle h x hqx hcap hx
    rw [lpB_succ] at h
    have hq1 : 1 ≤ m + 512 * (nb - 1 - n) := by omega
    have hqx' : m + 512 * (nb - 1 - n) ≤ x := by omega
    rw [stop_false k N D (m + 512 * (nb - 1 - n)) x hq1 hqx' hx, cond_false,
      Bool.and_eq_true] at h
    by_cases hin : x ≤ m + 512 * (nb - 1 - n) + 511
    · exact blk_sound k N D f (m + 512 * (nb - 1 - n) + 511) 512 h.1 (by omega) x (by omega) hin hx
    · exact ih (by omega) h.2 x (by omega) hcap hx

/-- Candidate part `q`: recurse if it is coprime to `P` and passes the valuation rule. -/
def cand (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P N D q : ℕ) : Bool :=
  cond (Nat.beq (Nat.gcd q P) 1 &&
      Nat.beq (Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q)) 1)
    (ih (P * q) (q + 1) (N * q) (D * (q + 1))) true

theorem cand_ok (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P N D q : ℕ) (h : cand ih P N D q = true)
    (h1 : Nat.gcd q P = 1)
    (h2 : Nat.gcd (D * (q + 1) / Nat.gcd (D * (q + 1)) (N * q)) (P * q) = 1) :
    ih (P * q) (q + 1) (N * q) (D * (q + 1)) = true := by
  unfold cand at h
  rw [h1, h2] at h
  simp only [Nat.beq_refl, Bool.and_self, cond_true] at h
  exact h

/-- Candidates that are powers of the demanded primes. -/
def glA (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ) : Bool :=
  us.all (fun s => gl k N D s (fun q => cond (Nat.ble m q) (cand ih P N D q) true) F s)

theorem glA_ok (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ)
    (h : glA F k ih P m N D us = true) (hus : ∀ p ∈ us, p.Prime) (x : ℕ) (hxpp : IsPrimePow x)
    (hxm : m ≤ x) (hbound : N * x ^ k ≤ (x + 1) ^ k * D) (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (hx : ∃ p ∈ us, ∃ j : ℕ, x = p ^ j) : ih (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  obtain ⟨p, hpL, j, hxj⟩ := hx
  unfold glA at h
  rw [List.all_eq_true] at h
  have hj : j ≠ 0 := by
    rintro rfl
    rw [hxj, pow_zero] at hxpp
    exact not_isPrimePow_one hxpp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_succ_of_ne_zero hj
  have hp1 : 1 ≤ p := (hus p hpL).one_lt.le
  have hx' : x = p * p ^ i := by rw [hxj, pow_succ']
  have hbound' : N * (p * p ^ i) ^ k ≤ (p * p ^ i + 1) ^ k * D := by
    rw [← hx']
    exact hbound
  have hcf := gl_sound k N D p _ hp1 F p (h p hpL) hp1 i hbound'
  rw [← hx'] at hcf
  simp only [Nat.ble_eq_true_of_le hxm, cond_true] at hcf
  exact cand_ok ih P N D x hcf hc1 hval

/-- Candidates in a plain loop, with the prime-power filters. -/
def plA (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ) (c : ℕ) :
    Bool :=
  lpB e k N D (fun q => cond (ppf q && pf us c q) (cand ih P N D q) true) m nb nb

theorem plA_ok (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ)
    (c : ℕ) (h : plA e nb k ih P m N D us c = true) (hm : 1 ≤ m) (hus : ∀ p ∈ us, p.Prime) (x : ℕ)
    (hcap : e = true → x < m + 512 * nb)
    (hxpp : IsPrimePow x) (hxm : m ≤ x) (hbound : N * x ^ k ≤ (x + 1) ^ k * D)
    (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1) :
    ih (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  unfold plA at h
  have hf := lpB_sound e k N D _ m nb hm nb le_rfl h x (by omega) hcap hbound
  simp only [ppf_sound x hxpp, pf_sound us c x hus hxpp, Bool.and_self, cond_true] at hf
  exact cand_ok ih P N D x hf hc1 hval

/-- Candidates that are multiples of the cofactor. -/
def mlA (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D c : ℕ) : Bool :=
  lpcT k N D c
    (fun q => cond (Nat.ble m q && Nat.beq (c ^ Nat.log2 q % q) 0) (cand ih P N D q) true)
    F F

theorem mlA_ok (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D c : ℕ)
    (h : mlA F k ih P m N D c = true) (hcne : c ≠ 1) (x : ℕ)
    (hxpp : IsPrimePow x) (hxm : m ≤ x) (hbound : N * x ^ k ≤ (x + 1) ^ k * D)
    (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (hcx : c ∣ x) : ih (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  obtain ⟨p, j, hp, _, hpj⟩ := (isPrimePow_nat_iff x).mp hxpp
  have hx0 : 0 < x := by
    rw [← hpj]
    exact pow_pos hp.pos j
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcx hx0
  have hpc : p ∣ c := by
    obtain ⟨i, _, hci⟩ := (Nat.dvd_prime_pow hp).mp (hpj ▸ hcx)
    have hi : i ≠ 0 := by
      rintro rfl
      exact hcne (by rw [hci, pow_zero])
    rw [hci]
    exact dvd_pow_self p hi
  have hmod : c ^ Nat.log2 x % x = 0 := by
    rw [← hpj]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_log p j c hp hpc)
  obtain ⟨t, ht⟩ := hcx
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht
      omega
    · exact h0
  unfold mlA at h
  have hbound' : N * (c * t) ^ k ≤ (c * t + 1) ^ k * D := by
    rw [← ht]
    exact hbound
  have hf := lpcT_sound k N D c _ F hc0 F h le_rfl t (by omega) hbound'
  rw [← ht] at hf
  simp only [Nat.ble_eq_true_of_le hxm, hmod, Nat.beq_refl, Bool.and_self, cond_true] at hf
  exact cand_ok ih P N D x hf hc1 hval

/-- The numerator, in lowest terms, is a product of `2` and primes of the table. -/
def smok (N D : ℕ) : Bool :=
  Nat.beq (N / Nat.gcd D N /
    Nat.gcd (N / Nat.gcd D N) ((2 * (units (N / Nat.gcd D N)).prod) ^ 256)) 1

theorem smok_spec (N D : ℕ) (h : smok N D = true) (π : ℕ) (hπ : π.Prime)
    (hd : π ∣ N / Nat.gcd D N) : π = 2 ∨ π ∈ units (N / Nat.gcd D N) := by
  unfold smok at h
  have h1 := Nat.eq_of_beq_eq_true h
  have h2 := Nat.div_mul_cancel
    (Nat.gcd_dvd_left (N / Nat.gcd D N) ((2 * (units (N / Nat.gcd D N)).prod) ^ 256))
  rw [h1, one_mul] at h2
  have h3 : N / Nat.gcd D N ∣ (2 * (units (N / Nat.gcd D N)).prod) ^ 256 := by
    have h4 := Nat.gcd_dvd_right (N / Nat.gcd D N) ((2 * (units (N / Nat.gcd D N)).prod) ^ 256)
    rwa [h2] at h4
  have h5 : π ∣ 2 * (units (N / Nat.gcd D N)).prod := hπ.dvd_of_dvd_pow (hd.trans h3)
  rcases (hπ.dvd_mul).mp h5 with h6 | h6
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hπ Nat.prime_two).mp h6)
  · exact Or.inr (mem_of_dvd_prod _ (fun s hs => (units_spec _ s hs).1) π hπ h6)

/-- Candidates `v - 1` with `v` built from `2`, the demanded primes and the primes of the
numerator. -/
def smA (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ) : Bool :=
  sm F k N D (fun v => cond (Nat.ble m (v - 1) && (ppf (v - 1) && pf us 1 (v - 1)))
      (cand ih P N D (v - 1)) true)
    (2 :: (us ++ units (N / Nat.gcd D N))) 2

theorem smA_ok (F k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ)
    (h : smA F k ih P m N D us = true) (hus : ∀ p ∈ us, p.Prime) (x : ℕ) (hxpp : IsPrimePow x)
    (hxm : m ≤ x) (hxodd : x % 2 = 1) (hbound : N * x ^ k ≤ (x + 1) ^ k * D)
    (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (hpr : ∀ π : ℕ, π.Prime → π ∣ x + 1 → π ∈ 2 :: (us ++ units (N / Nat.gcd D N))) :
    ih (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  unfold smA at h
  have hbs : ∀ b ∈ 2 :: (us ++ units (N / Nat.gcd D N)), b.Prime := by
    intro b hb
    rcases List.mem_cons.mp hb with hb2 | hb'
    · rw [hb2]
      exact Nat.prime_two
    · rcases List.mem_append.mp hb' with h1 | h1
      · exact hus b h1
      · exact (units_spec _ b h1).1
  have h2 : 2 ∣ x + 1 := by omega
  have hbnd : N * (x + 1 - 1) ^ k ≤ (x + 1) ^ k * D := by
    rw [Nat.add_sub_cancel]
    exact hbound
  have hf := sm_sound F k N D _ _ 2 (x + 1) h hbs le_rfl h2 (by omega)
    (fun π hπ hd => hpr π hπ (hd.trans (Nat.div_dvd_of_dvd h2))) hbnd
  simp only [Nat.add_sub_cancel, Nat.ble_eq_true_of_le hxm, ppf_sound x hxpp,
    pf_sound us 1 x hus hxpp, Bool.and_self, cond_true] at hf
  exact cand_ok ih P N D x hf hc1 hval

/-- The rules at a node with `k ≥ 2` parts left: `us` are the demanded primes of the table and `c`
is the cofactor of the reduced denominator. -/
def node (F : ℕ) (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) (us : List ℕ)
    (c : ℕ) : Bool :=
  cond (Nat.beq c 1)
    (cond (Nat.blt k us.length) true
      (cond (Nat.beq us.length k) (glA F k ih P m N D us)
        (cond (Nat.beq (us.length + 1) k)
          (cond (smok N D) (glA F k ih P m N D us && smA F k ih P m N D us) (plA e nb k ih P m N D us c))
          (plA e nb k ih P m N D us c))))
    (cond (Nat.blt k (us.length + 1)) true
      (cond (Nat.beq (us.length + 1) k) (glA F k ih P m N D us && mlA F k ih P m N D c)
        (plA e nb k ih P m N D us c)))

theorem node_sound (F : ℕ) (e : Bool) (nb k : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ)
    (hD : 0 < D) (hm : 1 ≤ m)
    (S : Finset ℕ) (hcard : S.card = k) (hmS : ∀ x ∈ S, m ≤ x) (hodd : ∀ x ∈ S, x % 2 = 1)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) (hpp : ∀ x ∈ S, IsPrimePow x)
    (heq : (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x)
    (h : node F e nb k ih P m N D (units (D / Nat.gcd D N))
      (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) = true)
    (x : ℕ) (hxS : x ∈ S) (hcap : e = true → x < m + 512 * nb)
    (hbound : N * x ^ k ≤ (x + 1) ^ k * D) (hc1 : Nat.gcd x P = 1)
    (hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1)
    (heq' : (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) = (N * x) * ∏ y ∈ S.erase x, y) :
    ih (P * x) (x + 1) (N * x) (D * (x + 1)) = true := by
  classical
  have hposS : ∀ y ∈ S, 0 < y := fun y hy => by
    have := hmS y hy
    omega
  have hxm : m ≤ x := hmS x hxS
  have hxpp : IsPrimePow x := hpp x hxS
  have hdS : D / Nat.gcd D N ∣ ∏ y ∈ S, y := red_dvd D N _ _ hD heq
  have husP : ∀ p ∈ units (D / Nat.gcd D N), p.Prime ∧ p ∣ D / Nat.gcd D N :=
    fun p hp => units_spec _ p hp
  have hus : ∀ p ∈ units (D / Nat.gcd D N), p.Prime := fun p hp => (husP p hp).1
  have hnd : (units (D / Nat.gcd D N)).Nodup := units_nodup _
  unfold node at h
  by_cases hcof : cof (D / Nat.gcd D N) (units (D / Nat.gcd D N)) = 1
  · rw [hcof] at h
    simp only [Nat.beq_refl, cond_true] at h
    obtain ⟨hlen, hfull⟩ := demand S hpp hpair hposS _ hdS _ hnd husP
    rw [hcard] at hlen hfull
    have hblt : Nat.blt k (units (D / Nat.gcd D N)).length = false := by
      cases hh : Nat.blt k (units (D / Nat.gcd D N)).length
      · rfl
      · rw [Nat.blt_eq] at hh
        omega
    rw [hblt, cond_false] at h
    cases hbeq : Nat.beq (units (D / Nat.gcd D N)).length k
    · rw [hbeq, cond_false] at h
      have hplain : plA e nb k ih P m N D (units (D / Nat.gcd D N)) 1 = true →
          ih (P * x) (x + 1) (N * x) (D * (x + 1)) = true := fun hp =>
        plA_ok e nb k ih P m N D _ 1 hp hm hus x hcap hxpp hxm hbound hc1 hval
      cases hb1 : Nat.beq ((units (D / Nat.gcd D N)).length + 1) k
      · rw [hb1, cond_false] at h
        exact hplain h
      · rw [hb1, cond_true] at h
        cases hs : smok N D
        · rw [hs, cond_false] at h
          exact hplain h
        · rw [hs, cond_true, Bool.and_eq_true] at h
          by_cases hx : ∃ p ∈ units (D / Nat.gcd D N), p ∣ x
          · obtain ⟨p, hpL, hpx⟩ := hx
            obtain ⟨j, hj⟩ := pow_of_dvd x p hxpp (hus p hpL) hpx
            exact glA_ok F k ih P m N D _ h.1 hus x hxpp hxm hbound hc1 hval ⟨p, hpL, j, hj⟩
          · have hxn : ∀ p ∈ units (D / Nat.gcd D N), ¬ p ∣ x :=
              fun p hp hpx => hx ⟨p, hp, hpx⟩
            have hothers := demand_one S hpp hpair hposS _ hdS _ hnd husP
              (by rw [hcard]; exact Nat.eq_of_beq_eq_true hb1) x hxS hxn
            refine smA_ok F k ih P m N D _ h.2 hus x hxpp hxm (hodd x hxS) hbound hc1 hval ?_
            intro π hπ hπx
            have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
            have hDg : D / Nat.gcd D N * Nat.gcd D N = D :=
              Nat.div_mul_cancel (Nat.gcd_dvd_left D N)
            have hNg : N / Nat.gcd D N * Nat.gcd D N = N :=
              Nat.div_mul_cancel (Nat.gcd_dvd_right D N)
            have e1 : Nat.gcd D N *
                ((∏ y ∈ S.erase x, (1 + y)) * (D / Nat.gcd D N) * (x + 1)) =
                Nat.gcd D N * (N / Nat.gcd D N * x * ∏ y ∈ S.erase x, y) := by
              calc Nat.gcd D N * ((∏ y ∈ S.erase x, (1 + y)) * (D / Nat.gcd D N) * (x + 1))
                  = (∏ y ∈ S.erase x, (1 + y)) *
                      ((D / Nat.gcd D N * Nat.gcd D N) * (x + 1)) := by ring
                _ = (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) := by rw [hDg]
                _ = (N * x) * ∏ y ∈ S.erase x, y := heq'
                _ = ((N / Nat.gcd D N * Nat.gcd D N) * x) * ∏ y ∈ S.erase x, y := by rw [hNg]
                _ = Nat.gcd D N * (N / Nat.gcd D N * x * ∏ y ∈ S.erase x, y) := by ring
            have e2 := Nat.eq_of_mul_eq_mul_left hg e1
            have e3 : x + 1 ∣ x * (N / Nat.gcd D N * ∏ y ∈ S.erase x, y) := by
              have e3' := Dvd.intro_left _ e2
              rwa [show N / Nat.gcd D N * x * ∏ y ∈ S.erase x, y =
                x * (N / Nat.gcd D N * ∏ y ∈ S.erase x, y) by ring] at e3'
            have hcop : Nat.Coprime (x + 1) x := by
              have g1 : Nat.gcd (x + 1) x ∣ x + 1 := Nat.gcd_dvd_left _ _
              have g2 : Nat.gcd (x + 1) x ∣ x := Nat.gcd_dvd_right _ _
              exact Nat.dvd_one.mp ((Nat.dvd_add_right g2).mp g1)
            have e4 : x + 1 ∣ N / Nat.gcd D N * ∏ y ∈ S.erase x, y :=
              hcop.dvd_of_dvd_mul_left e3
            rcases (hπ.dvd_mul).mp (hπx.trans e4) with h5 | h5
            · rcases smok_spec N D hs π hπ h5 with h6 | h6
              · rw [h6]
                exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ h6)
            · obtain ⟨y, hy, hπy⟩ := (Prime.dvd_finset_prod_iff hπ.prime _).mp h5
              obtain ⟨p, hpL, j, hyj⟩ := hothers y hy
              rw [hyj] at hπy
              have hπp : π = p := prime_of_dvd_pow π p j hπ (hus p hpL) hπy
              rw [hπp]
              exact List.mem_cons_of_mem _ (List.mem_append_left _ hpL)
    · rw [hbeq, cond_true] at h
      exact glA_ok F k ih P m N D _ h hus x hxpp hxm hbound hc1 hval
        (hfull (Nat.eq_of_beq_eq_true hbeq) x hxS)
  · have hb : Nat.beq (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) 1 = false := by
      cases hh : Nat.beq (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))) 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) hcof
    rw [hb, cond_false] at h
    obtain ⟨hlen, hfull⟩ := demand_cof S hpp hpair hposS _ hdS _ hnd husP _ (cof_dvd _ _)
      (cof_cop _ _) hcof
    rw [hcard] at hlen hfull
    have hblt : Nat.blt k ((units (D / Nat.gcd D N)).length + 1) = false := by
      cases hh : Nat.blt k ((units (D / Nat.gcd D N)).length + 1)
      · rfl
      · rw [Nat.blt_eq] at hh
        omega
    rw [hblt, cond_false] at h
    cases hbeq : Nat.beq ((units (D / Nat.gcd D N)).length + 1) k
    · rw [hbeq, cond_false] at h
      exact plA_ok e nb k ih P m N D _ _ h hm hus x hcap hxpp hxm hbound hc1 hval
    · rw [hbeq, cond_true, Bool.and_eq_true] at h
      rcases hfull (Nat.eq_of_beq_eq_true hbeq) x hxS with hx | hx
      · exact glA_ok F k ih P m N D _ h.1 hus x hxpp hxm hbound hc1 hval hx
      · exact mlA_ok F k ih P m N D _ h.2 hcof x hxpp hxm hbound hc1 hval hx

/-- One level of the search with `r + 1` parts left; the recursive calls go through `g`. The
plain loop is complete when `e = false` and restricted to `[m, m + 512 * nb)` when `e = true`. -/
def body (X F : ℕ) (e : Bool) (nb r : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool) (P m N D : ℕ) : Bool :=
  cond (Nat.ble N D) true
    (cond (Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0) true
      (cond (Nat.beq r 0) (last X P m N D)
        (node F e nb (r + 1) g P m N D (units (D / Nat.gcd D N))
          (cof (D / Nat.gcd D N) (units (D / Nat.gcd D N))))))

/-- The search with `r` odd prime-power parts left, all at least `m` and coprime to `P`, whose
shifted product over their product must equal `N / D`. It returns `true` when every solution has
full product `X`. -/
def srch (X F : ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun P _ N D => cond (Nat.beq N D) (Nat.beq P X) true)
    (fun r ih P m N D => body X F false F r ih P m N D) r

theorem srch_zero (X F P m N D : ℕ) :
    srch X F 0 P m N D = cond (Nat.beq N D) (Nat.beq P X) true := rfl

theorem srch_succ (X F r P m N D : ℕ) :
    srch X F (r + 1) P m N D = body X F false F r (srch X F r) P m N D := rfl

/-- What a state with `r` parts left must guarantee: every solution has full product `X`. -/
def Good (X r P m N D : ℕ) : Prop :=
  0 < D → 1 ≤ m → ∀ S : Finset ℕ, S.card = r → (∀ x ∈ S, m ≤ x) → (∀ x ∈ S, x % 2 = 1) →
    (∀ x ∈ S, Nat.Coprime x P) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y) →
    (∀ x ∈ S, IsPrimePow x) →
    (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x → P * ∏ x ∈ S, x = X

theorem ratio_le (S : Finset ℕ) (x : ℕ) (hx : ∀ y ∈ S, x ≤ y) :
    (∏ y ∈ S, (1 + y)) * x ^ S.card ≤ (1 + x) ^ S.card * ∏ y ∈ S, y := by
  have h : ∀ y ∈ S, (1 + y) * x ≤ (1 + x) * y := fun y hy => by nlinarith [hx y hy]
  calc (∏ y ∈ S, (1 + y)) * x ^ S.card = ∏ y ∈ S, ((1 + y) * x) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∏ y ∈ S, ((1 + x) * y) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h
    _ = (1 + x) ^ S.card * ∏ y ∈ S, y := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]


/-- One level of the search is sound, whatever function `g` makes the recursive calls, as long
as `g` is sound. With `e = true` only the solutions with a part below `m + 512 * nb` are covered. -/
theorem step_sound (X F : ℕ) (e : Bool) (nb r : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m N D : ℕ, g P m N D = true → Good X r P m N D) (P m N D : ℕ)
    (h : body X F e nb r g P m N D = true) (hD : 0 < D) (hm : 1 ≤ m) (S : Finset ℕ)
    (hcard : S.card = r + 1) (hmS : ∀ x ∈ S, m ≤ x) (hodd : ∀ x ∈ S, x % 2 = 1)
    (hcopP : ∀ x ∈ S, Nat.Coprime x P) (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y)
    (hpp : ∀ x ∈ S, IsPrimePow x) (heq : (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x)
    (hcap : e = true → ∃ x ∈ S, x < m + 512 * nb) : P * ∏ x ∈ S, x = X := by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hposS : ∀ x ∈ S, 0 < x := fun x hx => by
      have := hmS x hx
      omega
    have hprod_pos : 0 < ∏ x ∈ S, x := Finset.prod_pos hposS
    have hND : D < N := by
      by_contra hcon
      have hle : N ≤ D := by omega
      have h1 : ∏ x ∈ S, x < ∏ x ∈ S, (1 + x) :=
        Finset.prod_lt_prod_of_nonempty hposS (fun x _ => by omega) hne
      have h2 : N * ∏ x ∈ S, x ≤ D * ∏ x ∈ S, x := Nat.mul_le_mul_right _ hle
      have h3 : D * ∏ x ∈ S, x < D * ∏ x ∈ S, (1 + x) := Nat.mul_lt_mul_of_pos_left h1 hD
      have h4 : (∏ x ∈ S, (1 + x)) * D = D * ∏ x ∈ S, (1 + x) := Nat.mul_comm _ _
      omega
    unfold body at h
    have hble : Nat.ble N D = false := by
      cases hh : Nat.ble N D
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hh) (by omega)
    rw [hble, cond_false] at h
    have h2pow : 2 ^ (r + 1) ∣ ∏ x ∈ S, (1 + x) := by
      have h2c : ∏ _x ∈ S, 2 ∣ ∏ x ∈ S, (1 + x) :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun x hx => by
          have := hodd x hx
          omega)
      rwa [Finset.prod_const, hcard] at h2c
    obtain ⟨M, hM⟩ := h2pow
    have hoddprod : (∏ x ∈ S, x) % 2 = 1 :=
      Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
        (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
          rw [Nat.mul_mod, ha, hb])
        (show 1 % 2 = 1 by rfl) (fun x hx => hodd x hx)
    have hV : D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N ∣ ∏ x ∈ S, x :=
      red_dvd (D * 2 ^ (r + 1)) N (∏ x ∈ S, x) M (Nat.mul_pos hD (by positivity)) (by
        rw [← heq, hM]
        ring)
    have hVodd : D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2 = 1 := by
      obtain ⟨c, hc⟩ := hV
      rw [hc, Nat.mul_mod] at hoddprod
      rcases Nat.mod_two_eq_zero_or_one (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N) with
        h0 | h1
      · rw [h0] at hoddprod
        simp at hoddprod
      · exact h1
    have hbV : Nat.beq (D * 2 ^ (r + 1) / Nat.gcd (D * 2 ^ (r + 1)) N % 2) 0 = false := by
      rw [hVodd]
      rfl
    rw [hbV, cond_false] at h
    obtain ⟨x, hxS, hxmin⟩ : ∃ x ∈ S, ∀ y ∈ S, x ≤ y :=
      ⟨S.min' hne, Finset.min'_mem S hne, fun y hy => Finset.min'_le S y hy⟩
    have hsplit1 : (1 + x) * ∏ y ∈ S.erase x, (1 + y) = ∏ y ∈ S, (1 + y) :=
      Finset.mul_prod_erase S (fun y => 1 + y) hxS
    have hsplit2 : x * ∏ y ∈ S.erase x, y = ∏ y ∈ S, y :=
      Finset.mul_prod_erase S (fun y => y) hxS
    have hcardE : (S.erase x).card = r := by
      rw [Finset.card_erase_of_mem hxS, hcard]
      omega
    have hxm : m ≤ x := hmS x hxS
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · subst hr0
      have hSx : S.erase x = ∅ := Finset.card_eq_zero.mp hcardE
      rw [hSx, Finset.prod_empty, mul_one] at hsplit1 hsplit2
      rw [← hsplit1, ← hsplit2] at heq
      rw [← hsplit2]
      have hb0 : Nat.beq 0 0 = true := rfl
      rw [hb0, cond_true] at h
      exact last_sound X P m N D h hD x hxm heq (hcopP x hxS)
    · have hb0 : Nat.beq r 0 = false := by
        cases hh : Nat.beq r 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) (by omega)
      rw [hb0, cond_false] at h
      have hratio := ratio_le S x hxmin
      rw [hcard] at hratio
      have hbound : N * x ^ (r + 1) ≤ (x + 1) ^ (r + 1) * D := by
        refine Nat.le_of_mul_le_mul_right (c := ∏ y ∈ S, y) ?_ hprod_pos
        calc N * x ^ (r + 1) * ∏ y ∈ S, y = (N * ∏ y ∈ S, y) * x ^ (r + 1) := by ring
          _ = (∏ y ∈ S, (1 + y)) * D * x ^ (r + 1) := by rw [heq]
          _ = (∏ y ∈ S, (1 + y)) * x ^ (r + 1) * D := by ring
          _ ≤ (1 + x) ^ (r + 1) * (∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ hratio
          _ = (x + 1) ^ (r + 1) * D * ∏ y ∈ S, y := by ring
      have hc1 : Nat.gcd x P = 1 := hcopP x hxS
      have heq' : (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) =
          (N * x) * ∏ y ∈ S.erase x, y := by
        have h' := heq
        rw [← hsplit1, ← hsplit2] at h'
        calc (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1))
            = (1 + x) * (∏ y ∈ S.erase x, (1 + y)) * D := by ring
          _ = N * (x * ∏ y ∈ S.erase x, y) := h'
          _ = (N * x) * ∏ y ∈ S.erase x, y := by ring
      have hcopE : Nat.Coprime (∏ y ∈ S.erase x, y) (P * x) :=
        Nat.coprime_prod_left_iff.mpr (fun y hy =>
          Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
            (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
      have hval : Nat.gcd (D * (x + 1) / Nat.gcd (D * (x + 1)) (N * x)) (P * x) = 1 :=
        Nat.Coprime.coprime_dvd_left
          (red_dvd (D * (x + 1)) (N * x) _ _ (Nat.mul_pos hD (by omega)) heq') hcopE
      have hxcap : e = true → x < m + 512 * nb := fun he => by
        obtain ⟨x0, hx0S, hx0⟩ := hcap he
        have := hxmin x0 hx0S
        omega
      have hf : g (P * x) (x + 1) (N * x) (D * (x + 1)) = true :=
        node_sound F e nb (r + 1) g P m N D hD hm S hcard hmS hodd hpair hpp heq h x hxS hxcap
          hbound hc1 hval heq'
      have hG := hg (P * x) (x + 1) (N * x) (D * (x + 1)) hf
      unfold Good at hG
      have hres := hG (Nat.mul_pos hD (by omega))
        (by omega) (S.erase x) hcardE
        (fun y hy => by
          have hyS := Finset.mem_of_mem_erase hy
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          have := hxmin y hyS
          omega)
        (fun y hy => hodd y (Finset.mem_of_mem_erase hy))
        (fun y hy => Nat.Coprime.mul_right (hcopP y (Finset.mem_of_mem_erase hy))
          (hpair y (Finset.mem_of_mem_erase hy) x hxS (Finset.ne_of_mem_erase hy)))
        (fun y hy z hz hyz =>
          hpair y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz)
        (fun y hy => hpp y (Finset.mem_of_mem_erase hy))
        heq'
      rw [← hsplit2, ← mul_assoc]
      exact hres

theorem srch_good (X F : ℕ) : ∀ (r P m N D : ℕ), srch X F r P m N D = true → Good X r P m N D := by
  intro r
  induction r with
  | zero =>
    intro P m N D h
    unfold Good
    intro hD hm S hcard _ _ _ _ _ heq
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simp only [Finset.prod_empty, one_mul, mul_one] at heq ⊢
    rw [srch_zero, ← heq] at h
    have hb : Nat.beq D D = true := Nat.beq_refl D
    rw [hb, cond_true] at h
    exact Nat.eq_of_beq_eq_true h
  | succ r ih =>
    intro P m N D h
    unfold Good
    intro hD hm S hcard hmS hodd hcopP hpair hpp heq
    rw [srch_succ] at h
    exact step_sound X F false F r (srch X F r) ih P m N D h hD hm S hcard hmS hodd hcopP hpair
      hpp heq (fun hc => Bool.noConfusion hc)

/-- A complete level whose recursive calls are sound. -/
theorem node_good (X F r : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m N D : ℕ, g P m N D = true → Good X r P m N D) (P m N D : ℕ)
    (h : body X F false F r g P m N D = true) : Good X (r + 1) P m N D := by
  unfold Good
  intro hD hm S hcard hmS hodd hcopP hpair hpp heq
  exact step_sound X F false F r g hg P m N D h hD hm S hcard hmS hodd hcopP hpair hpp heq
    (fun hc => Bool.noConfusion hc)

/-- A level restricted to the range `[m, m + 512 * nb)` of the smallest part, together with the
same state from `m + 512 * nb` on. -/
theorem range_good (X F nb r : ℕ) (g : ℕ → ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m N D : ℕ, g P m N D = true → Good X r P m N D) (P m N D : ℕ)
    (h : body X F true nb r g P m N D = true) (hnext : Good X (r + 1) P (m + 512 * nb) N D) :
    Good X (r + 1) P m N D := by
  unfold Good at hnext ⊢
  intro hD hm S hcard hmS hodd hcopP hpair hpp heq
  by_cases hc : ∃ x ∈ S, x < m + 512 * nb
  · exact step_sound X F true nb r g hg P m N D h hD hm S hcard hmS hodd hcopP hpair hpp heq
      (fun _ => hc)
  · exact hnext hD (by omega) S hcard (fun x hx => by
      by_contra hlt
      exact hc ⟨x, hx, by omega⟩) hodd hcopP hpair hpp heq

/-- The recursive call with a list of states that are proved separately. -/
def ihT (X F r : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) (P m N D : ℕ) : Bool :=
  cond (L.any (fun st =>
      Nat.beq st.1 P && (Nat.beq st.2.1 m && (Nat.beq st.2.2.1 N && Nat.beq st.2.2.2 D))))
    true (srch X F r P m N D)

theorem ihT_good (X F r : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
    (hL : ∀ st ∈ L, Good X r st.1 st.2.1 st.2.2.1 st.2.2.2) (P m N D : ℕ)
    (h : ihT X F r L P m N D = true) : Good X r P m N D := by
  unfold ihT at h
  cases hany : L.any (fun st =>
      Nat.beq st.1 P && (Nat.beq st.2.1 m && (Nat.beq st.2.2.1 N && Nat.beq st.2.2.2 D)))
  · rw [hany, cond_false] at h
    exact srch_good X F r P m N D h
  · rw [List.any_eq_true] at hany
    obtain ⟨st, hmem, hc⟩ := hany
    simp only [Bool.and_eq_true] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hg := hL st hmem
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4] at hg
    exact hg


theorem hL_nil (X r : ℕ) :
    ∀ st ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good X r st.1 st.2.1 st.2.2.1 st.2.2.2 :=
  fun _ h => by simp at h

theorem hL_cons (X r P m N D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) (h1 : Good X r P m N D)
    (h2 : ∀ st ∈ L, Good X r st.1 st.2.1 st.2.2.1 st.2.2.2) :
    ∀ st ∈ (P, m, N, D) :: L, Good X r st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  intro st hst
  rcases List.mem_cons.mp hst with rfl | h
  · exact h1
  · exact h2 st h

set_option maxHeartbeats 0 in
theorem tab5 : ∀ k < 7, srch 87360 100000 k 32 3 64 33 = true := by
  decide +kernel

theorem good5 : ∀ k < 7, Good 87360 k 32 3 64 33 :=
  fun k hk => srch_good 87360 100000 k 32 3 64 33 (tab5 k hk)

set_option maxHeartbeats 0 in
theorem tab6 : ∀ k < 8, srch 87360 100000 k 64 3 128 65 = true := by
  decide +kernel

theorem good6 : ∀ k < 8, Good 87360 k 64 3 128 65 :=
  fun k hk => srch_good 87360 100000 k 64 3 128 65 (tab6 k hk)

set_option maxHeartbeats 0 in
theorem tab7 : ∀ k < 9, srch 87360 100000 k 128 3 256 129 = true := by
  decide +kernel

theorem good7 : ∀ k < 9, Good 87360 k 128 3 256 129 :=
  fun k hk => srch_good 87360 100000 k 128 3 256 129 (tab7 k hk)

set_option maxHeartbeats 0 in
theorem tab8 : ∀ k < 10, srch 87360 100000 k 256 3 512 257 = true := by
  decide +kernel

theorem good8 : ∀ k < 10, Good 87360 k 256 3 512 257 :=
  fun k hk => srch_good 87360 100000 k 256 3 512 257 (tab8 k hk)

set_option maxHeartbeats 0 in
theorem tab9 : ∀ k < 11, srch 87360 100000 k 512 3 1024 513 = true := by
  decide +kernel

theorem good9 : ∀ k < 11, Good 87360 k 512 3 1024 513 :=
  fun k hk => srch_good 87360 100000 k 512 3 1024 513 (tab9 k hk)

set_option maxHeartbeats 0 in
theorem tab10 : ∀ k < 12, srch 87360 100000 k 1024 3 2048 1025 = true := by
  decide +kernel

theorem good10 : ∀ k < 12, Good 87360 k 1024 3 2048 1025 :=
  fun k hk => srch_good 87360 100000 k 1024 3 2048 1025 (tab10 k hk)

set_option maxHeartbeats 0 in
theorem g11_1 : Good 87360 0 2048 3 4096 2049 :=
  srch_good 87360 100000 0 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_2 : Good 87360 1 2048 3 4096 2049 :=
  srch_good 87360 100000 1 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_3 : Good 87360 2 2048 3 4096 2049 :=
  srch_good 87360 100000 2 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_4 : Good 87360 3 2048 3 4096 2049 :=
  srch_good 87360 100000 3 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_5 : Good 87360 4 2048 3 4096 2049 :=
  srch_good 87360 100000 4 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_6 : Good 87360 5 2048 3 4096 2049 :=
  srch_good 87360 100000 5 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_7 : Good 87360 6 2048 3 4096 2049 :=
  srch_good 87360 100000 6 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_8 : Good 87360 7 2048 3 4096 2049 :=
  srch_good 87360 100000 7 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_9 : Good 87360 8 2048 3 4096 2049 :=
  srch_good 87360 100000 8 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_10 : Good 87360 9 2048 3 4096 2049 :=
  srch_good 87360 100000 9 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_11 : Good 87360 10 2048 3 4096 2049 :=
  srch_good 87360 100000 10 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_12 : Good 87360 11 2048 3 4096 2049 :=
  srch_good 87360 100000 11 2048 3 4096 2049 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g11_13 : Good 87360 12 2048 3 4096 2049 :=
  srch_good 87360 100000 12 2048 3 4096 2049 (by decide +kernel)

theorem good11 : ∀ k < 13, Good 87360 k 2048 3 4096 2049 := by
  intro k hk
  interval_cases k
  · exact g11_1
  · exact g11_2
  · exact g11_3
  · exact g11_4
  · exact g11_5
  · exact g11_6
  · exact g11_7
  · exact g11_8
  · exact g11_9
  · exact g11_10
  · exact g11_11
  · exact g11_12
  · exact g11_13

set_option maxHeartbeats 0 in
theorem g12_1 : Good 87360 0 4096 3 8192 4097 :=
  srch_good 87360 100000 0 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_2 : Good 87360 1 4096 3 8192 4097 :=
  srch_good 87360 100000 1 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_3 : Good 87360 2 4096 3 8192 4097 :=
  srch_good 87360 100000 2 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_4 : Good 87360 3 4096 3 8192 4097 :=
  srch_good 87360 100000 3 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_5 : Good 87360 4 4096 3 8192 4097 :=
  srch_good 87360 100000 4 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_6 : Good 87360 5 4096 3 8192 4097 :=
  srch_good 87360 100000 5 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_7 : Good 87360 6 4096 3 8192 4097 :=
  srch_good 87360 100000 6 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_8 : Good 87360 7 4096 3 8192 4097 :=
  srch_good 87360 100000 7 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_11 : Good 87360 6 61440 6 122880 98328 :=
  srch_good 87360 100000 6 61440 6 122880 98328 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_12 : Good 87360 6 86016 8 172032 131104 :=
  srch_good 87360 100000 6 86016 8 172032 131104 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_10 : body 87360 100000 false 100000 6 (ihT 87360 100000 6 [(61440, 6, 122880, 98328), (86016, 8, 172032, 131104)]) 12288 4 24576 16388 = true := by
  decide +kernel

theorem g12_10 : Good 87360 7 12288 4 24576 16388 :=
  node_good 87360 100000 6 _ (ihT_good 87360 100000 6 _ (hL_cons 87360 6 _ _ _ _ _ g12_11 (hL_cons 87360 6 _ _ _ _ _ g12_12 (hL_nil 87360 6)))) 12288 4 24576 16388 cg12_10

set_option maxHeartbeats 0 in
theorem g12_13 : Good 87360 7 20480 6 40960 24582 :=
  srch_good 87360 100000 7 20480 6 40960 24582 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_9 : body 87360 100000 false 100000 7 (ihT 87360 100000 7 [(12288, 4, 24576, 16388), (20480, 6, 40960, 24582)]) 4096 3 8192 4097 = true := by
  decide +kernel

theorem g12_9 : Good 87360 8 4096 3 8192 4097 :=
  node_good 87360 100000 7 _ (ihT_good 87360 100000 7 _ (hL_cons 87360 7 _ _ _ _ _ g12_10 (hL_cons 87360 7 _ _ _ _ _ g12_13 (hL_nil 87360 7)))) 4096 3 8192 4097 cg12_9

set_option maxHeartbeats 0 in
theorem cg12_19_2 : body 87360 100000 false 100000 3 (ihT 87360 100000 3 []) 374599680 7236 749199360 748866048 = true := by
  decide +kernel

theorem g12_19_2 : Good 87360 4 374599680 7236 749199360 748866048 :=
  node_good 87360 100000 3 _ (ihT_good 87360 100000 3 _ (hL_nil 87360 3)) 374599680 7236 749199360 748866048 cg12_19_2

set_option maxHeartbeats 0 in
theorem cg12_19_1 : body 87360 100000 true 6 3 (ihT 87360 100000 3 []) 374599680 4164 749199360 748866048 = true := by
  decide +kernel

theorem g12_19_1 : Good 87360 4 374599680 4164 749199360 748866048 :=
  range_good 87360 100000 6 3 _ (ihT_good 87360 100000 3 _ (hL_nil 87360 3)) 374599680 4164 749199360 748866048 cg12_19_1 g12_19_2

set_option maxHeartbeats 0 in
theorem cg12_19 : body 87360 100000 true 8 3 (ihT 87360 100000 3 []) 374599680 68 749199360 748866048 = true := by
  decide +kernel

theorem g12_19 : Good 87360 4 374599680 68 749199360 748866048 :=
  range_good 87360 100000 8 3 _ (ihT_good 87360 100000 3 _ (hL_nil 87360 3)) 374599680 68 749199360 748866048 cg12_19 g12_19_1

set_option maxHeartbeats 0 in
theorem g12_20 : Good 87360 4 609423360 110 1218846720 1211400960 :=
  srch_good 87360 100000 4 609423360 110 1218846720 1211400960 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_18 : body 87360 100000 false 100000 4 (ihT 87360 100000 4 [(374599680, 68, 749199360, 748866048), (609423360, 110, 1218846720, 1211400960)]) 5591040 14 11182080 11012736 = true := by
  decide +kernel

theorem g12_18 : Good 87360 5 5591040 14 11182080 11012736 :=
  node_good 87360 100000 4 _ (ihT_good 87360 100000 4 _ (hL_cons 87360 4 _ _ _ _ _ g12_19 (hL_cons 87360 4 _ _ _ _ _ g12_20 (hL_nil 87360 4)))) 5591040 14 11182080 11012736 cg12_18

set_option maxHeartbeats 0 in
theorem g12_21 : Good 87360 5 8171520 20 16343040 15732480 :=
  srch_good 87360 100000 5 8171520 20 16343040 15732480 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_17 : body 87360 100000 false 100000 5 (ihT 87360 100000 5 [(5591040, 14, 11182080, 11012736), (8171520, 20, 16343040, 15732480)]) 430080 8 860160 786624 = true := by
  decide +kernel

theorem g12_17 : Good 87360 6 430080 8 860160 786624 :=
  node_good 87360 100000 5 _ (ihT_good 87360 100000 5 _ (hL_cons 87360 5 _ _ _ _ _ g12_18 (hL_cons 87360 5 _ _ _ _ _ g12_21 (hL_nil 87360 5)))) 430080 8 860160 786624 cg12_17

set_option maxHeartbeats 0 in
theorem cg12_16 : body 87360 100000 false 100000 6 (ihT 87360 100000 6 [(430080, 8, 860160, 786624)]) 61440 6 122880 98328 = true := by
  decide +kernel

theorem g12_16 : Good 87360 7 61440 6 122880 98328 :=
  node_good 87360 100000 6 _ (ihT_good 87360 100000 6 _ (hL_cons 87360 6 _ _ _ _ _ g12_17 (hL_nil 87360 6))) 61440 6 122880 98328 cg12_16

set_option maxHeartbeats 0 in
theorem cg12_15 : body 87360 100000 false 100000 7 (ihT 87360 100000 7 [(61440, 6, 122880, 98328)]) 12288 4 24576 16388 = true := by
  decide +kernel

theorem g12_15 : Good 87360 8 12288 4 24576 16388 :=
  node_good 87360 100000 7 _ (ihT_good 87360 100000 7 _ (hL_cons 87360 7 _ _ _ _ _ g12_16 (hL_nil 87360 7))) 12288 4 24576 16388 cg12_15

set_option maxHeartbeats 0 in
theorem cg12_14 : body 87360 100000 false 100000 8 (ihT 87360 100000 8 [(12288, 4, 24576, 16388)]) 4096 3 8192 4097 = true := by
  decide +kernel

theorem g12_14 : Good 87360 9 4096 3 8192 4097 :=
  node_good 87360 100000 8 _ (ihT_good 87360 100000 8 _ (hL_cons 87360 8 _ _ _ _ _ g12_15 (hL_nil 87360 8))) 4096 3 8192 4097 cg12_14

set_option maxHeartbeats 0 in
theorem cg12_27_1 : body 87360 100000 false 100000 4 (ihT 87360 100000 4 []) 408145920 2122 816291840 814942464 = true := by
  decide +kernel

theorem g12_27_1 : Good 87360 5 408145920 2122 816291840 814942464 :=
  node_good 87360 100000 4 _ (ihT_good 87360 100000 4 _ (hL_nil 87360 4)) 408145920 2122 816291840 814942464 cg12_27_1

set_option maxHeartbeats 0 in
theorem cg12_27 : body 87360 100000 true 4 4 (ihT 87360 100000 4 []) 408145920 74 816291840 814942464 = true := by
  decide +kernel

theorem g12_27 : Good 87360 5 408145920 74 816291840 814942464 :=
  range_good 87360 100000 4 4 _ (ihT_good 87360 100000 4 _ (hL_nil 87360 4)) 408145920 74 816291840 814942464 cg12_27 g12_27_1

set_option maxHeartbeats 0 in
theorem g12_29 : Good 87360 4 146871029760 242 293742059520 293159032320 :=
  srch_good 87360 100000 4 146871029760 242 293742059520 293159032320 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_28 : body 87360 100000 false 100000 4 (ihT 87360 100000 4 [(146871029760, 242, 293742059520, 293159032320)]) 609423360 110 1218846720 1211400960 = true := by
  decide +kernel

theorem g12_28 : Good 87360 5 609423360 110 1218846720 1211400960 :=
  node_good 87360 100000 4 _ (ihT_good 87360 100000 4 _ (hL_cons 87360 4 _ _ _ _ _ g12_29 (hL_nil 87360 4))) 609423360 110 1218846720 1211400960 cg12_28

set_option maxHeartbeats 0 in
theorem g12_31 : Good 87360 4 163040317440 242 326080634880 325140017664 :=
  srch_good 87360 100000 4 163040317440 242 326080634880 325140017664 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_30 : body 87360 100000 false 100000 4 (ihT 87360 100000 4 [(163040317440, 242, 326080634880, 325140017664)]) 676515840 122 1353031680 1343553792 = true := by
  decide +kernel

theorem g12_30 : Good 87360 5 676515840 122 1353031680 1343553792 :=
  node_good 87360 100000 4 _ (ihT_good 87360 100000 4 _ (hL_cons 87360 4 _ _ _ _ _ g12_31 (hL_nil 87360 4))) 676515840 122 1353031680 1343553792 cg12_30

set_option maxHeartbeats 0 in
theorem g12_32 : Good 87360 5 877793280 158 1755586560 1740012288 :=
  srch_good 87360 100000 5 877793280 158 1755586560 1740012288 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_33 : Good 87360 5 1079070720 194 2158141440 2136470784 :=
  srch_good 87360 100000 5 1079070720 194 2158141440 2136470784 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_34 : Good 87360 5 1347440640 242 2694881280 2665082112 :=
  srch_good 87360 100000 5 1347440640 242 2694881280 2665082112 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_35 : Good 87360 5 1615810560 290 3231621120 3193693440 :=
  srch_good 87360 100000 5 1615810560 290 3231621120 3193693440 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_26 : body 87360 100000 false 100000 5 (ihT 87360 100000 5 [(408145920, 74, 816291840, 814942464), (609423360, 110, 1218846720, 1211400960), (676515840, 122, 1353031680, 1343553792), (877793280, 158, 1755586560, 1740012288), (1079070720, 194, 2158141440, 2136470784), (1347440640, 242, 2694881280, 2665082112), (1615810560, 290, 3231621120, 3193693440)]) 5591040 14 11182080 11012736 = true := by
  decide +kernel

theorem g12_26 : Good 87360 6 5591040 14 11182080 11012736 :=
  node_good 87360 100000 5 _ (ihT_good 87360 100000 5 _ (hL_cons 87360 5 _ _ _ _ _ g12_27 (hL_cons 87360 5 _ _ _ _ _ g12_28 (hL_cons 87360 5 _ _ _ _ _ g12_30 (hL_cons 87360 5 _ _ _ _ _ g12_32 (hL_cons 87360 5 _ _ _ _ _ g12_33 (hL_cons 87360 5 _ _ _ _ _ g12_34 (hL_cons 87360 5 _ _ _ _ _ g12_35 (hL_nil 87360 5))))))))) 5591040 14 11182080 11012736 cg12_26

set_option maxHeartbeats 0 in
theorem cg12_25 : body 87360 100000 false 100000 6 (ihT 87360 100000 6 [(5591040, 14, 11182080, 11012736)]) 430080 8 860160 786624 = true := by
  decide +kernel

theorem g12_25 : Good 87360 7 430080 8 860160 786624 :=
  node_good 87360 100000 6 _ (ihT_good 87360 100000 6 _ (hL_cons 87360 6 _ _ _ _ _ g12_26 (hL_nil 87360 6))) 430080 8 860160 786624 cg12_25

set_option maxHeartbeats 0 in
theorem cg12_24 : body 87360 100000 false 100000 7 (ihT 87360 100000 7 [(430080, 8, 860160, 786624)]) 61440 6 122880 98328 = true := by
  decide +kernel

theorem g12_24 : Good 87360 8 61440 6 122880 98328 :=
  node_good 87360 100000 7 _ (ihT_good 87360 100000 7 _ (hL_cons 87360 7 _ _ _ _ _ g12_25 (hL_nil 87360 7))) 61440 6 122880 98328 cg12_24

set_option maxHeartbeats 0 in
theorem cg12_23 : body 87360 100000 false 100000 8 (ihT 87360 100000 8 [(61440, 6, 122880, 98328)]) 12288 4 24576 16388 = true := by
  decide +kernel

theorem g12_23 : Good 87360 9 12288 4 24576 16388 :=
  node_good 87360 100000 8 _ (ihT_good 87360 100000 8 _ (hL_cons 87360 8 _ _ _ _ _ g12_24 (hL_nil 87360 8))) 12288 4 24576 16388 cg12_23

set_option maxHeartbeats 0 in
theorem g12_36 : Good 87360 9 20480 6 40960 24582 :=
  srch_good 87360 100000 9 20480 6 40960 24582 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem cg12_22 : body 87360 100000 false 100000 9 (ihT 87360 100000 9 [(12288, 4, 24576, 16388), (20480, 6, 40960, 24582)]) 4096 3 8192 4097 = true := by
  decide +kernel

theorem g12_22 : Good 87360 10 4096 3 8192 4097 :=
  node_good 87360 100000 9 _ (ihT_good 87360 100000 9 _ (hL_cons 87360 9 _ _ _ _ _ g12_23 (hL_cons 87360 9 _ _ _ _ _ g12_36 (hL_nil 87360 9)))) 4096 3 8192 4097 cg12_22

set_option maxHeartbeats 0 in
theorem g12_37 : Good 87360 11 4096 3 8192 4097 :=
  srch_good 87360 100000 11 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_38 : Good 87360 12 4096 3 8192 4097 :=
  srch_good 87360 100000 12 4096 3 8192 4097 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g12_39 : Good 87360 13 4096 3 8192 4097 :=
  srch_good 87360 100000 13 4096 3 8192 4097 (by decide +kernel)

theorem good12 : ∀ k < 14, Good 87360 k 4096 3 8192 4097 := by
  intro k hk
  interval_cases k
  · exact g12_1
  · exact g12_2
  · exact g12_3
  · exact g12_4
  · exact g12_5
  · exact g12_6
  · exact g12_7
  · exact g12_8
  · exact g12_9
  · exact g12_14
  · exact g12_22
  · exact g12_37
  · exact g12_38
  · exact g12_39

set_option maxHeartbeats 0 in
theorem g13_1 : Good 87360 0 8192 3 16384 8193 :=
  srch_good 87360 100000 0 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_2 : Good 87360 1 8192 3 16384 8193 :=
  srch_good 87360 100000 1 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_3 : Good 87360 2 8192 3 16384 8193 :=
  srch_good 87360 100000 2 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_4 : Good 87360 3 8192 3 16384 8193 :=
  srch_good 87360 100000 3 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_5 : Good 87360 4 8192 3 16384 8193 :=
  srch_good 87360 100000 4 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_6 : Good 87360 5 8192 3 16384 8193 :=
  srch_good 87360 100000 5 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_7 : Good 87360 6 8192 3 16384 8193 :=
  srch_good 87360 100000 6 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_8 : Good 87360 7 8192 3 16384 8193 :=
  srch_good 87360 100000 7 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_9 : Good 87360 8 8192 3 16384 8193 :=
  srch_good 87360 100000 8 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_10 : Good 87360 9 8192 3 16384 8193 :=
  srch_good 87360 100000 9 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_11 : Good 87360 10 8192 3 16384 8193 :=
  srch_good 87360 100000 10 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_12 : Good 87360 11 8192 3 16384 8193 :=
  srch_good 87360 100000 11 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_13 : Good 87360 12 8192 3 16384 8193 :=
  srch_good 87360 100000 12 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_14 : Good 87360 13 8192 3 16384 8193 :=
  srch_good 87360 100000 13 8192 3 16384 8193 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem g13_15 : Good 87360 14 8192 3 16384 8193 :=
  srch_good 87360 100000 14 8192 3 16384 8193 (by decide +kernel)

theorem good13 : ∀ k < 15, Good 87360 k 8192 3 16384 8193 := by
  intro k hk
  interval_cases k
  · exact g13_1
  · exact g13_2
  · exact g13_3
  · exact g13_4
  · exact g13_5
  · exact g13_6
  · exact g13_7
  · exact g13_8
  · exact g13_9
  · exact g13_10
  · exact g13_11
  · exact g13_12
  · exact g13_13
  · exact g13_14
  · exact g13_15

/-- The certified enumeration: for `5 ≤ a ≤ 13` and at most `a + 1` odd parts, every solution
has full product `87360`. -/
theorem good_tab : ∀ a < 14, ∀ k < a + 2, 5 ≤ a →
    Good 87360 k (2 ^ a) 3 (2 * 2 ^ a) (2 ^ a + 1) := by
  intro a ha k hk h5
  interval_cases a
  · exact good5 k hk
  · exact good6 k hk
  · exact good7 k hk
  · exact good8 k hk
  · exact good9 k hk
  · exact good10 k hk
  · exact good11 k hk
  · exact good12 k hk
  · exact good13 k hk

theorem part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hne)

theorem part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ p ^ n.factorization p := by
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hpos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.mem_primeFactors.mp hp).2.1
  exact Nat.le_self_pow (by omega) p

theorem classify (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2 ≤ 13) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  by_cases h5 : n.factorization 2 < 5
  · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn h5 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right
    have hn0 : n ≠ 0 := hn.2.ne'
    have h2n : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
    have hform : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0]
      exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
    have hf1 : (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2n
    have hf2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2n
    have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
      intro p hp q hq hpq
      by_contra hne
      have hcop := part_cop n p q hp hq hne
      simp only at hpq
      rw [hpq, Nat.coprime_self] at hcop
      have h1 := part_ge n q hq
      have h2 := (Nat.mem_primeFactors.mp hq).1.two_le
      omega
    have hinjO : Set.InjOn (fun p => p ^ n.factorization p)
        ((n.primeFactors.erase 2 : Finset ℕ) : Set ℕ) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.erase_subset 2 _))
    have hQ1 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) =
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [Finset.prod_image hinjO]
    have hQ2 : ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q =
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
      rw [Finset.prod_image hinjO]
    have heqQ : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q)) *
        (2 ^ n.factorization 2 + 1) =
        (2 * 2 ^ n.factorization 2) *
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
      rw [hQ1, hQ2]
      calc (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) *
            (2 ^ n.factorization 2 + 1)
          = (1 + 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by ring
        _ = 2 * n := by rw [hf1, hform]
        _ = 2 * (2 ^ n.factorization 2 *
            ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by rw [hf2, hself]
        _ = (2 * 2 ^ n.factorization 2) *
            ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by ring
    have hmemQ : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        ∃ p, p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ^ n.factorization p = q := by
      intro q hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      exact ⟨p, Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp, hpq⟩
    have hQodd : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        q % 2 = 1 := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      have hp1 : p % 2 = 1 := by
        rcases (Nat.mem_primeFactors.mp hp).1.eq_two_or_odd with h | h
        · exact absurd h hp2
        · exact h
      rw [Nat.pow_mod, hp1, one_pow]
      norm_num
    have hQge : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        3 ≤ q := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      have h1 := part_ge n p hp
      have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
      omega
    have hQcop : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        Nat.Coprime q (2 ^ n.factorization 2) := by
      intro q hq
      obtain ⟨p, hp, hp2, rfl⟩ := hmemQ q hq
      exact Nat.Coprime.pow _ _
        ((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 Nat.prime_two).mpr hp2)
    have hQpair : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        ∀ q' ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        q ≠ q' → Nat.Coprime q q' := by
      intro q hq q' hq' hne
      obtain ⟨p, hp, _, rfl⟩ := hmemQ q hq
      obtain ⟨p', hp', _, rfl⟩ := hmemQ q' hq'
      exact part_cop n p p' hp hp' (fun h => hne (by rw [h]))
    have hoddprod : (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q)
        % 2 = 1 :=
      Finset.prod_induction (fun x => x) (fun n => n % 2 = 1)
        (fun a b (ha : a % 2 = 1) (hb : b % 2 = 1) => show (a * b) % 2 = 1 by
          rw [Nat.mul_mod, ha, hb])
        (show 1 % 2 = 1 by rfl) (fun x hx => hQodd x hx)
    have hcard : ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ≤
        n.factorization 2 + 1 := by
      have h2c : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
          ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) := by
        have h2d : ∏ _q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), 2 ∣
            ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), (1 + q) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => by
            have := hQodd q hq
            omega)
        rwa [Finset.prod_const] at h2d
      have h3 : 2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card ∣
          2 ^ (n.factorization 2 + 1) *
            ∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q := by
        have h4 := Dvd.dvd.mul_right h2c (2 ^ n.factorization 2 + 1)
        rw [heqQ] at h4
        rwa [show 2 * 2 ^ n.factorization 2 = 2 ^ (n.factorization 2 + 1) by ring] at h4
      have hcop2 : Nat.Coprime
          (2 ^ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card)
          (∏ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p), q) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have h5 := hcop2.dvd_of_dvd_mul_right h3
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h5
    have hQpp : ∀ q ∈ (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p),
        IsPrimePow q := by
      intro q hq
      obtain ⟨p, hp, _, rfl⟩ := hmemQ q hq
      have hpp' := (Nat.mem_primeFactors.mp hp).1
      exact (isPrimePow_nat_iff _).mpr ⟨p, n.factorization p, hpp',
        hpp'.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
          (Nat.mem_primeFactors.mp hp).2.1, rfl⟩
    have hG := good_tab (n.factorization 2) (by omega)
      ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)).card (by omega) (by omega)
    unfold Good at hG
    have hres := hG (by positivity) (by norm_num)
      ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)) rfl hQge hQodd hQcop
      hQpair hQpp heqQ
    rw [hQ2, hf2, hself] at hres
    exact hres


end OMA.W9Exp3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1.H1 :=
  fun n hn ha => OMA.W9Exp3.classify n hn ha
