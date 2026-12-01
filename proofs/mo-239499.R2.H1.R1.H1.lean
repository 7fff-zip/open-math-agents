import OMAReductions.R_mo_239499_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
Finite part (6 < k ≤ 214) of the half-gcd divisor search for MO 239499.

If p ≤ q are prime factors of 2^k+1 with p > 73, gcd((p-1)/2,(q-1)/2) = k and p*q = 4+n^2
with n odd, then:
* p ≡ q ≡ 1 (mod 2k), so 4+n^2 ≡ 1 (mod 2k), i.e. n^2 ≡ -3 (mod 2k);
* for odd k, -2 = (2^((k+1)/2))^2 and -4 = n^2 are squares mod p, so p ≡ 1 (mod 8), likewise q,
  contradicting p*q = 4+n^2 ≡ 5 (mod 8);
* for even k, either n^2 ≡ -3 (mod 2k) has no odd solution (checked by decide), or k is one of
  18 exceptional values; for those the complete factorization of 2^k+1 is given, every factor is
  certified prime by a Lucas (Pratt) certificate checked in the kernel, and for every admissible
  pair p*q-4 lies strictly between two consecutive squares.
The Lucas certificate checker (pm, step, allOk and their soundness lemmas) is defined in this file.
-/

namespace MO239499H1

def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f+1, b, e, m => if e = 0 then 1 % m else
      if e % 2 = 1 then pm f (b * b % m) (e / 2) m * b % m else pm f (b * b % m) (e / 2) m

theorem pm_eq (f : ℕ) : ∀ b e m : ℕ, e < 2 ^ f → pm f b e m = b ^ e % m := by
  induction f with
  | zero =>
    intro b e m h
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | succ f ih =>
    intro b e m h
    have hf : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    rw [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ _ hf, ← Nat.pow_mod, Nat.mod_mul_mod]
      obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      rw [show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul, sq]
    · rw [ih _ _ _ hf, ← Nat.pow_mod]
      obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      rw [show (2 * k) / 2 = k by omega, pow_mul, sq]

def step (known : List ℕ) (c : ℕ × ℕ × List ℕ) : Bool :=
  decide (2 ≤ c.1) && decide (c.1 < 2 ^ 400) && (c.2.2.prod == c.1 - 1) &&
    c.2.2.all (fun q => known.contains q) && (pm 400 c.2.1 (c.1 - 1) c.1 == 1) &&
    c.2.2.all (fun q => pm 400 c.2.1 ((c.1 - 1) / q) c.1 != 1)

def allOk : List (ℕ × ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | c :: cs, k => step k c && allOk cs (c.1 :: k)

theorem step_sound (k : List ℕ) (c : ℕ × ℕ × List ℕ) (hk : ∀ q ∈ k, q.Prime)
    (h : step k c = true) : c.1.Prime := by
  obtain ⟨p, g, fs⟩ := c
  simp only [step, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h2, hlt⟩, hprod⟩, hknown⟩, hfull⟩, htest⟩ := h
  have hfs : ∀ q ∈ fs, q.Prime := fun q hq => hk q (hknown q hq)
  have key : ∀ e, e < 2 ^ 400 → ((g : ZMod p) ^ e = 1 ↔ pm 400 g e p = 1) := by
    intro e he
    rw [pm_eq _ _ _ _ he, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
      ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < p by omega)]
  apply lucas_primality p (g : ZMod p)
  · rw [key _ (by omega)]; exact hfull
  · intro q hq hqd
    have hmem : q ∈ fs := by
      rw [← hprod] at hqd
      obtain ⟨a, ha, hqa⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hqd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hfs a ha)).mp hqa]
    rw [Ne, key _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    exact htest q hmem

theorem allOk_sound : ∀ (cs : List (ℕ × ℕ × List ℕ)) (k : List ℕ), (∀ q ∈ k, q.Prime) →
    allOk cs k = true → ∀ c ∈ cs, c.1.Prime := by
  intro cs
  induction cs with
  | nil => intro k _ _ c hc; simp at hc
  | cons c cs ih =>
    intro k hk h d hd
    simp only [allOk, Bool.and_eq_true] at h
    have hc := step_sound k c hk h.1
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · refine ih (c.1 :: k) ?_ h.2 d hd
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc
      · exact hk q hq

def tab : List (ℕ × List ℕ) := [(14, [5, 29, 113]),
  (26, [5, 53, 157, 1613]),
  (38, [5, 229, 457, 525313]),
  (42, [5, 13, 29, 113, 1429, 14449]),
  (62, [5, 5581, 8681, 49477, 384773]),
  (74, [5, 149, 593, 184481113, 231769777]),
  (78, [5, 13, 13, 53, 157, 313, 1249, 1613, 3121, 21841]),
  (86, [5, 173, 101653, 500177, 1759217765581]),
  (98, [5, 29, 113, 197, 19707683773, 4981857697937]),
  (114, [5, 13, 229, 457, 131101, 160969, 525313, 275415303169]),
  (122, [5, 733, 1709, 3456749, 368140581013, 667055378149]),
  (134, [5, 269, 15152453, 42875177, 2559066073, 9739278030221]),
  (146, [5, 293, 9929, 649301712182209, 9444732965601851473921]),
  (158, [5, 317, 381364611866507317969, 604462909806215075725313]),
  (182, [5, 29, 53, 113, 157, 1093, 1093, 1613, 4733, 8861085190774909, 556338525912325157]),
  (186, [5, 13, 373, 5581, 8681, 49477, 384773, 951088215727633, 4611545283086450689]),
  (194, [5, 389, 3881, 4657, 5821, 3555339061, 4959325597, 394563864677, 17637260034881]),
  (206, [5, 41201, 17325013, 520379897, 473000157711296729, 117070097457656623005977])]


def certs : List (ℕ × ℕ × List ℕ) := [(2, 1, []),
  (3, 2, [2]),
  (5, 2, [2, 2]),
  (7, 3, [2, 3]),
  (11, 2, [2, 5]),
  (13, 2, [2, 2, 3]),
  (17, 3, [2, 2, 2, 2]),
  (19, 2, [2, 3, 3]),
  (23, 5, [2, 11]),
  (29, 2, [2, 2, 7]),
  (31, 3, [2, 3, 5]),
  (37, 2, [2, 2, 3, 3]),
  (41, 6, [2, 2, 2, 5]),
  (43, 3, [2, 3, 7]),
  (47, 5, [2, 23]),
  (53, 2, [2, 2, 13]),
  (59, 2, [2, 29]),
  (61, 2, [2, 2, 3, 5]),
  (67, 2, [2, 3, 11]),
  (71, 7, [2, 5, 7]),
  (73, 5, [2, 2, 2, 3, 3]),
  (79, 3, [2, 3, 13]),
  (83, 2, [2, 41]),
  (97, 5, [2, 2, 2, 2, 2, 3]),
  (101, 2, [2, 2, 5, 5]),
  (103, 5, [2, 3, 17]),
  (107, 2, [2, 53]),
  (109, 6, [2, 2, 3, 3, 3]),
  (113, 3, [2, 2, 2, 2, 7]),
  (127, 3, [2, 3, 3, 7]),
  (131, 2, [2, 5, 13]),
  (137, 3, [2, 2, 2, 17]),
  (139, 2, [2, 3, 23]),
  (149, 2, [2, 2, 37]),
  (151, 6, [2, 3, 5, 5]),
  (157, 5, [2, 2, 3, 13]),
  (173, 2, [2, 2, 43]),
  (181, 2, [2, 2, 3, 3, 5]),
  (197, 2, [2, 2, 7, 7]),
  (223, 3, [2, 3, 37]),
  (229, 6, [2, 2, 3, 19]),
  (241, 7, [2, 2, 2, 2, 3, 5]),
  (251, 6, [2, 5, 5, 5]),
  (257, 3, [2, 2, 2, 2, 2, 2, 2, 2]),
  (269, 2, [2, 2, 67]),
  (281, 3, [2, 2, 2, 5, 7]),
  (293, 2, [2, 2, 73]),
  (313, 10, [2, 2, 2, 3, 13]),
  (317, 2, [2, 2, 79]),
  (331, 3, [2, 3, 5, 11]),
  (337, 10, [2, 2, 2, 2, 3, 7]),
  (349, 2, [2, 2, 3, 29]),
  (353, 3, [2, 2, 2, 2, 2, 11]),
  (373, 2, [2, 2, 3, 31]),
  (389, 2, [2, 2, 97]),
  (457, 13, [2, 2, 2, 3, 19]),
  (593, 3, [2, 2, 2, 2, 37]),
  (727, 5, [2, 3, 11, 11]),
  (733, 6, [2, 2, 3, 61]),
  (1049, 3, [2, 2, 2, 131]),
  (1093, 5, [2, 2, 3, 7, 13]),
  (1163, 5, [2, 7, 83]),
  (1249, 7, [2, 2, 2, 2, 2, 3, 13]),
  (1429, 6, [2, 2, 3, 7, 17]),
  (1483, 2, [2, 3, 13, 19]),
  (1543, 5, [2, 3, 257]),
  (1613, 3, [2, 2, 13, 31]),
  (1709, 3, [2, 2, 7, 61]),
  (1951, 3, [2, 3, 5, 5, 13]),
  (1973, 2, [2, 2, 17, 29]),
  (2371, 2, [2, 3, 5, 79]),
  (2503, 3, [2, 3, 3, 139]),
  (2539, 2, [2, 3, 3, 3, 47]),
  (2621, 2, [2, 2, 5, 131]),
  (2801, 3, [2, 2, 2, 2, 5, 5, 7]),
  (2953, 13, [2, 2, 2, 3, 3, 41]),
  (3121, 7, [2, 2, 2, 2, 3, 5, 13]),
  (3461, 2, [2, 2, 5, 173]),
  (3851, 2, [2, 5, 5, 7, 11]),
  (3881, 13, [2, 2, 2, 5, 97]),
  (3947, 2, [2, 1973]),
  (4027, 3, [2, 3, 11, 61]),
  (4657, 15, [2, 2, 2, 2, 3, 97]),
  (4733, 5, [2, 2, 7, 13, 13]),
  (5233, 10, [2, 2, 2, 2, 3, 109]),
  (5303, 5, [2, 11, 241]),
  (5419, 3, [2, 3, 3, 7, 43]),
  (5581, 6, [2, 2, 3, 3, 5, 31]),
  (5821, 6, [2, 2, 3, 5, 97]),
  (7703, 5, [2, 3851]),
  (8191, 17, [2, 3, 3, 5, 7, 13]),
  (8681, 15, [2, 2, 2, 5, 7, 31]),
  (9929, 3, [2, 2, 2, 17, 73]),
  (10607, 5, [2, 5303]),
  (12503, 5, [2, 7, 19, 47]),
  (12973, 14, [2, 2, 3, 23, 47]),
  (14449, 22, [2, 2, 2, 2, 3, 7, 43]),
  (14831, 11, [2, 5, 1483]),
  (15727, 3, [2, 3, 2621]),
  (21841, 11, [2, 2, 2, 2, 3, 5, 7, 13]),
  (25391, 7, [2, 5, 2539]),
  (34283, 2, [2, 61, 281]),
  (38767, 5, [2, 3, 7, 13, 71]),
  (41201, 3, [2, 2, 2, 2, 5, 5, 103]),
  (49477, 11, [2, 2, 3, 7, 19, 31]),
  (68567, 5, [2, 34283]),
  (78941, 2, [2, 2, 5, 3947]),
  (83761, 11, [2, 2, 2, 2, 3, 5, 349]),
  (101653, 5, [2, 2, 3, 43, 197]),
  (107843, 2, [2, 7, 7703]),
  (109097, 3, [2, 2, 2, 13, 1049]),
  (109717, 5, [2, 2, 3, 41, 223]),
  (121369, 7, [2, 2, 2, 3, 13, 389]),
  (131101, 17, [2, 2, 3, 5, 5, 19, 23]),
  (148471, 3, [2, 3, 5, 7, 7, 101]),
  (160969, 11, [2, 2, 2, 3, 19, 353]),
  (162917, 2, [2, 2, 13, 13, 241]),
  (174763, 17, [2, 3, 3, 7, 19, 73]),
  (185243, 2, [2, 23, 4027]),
  (215687, 5, [2, 107843]),
  (281651, 6, [2, 5, 5, 43, 131]),
  (384773, 3, [2, 2, 29, 31, 107]),
  (500177, 3, [2, 2, 2, 2, 43, 727]),
  (525313, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]),
  (593627, 2, [2, 11, 11, 11, 223]),
  (631529, 3, [2, 2, 2, 78941]),
  (658303, 6, [2, 3, 109717]),
  (855739, 2, [2, 3, 3, 3, 13, 23, 53]),
  (1725497, 3, [2, 2, 2, 215687]),
  (2852249, 3, [2, 2, 2, 7, 31, 31, 53]),
  (3456749, 3, [2, 2, 31, 61, 457]),
  (5704499, 2, [2, 2852249]),
  (15152453, 11, [2, 2, 7, 41, 67, 197]),
  (17325013, 7, [2, 2, 3, 103, 107, 131]),
  (25173179, 2, [2, 23, 31, 127, 139]),
  (36558773, 2, [2, 2, 17, 43, 12503]),
  (42875177, 3, [2, 2, 2, 41, 67, 1951]),
  (184481113, 15, [2, 2, 2, 3, 37, 83, 2503]),
  (231769777, 5, [2, 2, 2, 2, 3, 7, 37, 103, 181]),
  (311570027, 2, [2, 29, 31, 149, 1163]),
  (520379897, 3, [2, 2, 2, 103, 631529]),
  (568210697, 3, [2, 2, 2, 83, 855739]),
  (715827883, 5, [2, 3, 7, 11, 31, 151, 331]),
  (916978591, 11, [2, 3, 3, 3, 5, 11, 59, 5233]),
  (2559066073, 15, [2, 2, 2, 3, 19, 67, 83761]),
  (3555339061, 6, [2, 2, 3, 5, 7, 7, 7, 13, 97, 137]),
  (4959325597, 6, [2, 2, 3, 23, 97, 185243]),
  (19707683773, 5, [2, 2, 3, 7, 7, 7, 17, 281651]),
  (275415303169, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 174763]),
  (368140581013, 6, [2, 2, 3, 61, 12973, 38767]),
  (394563864677, 3, [2, 2, 97, 14831, 68567]),
  (667055378149, 6, [2, 2, 3, 61, 251, 1049, 3461]),
  (1759217765581, 6, [2, 2, 3, 3, 3, 5, 11, 31, 41, 43, 5419]),
  (4981857697937, 5, [2, 2, 2, 2, 7, 7, 127, 337, 148471]),
  (5364759977671, 6, [2, 3, 5, 37, 2801, 1725497]),
  (7390441040441, 3, [2, 2, 2, 5, 593, 311570027]),
  (9739278030221, 3, [2, 2, 5, 17, 17, 67, 2371, 10607]),
  (14780882080883, 2, [2, 7390441040441]),
  (17637260034881, 3, [2, 2, 2, 2, 2, 2, 5, 97, 568210697]),
  (649301712182209, 13, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 73, 15727, 109097]),
  (951088215727633, 5, [2, 2, 2, 2, 3, 31, 25391, 25173179]),
  (8861085190774909, 6, [2, 2, 3, 3, 7, 13, 1543, 2953, 593627]),
  (473000157711296729, 3, [2, 2, 2, 103, 107, 5364759977671]),
  (556338525912325157, 3, [2, 2, 7, 11, 13, 37, 658303, 5704499]),
  (4611545283086450689, 11, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 31, 151, 715827883]),
  (381364611866507317969, 11, [2, 2, 2, 2, 3, 3, 79, 36558773, 916978591]),
  (9444732965601851473921, 23, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 19, 37, 73, 109]),
  (117070097457656623005977, 3, [2, 2, 2, 59, 103, 162917, 14780882080883]),
  (604462909806215075725313, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 79, 8191, 121369])]


/-- Odd k: p ≡ 1 (mod 8) for every odd prime p dividing both 2^k+1 and 4+n^2. -/
theorem odd_case (k p n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : k % 2 = 1)
    (hdk : p ∣ 2 ^ k + 1) (hdn : p ∣ 4 + n ^ 2) : p % 8 = 1 := by
  have := Fact.mk hp
  have h1 := (ZMod.natCast_eq_zero_iff (2 ^ k + 1) p).mpr hdk
  have h2 := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hdn
  push_cast at h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have hneg2 : IsSquare (-2 : ZMod p) := ⟨2 ^ (m + 1), by linear_combination (-2 : ZMod p) * h1⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'
    exact hp2 this
  have hsq : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination h2
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' htwo hsq
  have h8 := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hneg2
  omega

theorem sq_mod_eight (n : ℕ) (hn : n % 2 = 1) : (4 + n ^ 2) % 8 = 5 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
  have h := Nat.even_mul_succ_self t
  obtain ⟨u, hu⟩ := h
  have : 4 + (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 5 := by ring
  rw [this, hu]
  omega

/-- No odd r < 2k with r^2 ≡ -3 (mod 2k). -/
def res (k : ℕ) : Bool := (List.range (2 * k)).all fun r => r % 2 == 0 || (r * r + 3) % (2 * k) != 0

def isq : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | f + 1, x, m => if (x + m / x) / 2 < x then isq f ((x + m / x) / 2) m else x

/-- m lies strictly between two consecutive squares. -/
def nsq (m : ℕ) : Bool :=
  let r := isq 400 m m
  decide (r * r < m) && decide (m < (r + 1) * (r + 1))

theorem nsq_sound (m n : ℕ) (h : nsq m = true) : n * n ≠ m := by
  simp only [nsq, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hn
  subst hn
  obtain ⟨h1, h2⟩ := h
  have a := Nat.mul_self_lt_mul_self_iff.mp h1
  have b := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

def pairsOk (k : ℕ) (L : List ℕ) : Bool :=
  L.all fun p => L.all fun q =>
    !(decide (73 < p) && decide (p ≤ q) && Nat.gcd ((p - 1) / 2) ((q - 1) / 2) == k) || nsq (p * q - 4)

def entryOk (e : ℕ × List ℕ) : Bool := e.2.prod == 2 ^ e.1 + 1 && pairsOk e.1 e.2

theorem cover : ((List.range 215).all fun k =>
    decide (k < 7) || k % 2 == 1 || res k || tab.any (fun e => e.1 == k)) = true := by
  decide +kernel

theorem tab_ok : tab.all entryOk = true := by decide +kernel

theorem certs_ok : allOk certs [] = true := by decide +kernel

theorem tab_in_certs : (tab.all fun e => e.2.all fun x => certs.any fun c => c.1 == x) = true := by
  decide +kernel

theorem tab_prime (e : ℕ × List ℕ) (he : e ∈ tab) (x : ℕ) (hx : x ∈ e.2) : x.Prime := by
  have h1 := List.all_eq_true.mp tab_in_certs e he
  have h2 := List.all_eq_true.mp h1 x hx
  obtain ⟨c, hc, hcx⟩ := List.any_eq_true.mp h2
  have := allOk_sound certs [] (by simp) certs_ok c hc
  rw [beq_iff_eq] at hcx
  rw [← hcx]; exact this

theorem mem_of_dvd_prod (L : List ℕ) (hL : ∀ a ∈ L, a.Prime) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ L.prod) : p ∈ L := by
  obtain ⟨a, ha, hpa⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hL a ha)).mp hpa]

end MO239499H1

open MO239499H1 in
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1.H1 := by
  intro k hk1 hk2 p hp q hq hp73 hpq hg n hn heq
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have pd := Nat.dvd_of_mem_primeFactors hp
  have qd := Nat.dvd_of_mem_primeFactors hq
  have hkp : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hkq : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have podd : p % 2 = 1 := (pp.eq_two_or_odd).resolve_left (by omega)
  have qodd : q % 2 = 1 := (qp.eq_two_or_odd).resolve_left (by omega)
  have h8 := sq_mod_eight n hn
  rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
  · -- even k
    have hcov := List.all_eq_true.mp cover k (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
    rcases hcov with ((h | h) | h) | h
    · omega
    · omega
    · -- residue obstruction
      obtain ⟨s, hs⟩ := hkp
      obtain ⟨t, ht⟩ := hkq
      have ep : p = 2 * (k * s) + 1 := by omega
      have eq' : q = 2 * (k * t) + 1 := by omega
      have hpq2 : p * q = 2 * k * (2 * k * s * t + s + t) + 1 := by rw [ep, eq']; ring
      have hmod : (4 + n ^ 2) % (2 * k) = 1 := by
        rw [← heq, hpq2, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hr := List.all_eq_true.mp h (n % (2 * k)) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hr
      have hpar : n % (2 * k) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd n (Dvd.intro k rfl)]; exact hn
      have hdiv : (n % (2 * k) * (n % (2 * k)) + 3) % (2 * k) = 0 := by
        have e1 : (n % (2 * k) * (n % (2 * k)) + 3) % (2 * k) = (n * n + 3) % (2 * k) := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [e1]
        have e2 := Nat.div_add_mod (4 + n ^ 2) (2 * k)
        rw [hmod] at e2
        have e3 : n * n + 3 = 2 * k * ((4 + n ^ 2) / (2 * k)) := by rw [← sq]; omega
        rw [e3, Nat.mul_mod_right]
      rcases hr with hr | hr
      · omega
      · exact hr hdiv
    · -- factor table
      obtain ⟨e, he, hek⟩ := List.any_eq_true.mp h
      rw [beq_iff_eq] at hek
      have hent := List.all_eq_true.mp tab_ok e he
      simp only [entryOk, Bool.and_eq_true, beq_iff_eq] at hent
      obtain ⟨hprod, hpairs⟩ := hent
      rw [hek] at hprod hpairs
      have pL := mem_of_dvd_prod e.2 (tab_prime e he) p pp (hprod ▸ pd)
      have qL := mem_of_dvd_prod e.2 (tab_prime e he) q qp (hprod ▸ qd)
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpairs p pL) q qL
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        beq_eq_false_iff_ne] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · omega
      · omega
      · exact h1 hg
      · exact nsq_sound _ n h1 (by rw [← sq]; omega)
  · -- odd k
    have hp8 := odd_case k p n pp (by omega) (by omega) pd (heq ▸ Dvd.intro q rfl)
    have hq8 := odd_case k q n qp (by omega) (by omega) qd (heq ▸ Dvd.intro_left p rfl)
    have : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hp8, hq8]
    omega
