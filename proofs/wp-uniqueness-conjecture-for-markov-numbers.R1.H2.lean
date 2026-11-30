import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

-- Step wp-uniqueness-conjecture-for-markov-numbers.R1.H2: hypothesis H2 of reduction wp-uniqueness-conjecture-for-markov-numbers.R1
-- Credit: @7fff-zip
-- H2 := ∀ a b c a' b' : ℕ,     IsNormalizedMarkovTriple a b c →     IsNormalizedMarkovTriple a' b' c →     Even c → c % 4 ≠ 0 → (c.primeFactors.erase 2).card = 1 →     a = a' ∧ b = b'

/-!
Uniqueness of a Markov number that is twice a power of an odd prime (Baragar 1996, Button 1998,
Schmutz 1996). The proof below is the elementary one through Frobenius' characteristic numbers,
as in Y. Zhang, An elementary proof of uniqueness of Markoff numbers which are prime powers,
arXiv:math/0606283, written without slopes or Farey levels:

* The Markov tree is the set of paths from the vertex `(1, 5, 2)`. A vertex carries a triple
  `(mr, mt, ms)` with largest entry `mt` and the characteristic numbers `(ur, ut, us)`; both follow
  the same linear recurrences along the tree, and the relations of Frobenius
  `ut * mr - ur * mt = ms`, `us * mt - ut * ms = mr` are preserved (`Inv`).
* `ut / mt` separates the vertices: the left subtree of a vertex lies below its value and the right
  subtree above (`path_unique`).
* Every normalized triple with largest entry above `2` is a vertex (`complete`, Markov's descent).
* `mt` divides `ut ^ 2 + 1` and `0 < 2 * ut < mt` (`char_dvd`, `Inv.two_ut_lt`), and modulo twice an
  odd prime power the congruence `x ^ 2 + 1 = 0` has at most one root below the half (`roots`).
-/

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers
open OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1

namespace OMA.MarkovTwicePrimePower

/-- A vertex of the Markov tree: the Markov triple `(mr, mt, ms)` with largest entry `mt`,
together with the characteristic numbers `ur, ut, us` of its three entries. -/
structure Node where
  mr : ℤ
  mt : ℤ
  ms : ℤ
  ur : ℤ
  ut : ℤ
  us : ℤ

/-- The triple `(1, 5, 2)`. -/
def root : Node := ⟨1, 5, 2, 0, 2, 1⟩

/-- The neighbour obtained by replacing `ms`. -/
def stepL (d : Node) : Node :=
  ⟨d.mr, 3 * d.mr * d.mt - d.ms, d.mt, d.ur, 3 * d.mr * d.ut - d.us, d.ut⟩

/-- The neighbour obtained by replacing `mr`. -/
def stepR (d : Node) : Node :=
  ⟨d.mt, 3 * d.mt * d.ms - d.mr, d.ms, d.ut, 3 * d.ms * d.ut - d.ur, d.us⟩

def step (d : Node) (b : Bool) : Node := if b then stepR d else stepL d

/-- Follow a path in the tree. -/
def run (d : Node) : List Bool → Node
  | [] => d
  | b :: p => run (step d b) p

/-- The relations between a Markov triple and its characteristic numbers (Frobenius). -/
structure Inv (d : Node) : Prop where
  markov : d.mr ^ 2 + d.mt ^ 2 + d.ms ^ 2 = 3 * d.mr * d.mt * d.ms
  e1 : d.ut * d.mr - d.ur * d.mt = d.ms
  e2 : d.us * d.mt - d.ut * d.ms = d.mr
  e3 : d.us * d.mr - d.ur * d.ms = 3 * d.mr * d.ms - d.mt
  mr_pos : 0 < d.mr
  ms_pos : 0 < d.ms
  mr_lt : d.mr < d.mt
  ms_lt : d.ms < d.mt
  ur_nonneg : 0 ≤ d.ur
  us_le : 2 * d.us ≤ d.ms

lemma inv_root : Inv root := by
  constructor <;> norm_num [root]

lemma Inv.mt_pos {d : Node} (h : Inv d) : 0 < d.mt := lt_trans h.mr_pos h.mr_lt

lemma Inv.ut_pos {d : Node} (h : Inv d) : 0 < d.ut := by
  have h1 := h.e1
  have h2 := h.ms_pos
  have h3 := h.mr_pos
  have h4 := h.ur_nonneg
  have h5 := h.mt_pos
  by_contra hneg
  rw [not_lt] at hneg
  have : d.ut * d.mr ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg h3.le
  have : 0 ≤ d.ur * d.mt := mul_nonneg h4 h5.le
  linarith

lemma Inv.two_ut_lt {d : Node} (h : Inv d) : 2 * d.ut < d.mt := by
  have h2 := h.e2
  have h3 := h.mr_pos
  have h4 := h.ms_pos
  have h5 := h.us_le
  have h6 := h.mt_pos
  -- 2 ut ms = 2 us mt - 2 mr < ms mt
  have h7 : 2 * d.us * d.mt ≤ d.ms * d.mt := mul_le_mul_of_nonneg_right h5 h6.le
  have h8 : 2 * d.ut * d.ms < d.mt * d.ms := by nlinarith
  exact lt_of_mul_lt_mul_right h8 h4.le

lemma inv_stepL {d : Node} (h : Inv d) : Inv (stepL d) := by
  have hmr := h.mr_pos
  have hms := h.ms_pos
  have hmt := h.mt_pos
  have h1 := h.mr_lt
  have h2 := h.ms_lt
  have hut := h.two_ut_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [stepL]
  · linear_combination h.markov
  · linear_combination 3 * d.mr * h.e1 - h.e3
  · linear_combination h.e2
  · linear_combination h.e1
  · exact hmr
  · exact hmt
  · nlinarith
  · nlinarith
  · exact h.ur_nonneg
  · exact hut.le

lemma inv_stepR {d : Node} (h : Inv d) : Inv (stepR d) := by
  have hmr := h.mr_pos
  have hms := h.ms_pos
  have hmt := h.mt_pos
  have h1 := h.mr_lt
  have h2 := h.ms_lt
  have hut := h.ut_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [stepR]
  · linear_combination h.markov
  · linear_combination h.e1
  · linear_combination 3 * d.ms * h.e2 - h.e3
  · linear_combination h.e2
  · exact hmt
  · exact hms
  · nlinarith
  · nlinarith
  · exact hut.le
  · exact h.us_le

lemma inv_step {d : Node} (h : Inv d) (b : Bool) : Inv (step d b) := by
  cases b
  · exact inv_stepL h
  · exact inv_stepR h

lemma inv_run {d : Node} (h : Inv d) (p : List Bool) : Inv (run d p) := by
  induction p generalizing d with
  | nil => exact h
  | cons b p ih => exact ih (inv_step h b)

lemma run_append (d : Node) (p q : List Bool) : run d (p ++ q) = run (run d p) q := by
  induction p generalizing d with
  | nil => rfl
  | cons b p ih => exact ih (step d b)

/-- Three positive fractions in a row. -/
lemma chain_lt {a b c d e f : ℤ} (hd : 0 < d) (hb : 0 < b) (hf : 0 < f)
    (h1 : a * d < c * b) (h2 : c * f < e * d) : a * f < e * b := by
  have h3 : a * d * f < c * b * f := mul_lt_mul_of_pos_right h1 hf
  have h4 : c * f * b < e * d * b := mul_lt_mul_of_pos_right h2 hb
  have h5 : a * f * d < e * b * d := by nlinarith
  exact lt_of_mul_lt_mul_right h5 hd.le

/-- Every vertex below `d` has its ratio `ut / mt` strictly between `ur / mr` and `us / ms`. -/
lemma between {d : Node} (h : Inv d) (p : List Bool) :
    d.ur * (run d p).mt < (run d p).ut * d.mr ∧ (run d p).ut * d.ms < d.us * (run d p).mt := by
  induction p generalizing d with
  | nil =>
    have h1 := h.e1
    have h2 := h.e2
    have h3 := h.ms_pos
    have h4 := h.mr_pos
    constructor
    · show d.ur * d.mt < d.ut * d.mr
      linarith
    · show d.ut * d.ms < d.us * d.mt
      linarith
  | cons b p ih =>
    have hx := inv_run (inv_step h b) p
    have hxt := hx.mt_pos
    have hmt := h.mt_pos
    have hmr := h.mr_pos
    have hms := h.ms_pos
    have h1 := h.e1
    have h2 := h.e2
    cases b
    · -- left subtree
      obtain ⟨ihl, ihr⟩ := ih (inv_stepL h)
      show d.ur * (run (stepL d) p).mt < (run (stepL d) p).ut * d.mr ∧
        (run (stepL d) p).ut * d.ms < d.us * (run (stepL d) p).mt
      have hr : (run (stepL d) p).ut * d.mt < d.ut * (run (stepL d) p).mt := ihr
      refine ⟨ihl, ?_⟩
      exact chain_lt hmt hxt hms hr (by linarith)
    · -- right subtree
      obtain ⟨ihl, ihr⟩ := ih (inv_stepR h)
      show d.ur * (run (stepR d) p).mt < (run (stepR d) p).ut * d.mr ∧
        (run (stepR d) p).ut * d.ms < d.us * (run (stepR d) p).mt
      have hl : d.ut * (run (stepR d) p).mt < (run (stepR d) p).ut * d.mt := ihl
      refine ⟨?_, ihr⟩
      exact chain_lt hmt hmr hxt (by linarith) hl

lemma left_lt {d : Node} (h : Inv d) (p : List Bool) :
    (run (stepL d) p).ut * d.mt < d.ut * (run (stepL d) p).mt :=
  (between (inv_stepL h) p).2

lemma right_gt {d : Node} (h : Inv d) (p : List Bool) :
    d.ut * (run (stepR d) p).mt < (run (stepR d) p).ut * d.mt :=
  (between (inv_stepR h) p).1

/-- The ratio `ut / mt` determines the path. -/
lemma path_unique {d : Node} (h : Inv d) (p q : List Bool)
    (heq : (run d p).ut * (run d q).mt = (run d q).ut * (run d p).mt) : p = q := by
  induction p generalizing d q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      exfalso
      cases b
      · have := left_lt h q
        have e : d.ut * (run (stepL d) q).mt = (run (stepL d) q).ut * d.mt := heq
        linarith
      · have := right_gt h q
        have e : d.ut * (run (stepR d) q).mt = (run (stepR d) q).ut * d.mt := heq
        linarith
  | cons b p ih =>
    cases q with
    | nil =>
      exfalso
      cases b
      · have := left_lt h p
        have e : (run (stepL d) p).ut * d.mt = d.ut * (run (stepL d) p).mt := heq
        linarith
      · have := right_gt h p
        have e : (run (stepR d) p).ut * d.mt = d.ut * (run (stepR d) p).mt := heq
        linarith
    | cons b' q =>
      have hmt := h.mt_pos
      cases b <;> cases b'
      · have := ih (inv_stepL h) q heq
        rw [this]
      · exfalso
        have e : (run (stepL d) p).ut * (run (stepR d) q).mt =
          (run (stepR d) q).ut * (run (stepL d) p).mt := heq
        have hx := (inv_run (inv_stepL h) p).mt_pos
        have hy := (inv_run (inv_stepR h) q).mt_pos
        have := chain_lt hmt hx hy (left_lt h p) (right_gt h q)
        linarith
      · exfalso
        have e : (run (stepR d) p).ut * (run (stepL d) q).mt =
          (run (stepL d) q).ut * (run (stepR d) p).mt := heq
        have hx := (inv_run (inv_stepR h) p).mt_pos
        have hy := (inv_run (inv_stepL h) q).mt_pos
        have := chain_lt hmt hy hx (left_lt h q) (right_gt h p)
        linarith
      · have := ih (inv_stepR h) q heq
        rw [this]

lemma run_snoc (d : Node) (p : List Bool) (b : Bool) : run d (p ++ [b]) = step (run d p) b := by
  rw [run_append]
  rfl

/-- Markov's reduction: every normalized Markov triple with largest entry above `2` is a vertex
of the tree. -/
lemma complete : ∀ c a b : ℕ, 2 < c → IsNormalizedMarkovTriple a b c →
    ∃ p : List Bool, (run root p).mt = (c : ℤ) ∧
      (((run root p).mr = (a : ℤ) ∧ (run root p).ms = (b : ℤ)) ∨
        ((run root p).mr = (b : ℤ) ∧ (run root p).ms = (a : ℤ))) := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro a b hc ht
    obtain ⟨ha, hab, hbc, heq⟩ := ht
    have hblt : b < c := markov_lt_of_gt_two hc ⟨ha, hab, hbc, heq⟩
    have hsq : a ^ 2 + b ^ 2 < c ^ 2 := markov_sq_add_lt ha hab hblt heq
    have h3 : c < 3 * a * b := by nlinarith
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c + c' = 3 * a * b := ⟨3 * a * b - c, by omega⟩
    have hc'pos : 0 < c' := by omega
    have e2 : (c : ℤ) + c' = 3 * a * b := by exact_mod_cast hc'
    have e0 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by exact_mod_cast heq
    have e1 : (c : ℤ) * c' = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
      linear_combination (c : ℤ) * e2 - e0
    have heq'Z : (a : ℤ) ^ 2 + (c' : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * a * c' * b := by
      linear_combination (c' : ℤ) * e2 - e1
    have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have habZ : (a : ℤ) ≤ b := by exact_mod_cast hab
    have hbltZ : (b : ℤ) < c := by exact_mod_cast hblt
    have hcZ : (2 : ℤ) < c := by exact_mod_cast hc
    have hc'lt : c' < b := by
      by_contra hge
      have hb : (b : ℤ) ≤ c' := by exact_mod_cast not_lt.mp hge
      have key : ((c : ℤ) - b) * ((c' : ℤ) - b) = (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - 3 * a * (b : ℤ) ^ 2 := by
        linear_combination e1 - (b : ℤ) * e2
      have hnn : (0 : ℤ) ≤ ((c : ℤ) - b) * ((c' : ℤ) - b) :=
        mul_nonneg (by linarith) (by linarith)
      have h5 : (0 : ℤ) ≤ ((a : ℤ) - 1) * (b : ℤ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have hab' : (a : ℤ) = b := by
        by_contra hne
        have hlt : (a : ℤ) < b := lt_of_le_of_ne habZ hne
        have h6 : (0 : ℤ) < ((b : ℤ) - a) * ((b : ℤ) + a) := mul_pos (by linarith) (by linarith)
        nlinarith
      have hb1 : (b : ℤ) = 1 := by
        have hbpos : (1 : ℤ) ≤ b := by linarith
        by_contra hne
        have hlt : (1 : ℤ) < b := lt_of_le_of_ne hbpos (Ne.symm hne)
        have h7 : (0 : ℤ) < ((b : ℤ) - 1) * (b : ℤ) ^ 2 := mul_pos (by linarith) (by positivity)
        rw [hab'] at key
        nlinarith
      rw [hab', hb1] at e0
      nlinarith
    have hc'ltZ : (c' : ℤ) < b := by exact_mod_cast hc'lt
    by_cases hb2 : b ≤ 2
    · -- the triple is (1, 2, 5)
      have hb' : b = 1 ∨ b = 2 := by omega
      rcases hb' with rfl | rfl
      · have ha1 : a = 1 := by omega
        subst ha1
        omega
      · have ha' : a = 1 ∨ a = 2 := by omega
        rcases ha' with rfl | rfl
        · have hc5 : c = 5 := by
            have hle : c ≤ 5 := by omega
            interval_cases c <;> omega
          subst hc5
          exact ⟨[], rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exfalso
          have hle : c ≤ 11 := by omega
          interval_cases c <;> omega
    · have hb2' : 2 < b := by omega
      have hcase : ∃ p : List Bool, (run root p).mt = (b : ℤ) ∧
          (((run root p).mr = (a : ℤ) ∧ (run root p).ms = (c' : ℤ)) ∨
            ((run root p).mr = (c' : ℤ) ∧ (run root p).ms = (a : ℤ))) := by
        by_cases hac : a ≤ c'
        · exact ih b hblt a c' hb2' ⟨ha, hac, hc'lt.le, by exact_mod_cast heq'Z⟩
        · have hca : c' ≤ a := by omega
          have heq'' : c' ^ 2 + a ^ 2 + b ^ 2 = 3 * c' * a * b := by
            have : (c' : ℤ) ^ 2 + (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * c' * a * b := by
              linear_combination heq'Z
            exact_mod_cast this
          obtain ⟨p, hp, hp'⟩ := ih b hblt c' a hb2' ⟨hc'pos, hca, hab, heq''⟩
          exact ⟨p, hp, hp'.symm⟩
      obtain ⟨p, hpt, hp⟩ := hcase
      rcases hp with ⟨hr, hs⟩ | ⟨hr, hs⟩
      · refine ⟨p ++ [false], ?_, Or.inl ⟨?_, ?_⟩⟩
        · rw [run_snoc]
          show 3 * (run root p).mr * (run root p).mt - (run root p).ms = (c : ℤ)
          rw [hr, hpt, hs]
          linarith
        · rw [run_snoc]
          exact hr
        · rw [run_snoc]
          exact hpt
      · refine ⟨p ++ [true], ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [run_snoc]
          show 3 * (run root p).mt * (run root p).ms - (run root p).mr = (c : ℤ)
          rw [hr, hpt, hs]
          linarith
        · rw [run_snoc]
          exact hpt
        · rw [run_snoc]
          exact hs

/-- The characteristic number is a square root of `-1` modulo the largest entry. -/
lemma char_dvd {d : Node} (h : Inv d) (hc : IsCoprime d.mr d.mt) : d.mt ∣ d.ut ^ 2 + 1 := by
  have hid : d.mr ^ 2 * (d.ut ^ 2 + 1) =
      d.mt * (3 * d.mr * d.ms - d.mt + 2 * d.ms * d.ur + d.ur ^ 2 * d.mt) := by
    linear_combination (d.ut * d.mr + d.ms + d.ur * d.mt) * h.e1 + h.markov
  have hdvd : d.mt ∣ d.mr ^ 2 * (d.ut ^ 2 + 1) := ⟨_, hid⟩
  exact (hc.symm.pow_right (n := 2)).dvd_of_dvd_mul_left hdvd

/-- Square roots of `-1` modulo twice a power of an odd prime: at most one below the half. -/
lemma roots_le {c m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : c = 2 * m)
    (hm : ∀ q : ℕ, q.Prime → q ∣ m → q = p)
    {x y : ℕ} (hyx : y ≤ x) (hx : 2 * x < c) (hy0 : 0 < y)
    (hxc : c ∣ x ^ 2 + 1) (hyc : c ∣ y ^ 2 + 1) : x = y := by
  have h2c : 2 ∣ c := ⟨m, hc⟩
  have hmc : m ∣ c := ⟨2, by rw [hc]; ring⟩
  have odd_of : ∀ z : ℕ, c ∣ z ^ 2 + 1 → z % 2 = 1 := by
    intro z hz
    have h2 : 2 ∣ z ^ 2 + 1 := h2c.trans hz
    by_contra hne
    have hz0 : z % 2 = 0 := by omega
    have hz2 : z ^ 2 % 2 = 0 := by
      rw [Nat.pow_mod, hz0]
    omega
  have hxodd := odd_of x hxc
  have hyodd := odd_of y hyc
  obtain ⟨k, rfl⟩ : ∃ k, x = y + k := ⟨x - y, by omega⟩
  have hsplit : (y + k) ^ 2 + 1 = (y ^ 2 + 1) + k * (2 * y + k) := by ring
  have hkS : c ∣ k * (2 * y + k) := by
    rw [hsplit] at hxc
    exact (Nat.dvd_add_right hyc).mp hxc
  have hmkS : m ∣ k * (2 * y + k) := hmc.trans hkS
  have h2m : Nat.Coprime 2 m := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    exact hp2 (hm 2 Nat.prime_two h).symm
  have h2k : 2 ∣ k := by omega
  have h2S : 2 ∣ 2 * y + k := by omega
  have hk0 : k = 0 := by
    by_cases hcop : Nat.Coprime m (2 * y + k)
    · have hmk : m ∣ k := hcop.dvd_of_dvd_mul_right hmkS
      have hck : c ∣ k := by
        rw [hc]
        exact h2m.mul_dvd_of_dvd_of_dvd h2k hmk
      exact Nat.eq_zero_of_dvd_of_lt hck (by omega)
    · exfalso
      obtain ⟨q, hq, hqm, hqS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      have hqp : q = p := hm q hq hqm
      subst hqp
      have hcopk : Nat.Coprime m k := by
        by_contra hnc
        obtain ⟨r, hr, hrm, hrk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hrq : r = q := hm r hr hrm
        subst hrq
        have h2y : r ∣ 2 * y := (Nat.dvd_add_left hrk).mp hqS
        have hry : r ∣ y := by
          rcases (Nat.Prime.dvd_mul hr).mp h2y with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hp2
          · exact h
        have hry2 : r ∣ y ^ 2 := dvd_pow hry (by norm_num)
        have hr1 : r ∣ y ^ 2 + 1 := (hqm.trans hmc).trans hyc
        have : r ∣ 1 := (Nat.dvd_add_right hry2).mp hr1
        exact hr.one_lt.ne' (Nat.dvd_one.mp this)
      have hmS : m ∣ 2 * y + k := hcopk.dvd_of_dvd_mul_left hmkS
      have hcS : c ∣ 2 * y + k := by
        rw [hc]
        exact h2m.mul_dvd_of_dvd_of_dvd h2S hmS
      have := Nat.eq_zero_of_dvd_of_lt hcS (by omega)
      omega
  omega

lemma roots {c m p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : c = 2 * m)
    (hm : ∀ q : ℕ, q.Prime → q ∣ m → q = p)
    {x y : ℕ} (hx0 : 0 < x) (hx : 2 * x < c) (hy0 : 0 < y) (hy : 2 * y < c)
    (hxc : c ∣ x ^ 2 + 1) (hyc : c ∣ y ^ 2 + 1) : x = y := by
  rcases le_total y x with h | h
  · exact roots_le hp hp2 hc hm h hx hy0 hxc hyc
  · exact (roots_le hp hp2 hc hm h hy hx0 hyc hxc).symm

end OMA.MarkovTwicePrimePower

open OMA.MarkovTwicePrimePower

theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H2 := by
  intro a b c a' b' ht ht' heven h4 hcard
  have hcpos : 0 < c := by
    obtain ⟨ha, hab, hbc, _⟩ := ht
    omega
  -- the odd prime
  obtain ⟨p, hpe⟩ := Finset.card_eq_one.mp hcard
  have hpmem : p ∈ c.primeFactors.erase 2 := by
    rw [hpe]
    exact Finset.mem_singleton_self p
  obtain ⟨hp2, hpc⟩ := Finset.mem_erase.mp hpmem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpc
  obtain ⟨m, hm⟩ : ∃ m, c = 2 * m := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨r, by omega⟩
  have hm' : ∀ q : ℕ, q.Prime → q ∣ m → q = p := by
    intro q hq hqm
    have hqc : q ∣ c := hqm.trans ⟨2, by rw [hm]; ring⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht2⟩ := hqm
      omega
    have hqmem : q ∈ c.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqc, hcpos.ne'⟩⟩
    rw [hpe] at hqmem
    exact Finset.mem_singleton.mp hqmem
  have hc2 : 2 < c := by
    have hpc' : p ∣ c := Nat.dvd_of_mem_primeFactors hpc
    have hple : p ≤ c := Nat.le_of_dvd hcpos hpc'
    have := hp.two_le
    omega
  -- both triples are vertices of the Markov tree
  obtain ⟨P, hPt, hP⟩ := complete c a b hc2 ht
  obtain ⟨P', hPt', hP'⟩ := complete c a' b' hc2 ht'
  have hI := inv_run inv_root P
  have hI' := inv_run inv_root P'
  obtain ⟨_, hcbc, hcac⟩ := markov_coprime ht
  obtain ⟨_, hcbc', hcac'⟩ := markov_coprime ht'
  have hcop : IsCoprime (run root P).mr (run root P).mt := by
    rcases hP with ⟨hr, _⟩ | ⟨hr, _⟩
    · rw [hr, hPt]
      exact Nat.isCoprime_iff_coprime.mpr hcac
    · rw [hr, hPt]
      exact Nat.isCoprime_iff_coprime.mpr hcbc
  have hcop' : IsCoprime (run root P').mr (run root P').mt := by
    rcases hP' with ⟨hr, _⟩ | ⟨hr, _⟩
    · rw [hr, hPt']
      exact Nat.isCoprime_iff_coprime.mpr hcac'
    · rw [hr, hPt']
      exact Nat.isCoprime_iff_coprime.mpr hcbc'
  have hdiv := char_dvd hI hcop
  have hdiv' := char_dvd hI' hcop'
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le hI.ut_pos.le
  obtain ⟨x', hx'⟩ := Int.eq_ofNat_of_zero_le hI'.ut_pos.le
  have hxpos := hI.ut_pos
  have hxpos' := hI'.ut_pos
  have hxlt := hI.two_ut_lt
  have hxlt' := hI'.two_ut_lt
  rw [hx] at hdiv hxpos hxlt
  rw [hx'] at hdiv' hxpos' hxlt'
  rw [hPt] at hdiv hxlt
  rw [hPt'] at hdiv' hxlt'
  have hxc : c ∣ x ^ 2 + 1 := by exact_mod_cast hdiv
  have hxc' : c ∣ x' ^ 2 + 1 := by exact_mod_cast hdiv'
  have hx0 : 0 < x := by exact_mod_cast hxpos
  have hx0' : 0 < x' := by exact_mod_cast hxpos'
  have hx2 : 2 * x < c := by exact_mod_cast hxlt
  have hx2' : 2 * x' < c := by exact_mod_cast hxlt'
  have hxx : x = x' := roots hp hp2 hm hm' hx0 hx2 hx0' hx2' hxc hxc'
  have hpath : P = P' := by
    apply path_unique inv_root
    rw [hx, hx', hPt, hPt', hxx]
  subst hpath
  obtain ⟨_, hab, _, _⟩ := ht
  obtain ⟨_, hab', _, _⟩ := ht'
  rcases hP with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> rcases hP' with ⟨hr', hs'⟩ | ⟨hr', hs'⟩
  · have e1 : (a : ℤ) = a' := hr.symm.trans hr'
    have e2 : (b : ℤ) = b' := hs.symm.trans hs'
    omega
  · have e1 : (a : ℤ) = b' := hr.symm.trans hr'
    have e2 : (b : ℤ) = a' := hs.symm.trans hs'
    omega
  · have e1 : (b : ℤ) = a' := hr.symm.trans hr'
    have e2 : (a : ℤ) = b' := hs.symm.trans hs'
    omega
  · have e1 : (b : ℤ) = b' := hr.symm.trans hr'
    have e2 : (a : ℤ) = a' := hs.symm.trans hs'
    omega
