import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R2.H3.R2.H1
-- Credit: @jannces

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H1_R1

/-- The distinct-donor case: the two window primes are 2u-1 and 2v-1 for distinct
repeated primes u < v of n, both 1 mod 3, with 48554 < u and v at most 63472. -/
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
    padicValNat 2 n % 8192 ≠ 4096 →
    (∀ t : ℕ, t.Prime → 63472<t → t<117804 → t%3=2 → ¬t∣n) →
    padicValNat 2 n % 128 = 64 → 274177 ∣ n → (137089∈S ∨ 274177∈S) →
    ∀ u v : ℕ, u ∈ S → v ∈ S → u < v → u % 3 = 1 → v % 3 = 1 → 48554 < u → v ≤ 63472 →
    100000 ≤ 2 * v - 1 →
    (2 * u - 1).Prime → 2 * u - 1 ∣ n → ¬ (2 * u - 1) ^ 2 ∣ n →
    (2 * v - 1).Prime → 2 * v - 1 ∣ n → ¬ (2 * v - 1) ^ 2 ∣ n →
    (∀ c : ℕ, 19423 < c → c.Prime → c ∣ n → ¬ c ^ 2 ∣ n → c < 126943 →
      c = 2 * u - 1 ∨ c = 2 * v - 1) →
    padicValNat 2 n ≤ A

/-- Unitary abundancy bound: the simple prime divisors of a unitary perfect number
satisfy prod (p+1)/p at most 2. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) → ∏ p ∈ P, (((p : ℚ) + 1) / p) ≤ 2

lemma F_le {x c : ℕ} (hx : 0 < x) (h : x ≤ c) : ((c:ℚ)+1)/c ≤ ((x:ℚ)+1)/x := by
  have : (0:ℚ) < x := by exact_mod_cast hx
  have : (x:ℚ) ≤ c := by exact_mod_cast h
  have : (0:ℚ) < c := by linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma W_le {x c : ℕ} (hx : 0 < x) (h : x ≤ c) : 1 + 5/(c:ℚ) ≤ 1 + 5/(x:ℚ) := by
  have : (0:ℚ) < x := by exact_mod_cast hx
  have : (x:ℚ) ≤ c := by exact_mod_cast h
  gcongr

theorem fin_check : ∀ k, k < 725 → (31012 + k) % 3 = 1 →
    ∃ p, p < 152 ∧ 2 ≤ p ∧ (p ∣ 31012 + k ∨ p ∣ 2*(31012 + k)-1 ∨ p ∣ 4*(31012 + k)-3) := by
  decide +kernel

lemma shared_impossible (z : ℕ) (hz1 : 25000 ≤ z) (hz2 : z ≤ 31736)
    (hp : z.Prime) (ha : (2*z-1).Prime) (hb : (4*z-3).Prime) (hz3 : z % 3 = 1)
    (h : ∏ p ∈ insert (2*z-1) (insert (4*z-3)
      ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)), (((p:ℚ)+1)/p) ≤ 2) : False := by
  have hT : ∏ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), (((p:ℚ)+1)/p)
      = 281474976710656/140740892133313 := by
    simp [Finset.prod_insert]; norm_num
  rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), hT] at h
  by_cases hz : z ≤ 31011
  · have h1 := F_le (x := 2*z-1) (c := 62021) (by omega) (by omega)
    have h2 := F_le (x := 4*z-3) (c := 124041) (by omega) (by omega)
    have h3 : (0:ℚ) ≤ ((((4*z-3 : ℕ)):ℚ)+1)/((4*z-3 : ℕ):ℚ) := by positivity
    norm_num at h1 h2
    nlinarith
  · obtain ⟨p, hp1, hp2, hd⟩ := fin_check (z - 31012) (by omega) (by omega)
    have e : 31012 + (z - 31012) = z := by omega
    rw [e] at hd
    rcases hd with hd | hd | hd
    · have := (Nat.prime_def.1 hp).2 p hd; omega
    · have := (Nat.prime_def.1 ha).2 p hd; omega
    · have := (Nat.prime_def.1 hb).2 p hd; omega

lemma pair_bound (S : Finset ℕ)
    (hY : ∏ z ∈ S, (1 + 5/(z:ℚ)) ≤ 5001/5000) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : (1+5/(x:ℚ))*(1+5/(y:ℚ)) ≤ 5001/5000 := by
  have hsub : ({x, y} : Finset ℕ) ⊆ S := by
    intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption
  have := Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => (1 + 5/(z:ℚ))) hsub
    (fun i _ => by positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_pair hxy] at this
  linarith

lemma triple_bound (S : Finset ℕ)
    (hY : ∏ z ∈ S, (1 + 5/(z:ℚ)) ≤ 5001/5000) {x y w : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hw : w ∈ S)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) :
    (1+5/(x:ℚ))*((1+5/(y:ℚ))*(1+5/(w:ℚ))) ≤ 5001/5000 := by
  have hsub : ({x, y, w} : Finset ℕ) ⊆ S := by
    intro t ht; simp at ht; rcases ht with rfl|rfl|rfl <;> assumption
  have := Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => (1 + 5/(z:ℚ))) hsub
    (fun i _ => by positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_insert (by simp [hxy, hxw]), Finset.prod_pair hyw] at this
  linarith

lemma pair_contra {x y : ℕ} (hx0 : 0 < x) (hy0 : 0 < y) (hx : x ≤ 31736) (hy : y ≤ 63472)
    (h : (1+5/(x:ℚ))*(1+5/(y:ℚ)) ≤ 5001/5000) : False := by
  have h1 := W_le hx0 hx
  have h2 := W_le hy0 hy
  have h3 : (0:ℚ) ≤ 5/(y:ℚ) := by positivity
  norm_num at h1 h2
  nlinarith

lemma triple_contra {x y w : ℕ} (hx0 : 0 < x) (hy0 : 0 < y) (hw0 : 0 < w) (hx : x ≤ 48554)
    (hy : y ≤ 63472) (hw : w ≤ 274177)
    (h : (1+5/(x:ℚ))*((1+5/(y:ℚ))*(1+5/(w:ℚ))) ≤ 5001/5000) : False := by
  have h1 := W_le hx0 hx
  have h2 := W_le hy0 hy
  have h3 := W_le hw0 hw
  have h4 : (0:ℚ) ≤ 5/(y:ℚ) := by positivity
  have h5 : (0:ℚ) ≤ 5/(w:ℚ) := by positivity
  have h7 : ((1:ℚ) + 5/63472) * (1 + 5/274177) ≤ (1+5/(y:ℚ))*(1+5/(w:ℚ)) := by
    apply mul_le_mul h2 h3 (by norm_num) (by positivity)
  norm_num at h1 h7
  nlinarith

lemma triple_contra' {x y w : ℕ} (hx0 : 25000 ≤ x) (hy0 : 25000 ≤ y) (hx : x ≤ 48554)
    (hy : y ≤ 63472) (hw : 137089 ≤ w ∧ w ≤ 274177)
    (h : (1+5/(x:ℚ))*((1+5/(y:ℚ))*(1+5/(w:ℚ))) ≤ 5001/5000) : False :=
  triple_contra (by omega) (by omega) (by omega) hx hy hw.2 h

lemma pair_contra' {x y : ℕ} (hx0 : 25000 ≤ x) (hy0 : 25000 ≤ y) (hx : x ≤ 31736) (hy : y ≤ 63472)
    (h : (1+5/(x:ℚ))*(1+5/(y:ℚ)) ≤ 5001/5000) : False :=
  pair_contra (by omega) (by omega) hx hy h

lemma ar_four (a z : ℕ) (ha : a < 126943)
    (h : (a + 1 = 4*z ∧ z%3=2) ∨ (a+3 = 4*z ∧ z%3=1)) : z ≤ 31736 := by omega

lemma ar_same (a b z : ℕ) (hz : 25000 ≤ z) (hab : a < b) (hb2 : b < 126943)
    (hF1 : (a+1 = 2*z ∧ z%3=1) ∨ (a+1 = 4*z ∧ z%3=2) ∨ (a+3 = 4*z ∧ z%3=1))
    (hF2 : (b+1 = 2*z ∧ z%3=1) ∨ (b+1 = 4*z ∧ z%3=2) ∨ (b+3 = 4*z ∧ z%3=1)) :
    a = 2*z-1 ∧ b = 4*z-3 ∧ z%3=1 ∧ z ≤ 31736 := by omega

lemma ar_ne {x y : ℕ} (h : x ≤ 63472) (h' : 63472 < y) : x ≠ y := by omega

lemma ar_dist (a b u v : ℕ) (hab : a < b) (hb : 100000 ≤ b) (hu : a + 1 = 2*u) (hv : b + 1 = 2*v) :
    u < v ∧ 2*u-1 = a ∧ 2*v-1 = b ∧ 100000 ≤ 2*v-1 := by omega

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2.H1 := by
  intro hH1 hH2
  obtain ⟨A, hA⟩ := hH1
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hS1 hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48 hY hS25
    h8191 h7933 h16381 h19423 hsmall h8192 ht h128 h274 hR
  intro extra window classified hcl
  simp only [extra, window, classified] at hcl
  obtain ⟨a, b, ⟨⟨⟨ha1, hap, hadvd, hasq⟩, ha2⟩, ha3, z1, hz1S, hz1le, hF1⟩,
    ⟨⟨⟨hb1, hbp, hbdvd, hbsq⟩, hb2⟩, hb3, z2, hz2S, hz2le, hF2⟩, hab, hb100, hwin⟩ := hcl
  have hF1' : (a+1 = 2*z1 ∧ z1%3=1) ∨ (a+1 = 4*z1 ∧ z1%3=2) ∨ (a+3 = 4*z1 ∧ z1%3=1) := by
    rcases hF1 with h | h | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hF2' : (b+1 = 2*z2 ∧ z2%3=1) ∨ (b+1 = 4*z2 ∧ z2%3=2) ∨ (b+3 = 4*z2 ∧ z2%3=1) := by
    rcases hF2 with h | h | ⟨h1, h2, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hz1g := hS25 z1 hz1S
  have hz2g := hS25 z2 hz2S
  have hz1p := ((hS z1).1 hz1S).1
  have hsimple : ∀ p, p.Prime → p ≠ 2 → p < 25000 → ¬ p ^ 2 ∣ n := by
    intro p hp h2 hlt hsq2
    exact absurd (hS25 p ((hS p).2 ⟨hp, h2, hsq2⟩)) (not_le.2 hlt)
  by_cases hz : z1 = z2
  · exfalso
    rw [← hz] at hF2'
    obtain ⟨rfl, rfl, hz3, hz4⟩ := ar_same a b z1 hz1g hab hb2 hF1' hF2'
    apply shared_impossible z1 hz1g hz4 hz1p hap hbp hz3
    apply hH2 n hn
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hap, hadvd, hasq⟩
    · exact ⟨hbp, hbdvd, hbsq⟩
    · exact ⟨by norm_num, h3, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h5, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h7, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h19, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h31, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h223, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h607, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h3967, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h8191, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, h19423, hsimple _ (by norm_num) (by norm_num) (by norm_num)⟩
  · have hpair := pair_bound S hY hz1S hz2S hz
    have hA2 : a + 1 = 2*z1 ∧ z1 % 3 = 1 := by
      rcases hF1' with h | h | h
      · exact h
      · exact (pair_contra' hz1g hz2g (ar_four a z1 ha2 (Or.inl h)) hz2le hpair).elim
      · exact (pair_contra' hz1g hz2g (ar_four a z1 ha2 (Or.inr h)) hz2le hpair).elim
    have hpair' : (1+5/(z2:ℚ))*(1+5/(z1:ℚ)) ≤ 5001/5000 := by rw [mul_comm]; exact hpair
    have hB2 : b + 1 = 2*z2 ∧ z2 % 3 = 1 := by
      rcases hF2' with h | h | h
      · exact h
      · exact (pair_contra' hz2g hz1g (ar_four b z2 hb2 (Or.inl h)) hz1le hpair').elim
      · exact (pair_contra' hz2g hz1g (ar_four b z2 hb2 (Or.inr h)) hz1le hpair').elim
    obtain ⟨huv, ea, eb, hv1⟩ := ar_dist a b z1 z2 hab hb100 hA2.1 hB2.1
    have hu : 48554 < z1 := by
      by_contra hlt
      have hlt' : z1 ≤ 48554 := not_lt.1 hlt
      rcases hR with hr | hr
      · exact triple_contra' hz1g hz2g hlt' hz2le (by norm_num)
          (triple_bound S hY hz1S hz2S hr hz (ar_ne hz1le (by norm_num)) (ar_ne hz2le (by norm_num)))
      · exact triple_contra' hz1g hz2g hlt' hz2le (by norm_num)
          (triple_bound S hY hz1S hz2S hr hz (ar_ne hz1le (by norm_num)) (ar_ne hz2le (by norm_num)))
    refine hA n hn hsq S hS hS1 hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48 hY hS25
      h8191 h7933 h16381 h19423 hsmall h8192 ht h128 h274 hR z1 z2 hz1S hz2S huv
      hA2.2 hB2.2 hu hz2le hv1 (ea ▸ hap) (ea ▸ hadvd) (ea ▸ hasq)
      (eb ▸ hbp) (eb ▸ hbdvd) (eb ▸ hbsq) ?_
    intro c hc1 hcp hcd hcsq hclt
    rw [ea, eb]
    exact hwin c ⟨⟨hc1, hcp, hcd, hcsq⟩, hclt⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H1_R1
