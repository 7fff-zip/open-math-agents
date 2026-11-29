import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1

/-!
# The six successors of the endpoint at 13 in Erdős 1052

The cutoff at 48 gives six eligible successors. Rational charge bounds close
the four branches beginning at 29, 31, 43, and 47. The two remaining
hypotheses begin at 17 and 19. The witness-union argument follows #58318, which adapted #49265.
-/

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1

/-- The branch starting at 17. -/
def H1 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 48 17 0 65536 {5,11,13,17} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

/-- The branch starting at 19. -/
def H2 : Prop :=
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  ∃ W : ℕ→ℕ→ℕ→ℕ→Finset ℕ→Prop, W 48 19 2 131072 {11,13,19} ∧
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X →
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 30000 in
set_option synthInstance.maxSize 8192 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1.H1 := by
  let Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
  let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
  let step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
    let K := 3^(c+1)*(∏f∈X,f)
    2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
    2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
    (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
    (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
    (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
     1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
    (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
     1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
     2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
    (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
     ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
    ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
     1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
     W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
  let valid (W : Family) : Prop :=
    (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X

  change (∃ W : Family, W 48 17 0 65536 {5,11,13,17} ∧ valid W) →
    (∃ W : Family, W 48 19 2 131072 {11,13,19} ∧ valid W) →
    (∃ W : Family, W 49 13 2 32768 {5,11,13} ∧ valid W)
  rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩
  let first : Family := fun l b c D X => l=48 ∧ b=17 ∧ c=0 ∧ D=65536 ∧ X={5,11,13,17}
  let second : Family := fun l b c D X => l=48 ∧ b=19 ∧ c=2 ∧ D=131072 ∧ X={11,13,19}
  let Finite : Family := fun l b c D X =>
    (l=49 ∧ b=13 ∧ c=2 ∧ D=32768 ∧ X={5,11,13}) ∨
    (l=48 ∧ b=29 ∧ c=1 ∧ D=65536 ∧ X={11,13,29}) ∨
    (l=47 ∧ b=31 ∧ c=1 ∧ D=2097152 ∧ X={11,13,29,31}) ∨
    (l=46 ∧ b=43 ∧ c=1 ∧ D=8388608 ∧ X={13,29,31,43}) ∨
    (l=45 ∧ b=47 ∧ c=0 ∧ D=134217728 ∧ X={13,29,31,43,47}) ∨
    (l=44 ∧ b=61 ∧ c=0 ∧ D=268435456 ∧ X={13,29,43,47,61}) ∨
    (l=43 ∧ b=103 ∧ c=0 ∧ D=2147483648 ∧ X={29,43,47,61,103}) ∨
    (l=42 ∧ b=127 ∧ c=0 ∧ D=274877906944 ∧ X={29,43,47,61,103,127}) ∨
    (l=44 ∧ b=103 ∧ c=0 ∧ D=1073741824 ∧ X={29,31,43,47,103}) ∨
    (l=45 ∧ b=61 ∧ c=1 ∧ D=16777216 ∧ X={13,29,43,61}) ∨
    (l=44 ∧ b=103 ∧ c=1 ∧ D=134217728 ∧ X={29,43,61,103}) ∨
    (l=46 ∧ b=47 ∧ c=0 ∧ D=33554432 ∧ X={11,13,29,31,47}) ∨
    (l=45 ∧ b=61 ∧ c=0 ∧ D=67108864 ∧ X={11,13,29,47,61}) ∨
    (l=46 ∧ b=61 ∧ c=1 ∧ D=4194304 ∧ X={11,13,29,61}) ∨
    (l=47 ∧ b=43 ∧ c=1 ∧ D=262144 ∧ X={13,29,43}) ∨
    (l=48 ∧ b=31 ∧ c=2 ∧ D=1048576 ∧ X={5,11,13,31}) ∨
    (l=47 ∧ b=43 ∧ c=2 ∧ D=4194304 ∧ X={5,13,31,43}) ∨
    (l=46 ∧ b=47 ∧ c=1 ∧ D=67108864 ∧ X={5,13,31,43,47}) ∨
    (l=45 ∧ b=59 ∧ c=0 ∧ D=268435456 ∧ X={13,31,43,47,59}) ∨
    (l=44 ∧ b=61 ∧ c=0 ∧ D=536870912 ∧ X={13,43,47,59,61}) ∨
    (l=45 ∧ b=61 ∧ c=1 ∧ D=134217728 ∧ X={5,13,43,47,61}) ∨
    (l=44 ∧ b=79 ∧ c=1 ∧ D=2147483648 ∧ X={13,43,47,61,79}) ∨
    (l=43 ∧ b=103 ∧ c=1 ∧ D=17179869184 ∧ X={43,47,61,79,103}) ∨
    (l=42 ∧ b=127 ∧ c=1 ∧ D=2199023255552 ∧ X={43,47,61,79,103,127}) ∨
    (l=45 ∧ b=79 ∧ c=1 ∧ D=1073741824 ∧ X={13,31,43,47,79}) ∨
    (l=46 ∧ b=59 ∧ c=1 ∧ D=16777216 ∧ X={13,31,43,59}) ∨
    (l=45 ∧ b=61 ∧ c=1 ∧ D=33554432 ∧ X={13,43,59,61}) ∨
    (l=46 ∧ b=61 ∧ c=2 ∧ D=8388608 ∧ X={5,13,43,61}) ∨
    (l=45 ∧ b=71 ∧ c=0 ∧ D=67108864 ∧ X={5,13,43,61,71}) ∨
    (l=44 ∧ b=79 ∧ c=0 ∧ D=1073741824 ∧ X={13,43,61,71,79}) ∨
    (l=43 ∧ b=103 ∧ c=0 ∧ D=8589934592 ∧ X={43,61,71,79,103}) ∨
    (l=45 ∧ b=79 ∧ c=2 ∧ D=134217728 ∧ X={13,43,61,79}) ∨
    (l=44 ∧ b=103 ∧ c=2 ∧ D=1073741824 ∧ X={43,61,79,103}) ∨
    (l=47 ∧ b=47 ∧ c=1 ∧ D=16777216 ∧ X={5,11,13,31,47}) ∨
    (l=46 ∧ b=59 ∧ c=0 ∧ D=67108864 ∧ X={11,13,31,47,59}) ∨
    (l=46 ∧ b=61 ∧ c=1 ∧ D=33554432 ∧ X={5,11,13,47,61}) ∨
    (l=45 ∧ b=79 ∧ c=1 ∧ D=536870912 ∧ X={11,13,47,61,79}) ∨
    (l=47 ∧ b=59 ∧ c=1 ∧ D=4194304 ∧ X={11,13,31,59}) ∨
    (l=47 ∧ b=61 ∧ c=2 ∧ D=2097152 ∧ X={5,11,13,61}) ∨
    (l=48 ∧ b=43 ∧ c=2 ∧ D=131072 ∧ X={5,13,43}) ∨
    (l=47 ∧ b=47 ∧ c=1 ∧ D=2097152 ∧ X={5,13,43,47}) ∨
    (l=48 ∧ b=47 ∧ c=1 ∧ D=524288 ∧ X={5,11,13,47})

  let Listed : Family := fun l b c D X => Finite l b c D X ∨ first l b c D X ∨ second l b c D X
  let V : Family := fun l b c D X => Finite l b c D X ∨ A l b c D X ∨ B l b c D X
  have inc (l b c D : ℕ) (X : Finset ℕ) (h : Listed l b c D X) : V l b c D X := by
    rcases h with h | h | h
    · exact Or.inl h
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact Or.inr (Or.inl ha)
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact Or.inr (Or.inr hb)
  have liftStep (W : Family) (hin : ∀ l b c D X, W l b c D X → V l b c D X)
      (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by
    rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩
    · exact Or.inl h
    · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩
      intro k j U hU
      dsimp only
      intro hk hlo hhi hy hn
      exact hin _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)
  refine ⟨V, Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩), ?_, ?_⟩
  · intro b c D X h
    rcases h with h | h | h
    · simp [Finite] at h
    · exact za _ _ _ _ h
    · exact zb _ _ _ _ h
  · intro l b c D X h
    rcases h with h | h | h
    · apply liftStep Listed inc
      dsimp only [Finite] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 48 := by omega
        refine Or.inr ⟨48,128,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/127:ℚ)),(2/127:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 47 := by omega
        refine Or.inr ⟨44,128,7,(fun f => if f=13 then (1/51:ℚ) else (2/127:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        refine Or.inr ⟨62,186,7,(fun f => if f=13 then (1/51:ℚ) else (2/185:ℚ)),(2/185:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨62,372,7,(fun f => if f=13 then (1/51:ℚ) else (2/371:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨104,416,7,(fun f => (2/415:ℚ)),(2/415:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        refine Or.inr ⟨104,832,7,(fun f => if f=29 then (1/231:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (2/831:ℚ)),(2/831:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 42 := by omega
        refine Or.inr ⟨128,384,13,(fun f => (2/383:ℚ)),(2/383:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 41 := by omega
        refine Or.inr ⟨128,768,13,(fun f => if f=29 then (1/231:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else (2/767:ℚ)),(2/767:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        refine Or.inr ⟨104,624,7,(fun f => if f=29 then (1/231:ℚ) else (2/623:ℚ)),(2/623:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨104,312,7,(fun f => (2/311:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        refine Or.inr ⟨104,624,7,(fun f => if f=29 then (1/231:ℚ) else if f=61 then (1/243:ℚ) else (2/623:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨62,248,7,(fun f => if f=13 then (1/51:ℚ) else (2/247:ℚ)),(2/247:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨62,496,7,(fun f => if f=13 then (1/51:ℚ) else if f=29 then (1/231:ℚ) else if f=61 then (1/243:ℚ) else (2/495:ℚ)),(2/495:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨62,248,7,(fun f => if f=13 then (1/51:ℚ) else (2/247:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        refine Or.inr ⟨44,264,7,(fun f => if f=13 then (1/51:ℚ) else (2/263:ℚ)),(1/23:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 47 := by omega
        refine Or.inr ⟨62,186,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/185:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        refine Or.inr ⟨62,496,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/495:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨80,320,7,(fun f => if f=13 then (1/51:ℚ) else (2/319:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨62,372,7,(fun f => if f=13 then (1/51:ℚ) else (2/371:ℚ)),(2/371:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        refine Or.inr ⟨62,744,7,(fun f => if f=13 then (1/51:ℚ) else if f=61 then (1/243:ℚ) else (2/743:ℚ)),(2/743:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨80,480,7,(fun f => if f=13 then (1/51:ℚ) else (2/479:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        refine Or.inr ⟨104,832,7,(fun f => if f=43 then (63/24448:ℚ) else if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=79 then (1/78:ℚ) else (2/831:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 42 := by omega
        refine Or.inr ⟨128,384,13,(fun f => if f=79 then (1/78:ℚ) else (2/383:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 41 := by omega
        refine Or.inr ⟨128,768,13,(fun f => if f=47 then (1/375:ℚ) else if f=61 then (1/243:ℚ) else if f=79 then (1/78:ℚ) else (2/767:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨80,960,7,(fun f => if f=13 then (1/51:ℚ) else if f=43 then (63/24448:ℚ) else if f=47 then (1/375:ℚ) else if f=79 then (1/78:ℚ) else (2/959:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨62,186,7,(fun f => if f=13 then (1/51:ℚ) else (2/185:ℚ)),(2/185:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨62,372,7,(fun f => if f=13 then (1/51:ℚ) else (2/371:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨80,240,7,(fun f => if f=13 then (1/51:ℚ) else (2/239:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨80,240,7,(fun f => if f=13 then (1/51:ℚ) else (2/239:ℚ)),(2/239:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        refine Or.inr ⟨104,312,7,(fun f => if f=71 then (1/141:ℚ) else if f=79 then (1/78:ℚ) else (2/311:ℚ)),(2/311:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 42 := by omega
        refine Or.inr ⟨104,624,7,(fun f => if f=61 then (1/243:ℚ) else if f=71 then (1/141:ℚ) else if f=79 then (1/78:ℚ) else (2/623:ℚ)),(2/623:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨104,312,7,(fun f => if f=79 then (1/78:ℚ) else (2/311:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 43 := by omega
        refine Or.inr ⟨104,624,7,(fun f => if f=61 then (1/243:ℚ) else if f=79 then (1/78:ℚ) else (2/623:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        refine Or.inr ⟨62,248,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/247:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨60,480,7,(fun f => if f=13 then (1/51:ℚ) else if f=31 then (1/30:ℚ) else (2/479:ℚ)),(2/479:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 45 := by omega
        refine Or.inr ⟨80,240,7,(fun f => if f=5 then (131/12906:ℚ) else if f=13 then (1/51:ℚ) else (2/239:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 44 := by omega
        refine Or.inr ⟨80,480,7,(fun f => if f=11 then (6/1235:ℚ) else if f=13 then (1/51:ℚ) else if f=79 then (1/78:ℚ) else (2/479:ℚ)),(1/95:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        refine Or.inr ⟨60,180,7,(fun f => if f=13 then (1/51:ℚ) else if f=31 then (1/30:ℚ) else (2/179:ℚ)),(2/179:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        refine Or.inr ⟨62,372,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/371:ℚ)),(1/70:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 47 := by omega
        refine Or.inr ⟨48,128,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/127:ℚ)),(2/127:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 46 := by omega
        refine Or.inr ⟨48,144,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/143:ℚ)),(2/143:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
      · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩
        obtain rfl : l = 47 := by omega
        refine Or.inr ⟨48,128,7,(fun f => if f=5 then (1/39:ℚ) else if f=13 then (1/51:ℚ) else (2/127:ℚ)),(2/127:ℚ),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        all_goals
          try dsimp only [v, Listed, Finite, first, second]
          decide +kernel
    · exact liftStep A (fun _ _ _ _ _ h => Or.inr (Or.inl h)) _ _ _ _ _ (sa _ _ _ _ _ h)
    · exact liftStep B (fun _ _ _ _ _ h => Or.inr (Or.inr h)) _ _ _ _ _ (sb _ _ _ _ _ h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1
