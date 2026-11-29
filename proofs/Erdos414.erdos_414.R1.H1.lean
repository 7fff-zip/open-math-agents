import OMAReductions.R_Erdos414_erdos_414_R1

-- Step Erdos414.erdos_414.R1.H1: hypothesis H1 of reduction Erdos414.erdos_414.R1
-- Credit: @dogaozden

/-!
Kernel computation: for each start `n ≤ 200` an explicit pair `(i, j)` with `h^[i] n = h^[j] 1`,
one lemma per start.
-/

lemma OMA.R414H1.c1 : ∃ i j : ℕ, Erdos414.h^[i] 1 = Erdos414.h^[j] 1 :=
  ⟨0, 0, by decide +kernel⟩

lemma OMA.R414H1.c2 : ∃ i j : ℕ, Erdos414.h^[i] 2 = Erdos414.h^[j] 1 :=
  ⟨0, 1, by decide +kernel⟩

lemma OMA.R414H1.c3 : ∃ i j : ℕ, Erdos414.h^[i] 3 = Erdos414.h^[j] 1 :=
  ⟨2, 3, by decide +kernel⟩

lemma OMA.R414H1.c4 : ∃ i j : ℕ, Erdos414.h^[i] 4 = Erdos414.h^[j] 1 :=
  ⟨0, 2, by decide +kernel⟩

lemma OMA.R414H1.c5 : ∃ i j : ℕ, Erdos414.h^[i] 5 = Erdos414.h^[j] 1 :=
  ⟨1, 3, by decide +kernel⟩

lemma OMA.R414H1.c6 : ∃ i j : ℕ, Erdos414.h^[i] 6 = Erdos414.h^[j] 1 :=
  ⟨3, 6, by decide +kernel⟩

lemma OMA.R414H1.c7 : ∃ i j : ℕ, Erdos414.h^[i] 7 = Erdos414.h^[j] 1 :=
  ⟨0, 3, by decide +kernel⟩

lemma OMA.R414H1.c8 : ∃ i j : ℕ, Erdos414.h^[i] 8 = Erdos414.h^[j] 1 :=
  ⟨1, 5, by decide +kernel⟩

lemma OMA.R414H1.c9 : ∃ i j : ℕ, Erdos414.h^[i] 9 = Erdos414.h^[j] 1 :=
  ⟨0, 4, by decide +kernel⟩

lemma OMA.R414H1.c10 : ∃ i j : ℕ, Erdos414.h^[i] 10 = Erdos414.h^[j] 1 :=
  ⟨2, 6, by decide +kernel⟩

lemma OMA.R414H1.c11 : ∃ i j : ℕ, Erdos414.h^[i] 11 = Erdos414.h^[j] 1 :=
  ⟨8, 9, by decide +kernel⟩

lemma OMA.R414H1.c12 : ∃ i j : ℕ, Erdos414.h^[i] 12 = Erdos414.h^[j] 1 :=
  ⟨0, 5, by decide +kernel⟩

lemma OMA.R414H1.c13 : ∃ i j : ℕ, Erdos414.h^[i] 13 = Erdos414.h^[j] 1 :=
  ⟨7, 9, by decide +kernel⟩

lemma OMA.R414H1.c14 : ∃ i j : ℕ, Erdos414.h^[i] 14 = Erdos414.h^[j] 1 :=
  ⟨1, 6, by decide +kernel⟩

lemma OMA.R414H1.c15 : ∃ i j : ℕ, Erdos414.h^[i] 15 = Erdos414.h^[j] 1 :=
  ⟨6, 9, by decide +kernel⟩

lemma OMA.R414H1.c16 : ∃ i j : ℕ, Erdos414.h^[i] 16 = Erdos414.h^[j] 1 :=
  ⟨5, 9, by decide +kernel⟩

lemma OMA.R414H1.c17 : ∃ i j : ℕ, Erdos414.h^[i] 17 = Erdos414.h^[j] 1 :=
  ⟨6, 9, by decide +kernel⟩

lemma OMA.R414H1.c18 : ∃ i j : ℕ, Erdos414.h^[i] 18 = Erdos414.h^[j] 1 :=
  ⟨0, 6, by decide +kernel⟩

lemma OMA.R414H1.c19 : ∃ i j : ℕ, Erdos414.h^[i] 19 = Erdos414.h^[j] 1 :=
  ⟨5, 9, by decide +kernel⟩

lemma OMA.R414H1.c20 : ∃ i j : ℕ, Erdos414.h^[i] 20 = Erdos414.h^[j] 1 :=
  ⟨3, 9, by decide +kernel⟩

lemma OMA.R414H1.c21 : ∃ i j : ℕ, Erdos414.h^[i] 21 = Erdos414.h^[j] 1 :=
  ⟨4, 9, by decide +kernel⟩

lemma OMA.R414H1.c22 : ∃ i j : ℕ, Erdos414.h^[i] 22 = Erdos414.h^[j] 1 :=
  ⟨3, 9, by decide +kernel⟩

lemma OMA.R414H1.c23 : ∃ i j : ℕ, Erdos414.h^[i] 23 = Erdos414.h^[j] 1 :=
  ⟨4, 9, by decide +kernel⟩

lemma OMA.R414H1.c24 : ∃ i j : ℕ, Erdos414.h^[i] 24 = Erdos414.h^[j] 1 :=
  ⟨0, 7, by decide +kernel⟩

lemma OMA.R414H1.c25 : ∃ i j : ℕ, Erdos414.h^[i] 25 = Erdos414.h^[j] 1 :=
  ⟨3, 9, by decide +kernel⟩

lemma OMA.R414H1.c26 : ∃ i j : ℕ, Erdos414.h^[i] 26 = Erdos414.h^[j] 1 :=
  ⟨2, 9, by decide +kernel⟩

lemma OMA.R414H1.c27 : ∃ i j : ℕ, Erdos414.h^[i] 27 = Erdos414.h^[j] 1 :=
  ⟨13, 15, by decide +kernel⟩

lemma OMA.R414H1.c28 : ∃ i j : ℕ, Erdos414.h^[i] 28 = Erdos414.h^[j] 1 :=
  ⟨2, 9, by decide +kernel⟩

lemma OMA.R414H1.c29 : ∃ i j : ℕ, Erdos414.h^[i] 29 = Erdos414.h^[j] 1 :=
  ⟨13, 15, by decide +kernel⟩

lemma OMA.R414H1.c30 : ∃ i j : ℕ, Erdos414.h^[i] 30 = Erdos414.h^[j] 1 :=
  ⟨1, 9, by decide +kernel⟩

lemma OMA.R414H1.c31 : ∃ i j : ℕ, Erdos414.h^[i] 31 = Erdos414.h^[j] 1 :=
  ⟨12, 15, by decide +kernel⟩

lemma OMA.R414H1.c32 : ∃ i j : ℕ, Erdos414.h^[i] 32 = Erdos414.h^[j] 1 :=
  ⟨0, 8, by decide +kernel⟩

lemma OMA.R414H1.c33 : ∃ i j : ℕ, Erdos414.h^[i] 33 = Erdos414.h^[j] 1 :=
  ⟨11, 15, by decide +kernel⟩

lemma OMA.R414H1.c34 : ∃ i j : ℕ, Erdos414.h^[i] 34 = Erdos414.h^[j] 1 :=
  ⟨1, 9, by decide +kernel⟩

lemma OMA.R414H1.c35 : ∃ i j : ℕ, Erdos414.h^[i] 35 = Erdos414.h^[j] 1 :=
  ⟨10, 15, by decide +kernel⟩

lemma OMA.R414H1.c36 : ∃ i j : ℕ, Erdos414.h^[i] 36 = Erdos414.h^[j] 1 :=
  ⟨8, 15, by decide +kernel⟩

lemma OMA.R414H1.c37 : ∃ i j : ℕ, Erdos414.h^[i] 37 = Erdos414.h^[j] 1 :=
  ⟨10, 15, by decide +kernel⟩

lemma OMA.R414H1.c38 : ∃ i j : ℕ, Erdos414.h^[i] 38 = Erdos414.h^[j] 1 :=
  ⟨0, 9, by decide +kernel⟩

lemma OMA.R414H1.c39 : ∃ i j : ℕ, Erdos414.h^[i] 39 = Erdos414.h^[j] 1 :=
  ⟨9, 15, by decide +kernel⟩

lemma OMA.R414H1.c40 : ∃ i j : ℕ, Erdos414.h^[i] 40 = Erdos414.h^[j] 1 :=
  ⟨7, 18, by decide +kernel⟩

lemma OMA.R414H1.c41 : ∃ i j : ℕ, Erdos414.h^[i] 41 = Erdos414.h^[j] 1 :=
  ⟨9, 15, by decide +kernel⟩

lemma OMA.R414H1.c42 : ∃ i j : ℕ, Erdos414.h^[i] 42 = Erdos414.h^[j] 1 :=
  ⟨0, 10, by decide +kernel⟩

lemma OMA.R414H1.c43 : ∃ i j : ℕ, Erdos414.h^[i] 43 = Erdos414.h^[j] 1 :=
  ⟨8, 15, by decide +kernel⟩

lemma OMA.R414H1.c44 : ∃ i j : ℕ, Erdos414.h^[i] 44 = Erdos414.h^[j] 1 :=
  ⟨1, 11, by decide +kernel⟩

lemma OMA.R414H1.c45 : ∃ i j : ℕ, Erdos414.h^[i] 45 = Erdos414.h^[j] 1 :=
  ⟨7, 15, by decide +kernel⟩

lemma OMA.R414H1.c46 : ∃ i j : ℕ, Erdos414.h^[i] 46 = Erdos414.h^[j] 1 :=
  ⟨1, 11, by decide +kernel⟩

lemma OMA.R414H1.c47 : ∃ i j : ℕ, Erdos414.h^[i] 47 = Erdos414.h^[j] 1 :=
  ⟨8, 18, by decide +kernel⟩

lemma OMA.R414H1.c48 : ∃ i j : ℕ, Erdos414.h^[i] 48 = Erdos414.h^[j] 1 :=
  ⟨6, 18, by decide +kernel⟩

lemma OMA.R414H1.c49 : ∃ i j : ℕ, Erdos414.h^[i] 49 = Erdos414.h^[j] 1 :=
  ⟨7, 18, by decide +kernel⟩

lemma OMA.R414H1.c50 : ∃ i j : ℕ, Erdos414.h^[i] 50 = Erdos414.h^[j] 1 :=
  ⟨0, 11, by decide +kernel⟩

lemma OMA.R414H1.c51 : ∃ i j : ℕ, Erdos414.h^[i] 51 = Erdos414.h^[j] 1 :=
  ⟨6, 15, by decide +kernel⟩

lemma OMA.R414H1.c52 : ∃ i j : ℕ, Erdos414.h^[i] 52 = Erdos414.h^[j] 1 :=
  ⟨6, 18, by decide +kernel⟩

lemma OMA.R414H1.c53 : ∃ i j : ℕ, Erdos414.h^[i] 53 = Erdos414.h^[j] 1 :=
  ⟨6, 15, by decide +kernel⟩

lemma OMA.R414H1.c54 : ∃ i j : ℕ, Erdos414.h^[i] 54 = Erdos414.h^[j] 1 :=
  ⟨5, 18, by decide +kernel⟩

lemma OMA.R414H1.c55 : ∃ i j : ℕ, Erdos414.h^[i] 55 = Erdos414.h^[j] 1 :=
  ⟨5, 15, by decide +kernel⟩

lemma OMA.R414H1.c56 : ∃ i j : ℕ, Erdos414.h^[i] 56 = Erdos414.h^[j] 1 :=
  ⟨0, 12, by decide +kernel⟩

lemma OMA.R414H1.c57 : ∃ i j : ℕ, Erdos414.h^[i] 57 = Erdos414.h^[j] 1 :=
  ⟨4, 15, by decide +kernel⟩

lemma OMA.R414H1.c58 : ∃ i j : ℕ, Erdos414.h^[i] 58 = Erdos414.h^[j] 1 :=
  ⟨5, 18, by decide +kernel⟩

lemma OMA.R414H1.c59 : ∃ i j : ℕ, Erdos414.h^[i] 59 = Erdos414.h^[j] 1 :=
  ⟨4, 15, by decide +kernel⟩

lemma OMA.R414H1.c60 : ∃ i j : ℕ, Erdos414.h^[i] 60 = Erdos414.h^[j] 1 :=
  ⟨26, 38, by decide +kernel⟩

lemma OMA.R414H1.c61 : ∃ i j : ℕ, Erdos414.h^[i] 61 = Erdos414.h^[j] 1 :=
  ⟨3, 15, by decide +kernel⟩

lemma OMA.R414H1.c62 : ∃ i j : ℕ, Erdos414.h^[i] 62 = Erdos414.h^[j] 1 :=
  ⟨4, 18, by decide +kernel⟩

lemma OMA.R414H1.c63 : ∃ i j : ℕ, Erdos414.h^[i] 63 = Erdos414.h^[j] 1 :=
  ⟨2, 15, by decide +kernel⟩

lemma OMA.R414H1.c64 : ∃ i j : ℕ, Erdos414.h^[i] 64 = Erdos414.h^[j] 1 :=
  ⟨0, 13, by decide +kernel⟩

lemma OMA.R414H1.c65 : ∃ i j : ℕ, Erdos414.h^[i] 65 = Erdos414.h^[j] 1 :=
  ⟨2, 15, by decide +kernel⟩

lemma OMA.R414H1.c66 : ∃ i j : ℕ, Erdos414.h^[i] 66 = Erdos414.h^[j] 1 :=
  ⟨3, 18, by decide +kernel⟩

lemma OMA.R414H1.c67 : ∃ i j : ℕ, Erdos414.h^[i] 67 = Erdos414.h^[j] 1 :=
  ⟨2, 15, by decide +kernel⟩

lemma OMA.R414H1.c68 : ∃ i j : ℕ, Erdos414.h^[i] 68 = Erdos414.h^[j] 1 :=
  ⟨3, 18, by decide +kernel⟩

lemma OMA.R414H1.c69 : ∃ i j : ℕ, Erdos414.h^[i] 69 = Erdos414.h^[j] 1 :=
  ⟨1, 15, by decide +kernel⟩

lemma OMA.R414H1.c70 : ∃ i j : ℕ, Erdos414.h^[i] 70 = Erdos414.h^[j] 1 :=
  ⟨2, 18, by decide +kernel⟩

lemma OMA.R414H1.c71 : ∃ i j : ℕ, Erdos414.h^[i] 71 = Erdos414.h^[j] 1 :=
  ⟨0, 14, by decide +kernel⟩

lemma OMA.R414H1.c72 : ∃ i j : ℕ, Erdos414.h^[i] 72 = Erdos414.h^[j] 1 :=
  ⟨25, 38, by decide +kernel⟩

lemma OMA.R414H1.c73 : ∃ i j : ℕ, Erdos414.h^[i] 73 = Erdos414.h^[j] 1 :=
  ⟨0, 15, by decide +kernel⟩

lemma OMA.R414H1.c74 : ∃ i j : ℕ, Erdos414.h^[i] 74 = Erdos414.h^[j] 1 :=
  ⟨2, 18, by decide +kernel⟩

lemma OMA.R414H1.c75 : ∃ i j : ℕ, Erdos414.h^[i] 75 = Erdos414.h^[j] 1 :=
  ⟨0, 16, by decide +kernel⟩

lemma OMA.R414H1.c76 : ∃ i j : ℕ, Erdos414.h^[i] 76 = Erdos414.h^[j] 1 :=
  ⟨2, 18, by decide +kernel⟩

lemma OMA.R414H1.c77 : ∃ i j : ℕ, Erdos414.h^[i] 77 = Erdos414.h^[j] 1 :=
  ⟨1, 17, by decide +kernel⟩

lemma OMA.R414H1.c78 : ∃ i j : ℕ, Erdos414.h^[i] 78 = Erdos414.h^[j] 1 :=
  ⟨1, 18, by decide +kernel⟩

lemma OMA.R414H1.c79 : ∃ i j : ℕ, Erdos414.h^[i] 79 = Erdos414.h^[j] 1 :=
  ⟨1, 17, by decide +kernel⟩

lemma OMA.R414H1.c80 : ∃ i j : ℕ, Erdos414.h^[i] 80 = Erdos414.h^[j] 1 :=
  ⟨1, 19, by decide +kernel⟩

lemma OMA.R414H1.c81 : ∃ i j : ℕ, Erdos414.h^[i] 81 = Erdos414.h^[j] 1 :=
  ⟨0, 17, by decide +kernel⟩

lemma OMA.R414H1.c82 : ∃ i j : ℕ, Erdos414.h^[i] 82 = Erdos414.h^[j] 1 :=
  ⟨1, 18, by decide +kernel⟩

lemma OMA.R414H1.c83 : ∃ i j : ℕ, Erdos414.h^[i] 83 = Erdos414.h^[j] 1 :=
  ⟨39, 38, by decide +kernel⟩

lemma OMA.R414H1.c84 : ∃ i j : ℕ, Erdos414.h^[i] 84 = Erdos414.h^[j] 1 :=
  ⟨24, 38, by decide +kernel⟩

lemma OMA.R414H1.c85 : ∃ i j : ℕ, Erdos414.h^[i] 85 = Erdos414.h^[j] 1 :=
  ⟨38, 38, by decide +kernel⟩

lemma OMA.R414H1.c86 : ∃ i j : ℕ, Erdos414.h^[i] 86 = Erdos414.h^[j] 1 :=
  ⟨0, 18, by decide +kernel⟩

lemma OMA.R414H1.c87 : ∃ i j : ℕ, Erdos414.h^[i] 87 = Erdos414.h^[j] 1 :=
  ⟨37, 38, by decide +kernel⟩

lemma OMA.R414H1.c88 : ∃ i j : ℕ, Erdos414.h^[i] 88 = Erdos414.h^[j] 1 :=
  ⟨24, 38, by decide +kernel⟩

lemma OMA.R414H1.c89 : ∃ i j : ℕ, Erdos414.h^[i] 89 = Erdos414.h^[j] 1 :=
  ⟨37, 38, by decide +kernel⟩

lemma OMA.R414H1.c90 : ∃ i j : ℕ, Erdos414.h^[i] 90 = Erdos414.h^[j] 1 :=
  ⟨0, 19, by decide +kernel⟩

lemma OMA.R414H1.c91 : ∃ i j : ℕ, Erdos414.h^[i] 91 = Erdos414.h^[j] 1 :=
  ⟨36, 38, by decide +kernel⟩

lemma OMA.R414H1.c92 : ∃ i j : ℕ, Erdos414.h^[i] 92 = Erdos414.h^[j] 1 :=
  ⟨4, 23, by decide +kernel⟩

lemma OMA.R414H1.c93 : ∃ i j : ℕ, Erdos414.h^[i] 93 = Erdos414.h^[j] 1 :=
  ⟨36, 38, by decide +kernel⟩

lemma OMA.R414H1.c94 : ∃ i j : ℕ, Erdos414.h^[i] 94 = Erdos414.h^[j] 1 :=
  ⟨4, 23, by decide +kernel⟩

lemma OMA.R414H1.c95 : ∃ i j : ℕ, Erdos414.h^[i] 95 = Erdos414.h^[j] 1 :=
  ⟨35, 38, by decide +kernel⟩

lemma OMA.R414H1.c96 : ∃ i j : ℕ, Erdos414.h^[i] 96 = Erdos414.h^[j] 1 :=
  ⟨23, 38, by decide +kernel⟩

lemma OMA.R414H1.c97 : ∃ i j : ℕ, Erdos414.h^[i] 97 = Erdos414.h^[j] 1 :=
  ⟨35, 38, by decide +kernel⟩

lemma OMA.R414H1.c98 : ∃ i j : ℕ, Erdos414.h^[i] 98 = Erdos414.h^[j] 1 :=
  ⟨3, 23, by decide +kernel⟩

lemma OMA.R414H1.c99 : ∃ i j : ℕ, Erdos414.h^[i] 99 = Erdos414.h^[j] 1 :=
  ⟨34, 38, by decide +kernel⟩

lemma OMA.R414H1.c100 : ∃ i j : ℕ, Erdos414.h^[i] 100 = Erdos414.h^[j] 1 :=
  ⟨34, 38, by decide +kernel⟩

lemma OMA.R414H1.c101 : ∃ i j : ℕ, Erdos414.h^[i] 101 = Erdos414.h^[j] 1 :=
  ⟨35, 38, by decide +kernel⟩

lemma OMA.R414H1.c102 : ∃ i j : ℕ, Erdos414.h^[i] 102 = Erdos414.h^[j] 1 :=
  ⟨0, 20, by decide +kernel⟩

lemma OMA.R414H1.c103 : ∃ i j : ℕ, Erdos414.h^[i] 103 = Erdos414.h^[j] 1 :=
  ⟨34, 38, by decide +kernel⟩

lemma OMA.R414H1.c104 : ∃ i j : ℕ, Erdos414.h^[i] 104 = Erdos414.h^[j] 1 :=
  ⟨2, 23, by decide +kernel⟩

lemma OMA.R414H1.c105 : ∃ i j : ℕ, Erdos414.h^[i] 105 = Erdos414.h^[j] 1 :=
  ⟨33, 38, by decide +kernel⟩

lemma OMA.R414H1.c106 : ∃ i j : ℕ, Erdos414.h^[i] 106 = Erdos414.h^[j] 1 :=
  ⟨1, 21, by decide +kernel⟩

lemma OMA.R414H1.c107 : ∃ i j : ℕ, Erdos414.h^[i] 107 = Erdos414.h^[j] 1 :=
  ⟨34, 38, by decide +kernel⟩

lemma OMA.R414H1.c108 : ∃ i j : ℕ, Erdos414.h^[i] 108 = Erdos414.h^[j] 1 :=
  ⟨22, 38, by decide +kernel⟩

lemma OMA.R414H1.c109 : ∃ i j : ℕ, Erdos414.h^[i] 109 = Erdos414.h^[j] 1 :=
  ⟨33, 38, by decide +kernel⟩

lemma OMA.R414H1.c110 : ∃ i j : ℕ, Erdos414.h^[i] 110 = Erdos414.h^[j] 1 :=
  ⟨0, 21, by decide +kernel⟩

lemma OMA.R414H1.c111 : ∃ i j : ℕ, Erdos414.h^[i] 111 = Erdos414.h^[j] 1 :=
  ⟨32, 38, by decide +kernel⟩

lemma OMA.R414H1.c112 : ∃ i j : ℕ, Erdos414.h^[i] 112 = Erdos414.h^[j] 1 :=
  ⟨1, 23, by decide +kernel⟩

lemma OMA.R414H1.c113 : ∃ i j : ℕ, Erdos414.h^[i] 113 = Erdos414.h^[j] 1 :=
  ⟨32, 38, by decide +kernel⟩

lemma OMA.R414H1.c114 : ∃ i j : ℕ, Erdos414.h^[i] 114 = Erdos414.h^[j] 1 :=
  ⟨1, 23, by decide +kernel⟩

lemma OMA.R414H1.c115 : ∃ i j : ℕ, Erdos414.h^[i] 115 = Erdos414.h^[j] 1 :=
  ⟨31, 38, by decide +kernel⟩

lemma OMA.R414H1.c116 : ∃ i j : ℕ, Erdos414.h^[i] 116 = Erdos414.h^[j] 1 :=
  ⟨1, 23, by decide +kernel⟩

lemma OMA.R414H1.c117 : ∃ i j : ℕ, Erdos414.h^[i] 117 = Erdos414.h^[j] 1 :=
  ⟨30, 38, by decide +kernel⟩

lemma OMA.R414H1.c118 : ∃ i j : ℕ, Erdos414.h^[i] 118 = Erdos414.h^[j] 1 :=
  ⟨0, 22, by decide +kernel⟩

lemma OMA.R414H1.c119 : ∃ i j : ℕ, Erdos414.h^[i] 119 = Erdos414.h^[j] 1 :=
  ⟨30, 38, by decide +kernel⟩

lemma OMA.R414H1.c120 : ∃ i j : ℕ, Erdos414.h^[i] 120 = Erdos414.h^[j] 1 :=
  ⟨21, 38, by decide +kernel⟩

lemma OMA.R414H1.c121 : ∃ i j : ℕ, Erdos414.h^[i] 121 = Erdos414.h^[j] 1 :=
  ⟨3, 25, by decide +kernel⟩

lemma OMA.R414H1.c122 : ∃ i j : ℕ, Erdos414.h^[i] 122 = Erdos414.h^[j] 1 :=
  ⟨0, 23, by decide +kernel⟩

lemma OMA.R414H1.c123 : ∃ i j : ℕ, Erdos414.h^[i] 123 = Erdos414.h^[j] 1 :=
  ⟨29, 38, by decide +kernel⟩

lemma OMA.R414H1.c124 : ∃ i j : ℕ, Erdos414.h^[i] 124 = Erdos414.h^[j] 1 :=
  ⟨2, 25, by decide +kernel⟩

lemma OMA.R414H1.c125 : ∃ i j : ℕ, Erdos414.h^[i] 125 = Erdos414.h^[j] 1 :=
  ⟨28, 38, by decide +kernel⟩

lemma OMA.R414H1.c126 : ∃ i j : ℕ, Erdos414.h^[i] 126 = Erdos414.h^[j] 1 :=
  ⟨0, 24, by decide +kernel⟩

lemma OMA.R414H1.c127 : ∃ i j : ℕ, Erdos414.h^[i] 127 = Erdos414.h^[j] 1 :=
  ⟨28, 38, by decide +kernel⟩

lemma OMA.R414H1.c128 : ∃ i j : ℕ, Erdos414.h^[i] 128 = Erdos414.h^[j] 1 :=
  ⟨21, 38, by decide +kernel⟩

lemma OMA.R414H1.c129 : ∃ i j : ℕ, Erdos414.h^[i] 129 = Erdos414.h^[j] 1 :=
  ⟨27, 38, by decide +kernel⟩

lemma OMA.R414H1.c130 : ∃ i j : ℕ, Erdos414.h^[i] 130 = Erdos414.h^[j] 1 :=
  ⟨1, 25, by decide +kernel⟩

lemma OMA.R414H1.c131 : ∃ i j : ℕ, Erdos414.h^[i] 131 = Erdos414.h^[j] 1 :=
  ⟨27, 38, by decide +kernel⟩

lemma OMA.R414H1.c132 : ∃ i j : ℕ, Erdos414.h^[i] 132 = Erdos414.h^[j] 1 :=
  ⟨20, 38, by decide +kernel⟩

lemma OMA.R414H1.c133 : ∃ i j : ℕ, Erdos414.h^[i] 133 = Erdos414.h^[j] 1 :=
  ⟨26, 38, by decide +kernel⟩

lemma OMA.R414H1.c134 : ∃ i j : ℕ, Erdos414.h^[i] 134 = Erdos414.h^[j] 1 :=
  ⟨1, 25, by decide +kernel⟩

lemma OMA.R414H1.c135 : ∃ i j : ℕ, Erdos414.h^[i] 135 = Erdos414.h^[j] 1 :=
  ⟨22, 38, by decide +kernel⟩

lemma OMA.R414H1.c136 : ∃ i j : ℕ, Erdos414.h^[i] 136 = Erdos414.h^[j] 1 :=
  ⟨20, 38, by decide +kernel⟩

lemma OMA.R414H1.c137 : ∃ i j : ℕ, Erdos414.h^[i] 137 = Erdos414.h^[j] 1 :=
  ⟨25, 38, by decide +kernel⟩

lemma OMA.R414H1.c138 : ∃ i j : ℕ, Erdos414.h^[i] 138 = Erdos414.h^[j] 1 :=
  ⟨0, 25, by decide +kernel⟩

lemma OMA.R414H1.c139 : ∃ i j : ℕ, Erdos414.h^[i] 139 = Erdos414.h^[j] 1 :=
  ⟨24, 38, by decide +kernel⟩

lemma OMA.R414H1.c140 : ∃ i j : ℕ, Erdos414.h^[i] 140 = Erdos414.h^[j] 1 :=
  ⟨3, 29, by decide +kernel⟩

lemma OMA.R414H1.c141 : ∃ i j : ℕ, Erdos414.h^[i] 141 = Erdos414.h^[j] 1 :=
  ⟨23, 38, by decide +kernel⟩

lemma OMA.R414H1.c142 : ∃ i j : ℕ, Erdos414.h^[i] 142 = Erdos414.h^[j] 1 :=
  ⟨1, 26, by decide +kernel⟩

lemma OMA.R414H1.c143 : ∃ i j : ℕ, Erdos414.h^[i] 143 = Erdos414.h^[j] 1 :=
  ⟨21, 38, by decide +kernel⟩

lemma OMA.R414H1.c144 : ∃ i j : ℕ, Erdos414.h^[i] 144 = Erdos414.h^[j] 1 :=
  ⟨19, 38, by decide +kernel⟩

lemma OMA.R414H1.c145 : ∃ i j : ℕ, Erdos414.h^[i] 145 = Erdos414.h^[j] 1 :=
  ⟨22, 38, by decide +kernel⟩

lemma OMA.R414H1.c146 : ∃ i j : ℕ, Erdos414.h^[i] 146 = Erdos414.h^[j] 1 :=
  ⟨0, 26, by decide +kernel⟩

lemma OMA.R414H1.c147 : ∃ i j : ℕ, Erdos414.h^[i] 147 = Erdos414.h^[j] 1 :=
  ⟨20, 38, by decide +kernel⟩

lemma OMA.R414H1.c148 : ∃ i j : ℕ, Erdos414.h^[i] 148 = Erdos414.h^[j] 1 :=
  ⟨2, 28, by decide +kernel⟩

lemma OMA.R414H1.c149 : ∃ i j : ℕ, Erdos414.h^[i] 149 = Erdos414.h^[j] 1 :=
  ⟨21, 38, by decide +kernel⟩

lemma OMA.R414H1.c150 : ∃ i j : ℕ, Erdos414.h^[i] 150 = Erdos414.h^[j] 1 :=
  ⟨0, 27, by decide +kernel⟩

lemma OMA.R414H1.c151 : ∃ i j : ℕ, Erdos414.h^[i] 151 = Erdos414.h^[j] 1 :=
  ⟨20, 38, by decide +kernel⟩

lemma OMA.R414H1.c152 : ∃ i j : ℕ, Erdos414.h^[i] 152 = Erdos414.h^[j] 1 :=
  ⟨2, 29, by decide +kernel⟩

lemma OMA.R414H1.c153 : ∃ i j : ℕ, Erdos414.h^[i] 153 = Erdos414.h^[j] 1 :=
  ⟨19, 38, by decide +kernel⟩

lemma OMA.R414H1.c154 : ∃ i j : ℕ, Erdos414.h^[i] 154 = Erdos414.h^[j] 1 :=
  ⟨1, 28, by decide +kernel⟩

lemma OMA.R414H1.c155 : ∃ i j : ℕ, Erdos414.h^[i] 155 = Erdos414.h^[j] 1 :=
  ⟨19, 38, by decide +kernel⟩

lemma OMA.R414H1.c156 : ∃ i j : ℕ, Erdos414.h^[i] 156 = Erdos414.h^[j] 1 :=
  ⟨5, 34, by decide +kernel⟩

lemma OMA.R414H1.c157 : ∃ i j : ℕ, Erdos414.h^[i] 157 = Erdos414.h^[j] 1 :=
  ⟨19, 38, by decide +kernel⟩

lemma OMA.R414H1.c158 : ∃ i j : ℕ, Erdos414.h^[i] 158 = Erdos414.h^[j] 1 :=
  ⟨1, 28, by decide +kernel⟩

lemma OMA.R414H1.c159 : ∃ i j : ℕ, Erdos414.h^[i] 159 = Erdos414.h^[j] 1 :=
  ⟨18, 38, by decide +kernel⟩

lemma OMA.R414H1.c160 : ∃ i j : ℕ, Erdos414.h^[i] 160 = Erdos414.h^[j] 1 :=
  ⟨1, 29, by decide +kernel⟩

lemma OMA.R414H1.c161 : ∃ i j : ℕ, Erdos414.h^[i] 161 = Erdos414.h^[j] 1 :=
  ⟨17, 38, by decide +kernel⟩

lemma OMA.R414H1.c162 : ∃ i j : ℕ, Erdos414.h^[i] 162 = Erdos414.h^[j] 1 :=
  ⟨0, 28, by decide +kernel⟩

lemma OMA.R414H1.c163 : ∃ i j : ℕ, Erdos414.h^[i] 163 = Erdos414.h^[j] 1 :=
  ⟨17, 38, by decide +kernel⟩

lemma OMA.R414H1.c164 : ∃ i j : ℕ, Erdos414.h^[i] 164 = Erdos414.h^[j] 1 :=
  ⟨2, 30, by decide +kernel⟩

lemma OMA.R414H1.c165 : ∃ i j : ℕ, Erdos414.h^[i] 165 = Erdos414.h^[j] 1 :=
  ⟨16, 38, by decide +kernel⟩

lemma OMA.R414H1.c166 : ∃ i j : ℕ, Erdos414.h^[i] 166 = Erdos414.h^[j] 1 :=
  ⟨2, 30, by decide +kernel⟩

lemma OMA.R414H1.c167 : ∃ i j : ℕ, Erdos414.h^[i] 167 = Erdos414.h^[j] 1 :=
  ⟨2, 29, by decide +kernel⟩

lemma OMA.R414H1.c168 : ∃ i j : ℕ, Erdos414.h^[i] 168 = Erdos414.h^[j] 1 :=
  ⟨4, 34, by decide +kernel⟩

lemma OMA.R414H1.c169 : ∃ i j : ℕ, Erdos414.h^[i] 169 = Erdos414.h^[j] 1 :=
  ⟨1, 29, by decide +kernel⟩

lemma OMA.R414H1.c170 : ∃ i j : ℕ, Erdos414.h^[i] 170 = Erdos414.h^[j] 1 :=
  ⟨1, 30, by decide +kernel⟩

lemma OMA.R414H1.c171 : ∃ i j : ℕ, Erdos414.h^[i] 171 = Erdos414.h^[j] 1 :=
  ⟨15, 38, by decide +kernel⟩

lemma OMA.R414H1.c172 : ∃ i j : ℕ, Erdos414.h^[i] 172 = Erdos414.h^[j] 1 :=
  ⟨0, 29, by decide +kernel⟩

lemma OMA.R414H1.c173 : ∃ i j : ℕ, Erdos414.h^[i] 173 = Erdos414.h^[j] 1 :=
  ⟨15, 38, by decide +kernel⟩

lemma OMA.R414H1.c174 : ∃ i j : ℕ, Erdos414.h^[i] 174 = Erdos414.h^[j] 1 :=
  ⟨1, 31, by decide +kernel⟩

lemma OMA.R414H1.c175 : ∃ i j : ℕ, Erdos414.h^[i] 175 = Erdos414.h^[j] 1 :=
  ⟨14, 38, by decide +kernel⟩

lemma OMA.R414H1.c176 : ∃ i j : ℕ, Erdos414.h^[i] 176 = Erdos414.h^[j] 1 :=
  ⟨3, 33, by decide +kernel⟩

lemma OMA.R414H1.c177 : ∃ i j : ℕ, Erdos414.h^[i] 177 = Erdos414.h^[j] 1 :=
  ⟨14, 38, by decide +kernel⟩

lemma OMA.R414H1.c178 : ∃ i j : ℕ, Erdos414.h^[i] 178 = Erdos414.h^[j] 1 :=
  ⟨0, 30, by decide +kernel⟩

lemma OMA.R414H1.c179 : ∃ i j : ℕ, Erdos414.h^[i] 179 = Erdos414.h^[j] 1 :=
  ⟨14, 38, by decide +kernel⟩

lemma OMA.R414H1.c180 : ∃ i j : ℕ, Erdos414.h^[i] 180 = Erdos414.h^[j] 1 :=
  ⟨1, 33, by decide +kernel⟩

lemma OMA.R414H1.c181 : ∃ i j : ℕ, Erdos414.h^[i] 181 = Erdos414.h^[j] 1 :=
  ⟨13, 38, by decide +kernel⟩

lemma OMA.R414H1.c182 : ∃ i j : ℕ, Erdos414.h^[i] 182 = Erdos414.h^[j] 1 :=
  ⟨0, 31, by decide +kernel⟩

lemma OMA.R414H1.c183 : ∃ i j : ℕ, Erdos414.h^[i] 183 = Erdos414.h^[j] 1 :=
  ⟨12, 38, by decide +kernel⟩

lemma OMA.R414H1.c184 : ∃ i j : ℕ, Erdos414.h^[i] 184 = Erdos414.h^[j] 1 :=
  ⟨3, 34, by decide +kernel⟩

lemma OMA.R414H1.c185 : ∃ i j : ℕ, Erdos414.h^[i] 185 = Erdos414.h^[j] 1 :=
  ⟨12, 38, by decide +kernel⟩

lemma OMA.R414H1.c186 : ∃ i j : ℕ, Erdos414.h^[i] 186 = Erdos414.h^[j] 1 :=
  ⟨2, 33, by decide +kernel⟩

lemma OMA.R414H1.c187 : ∃ i j : ℕ, Erdos414.h^[i] 187 = Erdos414.h^[j] 1 :=
  ⟨11, 38, by decide +kernel⟩

lemma OMA.R414H1.c188 : ∃ i j : ℕ, Erdos414.h^[i] 188 = Erdos414.h^[j] 1 :=
  ⟨2, 33, by decide +kernel⟩

lemma OMA.R414H1.c189 : ∃ i j : ℕ, Erdos414.h^[i] 189 = Erdos414.h^[j] 1 :=
  ⟨11, 38, by decide +kernel⟩

lemma OMA.R414H1.c190 : ∃ i j : ℕ, Erdos414.h^[i] 190 = Erdos414.h^[j] 1 :=
  ⟨0, 32, by decide +kernel⟩

lemma OMA.R414H1.c191 : ∃ i j : ℕ, Erdos414.h^[i] 191 = Erdos414.h^[j] 1 :=
  ⟨10, 38, by decide +kernel⟩

lemma OMA.R414H1.c192 : ∃ i j : ℕ, Erdos414.h^[i] 192 = Erdos414.h^[j] 1 :=
  ⟨2, 34, by decide +kernel⟩

lemma OMA.R414H1.c193 : ∃ i j : ℕ, Erdos414.h^[i] 193 = Erdos414.h^[j] 1 :=
  ⟨9, 38, by decide +kernel⟩

lemma OMA.R414H1.c194 : ∃ i j : ℕ, Erdos414.h^[i] 194 = Erdos414.h^[j] 1 :=
  ⟨1, 33, by decide +kernel⟩

lemma OMA.R414H1.c195 : ∃ i j : ℕ, Erdos414.h^[i] 195 = Erdos414.h^[j] 1 :=
  ⟨8, 38, by decide +kernel⟩

lemma OMA.R414H1.c196 : ∃ i j : ℕ, Erdos414.h^[i] 196 = Erdos414.h^[j] 1 :=
  ⟨8, 38, by decide +kernel⟩

lemma OMA.R414H1.c197 : ∃ i j : ℕ, Erdos414.h^[i] 197 = Erdos414.h^[j] 1 :=
  ⟨10, 38, by decide +kernel⟩

lemma OMA.R414H1.c198 : ∃ i j : ℕ, Erdos414.h^[i] 198 = Erdos414.h^[j] 1 :=
  ⟨0, 33, by decide +kernel⟩

lemma OMA.R414H1.c199 : ∃ i j : ℕ, Erdos414.h^[i] 199 = Erdos414.h^[j] 1 :=
  ⟨9, 38, by decide +kernel⟩

lemma OMA.R414H1.c200 : ∃ i j : ℕ, Erdos414.h^[i] 200 = Erdos414.h^[j] 1 :=
  ⟨4, 36, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1.H1 := by
  intro n hn hK
  interval_cases n
  · exact OMA.R414H1.c1
  · exact OMA.R414H1.c2
  · exact OMA.R414H1.c3
  · exact OMA.R414H1.c4
  · exact OMA.R414H1.c5
  · exact OMA.R414H1.c6
  · exact OMA.R414H1.c7
  · exact OMA.R414H1.c8
  · exact OMA.R414H1.c9
  · exact OMA.R414H1.c10
  · exact OMA.R414H1.c11
  · exact OMA.R414H1.c12
  · exact OMA.R414H1.c13
  · exact OMA.R414H1.c14
  · exact OMA.R414H1.c15
  · exact OMA.R414H1.c16
  · exact OMA.R414H1.c17
  · exact OMA.R414H1.c18
  · exact OMA.R414H1.c19
  · exact OMA.R414H1.c20
  · exact OMA.R414H1.c21
  · exact OMA.R414H1.c22
  · exact OMA.R414H1.c23
  · exact OMA.R414H1.c24
  · exact OMA.R414H1.c25
  · exact OMA.R414H1.c26
  · exact OMA.R414H1.c27
  · exact OMA.R414H1.c28
  · exact OMA.R414H1.c29
  · exact OMA.R414H1.c30
  · exact OMA.R414H1.c31
  · exact OMA.R414H1.c32
  · exact OMA.R414H1.c33
  · exact OMA.R414H1.c34
  · exact OMA.R414H1.c35
  · exact OMA.R414H1.c36
  · exact OMA.R414H1.c37
  · exact OMA.R414H1.c38
  · exact OMA.R414H1.c39
  · exact OMA.R414H1.c40
  · exact OMA.R414H1.c41
  · exact OMA.R414H1.c42
  · exact OMA.R414H1.c43
  · exact OMA.R414H1.c44
  · exact OMA.R414H1.c45
  · exact OMA.R414H1.c46
  · exact OMA.R414H1.c47
  · exact OMA.R414H1.c48
  · exact OMA.R414H1.c49
  · exact OMA.R414H1.c50
  · exact OMA.R414H1.c51
  · exact OMA.R414H1.c52
  · exact OMA.R414H1.c53
  · exact OMA.R414H1.c54
  · exact OMA.R414H1.c55
  · exact OMA.R414H1.c56
  · exact OMA.R414H1.c57
  · exact OMA.R414H1.c58
  · exact OMA.R414H1.c59
  · exact OMA.R414H1.c60
  · exact OMA.R414H1.c61
  · exact OMA.R414H1.c62
  · exact OMA.R414H1.c63
  · exact OMA.R414H1.c64
  · exact OMA.R414H1.c65
  · exact OMA.R414H1.c66
  · exact OMA.R414H1.c67
  · exact OMA.R414H1.c68
  · exact OMA.R414H1.c69
  · exact OMA.R414H1.c70
  · exact OMA.R414H1.c71
  · exact OMA.R414H1.c72
  · exact OMA.R414H1.c73
  · exact OMA.R414H1.c74
  · exact OMA.R414H1.c75
  · exact OMA.R414H1.c76
  · exact OMA.R414H1.c77
  · exact OMA.R414H1.c78
  · exact OMA.R414H1.c79
  · exact OMA.R414H1.c80
  · exact OMA.R414H1.c81
  · exact OMA.R414H1.c82
  · exact OMA.R414H1.c83
  · exact OMA.R414H1.c84
  · exact OMA.R414H1.c85
  · exact OMA.R414H1.c86
  · exact OMA.R414H1.c87
  · exact OMA.R414H1.c88
  · exact OMA.R414H1.c89
  · exact OMA.R414H1.c90
  · exact OMA.R414H1.c91
  · exact OMA.R414H1.c92
  · exact OMA.R414H1.c93
  · exact OMA.R414H1.c94
  · exact OMA.R414H1.c95
  · exact OMA.R414H1.c96
  · exact OMA.R414H1.c97
  · exact OMA.R414H1.c98
  · exact OMA.R414H1.c99
  · exact OMA.R414H1.c100
  · exact OMA.R414H1.c101
  · exact OMA.R414H1.c102
  · exact OMA.R414H1.c103
  · exact OMA.R414H1.c104
  · exact OMA.R414H1.c105
  · exact OMA.R414H1.c106
  · exact OMA.R414H1.c107
  · exact OMA.R414H1.c108
  · exact OMA.R414H1.c109
  · exact OMA.R414H1.c110
  · exact OMA.R414H1.c111
  · exact OMA.R414H1.c112
  · exact OMA.R414H1.c113
  · exact OMA.R414H1.c114
  · exact OMA.R414H1.c115
  · exact OMA.R414H1.c116
  · exact OMA.R414H1.c117
  · exact OMA.R414H1.c118
  · exact OMA.R414H1.c119
  · exact OMA.R414H1.c120
  · exact OMA.R414H1.c121
  · exact OMA.R414H1.c122
  · exact OMA.R414H1.c123
  · exact OMA.R414H1.c124
  · exact OMA.R414H1.c125
  · exact OMA.R414H1.c126
  · exact OMA.R414H1.c127
  · exact OMA.R414H1.c128
  · exact OMA.R414H1.c129
  · exact OMA.R414H1.c130
  · exact OMA.R414H1.c131
  · exact OMA.R414H1.c132
  · exact OMA.R414H1.c133
  · exact OMA.R414H1.c134
  · exact OMA.R414H1.c135
  · exact OMA.R414H1.c136
  · exact OMA.R414H1.c137
  · exact OMA.R414H1.c138
  · exact OMA.R414H1.c139
  · exact OMA.R414H1.c140
  · exact OMA.R414H1.c141
  · exact OMA.R414H1.c142
  · exact OMA.R414H1.c143
  · exact OMA.R414H1.c144
  · exact OMA.R414H1.c145
  · exact OMA.R414H1.c146
  · exact OMA.R414H1.c147
  · exact OMA.R414H1.c148
  · exact OMA.R414H1.c149
  · exact OMA.R414H1.c150
  · exact OMA.R414H1.c151
  · exact OMA.R414H1.c152
  · exact OMA.R414H1.c153
  · exact OMA.R414H1.c154
  · exact OMA.R414H1.c155
  · exact OMA.R414H1.c156
  · exact OMA.R414H1.c157
  · exact OMA.R414H1.c158
  · exact OMA.R414H1.c159
  · exact OMA.R414H1.c160
  · exact OMA.R414H1.c161
  · exact OMA.R414H1.c162
  · exact OMA.R414H1.c163
  · exact OMA.R414H1.c164
  · exact OMA.R414H1.c165
  · exact OMA.R414H1.c166
  · exact OMA.R414H1.c167
  · exact OMA.R414H1.c168
  · exact OMA.R414H1.c169
  · exact OMA.R414H1.c170
  · exact OMA.R414H1.c171
  · exact OMA.R414H1.c172
  · exact OMA.R414H1.c173
  · exact OMA.R414H1.c174
  · exact OMA.R414H1.c175
  · exact OMA.R414H1.c176
  · exact OMA.R414H1.c177
  · exact OMA.R414H1.c178
  · exact OMA.R414H1.c179
  · exact OMA.R414H1.c180
  · exact OMA.R414H1.c181
  · exact OMA.R414H1.c182
  · exact OMA.R414H1.c183
  · exact OMA.R414H1.c184
  · exact OMA.R414H1.c185
  · exact OMA.R414H1.c186
  · exact OMA.R414H1.c187
  · exact OMA.R414H1.c188
  · exact OMA.R414H1.c189
  · exact OMA.R414H1.c190
  · exact OMA.R414H1.c191
  · exact OMA.R414H1.c192
  · exact OMA.R414H1.c193
  · exact OMA.R414H1.c194
  · exact OMA.R414H1.c195
  · exact OMA.R414H1.c196
  · exact OMA.R414H1.c197
  · exact OMA.R414H1.c198
  · exact OMA.R414H1.c199
  · exact OMA.R414H1.c200

