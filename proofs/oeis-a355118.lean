import OMAStatements.S_oeis_a355118

namespace OMA.S_oeis_a355118

private theorem join_comm (a b : ℕ) : joinCode a b = joinCode b a := by
  simp only [joinCode,min_comm a b,max_comm a b]

private theorem join_eq {a b c d : ℕ} : joinCode a b = joinCode c d ↔
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  simp only [joinCode,Nat.add_right_cancel_iff,Nat.pair_eq_pair]
  omega

private theorem code_iso (u v : Tree) : shapeCode u = shapeCode v ↔ Iso u v := by
  induction u generalizing v with
  | leaf => cases v with
    | leaf => exact ⟨fun _ => .leaf, fun _ => rfl⟩
    | node c d =>
      constructor
      · simp [shapeCode,joinCode]
      · intro h; cases h
  | node a b ia ib => cases v with
    | leaf =>
      constructor
      · simp [shapeCode,joinCode]
      · intro h; cases h
    | node c d =>
      change joinCode _ _ = joinCode _ _ ↔ _
      rw [join_eq,ia c,ib d,ia d,ib c]
      exact ⟨fun h => h.elim (fun ⟨h₁,h₂⟩ => .aligned h₁ h₂) (fun ⟨h₁,h₂⟩ => .crossed h₁ h₂),
        fun h => by cases h with
                    | aligned h₁ h₂ => exact Or.inl ⟨h₁,h₂⟩
                    | crossed h₁ h₂ => exact Or.inr ⟨h₁,h₂⟩⟩

private theorem mem_pairs {A B : Finset ℕ} {x : ℕ} :
    x ∈ pairs A B ↔ ∃ a ∈ A, ∃ b ∈ B, joinCode a b = x := by
  simp only [pairs,Finset.mem_image,Prod.exists,Finset.mem_product]
  aesop

private theorem mem_restrictions (t : Tree) (x : ℕ) :
    x ∈ restrictions t ↔ ∃ u, Cut t u ∧ shapeCode u = x := by
  induction t generalizing x with
  | leaf =>
    constructor
    · intro h
      exact ⟨.leaf,.stop _,(Finset.mem_singleton.mp h).symm⟩
    · rintro ⟨u,hu,rfl⟩; cases hu; simp [restrictions,shapeCode]
  | node a b ia ib =>
    simp only [restrictions,Finset.mem_insert,mem_pairs]
    constructor
    · rintro (rfl|⟨i,hi,j,hj,rfl⟩)
      · exact ⟨.leaf,.stop _,rfl⟩
      · obtain ⟨p,hp,rfl⟩ := (ia _).mp hi
        obtain ⟨q,hq,rfl⟩ := (ib _).mp hj
        exact ⟨.node p q,.branches hp hq,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      cases hu with
      | stop => exact Or.inl rfl
      | branches hp hq =>
        exact Or.inr ⟨_,(ia _).mpr ⟨_,hp,rfl⟩,_,(ib _).mpr ⟨_,hq,rfl⟩,rfl⟩

private theorem shared_leaf (t : Tree) : 0 ∈ restrictions t := by
  cases t <;> simp [restrictions]

private theorem card_restrictions (t : Tree) : (restrictions t).card = configurations t + 1 :=
  (Finset.card_erase_add_one (shared_leaf t)).symm

private theorem root_count (a b : Tree) :
    configurations (.node a b) = (pairs (restrictions a) (restrictions b)).card := by
  have h : 0 ∉ pairs (restrictions a) (restrictions b) := by simp [mem_pairs,joinCode]
  simp [configurations,restrictions,Finset.erase_insert h]
/-- Count unordered pairs with one member drawn from each of two finite sets. -/
private theorem pair_count (A B : Finset ℕ) :
    (pairs A B).card + (A ∩ B).card.choose 2 = A.card * B.card := by
  let I := A ∩ B
  let P := A ×ˢ B
  let bad := (I ×ˢ I).filter (fun q => q.1 < q.2)
  have hbad {a b : ℕ} : (a,b) ∈ bad ↔ a∈A ∧ a∈B ∧ b∈A ∧ b∈B ∧ a<b := by
    simp [bad,I,and_assoc]
  have sub : bad ⊆ P := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,_,_,hb,_⟩ := hbad.mp h
    exact Finset.mem_product.mpr ⟨ha,hb⟩
  let key := fun q : ℕ × ℕ => joinCode q.1 q.2
  have cover : (P \ bad).image key = pairs A B := by
    ext x
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨q,(Finset.mem_sdiff.mp hq).1,rfl⟩
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_pairs.mp h
      by_cases hbad' : (a,b) ∈ bad
      · obtain ⟨_,ha',hb',_,hlt⟩ := hbad.mp hbad'
        apply Finset.mem_image.mpr
        exact ⟨(b,a),Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hb',ha'⟩,
          fun h => (Nat.not_lt_of_ge hlt.le) (hbad.mp h).2.2.2.2⟩,join_comm _ _⟩
      · exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_sdiff.mpr
            ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hbad'⟩,rfl⟩
  have inj : Set.InjOn key (↑(P \ bad)) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ h' eq
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hp',hn'⟩ := Finset.mem_sdiff.mp h'
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hp'
    rcases join_eq.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · by_cases hab : a<b
      · exact (hn (hbad.mpr ⟨ha,hd,hc,hb,hab⟩)).elim
      · by_cases hba : b<a
        · exact (hn' (hbad.mpr ⟨hc,hb,ha,hd,hba⟩)).elim
        · obtain rfl : a=b := by omega
          rfl
  have bc : bad.card = I.card.choose 2 := Finset.card_product_filter_lt
  calc
    _ = (P \ bad).card + bad.card := by rw [←cover,Finset.card_image_of_injOn inj,bc]
    _ = P.card := Finset.card_sdiff_add_card_eq_card sub
    _ = _ := Finset.card_product _ _
theorem maxSeq_plus_three {n : ℕ} (hn : 9 ≤ n) : maxSeq (n+3) = 3 * maxSeq n := by
  have he : (n+3)/3-3=(n/3-3)+1 := by omega
  have hm : (n+3)%3=n%3 := by omega
  simp only [maxSeq,if_neg (show ¬ n+3 < 9 by omega),if_neg (show ¬ n < 9 by omega),he,hm,pow_succ]
  ring

theorem maxSeq_closed {n : ℕ} (hn : 9 ≤ n) :
    maxSeq n = (2*(n%3)^2+8*(n%3)+23)*3^(n/3)/27 := by
  have e : n/3 = n/3-3 + 3 := by omega
  have ep : 3^(n/3) = 3^(n/3-3)*27 := by
    calc 3^(n/3) = 3^(n/3-3+3) := congrArg (fun d : ℕ => (3:ℕ)^d) e
         _ = _ := by rw [pow_add]; norm_num
  rw [maxSeq,if_neg (by omega),ep,←Nat.mul_assoc,Nat.mul_div_cancel _ (by decide)]
  ring

private theorem loss_bound (i j : ℕ) : overlapLoss i j ≤ maxSeq i+1 := by
  by_cases h : i < 9
  · interval_cases i <;> simp [maxSeq,overlapLoss] <;> split_ifs <;> omega
  · have hpow : 0 < (3:ℕ)^(i/3-3) := pow_pos (by decide) _
    simp only [maxSeq,if_neg h,overlapLoss]
    split_ifs <;> nlinarith [Nat.zero_le (i%3),Nat.zero_le ((i%3)^2)]

private theorem lift_right {i j : ℕ} (hi : 0 < i) (hj : 9 ≤ j)
    (h : (maxSeq i+1)*(maxSeq j+1) ≤ maxSeq (i+j)+overlapLoss i j) :
    (maxSeq i+1)*(maxSeq (j+3)+1) ≤ maxSeq (i+(j+3))+overlapLoss i (j+3) := by
  have hd : overlapLoss i (j+3) = overlapLoss i j := by
    simp [overlapLoss,show 3 ≤ j by omega,show 2 ≤ j by omega,show 3 ≤ j+3 by omega,show 2 ≤ j+3 by omega]
  rw [hd,maxSeq_plus_three hj,←Nat.add_assoc,maxSeq_plus_three (by omega)]
  have := loss_bound i j
  nlinarith

theorem maxSeq_split {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (maxSeq i+1)*(maxSeq j+1) ≤ maxSeq (i+j)+overlapLoss i j := by
  have tiny : ∀ p q : Fin 11, (maxSeq (p.val+1)+1)*(maxSeq (q.val+1)+1)
 ≤ maxSeq ((p.val+1)+(q.val+1))+overlapLoss (p.val+1) (q.val+1) := by decide
  have comm (p q : ℕ) : overlapLoss p q = overlapLoss q p := by simp [overlapLoss,and_comm]
  suffices H : ∀ N p q : ℕ, p+q=N → 0 < p → 0 < q →
      (maxSeq p+1)*(maxSeq q+1) ≤ maxSeq (p+q)+overlapLoss p q from H _ i j rfl hi hj
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro p q hsum hp hq
    by_cases hq' : 12 ≤ q
    · obtain ⟨v,rfl⟩ : ∃ v, q=v+3 := ⟨q-3,by omega⟩
      exact lift_right hp (by omega) (ih (p+v) (by omega) p v rfl hp (by omega))
    by_cases hp' : 12 ≤ p
    · obtain ⟨v,rfl⟩ : ∃ v, p=v+3 := ⟨p-3,by omega⟩
      have hv := lift_right hq (j:=v) (by omega) (ih (q+v) (by omega) q v rfl hq (by omega))
      simpa only [Nat.mul_comm (maxSeq q+1),Nat.add_comm q (v+3),comm q (v+3)] using hv
    have ht := tiny ⟨p-1,by omega⟩ ⟨q-1,by omega⟩
    simpa only [show p-1+1=p by omega,show q-1+1=q by omega] using ht
private theorem leaves_pos (t : Tree) : 0 < leaves t := by
  induction t with
  | leaf => decide
  | node a b ia ib => exact add_pos ia ib

private theorem shared_cherry (t : Tree) (ht : 2 ≤ leaves t) :
    joinCode 0 0 ∈ restrictions t := by
  cases t with
  | leaf => simp [leaves] at ht
  | node a b =>
    exact Finset.mem_insert_of_mem (mem_pairs.mpr ⟨0,shared_leaf a,0,shared_leaf b,rfl⟩)

private theorem shared_comb (t : Tree) (ht : 3 ≤ leaves t) :
    joinCode 0 (joinCode 0 0) ∈ restrictions t := by
  cases t with
  | leaf => simp [leaves] at ht
  | node a b =>
    apply Finset.mem_insert_of_mem
    apply mem_pairs.mpr
    by_cases hb : 2 ≤ leaves b
    · exact ⟨_,shared_leaf a,_,shared_cherry b hb,rfl⟩
    · have ha : 2 ≤ leaves a := by simp only [leaves] at ht; omega
      exact ⟨_,shared_cherry a ha,_,shared_leaf b,join_comm _ _⟩

private theorem collision_bound (a b : Tree) :
    overlapLoss (leaves a) (leaves b) ≤ (restrictions a ∩ restrictions b).card.choose 2 := by
  let I := restrictions a ∩ restrictions b
  have h0 : 0 ∈ I := Finset.mem_inter.mpr ⟨shared_leaf _,shared_leaf _⟩
  unfold overlapLoss
  split_ifs with h3 h2
  · have sub : ({0,joinCode 0 0,joinCode 0 (joinCode 0 0)} : Finset ℕ) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact h0
      · exact Finset.mem_inter.mpr ⟨shared_cherry _ (by omega),shared_cherry _ (by omega)⟩
      · exact Finset.mem_inter.mpr ⟨shared_comb _ h3.1,shared_comb _ h3.2⟩
    have hc : 3 ≤ I.card := by
      exact le_trans (by decide) (Finset.card_le_card sub)
    exact le_trans (by decide) (Nat.choose_le_choose 2 hc)
  · have sub : ({0,joinCode 0 0} : Finset ℕ) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact h0
      · exact Finset.mem_inter.mpr ⟨shared_cherry _ h2.1,shared_cherry _ h2.2⟩
    have hc : 2 ≤ I.card := le_trans (by decide) (Finset.card_le_card sub)
    exact le_trans (by decide) (Nat.choose_le_choose 2 hc)
  · exact Nat.zero_le _

private theorem root_pairs (a b : Tree) :
    configurations (.node a b) = (pairs (restrictions a) (restrictions b)).card := by
  have hz (A B : Finset ℕ) : 0 ∉ pairs A B := by
    rw [mem_pairs]; simp [joinCode]
  simp [configurations,restrictions,Finset.erase_insert (hz _ _)]

private theorem counting_identity (a b : Tree) :
    configurations (.node a b) + (restrictions a ∩ restrictions b).card.choose 2 =
      (configurations a+1)*(configurations b+1) := by
  rw [root_pairs,←card_restrictions,←card_restrictions,pair_count]

private theorem upper (t : Tree) : configurations t ≤ maxSeq (leaves t) := by
  induction t with
  | leaf => decide
  | node a b ia ib =>
    have h := counting_identity a b
    have c := collision_bound a b
    have m := maxSeq_split (leaves_pos a) (leaves_pos b)
    have p := Nat.mul_le_mul (Nat.add_le_add_right ia 1) (Nat.add_le_add_right ib 1)
    simp only [leaves]
    omega
private def comb : Tree := .node .leaf (.node .leaf .leaf)

private theorem graft (t : Tree) (ht : 3 ≤ leaves t) :
    configurations (.node t comb) = 3 * configurations t := by
  have hc : restrictions comb = {0,joinCode 0 0,joinCode 0 (joinCode 0 0)} := by decide
  have hsub : restrictions comb ⊆ restrictions t := by
    rw [hc]
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact shared_leaf _
    · exact shared_cherry _ (by omega)
    · exact shared_comb _ ht
  have h := counting_identity t comb
  rw [Finset.inter_eq_right.mpr hsub] at h
  have hchoose : (restrictions comb).card.choose 2 = 3 := by decide
  have hcount : configurations comb = 2 := by decide
  rw [hchoose,hcount] at h
  omega

/-- Fixed base witnesses of the types tabulated by Disanto and Rosenberg. -/
private def seed : ℕ → Tree
  | 1 => .leaf
  | 2 => (.node .leaf .leaf)
  | 3 => (.node .leaf (.node .leaf .leaf))
  | 4 => (.node .leaf (.node .leaf (.node .leaf .leaf)))
  | 5 => (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))
  | 6 => (.node (.node .leaf .leaf) (.node .leaf (.node .leaf (.node .leaf .leaf))))
  | 7 => (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))))
  | 8 => (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf (.node .leaf (.node .leaf .leaf)))))
  | 9 => (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))))
  | 10 => (.node (.node .leaf (.node .leaf .leaf)) (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf)))))
  | 11 => (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node (.node .leaf .leaf) (.node .leaf (.node .leaf .leaf))))))
  | _ => .leaf

private theorem seed_correct (j : Fin 11) :
    leaves (seed (j.val+1)) = j.val+1 ∧ configurations (seed (j.val+1)) = maxSeq (j.val+1) := by
  fin_cases j <;> decide +kernel

private theorem attained (n : ℕ) (hn : 0<n) :
    ∃ t, leaves t = n ∧ configurations t = maxSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 12
    · have s := seed_correct ⟨n-1,by omega⟩
      simp only [show n-1+1=n by omega] at s
      exact ⟨_,s⟩
    · obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
      obtain ⟨t,ht,hm⟩ := ih j (by omega) (by omega)
      refine ⟨.node t comb,?_,?_⟩
      · change leaves t + 3 = j+3
        rw [ht]
      · rw [graft _ (by omega), hm,maxSeq_plus_three (by omega)]
private theorem growth_bounds (n : ℕ) (hn : 9 ≤ n) :
    3^n ≤ 2*(maxSeq n)^3 ∧ (maxSeq n)^3 ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 12
    · interval_cases n <;> decide
    · obtain ⟨j,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
      obtain ⟨hl,hu⟩ := ih j (by omega) (by omega)
      rw [maxSeq_plus_three (by omega), pow_add, mul_pow]
      constructor <;> nlinarith

private theorem result : Statement := by
  refine ⟨code_iso,mem_restrictions,?_,?_,growth_bounds⟩
  · intro n hn
    refine ⟨attained n hn,?_⟩
    rintro k ⟨t,ht,rfl⟩
    simpa only [ht] using upper t
  · intro n hn
    by_cases h : 9 ≤ n
    · exact maxSeq_closed h
    · interval_cases n <;> decide

end OMA.S_oeis_a355118

theorem OMA.solution : type_of% @OMA.S_oeis_a355118.main := OMA.S_oeis_a355118.result
