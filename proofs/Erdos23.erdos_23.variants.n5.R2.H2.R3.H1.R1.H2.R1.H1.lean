import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1_H2_R1
import Mathlib

/-! The ten-class case of order-22 maximal triangle-free extremizers. The
template classification and weighted cut certificates are copied from the
merged reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2, which is not in
this step's import chain; they give a cut losing at most sixteen edges. -/
-- Credit: @catyeo18

namespace TenClasses
open Finset SimpleGraph
open scoped Classical

/-- Every triangle-free graph of order ten embeds as a spanning subgraph of a listed representative. -/
lemma cover_ten :
  let adj (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  ∀ G : SimpleGraph (Fin 10),G.CliqueFree 3 →
    ∃ k : Fin 31,∃ f : Equiv.Perm (Fin 10),∀ i j,G.Adj i j → adj k (f i).val (f j).val=true :=
  OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1_H2_R1.cover_ten

/-- Number the open neighborhoods of G and lift its quotient to a catalogue representative. -/
lemma realize_ten (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    (size : (univ.image (fun i => G.neighborFinset i)).card=10) :
  let adj (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  ∃ k,∃ f : Fin 22 → Fin 10,Function.Surjective f ∧
    (∀ i j,G.neighborFinset i=G.neighborFinset j → f i=f j) ∧
    (∀ i j,G.Adj i j → adj k (f i).val (f j).val=true) := by
  intro adj
  let S := univ.image (fun i => G.neighborFinset i)
  let e : S ≃ Fin 10 := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans size)
  let q (i : Fin 22) := e ⟨G.neighborFinset i,mem_image_of_mem _ (mem_univ i)⟩
  have onto : Function.Surjective q := by
    intro a
    obtain ⟨v,_,hv⟩ := mem_image.mp (e.symm a).property
    refine ⟨v,?_⟩
    change e _=a
    rw [←e.apply_symm_apply a]
    exact congrArg e (Subtype.ext hv)
  let g := Function.invFun q
  have same (i) : G.neighborFinset (g (q i))=G.neighborFinset i :=
    congrArg Subtype.val (e.injective (show q (g (q i))=q i from Function.apply_invFun_apply))
  have rep (i j) : G.Adj (g (q i)) j ↔ G.Adj i j := by
    simpa only [G.mem_neighborFinset] using
      (show j∈G.neighborFinset (g (q i)) ↔ j∈G.neighborFinset i by rw [same])
  let Q := G.comap g
  have clean : Q.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj (g i) (g j) from ij,show G.Adj (g i) (g k) from ik,show G.Adj (g j) (g k) from jk⟩)
  obtain ⟨k,h,hom⟩ := cover_ten Q clean
  refine ⟨k,h ∘ q,h.surjective.comp onto,fun i j eq => congrArg h (congrArg e (Subtype.ext eq)),?_⟩
  intro i j edge
  exact hom _ _ (show Q.Adj (q i) (q j) from (rep i _).2 ((rep j i).2 edge.symm).symm)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Edge maximality makes every template edge between two fibers present.
Equal template rows would then identify two distinct neighborhood classes. -/
lemma two_templates (G : SimpleGraph (Fin 22))
    (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    (size : (univ.image (fun i => G.neighborFinset i)).card=10) :
  let adj (k : Fin 31) (i j : ℕ) := (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*k.val+10*i+j)
  ∃ k : Fin 31,(k=29 ∨ k=30) ∧ ∃ f : Fin 22 → Fin 10,Function.Surjective f ∧
    ∀ i j,G.Adj i j ↔ adj k (f i).val (f j).val=true := by
  intro adj
  obtain ⟨k,f,onto,ident,hom⟩ := realize_ten G sat.1 size
  have sym : ∀ k,∀ i j : Fin 10,adj k i.val j.val=adj k j.val i.val := by decide +kernel
  have diag : ∀ k,∀ i : Fin 10,adj k i.val i.val=false := by decide +kernel
  have triangles : ∀ k,∀ i j h : Fin 10,
      (adj k i.val j.val && adj k i.val h.val && adj k j.val h.val)=false := by decide +kernel
  let K : SimpleGraph (Fin 22) := {
    Adj := fun i j => adj k (f i).val (f j).val=true
    symm := ⟨fun i j he => (sym k _ _).symm.trans he⟩
    loopless := ⟨fun i he => Bool.noConfusion ((diag k _).symm.trans he)⟩ }
  have clean : K.CliqueFree 3 := by
    intro s h
    obtain ⟨i,j,l,ij,il,jl,_⟩ := is3Clique_iff.mp h
    have impossible := triangles k (f i) (f j) (f l)
    change adj k (f i).val (f j).val=true at ij
    change adj k (f i).val (f l).val=true at il
    change adj k (f j).val (f l).val=true at jl
    rw [ij,il,jl] at impossible
    exact Bool.noConfusion impossible
  have sub : G ≤ K := fun i j h => hom i j h
  have eq : K=G := le_antisymm (sat.2 clean sub) sub
  have refl (i j) : G.Adj i j ↔ adj k (f i).val (f j).val=true := by rw [←eq]
  refine ⟨k,?_,f,onto,refl⟩
  let twins : Fin 31 → Fin 10 × Fin 10 := ![(1,2),(0,9),(0,1),(0,1),(0,1),(2,3),(1,2),(1,2),(1,2),(1,2),(0,1),(1,2),(0,1),(0,1),(1,2),(0,1),(1,2),(0,1),(0,1),(0,1),(4,5),(3,4),(1,2),(4,5),(6,7),(1,2),(0,1),(6,7),(5,6),(0,0),(0,0)]
  have cert : ∀ k : Fin 31,k≠29 → k≠30 → (twins k).1≠(twins k).2 ∧
      ∀ j : Fin 10,adj k (twins k).1.val j.val=adj k (twins k).2.val j.val := by decide +kernel
  by_contra! other
  obtain ⟨ne,rows⟩ := cert k other.1 other.2
  obtain ⟨i,hi⟩ := onto (twins k).1
  obtain ⟨j,hj⟩ := onto (twins k).2
  have twin : G.neighborFinset i=G.neighborFinset j := by
    ext v
    simp only [G.mem_neighborFinset,refl,hi,hj,rows]
  exact ne (hi.symm.trans ((ident i j twin).trans hj))

lemma search_boxes (x : Fin 10 → ℕ) (P : Prop)
    (leaf : ℕ → (Fin 10 → ℕ) → (Fin 10 → ℕ) → Bool)
    (valid : ∀ s lo hi, (∀ i,lo i ≤ x i) → (∀ i,x i ≤ hi i) → leaf s lo hi=true → P) :
    let run (t : BinaryTree ℕ) := BinaryTree.rec (motive:=fun _ => (Fin 10 → ℕ) → (Fin 10 → ℕ) → Bool)
      (fun _ _ => false) (fun s _ _ l r lo hi =>
        if s<512 then leaf s lo hi else
          l lo (Function.update hi (Fin.ofNat 10 ((s-512)%10)) ((s-512)/10)) &&
          r (Function.update lo (Fin.ofNat 10 ((s-512)%10)) ((s-512)/10+1)) hi) t
    ∀ t lo hi, (∀ i,lo i ≤ x i) → (∀ i,x i ≤ hi i) → run t lo hi=true → P := by
  intro run t
  induction t with
  | nil => simp [run]
  | node s l r hl hr =>
    intro lo hi low high h
    by_cases tip : s<512
    · exact valid s lo hi low high (by simpa only [run,BinaryTree.rec,tip,if_true] using h)
    let k := Fin.ofNat 10 ((s-512)%10)
    change (if s<512 then _ else _ && _)=true at h
    rw [if_neg tip,Bool.and_eq_true] at h
    by_cases side : x k ≤ (s-512)/10
    · apply hl lo _ low _ h.1
      intro i
      by_cases eq : i=k
      · subst i; simpa [k] using side
      · rw [Function.update_of_ne eq]; exact high i
    · apply hr _ hi _ high h.2
      intro i
      by_cases eq : i=k
      · subst i; simpa [k] using (show (s-512)/10+1 ≤ x k by omega)
      · rw [Function.update_of_ne eq]; exact low i

lemma tighten (x lo hi : Fin 10 → ℕ) (mass : ∑ i,x i=22)
    (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (i : Fin 10) :
    max (lo i) (22+hi i-(∑ j,hi j)) ≤ x i ∧
    x i ≤ min (hi i) (22+lo i-(∑ j,lo j)) := by
  have sl := sum_erase_add univ lo (mem_univ i)
  have sh := sum_erase_add univ hi (mem_univ i)
  have sx := sum_erase_add univ x (mem_univ i)
  have al := sum_le_sum (s:=univ.erase i) (fun j _ => low j)
  have au := sum_le_sum (s:=univ.erase i) (fun j _ => high j)
  exact ⟨max_le (low i) (by omega),le_min (high i) (by omega)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- The ten fibers are nonempty. Split codes encode a coordinate and a threshold.
At a nonempty leaf the ten-bit cut costs at most sixteen on the full box. -/
lemma weights_29 :
  let E : Finset (Fin 10 × Fin 10) := {(0,7),(0,8),(0,9),(1,6),(1,7),(1,8),(2,5),(2,7),(2,9),(3,4),(3,5),(3,6),(3,7),(4,8),(4,9),(5,8),(6,9)}
  let cost (x : Fin 10 → ℕ) (m : ℕ) := ∑ e∈E,
    if m.testBit e.1.val=m.testBit e.2.val then x e.1*x e.2 else 0
  ∀ x : Fin 10 → ℕ, (∀ i,1 ≤ x i) → (∑ i,x i)=22 → ∃ m,cost x m≤16 := by
  intro E cost x positive mass
  let leaf (s : ℕ) (lo hi : Fin 10 → ℕ) :=
    let sl := ∑ i,lo i
    let sh := ∑ i,hi i
    let h (i : Fin 10) := min (hi i) (22+lo i-sl)
    if s=511 then decide (22<sl ∨ sh<22) else decide (cost h s≤16)
  have valid s lo hi (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (check : leaf s lo hi=true) :
      ∃ m,cost x m≤16 := by
    by_cases empty : s=511
    · have bad : 22<(∑ i,lo i) ∨ (∑ i,hi i)<22 := of_decide_eq_true (by simpa only [leaf,empty,if_true] using check)
      have a := sum_le_sum (s:=univ) (fun i _ => low i)
      have b := sum_le_sum (s:=univ) (fun i _ => high i)
      omega
    · refine ⟨s,le_trans ?_ (of_decide_eq_true (by simpa only [leaf,empty,if_false] using check))⟩
      apply sum_le_sum; intro e _
      split
      · exact Nat.mul_le_mul (tighten x lo hi mass low high e.1).2 (tighten x lo hi mass low high e.2).2
      · exact le_rfl
  have cap (i : Fin 10) : x i≤13 := by
    have h := sum_erase_add univ x (mem_univ i)
    have low := sum_le_sum (s:=univ.erase i) (f:=fun _ => 1) (g:=x) (fun a _ => positive a)
    have size : (univ.erase i).card=9 := by simp
    simp only [sum_const,size,smul_eq_mul,mul_one] at low
    omega
  let readBlock (code : ℕ) := Nat.rec (motive := fun _ => ℕ → List (BinaryTree ℕ) → BinaryTree ℕ)
    (fun _ stk => stk.headD .nil)
    (fun _ step data stk => if data=0 then stk.headD .nil else
      let s := data%1024-1
      if s<512 then step (data >>> 10) (BinaryTree.node s .nil .nil :: stk)
      else match stk with
        | left :: right :: tail => step (data >>> 10) (BinaryTree.node s left right :: tail)
        | _ => .nil) 95 code []
  let branch := @BinaryTree.node ℕ
  let box (lo hi : Fin 10 → ℕ) :=
    (∀ i,lo i≤x i) → (∀ i,x i≤hi i) → ∃ m,cost x m≤16
  have divideBox (lo hi : Fin 10 → ℕ) (i : Fin 10) (k : ℕ)
      (left : box lo (Function.update hi i k))
      (right : box (Function.update lo i (k+1)) hi) : box lo hi := by
    intro low high
    by_cases h : x i≤k
    · apply left low
      intro a
      by_cases eq : a=i
      · subst a; simpa using h
      · rw [Function.update_of_ne eq]; exact high a
    · apply right _ high
      intro a
      by_cases eq : a=i
      · subst a; simpa using (show k+1≤x i by omega)
      · rw [Function.update_of_ne eq]; exact low a
  have done : box (fun _ => 1) (fun _ => 13) := by
    refine divideBox _ _ 3 7 ?_ ?_
    · refine divideBox _ _ 8 7 ?_ ?_
      · refine divideBox _ _ 9 7 ?_ ?_
        · refine divideBox _ _ 7 7 ?_ ?_
          · refine divideBox _ _ 8 4 ?_ ?_
            · refine divideBox _ _ 9 4 ?_ ?_
              · refine divideBox _ _ 3 4 ?_ ?_
                · refine divideBox _ _ 7 4 ?_ ?_
                  · refine divideBox _ _ 9 2 ?_ ?_
                    · refine divideBox _ _ 8 2 ?_ ?_
                      · refine divideBox _ _ 7 2 ?_ ?_
                        · refine divideBox _ _ 3 2 ?_ ?_
                          · refine divideBox _ _ 0 7 ?_ ?_
                            · refine divideBox _ _ 4 7 ?_ ?_
                              · refine divideBox _ _ 2 7 ?_ ?_
                                · refine divideBox _ _ 5 7 ?_ ?_
                                  · refine divideBox _ _ 1 7 ?_ ?_
                                    · intro low high
                                      apply search_boxes x _ leaf valid (branch 588 (branch 557 (branch 558 (branch 556 (branch 553 (branch 552
                                        (branch 554 (branch 533 (readBlock
                                        0x2173ca1a86c20854f2864208502083820848f284c561e2153ca1b8642084c20850f283820848f2082198502084c2083a123ca0c83d4e08020848f2082143ca13838203c8f2)
                                        (branch 534 (readBlock
                                        0x21b86820854f28642084c2083820848f2850341e2153ca1a864208502084cf2848f2838200821984c208502083a123ca0d83dd508020848f2082133ca14838203c8f2)
                                        (readBlock
                                        0x21a86c208642085614082133ca12838208420b754203ca0e080208502084e123c8200821b8642085613082143ca12838208460b538203ca0e0802084c20852123c820082198561308214082128394e83e0b538203ca0e82e0f538200802084c208502008213850f23ca143c8f2)))
                                        (branch 538 (readBlock 0x21a082190821685614442130820e082128454e3c91084c20852123c8200821308214848f208020)
                                        (readBlock
                                        0x21a85a1908215850f2838208485684c56162140820e08056864208502084a13158200821686615851108394e84c2084a0f538f244214082130814e85213440f283a130814e3ca1484c20082128394e08020)))
                                        (readBlock
                                        0x22b86a1b0821685c78864208502084876162190821408213848f20802086e17858788642084c20848740e2190821308214848f20802085a1783a1308214082121ca0d1e0788661308214082123c87884e14080761d21484c20082130802084e1408020850200821a86c20850200821308020))
                                        (branch 554 (branch 552 (branch 537 (readBlock
                                        0x21b0821908217856137c6140820e08212841d53c9d58502084e123c8200821408213848f208020) (readBlock
                                        0x21b85e190821584cf28382084834850340e2130820e080348642084c2084a140d020082178661584df1839d58502084a0f754f27561308214081d584e147c4f283a14081d53ca138502008212839d508020))
                                        (readBlock 0x21b8682084c200821408020)) (readBlock 0x21a86c20850200821308020))) (branch 553 (branch 554 (branch
                                        552 (readBlock
                                        0x21685cf286a1b1e2153ca143ca0e16076854f2850f284e0e080f21e21786e1a1e2153ca133ca0e0e074854f284cf28520e080f21e21a86e1284cf2850f283818840781e21584cf2850f2838201e2138502016038852133c8f284cf208213850f23ca143c820)
                                        (readBlock 0x21785a1b1e2121d87886e0e0e0780e21a86e0e1607815858)) (readBlock
                                        0x21a86e16162148481884cf20621284c581605885216838203c8208385815a1484cf23ca13838203c858)) (readBlock
                                        0x22186e1a87e13848f2851f185c38062120e20e0e0380e21385e0e080f20820e0e03484e143c8f28520e080f20e213850f206018)))
                                        (branch 553 (branch 554 (branch 552 (branch 556 (branch 534 (readBlock
                                        0x2163ca153ca1a866147c6133ca123ca0e835d5081d584cf28520e080f23ca133ca14838203c8f2) (readBlock
                                        0x21686a153ca1985020848f28385684c561da143ca123c856854f2850f283a13158f23ca1a85619851f1849d584cf283a0b75420756143ca133c9d5852137c42084a133c9d50821484cf23ca0e849d53c8f2))
                                        (readBlock 0x21685cf2850f23ca133c8f2)) (readBlock
                                        0x21685e1a1da148387284c201ca0e84c761d8768521a848f2080208487615a1484c2008213848f208076)) (readBlock
                                        0x21f88e1686a1483820848f284c200820e15a1215a1315856852133c8f283a135595655a1484c200821284d5655956850f215a1408056))
                                        (readBlock 0x22187e2386a147c61385df17c61985617755d5755d584e147c4f2839d5756133c820850203ca14081d5))) (branch
                                        558 (branch 554 (branch 553 (branch 552 (branch 556 (branch 533 (readBlock
                                        0x2173ca153ca1b86613442143ca123ca0e8314e08110850f284e0e080f23ca143ca13838203c8f2) (readBlock
                                        0x21786e153ca1984c20848f283834850341d2133ca123c834854f284cf283a140d0f23ca1b8561984d108494e850f283a0b53820442133ca143c94e84e144402084a143c94e08213850f23ca0e8494e3c8f2))
                                        (readBlock 0x217858f284cf23ca143c8f2)) (readBlock
                                        0x21785a1b1d21383872850201ca0e850741d07484e1b848f208020848740d2138502008214848f208074)) (readBlock
                                        0x21f88e1b85e1383820848f2850200820e0d2120d2140d03484e140802084a14735cd73613850f23ca0e851cd735cd84cf20d21308034))
                                        (readBlock 0x22087e2386e13442148591044219856164414e5394e85213440f28394e442143c82084c203ca130814e)) (readBlock
                                        0x2208861f88e173ca163c8f23ca0e84cf21c8f2850f253a133c9d5))) (readBlock
                                        0x22187e2488e2085cf2850f2858f27561385cf2755d5858f23ca173c8f2852137c5f11da1486a137c4f23ca123c856)) _ _ low high
                                      decide +kernel
                                    · intro low high
                                      apply search_boxes x _ leaf valid (readBlock
                                        0x22488e2187e258682084c2086c207561486820755d586c200821a0802084e147c5f10e21385e147c4200820e08034) _ _ low high
                                      decide +kernel
                                  · intro low high
                                    apply search_boxes x _ leaf valid (readBlock
                                      0x22087e2588e21858f284cf285cf253a14858f24411085cf23ca163c8f284e14441101d21386e14440f23ca123c834) _ _ low high
                                    decide +kernel
                                · intro low high
                                  apply search_boxes x _ leaf valid (readBlock
                                    0x22588e2087e2486c20850208682053a1386c2044110868200821b0802085213441101621485a13440200820e08056) _ _ low high
                                  decide +kernel
                              · intro low high
                                apply search_boxes x _ leaf valid (readBlock
                                  0x2208861f89225858f285cf21e2163c8f285cf23ca12858f20e078852163c8181621385cf206038) _ _ low high
                                decide +kernel
                            · intro low high
                              apply search_boxes x _ leaf valid (readBlock
                                0x22489623886208682086c200821b08020868200820e868201d0788521a080721da1386c201c874) _ _ low high
                              decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 577 (branch 576 (branch 578 (branch 573 (branch 572 (branch 574 (branch 548
                              (branch 547 (branch 546 (branch 542 (branch 544 (branch 543 (readBlock
                              0x21a8661b082153ca123ca14042163ca173c82086e123ca153ca163ca173ca133c820848f2854f2858f23ca1b866153ca123ca13042173ca163c820848f2854f285cf23ca19854f285cf2858f2042173ca163c8f2)
                              (branch 537 (readBlock
                              0x21986c2084c108501084a1585df1841d50821008020856177c4200821b84a133ca1404217856111e210754f2844781e2111e07884c108501085e158461008222080f2841f13c8780821385010848f23ca12850103ca147c4f2)
                              (readBlock
                              0x21b86613042128501085e158442083c203ca111e020844200821785614042110820f080f285010082140402084c1084a14844343c8f2850f23ca1984c1084a14040f2851f13ca133c8f2)))
                              (branch 543 (branch 538 (readBlock
                              0x219868208501084c1084a15859108454e082110802085616440200821a84a143ca1304216856101e211440f2840781e2101e0788501084c1085a158421108222080f2845103c8780821484c10848f23ca1284c103ca13440f2)
                              (readBlock
                              0x21a866140421284c1085a158402083c203ca101e020840200821685613042100820f080f284c1008213040208501084a13840563c8f284cf23ca198501084a13040f284d103ca143c8f2))
                              (readBlock 0x21b8661a0821304212850100802086a1284c10850101e213040203ca1a866140421284c10080203c810))) (branch 544 (branch
                              543 (readBlock
                              0x21a86e121e21908214042130421685c781e07884a161e2143ca133c8f286614042130421685e3384020888203c878080208501084cf21e21b84a171e2133ca143c8f286613042140421785a3384420888203c8780802084c10850f21e212850f284cf23ca1984c10850101e0f2)
                              (readBlock 0x21b86a190821284c10850101e213040788661304212850101e0203ca1a8661404213040203c810)) (readBlock
                              0x22086a1b8642084a140421304078850101e2198501084a1304078080f286e1984c1085010080f204020))) (branch 543 (readBlock
                              0x22187e163ca173ca123ca133c8f284a1a8587886c783ca1b85c783c8f286a1b852130421685c781e07884e17858781e0781e2133c878850f21e21f852163ca133c8f286a1286e138405885a353c8583ca16840783c8783ca1b84e1585a353c8581e078842111e0783c8f2848f23ca12850f21e010)
                              (readBlock
                              0x22187e1385cf2850f23ca1b84a1a852110e2178d0f20e0f285e111e0f21e0f286a14856178d0f20e0781e211840781e0f23ca123c8f284a133c8780421284e143c8781e0f2)))
                              (branch 546 (branch 542 (readBlock
                              0x2208861b854f285cf284cf2858f2082163ca173c8f286e1984d1085616442144414e851104421484d103ca13440f285213440f284d103ca2184e1b85010864103ca143c8f286e128661784474856143c8f23ca11850f2538f23ca1985e1584634850f283c203c820850f23c820080f2848f23ca130414e)
                              (readBlock 0x2208861386e1404219040f2850103ca1b84a173c8f285e16852198ccf21d0748460d1d0201e020082123c8f284c103ca1304074))
                              (readBlock 0x2218821f85cf2858f23ca123c8f284cf21d2143c8f2))) (branch 547 (branch 546 (branch 542 (readBlock
                              0x2218821a854f2858f2850f285cf2082173ca163c8f286a19851f1856177c6137c5d584df175613851f13ca147c4f284e147c4f2851f13ca208521a84c10864103ca133c8f286a128661684076856133c8f23ca1084cf2754f23ca1985a158423584cf283c203c82084cf23c820080f2848f23ca14041d5)
                              (readBlock 0x2218821486a1304219040f284c103ca1a84a163c8f285a1784e198ccf21d8768420c1d8201e020082123c8f2850103ca1404076))
                              (readBlock 0x2208861f858f285cf23ca123c8f2850f21da133c8f2)) (readBlock
                              0x2208861f88e173ca163c8f23ca123c8f2850f23ca133c8f2))) (readBlock
                              0x22588e248821f86e1986820850104421484c104421284d10161108661a8501084a1008110081104402008110851101621404056)) (readBlock
                              0x224896238822186a1b84878864201e212850101e2140402086e1284c101e213040201c8200807884876042121d010)) (readBlock
                              0x22488e258861f86a1986c2084c107c613850107c612851f10e1f18661b84c1084a11081f1081f17c420081f184df10e21304034)) (readBlock
                              0x2248861f8822386a153ca173c8f285cf23c8f27c6123c9f1850f21d8f2)) (readBlock
                              0x2208861f89225858f285cf23c8f23c878850f21e2133c878)) (readBlock
                              0x2258821f8862386e153ca163c8f2858f23c8f2442123c91084cf21d0f2)) _ _ low high
                            decide +kernel
                        · refine divideBox _ _ 3 2 ?_ ?_
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 573 (branch 572 (branch 574 (branch 577 (branch 576 (branch 578 (branch 543
                              (branch 544 (branch 542 (branch 546 (branch 548 (branch 547 (readBlock
                              0x216856173ca190820e082143c61a0821b080f285e0e082190821a0821b082130807883820864208682008217856190820e082133c61b0821a080f2838208642086c2008215864208682086c203c61b0821a08020)
                              (branch 533 (readBlock
                              0x21585cf284cf1850f183a1986d108314e3ca0c3c8208661b440f23ca1783a13082143c61b8660d1e20c44020834781e20d1e07884cf1850f186e198360c1e2261e02083110080781e213850f1838200820e850f10821444020)
                              (readBlock
                              0x217856133c60e850f186e198347882cf20820d1e020834f23ca1b866143c60d3ca0b3c820850f13ca143c4f284cf183a148343408020850200821584cf183a143c420851100821308020)))
                              (branch 547 (branch 534 (readBlock
                              0x215858f2850f184cf183a19869f1835d53ca0d3c8208661a7c4f23ca1683a14082133c61a8660c1e20d75420830781e20c1e078850f184cf186a198320d1e2261e020835f1080781e21484cf1838200820e84cf1082137c420)
                              (readBlock
                              0x216856143c60e84cf186a198307882cf20820c1e020830f23ca1a866133c60c3ca0b3c82084cf13ca133c4f2850f183a13830560802084c2008215850f183a133c42084df10821408020))
                              (readBlock 0x216856173ca143c60e84cf13c8f285e0e84cf1850f11e2133c4f208217856133c60e850f13c8f2080f1))) (branch 547 (branch
                              548 (readBlock
                              0x21785a0e1e2153ca133c6143c61a86c781e07883a1b082130821408020856133c6143c61b86a378347889878080783c8f284cf1850201e21683a1a082140821308020856143c6133c61a86e378307889878080783c8f2850f184c201e20e84c20850200821584cf1850f108020)
                              (readBlock 0x21685e153ca0e850f184cf11e2143c478856143c60e84cf11e0f208217856133c6143c4f2080f1)) (readBlock
                              0x22585e16854f283a133c6143c47884cf11e21584cf183a143c4783c82085a15850f184cf13c8203c4f2))) (branch 547 (readBlock
                              0x22588e1a0821b0820e082130802083a1786c208587808216868200802085a17852133c61a86c781e07884e1b868781e0781e21308078850201e2238521a082130802085a0e85e138307686a39080760821a83078080780821784e1986a3908076080788320d1e02008020838200820e850201e0f1)
                              (readBlock
                              0x22588e1386c20850200821783a168520d1d21b8e0201d02086e0d1e0201e02085a148661b8e0201d0201e20d83078080200820e0802083a13080783c60e84e14080781e020)))
                              (branch 542 (branch 546 (readBlock
                              0x2258921686420868208502086c200821b0821a0802085a15851108661b442134414e84d104421385110082144402084e144402085110082248521684cf1854f1082130802085a0e8561a8305886613080200820c84c20538200821586a198323984c2082cf2080f284c20080f23c82083820082143c54e)
                              (readBlock 0x2258921485a133c6153c42084cf10821683a1a0802086a1b84e158dc201605883210160f2080f23ca0e08020850f1082143c458))
                              (readBlock 0x224896238682086c200820e08020850201621308020))) (branch 544 (branch 542 (branch 546 (readBlock
                              0x224896178642086c2084c20868200821a0821b0802085e1584df18661a7c6147c5d5851f17561484df1082137c420852137c42084df10822584e17850f1854f1082140802085e0e8561b8343886614080200820d85020754200821586e19836388502082cf2080f285020080f23c82083820082133c5d5)
                              (readBlock 0x2248961385e143c6153c420850f10821783a1b0802086e1a852158dc200e038836110e0f2080f23ca0e0802084cf1082133c438))
                              (readBlock 0x2258922386c20868200820e0802084c200e21408020)) (readBlock
                              0x2248962387e1b0821a080200820e08020850200821308020))) (readBlock
                              0x22187e208922385e15858f2850f17c61484cf17c60e84df11d9f185616850f183a0c3c9f13c9f17c4f23c9f1851f11da143c456)) (readBlock
                              0x2208861f8922585a1783878854f21e20e850f11e2143c47885e0e84cf11e2133c478060f23c878838583c60e0e0f1)) (readBlock
                              0x22087e218962385a1585cf284cf144213850f14420e851101d1108561784cf183a0d3c9103c910440f23c91084d101d2133c434)) (readBlock
                              0x220896238921f85a190821b0802086c20080204420e081108502016020)) (readBlock
                              0x22489623886208682086c200802008078850201e21308078)) (readBlock
                              0x221892238961f85e190821a0802086820080207c60e081f184c200e020)) _ _ low high
                            decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 563 (branch 562 (branch 564 (branch 567 (branch 566 (branch 568 (branch 542
                              (branch 544 (branch 543 (branch 546 (branch 548 (branch 547 (branch 532 (branch 536 (readBlock
                              0x21a85df186c2085a14042130420b3ca0f080208501084c100821686d1085cf2850f184cf13ca1b85e13042140420b3ca0f0802084c10850100821784cf1850f13c810)
                              (readBlock
                              0x217858f284cf186a1b850f182cf2898f2082143c4f2850f13ca16850f186e1a84cf182cf2898f2082133c4f284cf13ca1b86a1304214040203c4f1))
                              (branch 536 (readBlock
                              0x21a86c208501085e1684c1083c20888203ca130402084c100821b84c1085a178501083c20888203ca1404020850100821685e1304214040f204010)
                              (readBlock
                              0x21785a1b86a14042130422688a10082110807884211080f23ca228320d1e0200802084cf1850f11e21a850f184cf11e0f184cf18501008216850f184c1008010)))
                              (readBlock
                              0x21585a173ca143c61986d103c8f285e133c61986e143c60b3c8203c8f284d104421685e133c61986e144420c440203c8f284d104421344020))
                              (readBlock
                              0x22485617858f284cf18661a7c4f23ca16850f18661a84cf182cf2080f23ca147c5f185e16850f18661a84df1835f1080f23ca147c5f1851f10821585a173c8f13c4f1))
                              (readBlock
                              0x2258921585a173ca143c6133c60b3c87885e133c6143c60b3c87884cf13ca1685e133c6143c62688a0c1e0783c878850f11e2133c4788561685cf23c4f13c61585e163c8f13c4f1))
                              (readBlock
                              0x223892258661a86c2085010856177c4200821b84c10856178501083c203c820082137c5f186a1b84c1085617851f1841f13c820082137c5f184df13ca1585e137c5f17c5f184e14040108520b3c42008213850f13c61489a22841f13c8f23c4f2))
                              (readBlock
                              0x22088e258921986e1a0821304215859100802086a140421585a130420f080f208020851104421b86a140421585a1344211440f2080208511044214440f28561685110441104421484c100421382cf108020852133c4f184e2688a11440f23c8f13ca1986e1a0801004010))
                              (branch 546 (readBlock
                              0x224896218821986e1a08213042140420f0807886a14042130420f0807884c100821b86a13042140422289a11080780807884c101e214040788661a86c20040100421986e1a0801004010852130401084e2289a0d7c4200801008213850100421488a26831100802004020)
                              (readBlock 0x2138501088a26844781e0781e21488a26830781e0781e078))) (readBlock 0x21585e163c9f1850f13ca147c5f1)) (readBlock
                              0x217856163ca133c4f284e143c4781e2143c4f2)) (readBlock 0x21585a173c91084cf13ca1344110)) (readBlock
                              0x21986e1a08110850100821444110)) (readBlock 0x21b8661a082130402084e14040781e21404020)) (readBlock
                              0x21986a1b081f184c10082137c5f1)) _ _ low high
                            decide +kernel
                      · refine divideBox _ _ 5 6 ?_ ?_
                        · refine divideBox _ _ 4 6 ?_ ?_
                          · refine divideBox _ _ 6 6 ?_ ?_
                            · refine divideBox _ _ 7 2 ?_ ?_
                              · refine divideBox _ _ 1 6 ?_ ?_
                                · refine divideBox _ _ 0 6 ?_ ?_
                                  · refine divideBox _ _ 2 6 ?_ ?_
                                    · refine divideBox _ _ 3 2 ?_ ?_
                                      · refine divideBox _ _ 5 3 ?_ ?_
                                        · refine divideBox _ _ 1 3 ?_ ?_
                                          · refine divideBox _ _ 6 3 ?_ ?_
                                            · intro low high
                                              apply search_boxes x _ leaf valid (branch 544 (branch 542 (branch 546 (branch 537 (readBlock
                                                0x2161e21b1e2198561783840850208487883c208402082e0d1e0f21e21408212839c58402083dd57560e082100802085e140820e102121e210080208502084a0e080200821585e0e1e214848788402089c201e2121e2101e0f28520e082125342083a121e0201e21783878852121e0201e020)
                                                (branch 533 (readBlock
                                                0x2171e2158661b848f4850f28387882cf2830f283e111e020082143ca0e8494d8307882d4e53a123ca0c3c8f286e143ca123d20e1e20c3c8f2850f283a121e0f23ca1986e121e21483878830f289c200820e1e20c1e020852123ca0e714f284a0e1e0f21e21b848788520e1e0f21e0f2)
                                                (branch 534 (readBlock
                                                0x21b1e2158660e851c5849cd8347882dc575612851cd83dd582d4d3ca1489cf283dc53ca0b83dd53c8f283a140e2121e0f2852121d0f23ca1983a140e2121e040852121d0201e034)
                                                (readBlock
                                                0x21b8661584a145360e736111e20f5354e83a147360b53a0f71420852270820b5342083e0b538200821285074838780821483838080208561285074838783d214838383c8200d2158660e851c5849cd53a128514d53820535c5))))
                                                (readBlock
                                                0x21685c7886878852123ca153c8788561b848f4838783c8f21e21786c7883a140e21a1e0f286a121e21489cf21e0f23ca1b86878852121d0381e214838383c820))
                                                (readBlock
                                                0x22386a1b1e2161e21483820864200821985e0e102121e0200807886e171e2128507485878082168387885227080780802085e161e214838381d078852121d0201e21a86c78858780e21685c781d034))
                                                (branch 546 (branch 542 (branch 537 (branch 533 (readBlock
                                                0x2198561b0821408212840208394d83c20830783ca0e082100820c82cf20802086c208502084a100820e080788402008215852125361b0820e0820c3c82086e1284078838208d47853a100820e0820c1e02084a101e20e83078538f283a10080781e21484a1b3d0f2838200821b84a101e0788407808078)
                                                (readBlock
                                                0x21986c2085612850208402083820756140820e08020850200821b84a140821584020838201e020856140820e08020082148494d08020))
                                                (branch 533 (branch 532 (readBlock
                                                0x21986e14536125360e82d4e8314e89c200820b53a0c83d4e53820852125360e5360c3c8f284a0e5360f534f283a0c82d4e5394e3ca148494d86e0e5360c3c8f23ca1b84a0e5360b534f483a0c82d4e080203c8f2)
                                                (readBlock
                                                0x219852125361b83820830f20802086e1283a270820f534f483e27080f43d20e89c20080203ca14848f4080f4))
                                                (readBlock
                                                0x2198561b84a145360e5360f5354e8520e082270814d83a0b53820082128514d5382084a1453420082128514d53820)))
                                                (readBlock
                                                0x21a86e1008219082121e0208521285a19080780802084a101e0781e21484a1686e19838201d0743c820838200821283a270807808020))
                                                (readBlock
                                                0x21f86a168521286cf483a15534783ca1583a1b0802086e0c3ca101e0f23ca0e0807883a101621b1607884a1b840781e078840781e21484a1b838183d020838201e212840780802085216856123ca0e830f23c8f23d0b484a0e89e0c3c8f43d0f43ca121e078)))
                                                _ _ low high
                                              decide +kernel
                                            · intro low high
                                              apply search_boxes x _ leaf valid (branch 544 (branch 542 (branch 546 (branch 533 (branch 537 (readBlock
                                                0x215866173ca143ca0e83078849c582cf284078082123ca0c3ca1083c203c8f285cf2850f283a0c1e2123c878830f21e2198520e716173ca123ca100802085e0e83078848f28e4787560c1e2123ca101e07883a0c1e212840787542084a0c1e0201e21483a1710020848f23ca1783a0c1e078830781e078)
                                                (readBlock
                                                0x21585cf28660e850f2830f2848f253a143ca123c8f2850f23ca1783a143ca1983078848f21e078866143ca123c8783ca14839c53c8f2))
                                                (branch 537 (branch 536 (readBlock
                                                0x21585e147160e7161283dd5841d589cf23ca0f7561082dd5754f28520e71612716100802083a127160b7142084a1083dd5755d508214839c585e1271610080200821783a127160f7144084a1083dd53c8f208020)
                                                (readBlock
                                                0x2158520e71617848f2840203c82085e0e84a273ca0b7144082e273c8401021289cf21e0f2082148384008040))
                                                (readBlock
                                                0x2158661783a14716127160b715d5852123ca273c9c584a0f754f23ca0e851c5754f283a14714f23ca0e851c5754f2)))
                                                (readBlock
                                                0x21685e0c3ca153ca0e1e0f28520e86a153c8783c8f283a0c1e0781e21483a1a85e15848f20e038080f2848f23ca0e84a273c8783c8f2))
                                                (readBlock
                                                0x22385a1a8520e85c4084a19714780821984a173c8f285e100820c1e020082123c87884a0c1da171d82083a17830781e078830780821483a1784872100f2848f21e20e830781e0788521a8660e0821284020080201003c83a1289e1008040100400820e1e078))
                                                (branch 542 (branch 546 (branch 533 (branch 537 (readBlock
                                                0x2148561983820848f284020830f20820e8494d082123c8f286612839c53ca0e080201e2158661283a0c15a1015a0b535d58420c1da0f75478830f27560e832101620b538788402053a0c840783c82083a12830781e0781e21283a10080781e078)
                                                (readBlock 0x2148560e8494d830f23ca123c8f23ca0e84a0b534f2538f2)) (readBlock
                                                0x21a8521984a0e7161008020838200802084a0e83dc5081d50814d)) (readBlock 0x21483a123c8f23c878)) (readBlock
                                                0x21484a0e0802008078))) _ _ low high
                                              decide +kernel
                                          · intro low high
                                            apply search_boxes x _ leaf valid (branch 548 (branch 544 (branch 546 (branch 542 (branch 537 (readBlock
                                              0x21b8642085c38848388502083838082198502085e158384084a0f756100820b755d583c20840207560e1021283c200802085612839c583dd50820e08020082148382084a170e02084020082178383884a10080f208020)
                                              (branch 538 (readBlock
                                              0x217866158383884838850388443883e0d0e0201e20e0e2120e2140e0788383884838850381e21984a15851cd839cd8443853a140d0208560e851cd8443808214844380802008212850340e020)
                                              (readBlock
                                              0x21985e1583a14716127360d0e1d584a147360f754f28520f714f27560e850380e1d584a14735d57160e850380e034)))
                                              (readBlock 0x21b86a19082140803885e0e0e2140e0780d21a85219080388384008034)) (readBlock
                                              0x21f86e1a8383885c38848380e21783838848380e03486a0e850380e21484838080780d038)) (readBlock
                                              0x22387e1a86e19082128502084020082140802086612850208382008214080200821b84a19856145360e7354e7354d8520e080200814d082128520e080380e020))
                                              (readBlock
                                              0x22387e2186a198520e71617855c584020756127142085617839c583dd584a10755d57560e849c5081d583a12714407561483a171002084a10080f20820e84a2782dd510040101d58661585e0e851c5849c575614849c5755d5715c57361484a0e71420081d58520e100201020e850380e0f2))
                                              _ _ low high
                                            decide +kernel
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 543 (branch 544 (branch 548 (branch 542 (branch 546 (branch 533
                                            (readBlock
                                            0x217854f286c7483874850f2848741e215850f286e19848f483a0b53a0c3ca0f5394e82cf2830f253a123d20e82cf23c8f28660e8494d82d4e3ca123c8f23ca14848f283a1b1d0f2830f20821b8487483a0c3c8203c8f2)
                                            (branch 534 (readBlock
                                            0x21b856198487483874850748347482e111d0f21e2121d20e1d2141d0788487483874850741e21583a19851cd849cd83474756140d0f286612851cd834743ca14834743c8f23ca0e850341d0f2)
                                            (readBlock
                                            0x21586e1984a145360e736111d14e83a147360b538208520b5342053a12850741d14e83a147354e53612850741d034)))
                                            (readBlock 0x21785a153ca143c87486e121d2141d0780d216852153c874848f43c834)) (readBlock
                                            0x22385e168487486c74838741d21b84874838741d03485a12850741d214838743c8200d074)) (readBlock
                                            0x21f88e1685e153ca0e850f2830f23ca143c8f28560e850f2848f23ca143c8f23ca1783a158661471612735d5735c5852123c8f23c94d3ca0e852123c8741d0f2))
                                            (readBlock
                                            0x21f88e2585a15852125361b8654d830f253a0e534f28661b8494d82d4e83a0c5394e53a128394d3c94e84a0e534f453a1484a1b3d0f283a0c3c8203ca1283a2783d4e3d0f43d14e8561986e128514d8394d53a148394d5394e5354d7361483a12534f23c94e852123d0f23d212850741d020))
                                            (readBlock
                                            0x2218961f88e1b85e0e0d2120d2198560d0d2140d1cd0d03484a140d20e7354e83a14735cd53a1783a140d212735d584a14735cd755cd838340d2120d03483a14715d5756128514d5394e))
                                            _ _ low high
                                          decide +kernel
                                      · refine divideBox _ _ 5 3 ?_ ?_
                                        · refine divideBox _ _ 6 3 ?_ ?_
                                          · intro low high
                                            apply search_boxes x _ leaf valid (branch 546 (branch 543 (branch 542 (branch 544 (branch 533 (branch 537
                                              (branch 536 (readBlock
                                              0x21586e171e2121e2143ca101e20f0820c3ca0b3c82085cf284878850f28420f0820c1e0f2830f23ca1b8487885c78852100820f0820c3c8208407883c201e2121e217850f2830f2840781e2148402008020)
                                              (readBlock 0x21586e171e2121e2143ca0c3ca101e07885cf284878850f23ca1b8487885c788520c3c8781e2121e2143c878))
                                              (readBlock
                                              0x21586e173ca19848f4850f2830f282cf2082123d2143c8f285cf2866123ca143c8f23ca1b85e123d219850f2830f2844781e2143c878866123d214830f2080203d217848f2850f23c8f2))
                                              (branch 537 (branch 536 (branch 538 (readBlock
                                              0x2158487885e0f08210082111e2148882089cf23ca0b888783c878840208520f082113d02083c20082121e217852100820f082111e0208402083c201e2148402008020)
                                              (readBlock
                                              0x21584a17850f28407883e0b756273c87889cf21e2148402083c203ca101e1d585e148402083c2089cf23ca1083c2082e273c9d50820f82e0d3c820080f2852100802008212852100820f080f2840781e2148402008020))
                                              (readBlock
                                              0x21b8487885617852111e2101e2221e0f284478840783ca14842111e0203c878852101e0781e21584a17850f2840783c8f285210888203c8f23c878))
                                              (readBlock
                                              0x21b8661585e123d21182cf4850f483e0d1e0201e21488a273ca0f82cf21e07889cf23ca0f82e0d3c8f21e0f284a143d2113d14e852113d0200821285c781d214846221e0200807885617848f4852113d0f21e0f41d2198561784a143ca0f82e22834783c8f23c8f2852273c8f23c8f23c8f2)))
                                              (branch 537 (branch 536 (branch 538 (readBlock
                                              0x21285616850f48407883c208454d830f41e214840208454d3d2100821183c2053820852163d2100802085a101e20f080780821585a1484020830f283c2082cf2082100820f0821182d4e080f2852100820f080208402008216852100820f080208402008020)
                                              (readBlock 0x21685614848f284020830f2082128407883e0c3c8203ca1083c201e0f284a143c87808212852100802008020))
                                              (readBlock
                                              0x21b84a14858f43d216856101e2111e0f21e07885a158520c3ca10844783c8f28420c1e0783c87808214848f23c878))
                                              (readBlock
                                              0x21986e1585a14848f4830f282cf20821283e115360b534f2844f43ca0f82e0c4414e4411084a143d14e08212850f43d020852123c8f23ca14848f43c8f4)))
                                              (branch 544 (readBlock
                                              0x21a86e121e21985a171e2101e21483c200802085e148402083c201e210080200821685c781e0788661285878852100802008216852100820f08078840781e020848781e21b84a171e2141d0f48661785a1488878830781e2111e0781e0201e2121e078)
                                              (readBlock 0x21a8661b84a14840203d2101e02084020080201e0f4))) (branch 542 (branch 544 (branch 537 (branch
                                              536 (branch 538 (readBlock
                                              0x212856111e2100821783c20852220e2270807889e22080781e21483c200802084478852100820f08078840200821585e0f0821008211852220e22708078888781e214888207c4208402083c20082178402083c201e020)
                                              (readBlock
                                              0x21584a1083c208502089dd57561483c2088a27081d53ca0f82dd5754f285e0f84020850207561085020755f108212852100802008020))
                                              (readBlock
                                              0x21b84a111e21484215888381e078888381e2101e07885617846101e214888381e07885210888207c4f21e0201e21285210888203c8f23c9f1))
                                              (readBlock
                                              0x21b866128561185c788507453a17852220d20f89c201d0f283e0b889cd1e0781e14d844781d2178561183e0d888381e20b88a147342008020852220e0781e20f8522289c20755f1080f20802084a111e0741e2128522283e27081d53c8f23c9f1))
                                              (readBlock 0x21a8661b84a14840208454d082100802084020080201e14d)) (readBlock
                                              0x21b86a1984a148402084478082111e0208521008020080781d020))) (readBlock
                                              0x2208861f85a17848f2854f286e1a1e0781e21286cf41e21586e143ca0c3c8783c87886e1285c781e2178561a852111e2221e0f2844781e0781e07884a143c8f23ca1285a171e0781e07886a168521286cf43ca0c3c87884a101e0f41e0783d21b84a1a84478852220e0781e07484614888381e0781e0f2))
                                              _ _ low high
                                            decide +kernel
                                          · intro low high
                                            apply search_boxes x _ leaf valid (branch 546 (branch 543 (branch 542 (branch 544 (branch 533 (readBlock
                                              0x21a8561985cf2850f2848f2830f2082173ca123c8f286617848f2850f2830f208212850f21e020848f23ca1585cf2850f23ca123c8f2)
                                              (readBlock
                                              0x21a8661585e14841f183df1848f23ca128420f756273c9d583e0b754f23ca1083dd53c8f28521083c20080207561484a1083c2008020081d584a143c8f23ca12850f23c8f2))
                                              (readBlock 0x21a85a1985215848f28420f080f23c82084a1083078754f23c8f2080f2)) (readBlock
                                              0x21686a1285219830f23c878830781e2148420f080781e0783c820)) (readBlock
                                              0x21a8661585e0f841d5851f175610851f1754f2080203c8f2)) (readBlock 0x21685e153c8f23c8f2)) _ _ low high
                                            decide +kernel
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 543 (branch 544 (readBlock
                                            0x22587e2385a1585cf286e143ca19848f4830f2538f4848f23ca1786e123d219850f2830f21e0f2848f23ca123d0f286e1585e123d2198460b3d2143d0788520b3c8f23c8f284a143d14e53a121d07484a143c8f23ca1685e153c8743d07484a1b85c743d0f28520c3c8741e21685e153c8f23c8f2)
                                            (readBlock 0x2168561486e123d20c3c9103ca12844f43c9103d14d)) (readBlock
                                            0x21b84a1784474852220d0f21d14d8460d888743c94e3c8f2)) _ _ low high
                                          decide +kernel
                                    · intro low high
                                      apply search_boxes x _ leaf valid (readBlock
                                        0x2188922088e1f8961a85a198561b0821408212840205385886c200821485612534201621284058160588661b08020082168561986e14536125354e5354d5354d852128394d08020160208521253458160208514d53a1a8661b84a148590d082100814e8521008110080204350d)
                                        _ _ low high
                                      decide +kernel
                                  · intro low high
                                    apply search_boxes x _ leaf valid (readBlock
                                      0x218892258862086a1b1e2161e04086e171e0741d02008214838401e0781d21a86e121e0781e074) _ _ low high
                                    decide +kernel
                                · intro low high
                                  apply search_boxes x _ leaf valid (readBlock
                                    0x218892238962187e1a8661b082140820e101d586e170e0380e21b85e1983838848380e034735c508020851c575438838340d21a8661b84a110e20f0802083c20081d50e034)
                                    _ _ low high
                                  decide +kernel
                              · refine divideBox _ _ 1 5 ?_ ?_
                                · refine divideBox _ _ 0 5 ?_ ?_
                                  · refine divideBox _ _ 2 5 ?_ ?_
                                    · refine divideBox _ _ 3 2 ?_ ?_
                                      · refine divideBox _ _ 5 3 ?_ ?_
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 543 (branch 546 (branch 548 (branch 544 (branch 542 (branch 537
                                            (branch 533 (branch 532 (readBlock
                                            0x21985e1b0820e1e2140820c1e20b3ca100820f0807886c2083820850208320b3ca100802084020082178387886c788520c3ca0b3ca10080f28307882cf21e20e1e21b85020840208307808214830f208078)
                                            (readBlock 0x21985e1b0820e1e214082100820c1e02086c208382085020082178387886c7885210080781e20e1e21408078))
                                            (readBlock
                                            0x21985e1b0821583840850208402083c203ca0e102140802086c208560e08214080200821786e0e102158502084020834781e214080788560e10214840203c8f21021b838208502008020))
                                            (branch 533 (branch 532 (branch 534 (readBlock
                                            0x2198387886e0b3ca0c1e20d1e2148987889c200820f8987808078830f28520b3ca0d1002082cf23ca0e1e21b8520c3ca0b3ca0d1e0788307882cf21e214830f23c8f2)
                                            (readBlock
                                            0x21983a1b850208307882e0f53a270807889c201e214830f282cf20820c1e14e86e14830f282cf289c200820c82cf283e270814e0820b83e1108020080208520c3c8f23ca0e8520c3ca0b3c8208307808214830f23c8f2))
                                            (readBlock
                                            0x217838788661b8520d1e20c1e2261e0208347883078082148320d1e020080788520c1e0781e21983a1b8502083078080208520c898f20802008020))
                                            (readBlock
                                            0x2178561986e0e1020d83c408504082e111e0f21e21489a270820b83c201e02089c200820b83e11080200802083a141020d101d58520d100203ca0e86c780e214836261e0783c8788661b838408520d100201e0400e2158661b83a140820b83e2684420080200802085227080200802008020)))
                                            (readBlock
                                            0x21a86e190820e082178587808020866178384085a1408210080780820e08020838781e21783a1b1e07885a1986e1483478898780820d1e0201e0780820e8502008020))
                                            (branch 542 (branch 537 (readBlock
                                            0x2168661586c208502083820840200821b0820e080208561b8382085020840200820e850201e0f2838200821986c20850200820e08020)
                                            (readBlock
                                            0x2168561986e0e850208320b53a270814e82e0f53820082148311082d100820c82d10080208520c82cf20802053a1483a0c82cf2080203c94e83a14080200820e8502008020))
                                            (readBlock 0x21a86e190802008020))) (branch 542 (branch 544 (branch 533 (branch 532 (branch 534 (readBlock
                                            0x20e8661a850408307882cf2835c58404008214830f2835c51020c1e20d82cf2754f28521a1020c3c8f286a0c1e20b3c8783ca1986a14830f28402082cf283c203ca0c3ca0b3ca0d83dd53c8208520c3ca0b3c8f2830f23ca1a8520c3ca0b3c820830f23c8f2)
                                            (readBlock 0x21a8661483820830f2840200820e8307882e10080200820c82cf20802083a14080783ca0e8520c3c8f23c8f2))
                                            (readBlock
                                            0x21783a14868401021a8660c1e20d1e0201e07886a19852100820c8347808020832101e078080781e2148382008078))
                                            (readBlock
                                            0x21585e1986a14838408402083c203ca0e82e0d7160f71420834400820b83e107c5d5755d583a14101d53ca0e85040100208520e08020082148384008040))
                                            (readBlock 0x21686a1585219838208320b3c8200802083a0c8407853820080203c820)) (readBlock
                                            0x21686a1483a1710020840200820e83078100781e040))) (branch 548 (branch 544 (readBlock
                                            0x21f85a17838788561a86c78830788520b3c8783ca1b8520c3ca0b3c878830781e0f286a1b1e0781e21583a1a1e214830783c8f286a14830f282cf21e20c1e0783ca0e1e07885e0e86c78850381021586e1a852261e21008078834781e0783c878838780820e86a1b1e0781e078)
                                            (readBlock 0x21686a0e85215832101e0200802084020082148320b3c878080783c820)) (readBlock
                                            0x2168561783a14830f21020c1e0f2830f23c8f21e040))) (branch 546 (branch 548 (readBlock
                                            0x22187e1a8661b082178560e1021408210081d5838400820e0802086e17838408561408210080780820e0802083840082178661b838408560d83c40850401e21483c20080200820e85040755d5838380e20e850200802086a1b864200e0400e21a86e190802008020)
                                            (readBlock 0x21a8661485e0e10210081d50820e83440081d5101c5)) (readBlock 0x20e85e1b0e04008214840200e078))) _
                                            _ low high
                                          decide +kernel
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 543 (branch 544 (branch 542 (branch 546 (branch 548 (branch 533
                                            (branch 532 (branch 534 (readBlock
                                            0x20e8660d1e20c3ca1b82cf2852261d2273c87889e263c8781e21482cf23c8f2834788520c3ca0b3c878830781e21986e0b3ca0c3ca0d852261d2273c878898781e214898f244020830f282cf23ca1b830f282cf21e0f2)
                                            (readBlock
                                            0x21983a0c82cf2850f289d4e53a1482cf289a273c94e0820b83d4e5382086e0b830f2850f24420c850f2441103ca0e8520c3c8f23c8f2))
                                            (readBlock
                                            0x21783a0d1e21483219898741e078898740820c1e0788661b8360c1e214898741e0788520c898f2440201e0781e20e8520c898f20802008110))
                                            (readBlock
                                            0x2178560e8660d86c78850387561b852260d20b89cf20e02082e0f899cd080781e1c5834780e21b8660d82e11898741e20f89a14734f23c8f2852261d0201e20b8522689cf253910080201e0f283a0d1e0381e20e8522682e273c94e0802008110))
                                            (readBlock 0x2168561783a14830f2835c53ca0c3c8f2830f23c8f21e1c5)) (readBlock
                                            0x21785a1583a14830f2834783ca0d1e0f28520c3c8f23c8780e0f2)) (readBlock
                                            0x21785a0e83478852261d0781e20d852261d0781e0200e020)) (readBlock
                                            0x2168561986e0b831108511053a0c85110538203c8f208020)) (readBlock
                                            0x21783a1586e0d0e2148983408038714388361189838081d508020)) _ _ low high
                                          decide +kernel
                                      · intro low high
                                        apply search_boxes x _ leaf valid (branch 547 (branch 546 (branch 548 (branch 543 (branch 542 (branch 544
                                          (branch 533 (branch 532 (branch 536 (branch 537 (readBlock
                                          0x21b85e0b3ca0f0820c3ca100821489c20898f208226846221e0f23c82083c20852100820c3ca0b3c82082e0c3ca1008020840200821782cf28520c3ca100820f080f283e100820c3c8f2830f23ca14830f2840200820b830f208020)
                                          (readBlock
                                          0x21786e0b3ca0c3ca1489cf2898f20820f8462689c201e0203c87882cf2830f23ca1b82e0c3ca143c910832143c910080f2))
                                          (readBlock
                                          0x21a85e1b82cf2830f2852263ca22840203c8f289a10888783c8780820c3ca0b3c8f286e14830f282cf20820b830f2080783ca1786e0b3ca0c3c8f23c8f2))
                                          (branch 537 (readBlock
                                          0x21986e1783c20840208522208226830f20802088a0c89878080783ca100820f0802085e148402083c203ca0f840201e0780821786e1488a1008226830781e07889a0c3c87808226832221e0781e0201e020)
                                          (readBlock 0x21985e1b8520c898f288a27440200822688a2783c201e0780802083e0c88a0d89878080203c8201e0f208078)))
                                          (branch 537 (readBlock
                                          0x2198561b85e0f082100821489c20888203ca0b8362289cf21e0f20802083c20840200821783e1008214081f184214081f13c82086e1783c2084020080200821586e17852108882089a277c4783ca2289a2782cf21e0783c8f282e1089a11888783c8f2080781e0203c820)
                                          (readBlock
                                          0x2158661786e0f82e1189a0d8887889cf23ca270802089c200820d88a273c8f23c8208462689c201e0200820b8362289cf21e0f23c8783c8203c820)))
                                          (readBlock
                                          0x21a866168561b8520c442100820b4402083c2084020442148320b3c82008020852100802008210080208520c82cf208020082148311044110))
                                          (readBlock
                                          0x21a8661786e168402083c2085222080201e210080208521008020082100802085222840201e0781e21488a2689e0f080781e02008078))
                                          (readBlock
                                          0x21a866178561b83c208402085222081f10820f840207c5f183c20082100802084214888207c4201e20f89e140802008020))
                                          (readBlock
                                          0x2168561786a19852107c60c3ca0f7c4f282cf2830f27c614830f23c8f2830f23ca148420f080f23c8f28521083c200802008214841f17c5f1))
                                          (readBlock
                                          0x2168561786e0c3ca0b3ca14898f21e078830f23ca14830f23c8f28522688a0c1e0783c8781e21489a22846101e0f23c8f23c878))
                                          (readBlock
                                          0x2168561786e1982cf2830f2852263c9103ca0b3c8f2830f23ca0b830f24411089a148321f3c8781e0784422782e0d88a1189a0f880f2080f23c8f23c8f208078))
                                          _ _ low high
                                        decide +kernel
                                    · intro low high
                                      apply search_boxes x _ leaf valid (readBlock 0x21886a168661b082140802083820080208520c4402053a148311008020) _ _
                                        low high
                                      decide +kernel
                                  · intro low high
                                    apply search_boxes x _ leaf valid (readBlock 0x21886a1b864201e20e1e020838781e21008020) _ _ low high
                                    decide +kernel
                                · intro low high
                                  apply search_boxes x _ leaf valid (readBlock 0x21886a1985e1b08214080400820e0e02083a0d0e0200820f08020) _ _ low high
                                  decide +kernel
                            · intro low high
                              apply search_boxes x _ leaf valid (branch 535 (readBlock
                                0x21c8822487e238861686a15866173ca143ca0e830f27547685cf23ca148660e714f21da0e830761d876856173c8f23ca1a8661585e147160e715d5715c5715c58520e849c53c8f21d8f28520e714761d8f2851c5756168561783a14869c13ca0c1e1d58520c3c9f13c8f2705c1)
                                (readBlock 0x21c85a1a8561985cf23c8f23c8f2754f2)) _ _ low high
                              decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (readBlock
                              0x21c86220886258921685c78868783d21786c780e0383c8f2852123d0781e03885a17848f21e0f41e21885a17838781e0780e0f2) _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (readBlock
                            0x21c8622087e218962385a1585cf2850f2848f453a1786c741d07485e1b856121d20e1d0740d1cd534f23ca145354e1d2120d03485a1586e173c8f43c8741d21885a1585e0e8347482cf23ca0b3c8f2440740d0f2)
                            _ _ low high
                          decide +kernel
                    · refine divideBox _ _ 8 2 ?_ ?_
                      · refine divideBox _ _ 2 6 ?_ ?_
                        · refine divideBox _ _ 0 6 ?_ ?_
                          · refine divideBox _ _ 1 6 ?_ ?_
                            · refine divideBox _ _ 3 2 ?_ ?_
                              · refine divideBox _ _ 6 6 ?_ ?_
                                · refine divideBox _ _ 4 6 ?_ ?_
                                  · refine divideBox _ _ 5 6 ?_ ?_
                                    · refine divideBox _ _ 7 2 ?_ ?_
                                      · refine divideBox _ _ 6 3 ?_ ?_
                                        · refine divideBox _ _ 2 3 ?_ ?_
                                          · refine divideBox _ _ 5 3 ?_ ?_
                                            · intro low high
                                              apply search_boxes x _ leaf valid (branch 543 (branch 546 (branch 542 (branch 538 (readBlock
                                                0x2171e21a1e219856168386084c208487883c208442082e0c1e0f21e21308212839568442083d4e53a0e082110802085a130820e182121e2110802084c2084a0e080200821585a0e1e21384878844208a0201e2121e2111e0f284e0e082125582083a121e0201e2168387884e121e0201e020)
                                                (branch 534 (readBlock
                                                0x2161e2158661a848f684cf28387882cf2834f283e101e020082133ca0e849568347882dd5756123ca0d3c8f286a133ca123da0e1e20d3c8f284cf283a121e0f23ca1986a121e21383878834f28a0200820e1e20d1e02084e123ca0e558f284a0e1e0f21e21a8487884e0e1e0f21e0f2)
                                                (branch 533 (readBlock
                                                0x21a1e2158660e84d56849568307882d5653a1284d5683d4e82d563ca138a0f283d5e3ca0b83d4e3c8f283a13162121e0f284e121d8f23ca1983a13162121e06084e121d8201e056)
                                                (readBlock
                                                0x21a8661584a1355a0e55a101e20f559d583a1355a0b7560f5582084e280820b7582083e0b754200821284c76838780821383858080208561284c76838783da13838583c82015a158660e84d568495653a1284d565382055956))))
                                                (readBlock
                                                0x21b8687885c7884e0e0821908020866168386084878080201e21a8587884a131da171e02085e0e1e2138a0201e0200821685c7884e0e160761e2138487608078))
                                                (readBlock
                                                0x21f85e161e21b1e213848f2854f21e21586a123da0e1e0f23c87885a1a1e20e84c5886c783ca1b8487884e283c8783c8f286a1b1e213848761607884e0e160f2082178587886c781da1b8687816056))
                                                (branch 546 (branch 542 (branch 538 (branch 534 (readBlock
                                                0x2198561a082130821284420839d683c20834783ca0e082110820d82cf2080208682084c2084a110820e08078844200821584e1275a1a0820e0820d3c82086a1284478838208d078756110820e0820d1e02084a111e20e83478754f283a11080781e21384a1a3d8f2838200821a84a111e0788447808078)
                                                (readBlock
                                                0x219868208561284c20844208382053a130820e0802084c200821a84a130821584420838201e020856130820e0802008213849d608020))
                                                (branch 534 (branch 532 (readBlock
                                                0x21986a1375a1275a0e82dd5835d58a0200820b7560d83dd57542084e1275a0e75a0d3c8f284a0e75a0f758f283a0d82dd5755d53ca13849d686a0e75a0d3c8f23ca1a84a0e75a0b758f683a0d82dd5080203c8f2)
                                                (readBlock
                                                0x21984e1275a1a83820834f20802086a1283a280820f758f683e28080f63da0e8a020080203ca13848f6080f6))
                                                (readBlock
                                                0x2198561a84a1375a0e75a0f759d584e0e08228081d683a0b754200821284dd67542084a13758200821284dd675420)))
                                                (readBlock
                                                0x21b86a1108219082121e02084e1285e19080780802084a111e0781e21384a1786a19838201d8763c820838200821283a280807808020))
                                                (readBlock
                                                0x21f86e1784e12868f683a15758783ca1583a1a0802086a0d3ca111e0f23ca0e0807883a110e21a0e07884a1a844781e078844781e21384a1a838183d820838201e212844780802084e17856123ca0e834f23c8f23d8d684a0e8a20d3c8f63d8f63ca121e078)))
                                                _ _ low high
                                              decide +kernel
                                            · intro low high
                                              apply search_boxes x _ leaf valid (branch 543 (branch 542 (branch 546 (branch 534 (branch 538 (readBlock
                                                0x215866163ca133ca0e834788495e82cf284478082123ca0d3ca1183c203c8f2858f284cf283a0d1e2123c878834f21e21984e0e57a163ca123ca110802085a0e83478848f28e07853a0d1e2123ca111e07883a0d1e212844785382084a0d1e0201e21383a1618020848f23ca1683a0d1e078834781e078)
                                                (readBlock
                                                0x215858f28660e84cf2834f2848f2756133ca123c8f284cf23ca1683a133ca1983478848f21e078866133ca123c8783ca138395e3c8f2))
                                                (branch 538 (branch 536 (readBlock
                                                0x21585a1357a0e57a1283d4e8454e8a0f23ca0f53a1182d4e538f284e0e57a1257a110802083a1257a0b5782084a1183d4e5394e082138395e85a1257a11080200821683a1257a0f5786084a1183d4e3c8f208020)
                                                (readBlock
                                                0x21584e0e57a16848f2844203c82085a0e84a283ca0b5786082e283c860182128a0f21e0f2082138386008060))
                                                (readBlock
                                                0x2158661683a1357a1257a0b5794e84e123ca283c95e84a0f538f23ca0e84d5e538f283a13578f23ca0e84d5e538f2)))
                                                (readBlock
                                                0x21785a0d3ca153ca0e1e0f284e0e86e153c8783c8f283a0d1e0781e21383a1b85a15848f216058080f2848f23ca0e84a283c8783c8f2))
                                                (readBlock
                                                0x22385e1b84e0e8586084a19578780821984a163c8f285a110820d1e020082123c87884a0d1d2161d02083a16834781e078834780821383a1684872180f2848f21e20e834781e07884e1b8660e0821284420080201805e83a128a21108060180600820e1e078))
                                                (branch 542 (branch 546 (branch 538 (branch 534 (readBlock
                                                0x2138561983820848f2834f2844200820e849d6082123c8f2866128395e3ca0e080201e2158660e84a110d20d0d20b7594e836110e20b7547884420756128460d1d20f53878834f253a0d844783c82083a12834781e0781e21283a11080781e078)
                                                (readBlock 0x213866128395e844200820e080200821283a0f5782053820)) (readBlock
                                                0x21784e1583a1275a0d3c8f2848f23c8f283a1282dd63c9d53c95e)) (readBlock 0x21383a123c8f23c878)) (readBlock
                                                0x21384a0e0802008078))) _ _ low high
                                              decide +kernel
                                          · intro low high
                                            apply search_boxes x _ leaf valid (branch 547 (branch 543 (branch 546 (branch 542 (branch 538 (readBlock
                                              0x21a86420858588485884c20838580821984c2085a158386084a0f53a110820b5394e83c208442053a0e1821283c2008020856128395683d4e0820e08020082138382084a161602084420082168385884a11080f208020)
                                              (branch 537 (readBlock
                                              0x21686615838588485884c588405883e0c160201e20e162121621316078838588485884c581e21984a1584d56839568405875613158208560e84d56840580821384058080200821284c5616020)
                                              (readBlock
                                              0x21985a1583a1355a1255a0c1614e84a1355a0f538f284e0f578f253a0e84c581614e84a135594e57a0e84c5816056)))
                                              (readBlock 0x21a86e19082130805885a0e162131607815a1b84e19080588386008056)) (readBlock
                                              0x21f86a1b8385885858848581621683858848581605686e0e84c5816213848580807815858)) (readBlock
                                              0x22387e1b86a190821284c208442008213080208661284c208382008213080200821a84a198561355a0e559d55595684e0e08020081560821284e0e0805816020))
                                              (readBlock
                                              0x22387e2086e1984e0e57a168555e8442053a1257820856168395e83d4e84a115394e53a0e8495e0814e83a125786053a1383a161802084a11080f20820e84a2882d4e180601814e8661585a0e84d5e8495e53a138495e5394e5795e55a1384a0e578200814e84e0e180201820e84c58160f2))
                                              _ _ low high
                                            decide +kernel
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 544 (branch 543 (branch 547 (branch 542 (branch 546 (branch 534
                                            (readBlock
                                            0x216854f2868768387684cf2848761e21584cf286a19848f683a0b7560d3ca0f755d582cf2834f2756123da0e82cf23c8f28660e8495682dd53ca123c8f23ca13848f283a1a1d8f2834f20821a8487683a0d3c8203c8f2)
                                            (branch 533 (readBlock
                                            0x21a85619848768387684c768307682e101d8f21e2121da0e1da131d878848768387684c761e21583a1984d56849568307653a13158f28661284d56830763ca13830763c8f23ca0e84c561d8f2)
                                            (readBlock
                                            0x21586a1984a1355a0e55a101d9d583a1355a0b7542084e0b758207561284c761d9d583a13559d575a1284c761d856)))
                                            (readBlock 0x21685e153ca133c87686a121da131d87815a1784e153c876848f63c856)) (readBlock
                                            0x22385a178487686876838761da1a84876838761d85685e1284c761da13838763c82015876)) (readBlock
                                            0x21f88e1785a153ca0e84cf2834f23ca133c8f28560e84cf2848f23ca133c8f23ca1683a158661355a125594e5595684e123c8f23c9563ca0e84e123c8761d8f2))
                                            (readBlock
                                            0x21f88e2485e1584e1275a1a865d6834f27560e758f28661a849d682dd583a0d755d575612839d63c9d584a0e758f67561384a1a3d8f283a0d3c8203ca1283a2883dd53d8f63d9d58561986a1284dd6839d675613839d6755d5759d655a1383a12758f23c9d584e123d8f23da1284c761d820))
                                            (readBlock
                                            0x2208922387e1a85a0e15a1215a158661015a13159561585684a1315a0e559d583a13559567561683a1315a125594e84a1355956539568485615a0e1585683a135594e53a1284d56755d5))
                                            _ _ low high
                                          decide +kernel
                                      · refine divideBox _ _ 2 3 ?_ ?_
                                        · refine divideBox _ _ 1 3 ?_ ?_
                                          · intro low high
                                            apply search_boxes x _ leaf valid (branch 542 (branch 548 (branch 546 (branch 547 (branch 538 (branch 534
                                              (branch 532 (readBlock
                                              0x21985a1a0820e1e2130820d1e20b3ca110820f08078868208382084c208360b3ca11080208442008216838788687884e0d3ca0b3ca11080f28347882cf21e20e1e21a84c20844208347808213834f208078)
                                              (readBlock 0x21985a1a0820e1e213082110820d1e020868208382084c2008216838788687884e11080781e20e1e21308078))
                                              (readBlock
                                              0x21985a1a082158386084c208442083c203ca0e1821308020868208560e08213080200821686a0e1821584c2084420830781e213080788560e18213844203c8f21821a8382084c2008020))
                                              (branch 534 (branch 532 (branch 533 (readBlock
                                              0x2198387886a0b3ca0d1e20c1e213898788a0200820f8987808078834f284e0b3ca0c1802082cf23ca0e1e21a84e0d3ca0b3ca0c1e0788347882cf21e213834f23c8f2)
                                              (readBlock
                                              0x21983a1a84c208347882e0f75628080788a0201e213834f282cf20820d1e1d586a13834f282cf28a0200820d82cf283e28081d50820b83e10080200802084e0d3c8f23ca0e84e0d3ca0b3c8208347808213834f23c8f2))
                                              (readBlock
                                              0x216838788661a84e0c1e20d1e2261e0208307883478082138360c1e0200807884e0d1e0781e21983a1a84c20834780802084e0d898f20802008020))
                                              (readBlock
                                              0x2168561986a0e1820c83c6084c6082e101e0f21e21389a280820b83c201e0208a0200820b83e10080200802083a131820c1814e84e0c180203ca0e8687816213832261e0783c8788661a8386084e0c180201e060162158661a83a130820b83e2684020080200802084e28080200802008020)))
                                              (branch 534 (branch 532 (branch 533 (readBlock
                                              0x20e8661b84c608347882cf28315e8446008213834f28315e1820d1e20c82cf2538f284e1b1820d3c8f286e0d1e20b3c8783ca1986e13834f28442082cf283c203ca0d3ca0b3ca0c83d4e3c82084e0d3ca0b3c8f2834f23ca1b84e0d3ca0b3c820834f23c8f2)
                                              (readBlock 0x21b8661383820834f2844200820e8347882e11080200820d82cf20802083a13080783ca0e84e0d3c8f23c8f2))
                                              (readBlock
                                              0x21683a1386c601821b8660d1e20c1e0201e07886e1984e110820d8307808020836111e078080781e2138382008078))
                                              (readBlock
                                              0x21585a1986e13838608442083c203ca0e82e0c57a0f57820830600820b83e114414e4411083a131814e3ca0e84c601802084e0e08020082138386008060)))
                                              (branch 547 (readBlock
                                              0x21785a0e1e21586e1a1e20d1e21382cf21e0f286a13834f282cf21e20d1e0783ca1b868781e0788560e86c7884e0d1e0f23ca1b84e0d3ca0b3c878834781e0f2838781e21683a1a1e213160608561a86e1389878844201e20c1e0781e0f21e20e1e020)
                                              (readBlock 0x2178561683a13834f21820d1e0f2834f23c8f21e060))) (branch 546 (branch 547 (branch 534 (branch
                                              532 (branch 533 (readBlock
                                              0x20e8660c1e20d3ca1a82cf284e261da283c8788a2263c8781e21382cf23c8f28307884e0d3ca0b3c878834781e21986a0b3ca0d3ca0c84e261da283c878898781e213898f27c420834f282cf23ca1a834f282cf21e0f2)
                                              (readBlock
                                              0x21983a0d82cf284cf28a1d57561382cf289a283c9d50820b83dd57542086a0b834f284cf27560d84cf2755f13ca0e84e0d3c8f23c8f2))
                                              (readBlock
                                              0x21683a0c1e21383619898761e078898760820d1e0788661a8320d1e213898761e07884e0d898f27c4201e0781e20e84e0d898f208020081f1))
                                              (readBlock
                                              0x2168560e8660c8687884c5853a1a84e2615a0b8a0f21602082e0f89956080781e15e830781621a8660c82e10898761e20f89a13558f23c8f284e261d8201e20b84e268a0f2755f1080201e0f283a0c1e0581e20e84e2682e283c9d508020081f1))
                                              (readBlock 0x2178561683a13834f28315e3ca0d3c8f2834f23c8f21e15e)) (readBlock
                                              0x21685e1583a13834f2830783ca0c1e0f284e0d3c8f23c878160f2))) (readBlock
                                              0x2258922386e1a838208642085a171e0200820e858600821985a1308211080780807885a0e868781e21a8661784e0c1e2261e02083078080201e07883a13080200820e86e1a1e0781e07885e1b84e0e85860082110802083a0d1e0601e0781821683a178307884e261d8781e05883213898761e07808020))
                                              _ _ low high
                                            decide +kernel
                                          · intro low high
                                            apply search_boxes x _ leaf valid (branch 542 (branch 548 (branch 546 (branch 547 (branch 538 (readBlock
                                              0x217866158682084c2083820844200821a0820e080208561a8382084c20844200820e84c201e0f283820082198682084c200820e08020)
                                              (readBlock
                                              0x2178561986a13835f182df1838200820e8360b75628081d582e0f754200820d82dd50802084e0d82cf2080207561383a0d82cf2080203c9d583a13080200820e84c2008020))
                                              (readBlock 0x21786e1584e19838208360b3c8200802083a0d8447875420080203c820)) (readBlock
                                              0x21b85e0e84e15844200802084420082138360b3c87808078080f2)) (readBlock
                                              0x2178561986a0b835d584df17560d84df1754203c8f208020)) (readBlock 0x21b86a190802008020)) _ _ low high
                                            decide +kernel
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 548 (branch 547 (readBlock
                                            0x22088e1f86e198682085a1308215838608442053860838200821a85a0e1821584c20844201e020838200820e1802085a1986a0e182158320f182131807884e0f080200802083a131814e53a0e1605883a13080200821b86a19080581805883a16868581802084e11080581e21b86a190802008020)
                                            (readBlock 0x21b8661385a0e18211081100820e83060081101815e)) (readBlock
                                            0x21683a1a8305884e26158201615e83210898580814e08020)) _ _ low high
                                          decide +kernel
                                    · intro low high
                                      apply search_boxes x _ leaf valid (readBlock
                                        0x21c8862587e238821786e15866163ca133ca0e834f253874858f23ca138660e578f21d20e834741d074856163c8f23ca1b8661585a1357a0e5794e5795e5795e84e0e8495e3c8f21d0f284e0e578741d0f284d5e53a178561683a1386d603ca0d1e14e84e0d3c9103c8f258160)
                                        _ _ low high
                                      decide +kernel
                                  · intro low high
                                    apply search_boxes x _ leaf valid (readBlock
                                      0x21c886208922585e161e21b1e0f685a1a1e058160f23ca13848f61e0781621785a0e1e0781e058) _ _ low high
                                    decide +kernel
                                · intro low high
                                  apply search_boxes x _ leaf valid (readBlock
                                    0x21c8861f8822488e17856163ca133ca123d9d585a1a1d8761da1686a1584876838761d856559563c8f284dd6754768485615a178561683a0c1da0b3c8f282cf23c9d51d856)
                                    _ _ low high
                                  decide +kernel
                              · refine divideBox _ _ 6 5 ?_ ?_
                                · refine divideBox _ _ 4 5 ?_ ?_
                                  · refine divideBox _ _ 5 5 ?_ ?_
                                    · refine divideBox _ _ 7 2 ?_ ?_
                                      · refine divideBox _ _ 2 3 ?_ ?_
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 548 (branch 542 (branch 543 (branch 547 (branch 546 (branch 534
                                            (branch 538 (branch 536 (readBlock
                                            0x21586a161e2121e2133ca111e20f0820d3ca0b3c820858f28487884cf28460f0820d1e0f2834f23ca1a848788587884e110820f0820d3c8208447883c201e2121e21684cf2834f2844781e2138442008020)
                                            (readBlock 0x21586a161e2121e2133ca0d3ca111e078858f28487884cf23ca1a848788587884e0d3c8781e2121e2133c878))
                                            (readBlock
                                            0x21586a163ca19848f684cf2834f282cf2082123da133c8f2858f2866123ca133c8f23ca1a85a123da1984cf2834f2840781e2133c878866123da13834f2080203da16848f284cf23c8f2))
                                            (branch 538 (branch 536 (branch 537 (readBlock
                                            0x2158487885a0f08211082101e213888208a0f23ca0b888783c8788442084e0f082103d82083c20082121e21684e110820f082101e0208442083c201e2138442008020)
                                            (readBlock
                                            0x21584a1684cf28447883e0b53a283c8788a0f21e2138442083c203ca111e14e85a138442083c208a0f23ca1183c2082e283c94e0820f82e0c3c820080f284e11080200821284e110820f080f2844781e2138442008020))
                                            (readBlock
                                            0x21a848788561684e101e2111e2221e0f284078844783ca13846101e0203c87884e111e0781e21584a1684cf2844783c8f284e11888203c8f23c878))
                                            (readBlock
                                            0x21a8661585a123da1082cf684cf683e0c1e0201e21388a283ca0f82cf21e0788a0f23ca0f82e0c3c8f21e0f284a133da103d9d584e103d82008212858781da13842221e0200807885616848f684e103d8f21e0f61da198561684a133ca0f82e22830783c8f23c8f284e283c8f23c8f23c8f2)))
                                            (readBlock
                                            0x21785a153ca123ca1a86c781e0788561a848f686e133ca0d3c8783ca121e0f2848781e21a84a161e07886e1585a1384078888783ca101e0781e0781e21284cf23c8f2))
                                            (branch 546 (branch 534 (readBlock
                                            0x21b85619858f284cf2848f2834f2082163ca123c8f286616848f284cf2834f20821284cf21e020848f23ca15858f284cf23ca123c8f2)
                                            (readBlock
                                            0x21b8661585a1284cf28460f53a283c94e83e0b538f23ca138451083d103ca1183d103c8f284e1183c200802053a1384a1183c20080200814e84a133c8f23ca1284cf23c8f2))
                                            (readBlock 0x21785a153c8f23c8f2))) (branch 546 (branch 547 (branch 538 (branch 536 (branch 537 (readBlock
                                            0x2128561784cf68447883c20841d6834f61e21384420841d63da110821083c207542084e173da110802085e111e20f080780821585e1384420834f283c2082cf2082110820f0821082dd5080f284e110820f08020844200821784e110820f080208442008020)
                                            (readBlock 0x21785613848f284420834f2082128447883e0d3c8203ca1183c201e0f284a133c8780821284e110802008020))
                                            (readBlock
                                            0x21a84a1385cf63da17856111e2101e0f21e07885e1584e0d3ca11840783c8f28460d1e0783c87808213848f23c878))
                                            (readBlock
                                            0x21986a1585e13848f6834f282cf20821283e1075a0b758f2840f63ca0f82e0d7c5d5755d584a133d9d50821284cf63d82084e123c8f23ca13848f63c8f6))
                                            (readBlock 0x21b85e1984e15848f28460f080f23c82084a1183478538f23c8f2080f2)) (readBlock
                                            0x21b85e1384a1a3d8f2834f21e212844783d8781e0f6))) (branch 543 (branch 547 (readBlock
                                            0x22386e1a8487886617858788447884e0f080200821684e110820f08078844200802085e161e0781e21984a171e213844200802085e138442083c201e2111e078082121e07886a128587884c763da1985a1784e221e20d1e078840781e07808078848781e21285e161e0781e078)
                                            (readBlock 0x21b85e1284e198460d1e0f23c878834781e2138460f080781e078080f2)) (readBlock
                                            0x21b8661a84a13844203da111e02084420080201e0f6))) (branch 542 (branch 543 (readBlock
                                            0x22488e17856163ca1a866123da133ca0d3c9d5848f63ca123c8f285a1a848f6866133ca0d3c8783ca123c8f2848f63ca1a85616848f68661082cf684cf61e21382cf23c8f23ca1284cf6755d5848761da1284cf23c8f285e16854f21d8f61da1785a153c8f23c8f2)
                                            (readBlock 0x2178561386a123da0d3c9d53ca12840f63c9d53d9d6)) (readBlock 0x21286a161d8f63ca13834f21d878))) _
                                            _ low high
                                          decide +kernel
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 548 (branch 547 (branch 546 (branch 542 (branch 543 (branch 538
                                            (branch 536 (branch 537 (readBlock
                                            0x212856101e2110821683c2084e2216228080788a222080781e21383c20080208407884e110820f08078844200821585a0f082110821084e221622808078888781e21388820440208442083c20082168442083c201e020)
                                            (readBlock
                                            0x21584a1183c2084c208a14e53a1383c2088a280814e3ca0f82d4e538f285a0f8442084c204421184c20441100821284e110802008020))
                                            (readBlock
                                            0x21a84a101e21384615888581e078888581e2111e07885616842111e213888581e07884e1188820440f21e0201e21284e11888203c8f23c910))
                                            (readBlock
                                            0x21a86612856108587884c767561684e2215a0f8a0201d8f283e0b889561e0781e1d6840781da168561083e0c888581e20b88a13558200802084e22160781e20f84e228a02053910080f20802084a101e0761e21284e2283e280814e3c8f23c910))
                                            (readBlock 0x21b8661a84a1384420841d6082110802084420080201e1d6)) (readBlock
                                            0x21a86e1984a138442084078082101e02084e1108020080781d820)) (readBlock
                                            0x21a86e128407884e22160781e21084e22160781e0781d8f2)) (readBlock
                                            0x21b8661585a0f8451084d1053a1184d10538f2080203c8f2)) (readBlock
                                            0x21a84a1985a101da13888563c876758768420c888763c9d53c8f2)) _ _ low high
                                          decide +kernel
                                      · intro low high
                                        apply search_boxes x _ leaf valid (branch 544 (branch 542 (branch 543 (branch 548 (branch 546 (branch 547
                                          (branch 534 (branch 532 (branch 536 (branch 538 (readBlock
                                          0x21686a0b3ca0f0820d3ca11082138a020888203ca26842221e0f23c82082cf284e0d3ca110820f080f283e110820d3c8f2834f23ca1a83c2084e110820d3ca0b3c82082e0d3ca11080208442008213834f2844200820f844203c8f2)
                                          (readBlock
                                          0x21686a0b3ca0d3ca138a0f2898f20820f842268a0201e0203c87882cf2834f23ca1a82e0d3ca133c9f1836133c9f1080f2))
                                          (readBlock
                                          0x21b85a1a82cf2834f284e263ca22844203c8f289a11888783c8780820d3ca0b3c8f286a13834f282cf20820b834f2080783ca1686a0b3ca0d3c8f23c8f2))
                                          (branch 538 (readBlock
                                          0x21986a1683c208442084e2208226834f20802088a0d89878080783ca110820f0802085a138442083c203ca0f844201e0780821686a1389a0d3ca22844201e07888a110807808226836221e0781e0201e020)
                                          (readBlock 0x21985a1a84e0d898f288a287c4200822688a2883c201e0780802083e0d88a0c89878080203c8201e0f208078)))
                                          (branch 538 (readBlock
                                          0x2198561a85a0f08211082138a020888203ca0b832228a0f21e0f20802083c20844200821683e11082130811084613081103c82086a1683c2084420080200821586a1684e118882089a28440783ca2289a2882cf21e0783c8f282e1189a10888783c8f2080781e0203c820)
                                          (readBlock
                                          0x2158661a85a0b83e0c88a10898788a020082283c8f28a0f23ca1089a280802008020832228a0f21e0f23ca0f842268a0201e02008078080f23c820)))
                                          (readBlock
                                          0x2178561b8661684e114420d3ca0f440f282cf2834f2442138460f080f23c8f284e0d3c8f23ca0d3c8f284e1183c2008020082138451044110))
                                          (readBlock
                                          0x2178561a85a1b834f282cf284e263c8781e20d3c8f284e0d3c8f23ca0d3c8f284e26834f21e0781e21389a228a20b3c8781e0f23c878))
                                          (readBlock
                                          0x2178561a8661682cf2834f284e263c9f13ca0b834f27c5f182cf23ca0d3c8f283613898f27c4781e20b8a2133c8f21e020))
                                          (readBlock
                                          0x21b8661a85e1584e0d7c6110820b7c42083c20844207c613844200802084420082138360b3c8200802084e0d82cf20802008213835f17c5f1))
                                          (readBlock
                                          0x21b8661a85a110820f0821388820080788442008213844200802084e2289a111e078080781e21388a268320d1e0200802008078))
                                          (readBlock
                                          0x21b8661a85a1583c208442084e22081100820f08020844200820f844204411088a1384623080781e0204422883e1089a0c88a0b8942008020080200802008020))
                                          _ _ low high
                                        decide +kernel
                                    · intro low high
                                      apply search_boxes x _ leaf valid (readBlock 0x21c85e1b856163ca133c8f2848f23c8f284e11440f253a13845103c8f2) _ _
                                        low high
                                      decide +kernel
                                  · intro low high
                                    apply search_boxes x _ leaf valid (readBlock 0x21c85e16854f21e2121e0f2848781e20d3c8f2) _ _ low high
                                    decide +kernel
                                · intro low high
                                  apply search_boxes x _ leaf valid (readBlock 0x21c85e1586a163ca133c8f63ca121d8f284a101d8f23ca0b3c8f2) _ _ low high
                                  decide +kernel
                            · intro low high
                              apply search_boxes x _ leaf valid (branch 539 (readBlock
                                0x2188962188e1f8921b85e198561a08213082128442075438868200821385612758200e212844380e0388661a08020082178561986a1375a12759d5759d6759d684e12839d6080200e02084e12758380e02084dd67561b8661a84a1385df608211081d584e11081f1080207d9f6)
                                (readBlock 0x21886e178661586820080200802075420)) _ _ low high
                              decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (readBlock
                              0x21887225892208861b8687885c781821a858781d8760802084e0e180781e07686e1a83820080601e21c86e1a848781e0781d820) _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (readBlock
                            0x2188722588e248821f86e198682084c208386053a1a858581605886a168660e16212160581595655820082135794e1620e1585686e1985a1a08060080581621c86e1986a128405883c200820f080204405815820)
                            _ _ low high
                          decide +kernel
                      · refine divideBox _ _ 1 5 ?_ ?_
                        · refine divideBox _ _ 2 5 ?_ ?_
                          · refine divideBox _ _ 0 5 ?_ ?_
                            · refine divideBox _ _ 5 5 ?_ ?_
                              · refine divideBox _ _ 4 5 ?_ ?_
                                · refine divideBox _ _ 6 5 ?_ ?_
                                  · refine divideBox _ _ 3 2 ?_ ?_
                                    · refine divideBox _ _ 7 2 ?_ ?_
                                      · intro low high
                                        apply search_boxes x _ leaf valid (branch 548 (branch 547 (branch 543 (branch 544 (branch 546 (branch 542
                                          (branch 538 (readBlock
                                          0x21a1e2171e21985616838788487882e0f53a0c1e07883e111e0781e21283e0b53a111e14e8447853a0e82e0f538200802085a121e20e1e020082168560e1e2121e0781e078)
                                          (branch 534 (readBlock
                                          0x2161e2158661a838788487882e0f7560d1e07883e101e0781e20e82e0f7560d1e1d5834787561283e0b754783c8f286a0e1e2121e0781e21a866121e20e1e0201e078)
                                          (readBlock
                                          0x21a858788661584a0f82dd584078756101e1d583a0b83dd508020080201e2168561983a0b83d4e8307853a0c1e14e84a0f82d4e1e0f23c8781e14e)))
                                          (readBlock 0x21a86c7885878848781e21b85c78848781e078)) (readBlock
                                          0x21f85a171e21a1e20e1e07885e1b1e20e1e0781e21685c781e078)) (branch 546 (branch 542 (branch 537 (branch 538
                                          (readBlock
                                          0x2198561684078848788387883e0b53a1108020844201e2128407883e0b53a110802084478082101e20e844200802085a101e2121e20e1e0208407808216856101e2121e20e1e078840781e2101e020)
                                          (readBlock
                                          0x2168661584a101e20f82d4e83a0c1e14e1e20e82e0c1e14e1e0788407883a0c1e14e53a101e078840781e2128407853820))
                                          (readBlock
                                          0x2198561b85a1283e0b53a0e53a115394e83a0b53a278a14e1807882e115394e1e20f82d4e83a0c5382053a0e82e0c538201814e84a0f82d4e0814e0820e84a0f82d4e5394e5394e84a0f83a2718078080601820e84a278a20b538781e07818078))
                                          (readBlock 0x21a86e1985a101e2121e060080781e060)) (readBlock 0x21a85a1b84078838781e0781e078))) (branch 544
                                          (branch 546 (branch 542 (branch 538 (branch 537 (readBlock
                                          0x2198561784478848788387883e0b7561008020840201e2128447883e0b756100802084078082111e20e840200802085e111e2121e20e1e0208447808217856111e2121e20e1e078844781e2111e020)
                                          (readBlock
                                          0x2178661584a111e20f82dd583a0d1e1d51e20e82e0d1e1d51e0788447883a0d1e1d5756111e078844781e2128447853820))
                                          (readBlock
                                          0x2198561a85e1283e0b7560e75610755d583a0b7562889dd51007882e10755d51e20f82dd583a0d754207560e82e0d75420101d584a0f82dd5081d50820e84a0f82dd5755d5755d584a0f83a2810078080401020e84a2889e0b754781e07810078))
                                          (readBlock 0x21b86a1985e111e2121e040080781e040)) (readBlock 0x21b85e1a84478838781e0781e078)) (readBlock
                                          0x21a86e1985612844208402053a1008020080207554e))) (branch 544 (branch 543 (branch 542 (branch 546 (branch 534
                                          (branch 533 (readBlock
                                          0x2158661b83478838788487882e0f53a0c3c878830781e20e8347882e0f53a0c3c8f2830783ca0d1e212830f23c8f286e0d1e20e1e2121e0f2834783ca1b8660d1e20e1e2121e078834781e20d1e078)
                                          (readBlock
                                          0x21b8561983a0d1e20b83d4e84a111e14e1e21283e111e14e1e0788347884a111e14e53a0d1e078834781e20e83478538f2))
                                          (readBlock
                                          0x2158661686e0e82e0f53a1253a0c5394e84a0f53a2889d4e3d07883e0c5394e1e20b83d4e84a11538f253a1283e11538f23d14e83a0b83d4e3c94e3ca1283a0b83d4e5394e5394e83a0b84a283d0783c8f43d21283a2889e0f538781e0783d078))
                                          (readBlock 0x21785a1586e0d1e20e1e0f43c8781e0f4)) (readBlock 0x21786e1683478848781e0781e078)) (readBlock
                                          0x21786e198560e836111e2121e1d584a111e1cd736128460d1e14e734781e0787554e)) (readBlock
                                          0x2158661686e0f82d4e84a0e5394e53a0b83a125394e5394e5394e5394e))) (branch 543 (branch 544 (branch 547 (branch
                                          542 (branch 546 (branch 533 (branch 534 (readBlock
                                          0x2158661a83078838788487882e0f7560d3c878834781e20e8307882e0f7560d3c8f2834783ca0c1e212834f23c8f286a0c1e20e1e2121e0f2830783ca1a8660c1e20e1e2121e078830781e20c1e078)
                                          (readBlock
                                          0x21a8561983a0c1e20b83dd584a101e1d51e21283e101e1d51e0788307884a101e1d57560c1e078830781e20e83078538f2))
                                          (readBlock
                                          0x2158661786a0e82e0f756127560d755d584a0f756278a1d53d87883e0d755d51e20b83dd584a10754f27561283e10754f23d9d583a0b83dd53c9d53ca1283a0b83dd5755d5755d583a0b84a273d8783c8f63da1283a278a20f754781e0783d878))
                                          (readBlock 0x21685e1586a0c1e20e1e0f63c8781e0f6)) (readBlock 0x21686a1783078848781e0781e078)) (readBlock
                                          0x21685e158660e834f2830f253a0c3c8f23c878539d5)) (readBlock
                                          0x21686a15866128420c1e20e1e1d583a0c1e15655a0e832101e14e558781e078539d5)) (readBlock
                                          0x2158661786a0b83dd583a12755d57560f84a0e755d5755d5755d5755d5))) _ _ low high
                                        decide +kernel
                                      · intro low high
                                        apply search_boxes x _ leaf valid (branch 543 (branch 544 (branch 542 (branch 546 (branch 547 (branch 548
                                          (branch 533 (branch 534 (readBlock
                                          0x2158661a86c78838788307882e0d1e20f840783c878834780821b838788347882e0c1e20f844783c878830780820e1e20b834f23c87886e1a1e20e1e20d1e0f286a0e1e20c1e0f21e21a86c788660e1e20c1e0781e21b8660e1e20d1e0781e078)
                                          (readBlock
                                          0x2158661a86e0e1e2101e20f82e0c1e21108020844200820c1e020838788320b83e101e0781e0780821b83a0c1e20b83e111e14e0802082e0c83d4e538200814e86a1b83878840781e0781e21a86e198387884078080781e060))
                                          (readBlock
                                          0x2178561986e1a838788447883e0b83478840200821008020834780820e1e20d82e0f844781e0781e02086a0e8347882e0f84078754200820b8360f755d5080207561b86a0e1e2111e0781e07886e1a8660e1e2111e0201e078102158661a86e0e1e210080200802008020))
                                          (readBlock
                                          0x216856178661a83a0c1e20b8347883e101e1d51e20d1e0788320b3ca0d1e07882e0d3c9d57560e830783c8f283a0c1e0783ca0e830781e07883a0c1e0781e20e82e0d83dd5755d5755d5))
                                          (readBlock
                                          0x21b85e1585a1983a0d1e20b8307883e111e14e1e20c1e0788360b3ca0c1e07882e0c3c94e53a0e834781e0f283a0d1e0781e20e834781e07883a0b8320f5394e5394e53a0e8360c1e0f23c8f2))
                                          (readBlock 0x21a86e1685c78838781e20e1e078838783ca0e1e0f2)) (readBlock
                                          0x21a86e1985e161e20e1e0208387808078838781e20e1e078)) (readBlock
                                          0x21a86e1985616838608402083e110814e0821008020840201820e840781807883a0c84078538201e20e82e0c83d4e180201814e))
                                          (readBlock
                                          0x21786e1a86615838408442083e10081d5082110804083a111e0401e20e836111e1d50807883a0b8360f75440080407561108020))
                                          _ _ low high
                                        decide +kernel
                                    · intro low high
                                      apply search_boxes x _ leaf valid (branch 539 (branch 547 (branch 548 (branch 546 (branch 542 (branch 543
                                        (branch 544 (branch 538 (branch 537 (readBlock
                                        0x2198561685c78848788407883e110820b8307808078844781e217848788447883e100820b8347808078840781e2121e20f840200802085a171e2121e2101e02085e121e2111e0200821685c78856121e2101e0781e217856121e2111e0781e078)
                                        (readBlock
                                        0x2198561785a121e20d1e20b83e111e20c3c8f2830f21e2111e0f2848788460f82e0d1e0201e0783ca1684a111e20f82e0c1e14e1e0f283e1182d4e538f23c94e85e1684878834781e0781e21785a1584878834783c8781e0f4))
                                        (readBlock
                                        0x21a8661585a17848788307882e0f84078834f23ca0d3c878840783ca121e21083e0b83078080781e0f285e128407883e0b83478754783ca0f8420b755d53c8f27561685e121e20c1e0781e07885a17856121e20c1e0f21e0783da198561685e121e20c3c8f23c8f21e0f2))
                                        (readBlock
                                        0x21a8661b8561684a101e20f8442082e0c1e14e1e2111e0788420f082111e07883e110814e53a12840780802084a101e02008212840781e07884a101e0781e21283e1182d4e5394e5394e))
                                        (readBlock
                                        0x21786e1986a1584a111e20f8402082e0d1e1d51e2101e0788460f082101e07883e10081d575612844780802084a111e0781e212844781e07884a0f8420b755d5755d575612846101e02008020))
                                        (readBlock 0x21685e1b86878848781e2121e07884878082121e020)) (readBlock
                                        0x21685e1586a1b1e2121e0f2848783c878848781e2121e078)) (readBlock
                                        0x21685e158661a848f6830f282e0d3c9d53ca0c3c8f2830f23da12830783d87884a1083078754781e21283e1082dd53d8f23d9d5))
                                        (readBlock
                                        0x21b85e1685619848f4834f282e0c3c94e3ca0d3c8f484a0d1e0f41e2128460d1e14e1e07884a0f8460b538f43c8f453a0d3c8f2))
                                        (branch 543 (branch 544 (branch 542 (branch 546 (branch 547 (branch 548 (branch 532 (branch 536 (branch 534
                                        (branch 533 (readBlock
                                        0x21a86e0b83e0c3ca0d3ca100821108020830f2834f284211080200820f84420840208320d3c82008210844208320d3c8781e20c834f21e07882e0d3ca0c3c82083e108360c3c8201e0f23ca1b82e0c3ca0d3c82083e118320d3c8201e0f23c8f2)
                                        (readBlock 0x21b86a0f84020844200820b83610844200807808020081d5)) (readBlock
                                        0x21a86e1683e11082100802082e0c84610080201e0200802008110)) (readBlock
                                        0x21685e1b86a0b830f2834f21e20c834f21e0783c8f21e078)) (readBlock
                                        0x21986a1b85e1683e10082110807884211080781e020080781e078)) (readBlock 0x20b834f23c8f2)) (readBlock
                                        0x20b830f23c8f2)) (readBlock 0x20b830f21e078)) (readBlock 0x20f8402008078)) (readBlock 0x20f8442008020))
                                        (readBlock 0x20f8402008020))) _ _ low high
                                      decide +kernel
                                  · intro low high
                                    apply search_boxes x _ leaf valid (readBlock
                                      0x2188721685e1586a198307683a0b83dd5834f21da121d9d582e0f754f63da0c1d8f683a0c3c8f23ca0c1d87683a0c1d9d51da0b83dd5755d583a0c1e1d53ca0c3c8f6)
                                      _ _ low high
                                    decide +kernel
                                · intro low high
                                  apply search_boxes x _ leaf valid (readBlock 0x21c8621685e1a1e0781e0781e078) _ _ low high
                                  decide +kernel
                              · intro low high
                                apply search_boxes x _ leaf valid (readBlock
                                  0x2188721785a1586e198347483a0b83d4e830f21d2121d14e82e0f538f43d20d1d0f483a0d3c8f23ca0d1d07483a0d1d14e1d20b83d4e5394e83a0d1e14e3ca0d3c8f4)
                                  _ _ low high
                                decide +kernel
                            · intro low high
                              apply search_boxes x _ leaf valid (readBlock 0x2188721a86e161e0781e0781e078) _ _ low high
                              decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (readBlock
                              0x21c8621a86e1985a158405884a0f82d4e844201620e1614e83e0b53860182101606084a1008020082101605884a101614e1620f82d4e5394e84a101e14e0821008060)
                              _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (readBlock
                            0x21c8621b86a1985e158443884a0f82dd5840200e20e0e1d583e0b75440102110e04084a1108020082110e03884a110e1d50e20f82dd5755d584a111e1d50821108040)
                            _ _ low high
                          decide +kernel
                  · refine divideBox _ _ 1 5 ?_ ?_
                    · refine divideBox _ _ 2 5 ?_ ?_
                      · refine divideBox _ _ 0 5 ?_ ?_
                        · refine divideBox _ _ 3 2 ?_ ?_
                          · refine divideBox _ _ 8 2 ?_ ?_
                            · intro low high
                              apply search_boxes x _ leaf valid (branch 541 (branch 567 (branch 566 (branch 568 (branch 543 (branch 544 (branch 542
                                (branch 546 (branch 547 (readBlock
                                0x22585a1585cf18642083820850f186c203c60e082190821784c20850200802085e15864208382084cf1868203c60e0821908020864208560e0802008217856163c6143c60e84cf1081f185a0e8502084cf1082143c6137c4208502008216856143c60e86a19080f13c6133c420850200821408020)
                                (readBlock
                                0x22585a1585cf184cf183a143c4204421783a13082143c42084cf185110082130802085e1584cf183a1b864203c4f1850f1082130802084c2008216856173c4f13c4f1))
                                (readBlock
                                0x2258920e85a17854f184c20850200821a0802085e1b0802008216856173c6143c6133c42085e133c6143c42044217856133c6143c4207c4f185e15858f13c4f13c616856173c4f13c4f1))
                                (readBlock 0x223892258382086c20868200821484c200820e0802084e1408020838200820e85a1a080200821308020)) (readBlock
                                0x21f88e25892168642086c200821b0802085a13851104411008216852133c420838200802085a0e868203c6143c4200821a08020)) (readBlock
                                0x22187e238922585e190821a080208682008217852137c5f17c42085e13850f10820e080200821783a1b080f184cf10802086c200821b08020))
                                (readBlock 0x217856163c5f1851f17c6143c4f1)) (readBlock 0x21785a153c60e1e0f1838203c60e080f1)) (readBlock
                                0x216856173c51084d10442133c4f1)) (branch 558 (branch 556 (branch 557 (branch 543 (branch 544 (branch 542 (branch 538
                                (branch 536 (readBlock
                                0x21a08216856178386084c208360b3c60c83c600802082e0c3c8200820e182130811085e0e1821308020182178560e84c2083478082130802008020)
                                (readBlock
                                0x21a8382085a178564484e0d3c60b3c611080208360b3ca0c1e02082e0c3c82008213834f1080f184e110802008213844200802084e0d82cf1080200821783a16856131820d1e0601802084e0d3c4f13c860))
                                (branch 536 (branch 533 (branch 534 (readBlock
                                0x21586a0e830608360b3c6441e0209120b84cf183e283c46008213180200824482e0d3ca0c3ca133c4208360c84cf183e283c4601e2133c4208320f84c60080200820b834f13c5f183a0c8347884c603ca0d82cf2080f18360b3c8f13c60e8306084c600820c836138a0f11802008020)
                                (readBlock 0x21583a0c18213180208320b83e283c4600802008060)) (readBlock
                                0x2178560e8360b3c6137c42082e133c4200820d82cf27c5f108020)) (readBlock
                                0x2178561683a0c868783c60d1e0f18360b3c8f13c4f11e058))) (readBlock 0x21b8661a0820e18020838780820e8307808020)) (readBlock
                                0x21b8661a0821308060838600820e8306008020)) (readBlock 0x21b8661a0821308020838200820d82df108020)) (readBlock
                                0x2178561683a1386c603c60d1e15084e11080f13c82018160)) (readBlock 0x20e85a1786e1a1e0f13c45808213834f13c4f2)) (readBlock
                                0x2178561683a0c8660d82cf11e0783c60d82cf27c5f182e0d3c8f17c5f11e058))) _ _ low high
                              decide +kernel
                            · intro low high
                              apply search_boxes x _ leaf valid (branch 541 (branch 557 (branch 556 (branch 558 (branch 544 (branch 543 (branch 542
                                (branch 537 (branch 536 (readBlock
                                0x21b082178561683840850208320b3c60d83c400802082e0d3c8200820e10214081f185a0e1021408020102168560e8502083078082140802008020)
                                (readBlock
                                0x21b8382085e16856448520c3c60b3c610080208320b3ca0d1e02082e0d3c82008214830f1080f185210080200821484020080208520c82cf1080200821683a17856141020c1e040100208520c3c4f13c840))
                                (branch 536 (branch 534 (branch 533 (readBlock
                                0x21586e0e834408320b3c6441e0209120b850f183e273c44008214100200824482e0c3ca0d3ca143c4208320d850f183e273c4401e2143c4208360f85040080200820b830f13c51083a0d83078850403ca0c82cf2080f18320b3c8f13c60e83440850400820d8321489cf11002008020)
                                (readBlock 0x21583a0d10214100208360b83e273c4400802008040)) (readBlock
                                0x2168560e8320b3c6144402082e143c4200820c82cf24411008020)) (readBlock
                                0x2168561783a0d86c783c60c1e0f18320b3c8f13c4f11e038))) (readBlock 0x21a8661b0820e10020838780820e8347808020)) (readBlock
                                0x21a8661b0821408040838400820e8344008020)) (readBlock 0x21a8661b0821408020838200820c82d1008020)) (readBlock
                                0x2168561783a14868403c60c1e1d185210080f13c820101c1)) (readBlock 0x20e85e1686a1b1e0f13c43808214830f13c4f2)) (readBlock
                                0x2168561783a0d8660c82cf11e0783c60c82cf24411082e0c3c8f1441101e038)) (branch 543 (branch 544 (branch 542 (branch 546
                                (branch 547 (branch 548 (branch 533 (readBlock
                                0x2178561986e1a8388083e11082100820b83440080209120b8320d3ca101802083611100200820c83478080200820e834781e20b8360c3c8204402086a0e830781e20b8320d3c8207c4201e20e86a1b1e0781e20d82e0c3c8200802083a1a86c781e07884020082158661a86e0e18210080201815018060)
                                (readBlock 0x2178561986e1a8384084420080407444010020)) (readBlock 0x20e83078744f2)) (readBlock 0x20e83478540f2))
                                (readBlock 0x20e1e0f2)) (readBlock 0x20e1e020)) (readBlock 0x20e18020)) (readBlock 0x20e10020))) _ _ low high
                              decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 540 (branch 541 (branch 556 (branch 557 (branch 558 (branch 542 (readBlock
                              0x2218821986a1b082140421585df184cf1082137c42086e130421585910850f108214440208561784cf13c4f10421585a173c6143c6133c4f185e133c6143c4f104213850f13c6143c4208661a86c207c6130402084df17c61986e1a08110850100821444110)
                              (readBlock 0x21986a1b082140402084c10082138501008020)) (readBlock 0x21585e143c4f13c5f1)) (readBlock
                              0x21585a133c4f13c510)) (readBlock 0x21585a173c4f13c4f1)) (branch 548 (branch 546 (branch 543 (branch 542 (branch 544
                              (branch 547 (branch 536 (readBlock
                              0x21b8561785a1a83c2082e0d3c64484cf1844203c820912110820d84cf1080200820b834f183e11080f13c60f844200802086a0f0820b834f2080200821686a0f08211080204402085e1a85a0f0821108020080200821585e1686a0b834f183e0c3c9f13c60d84cf17c4203c5f108020)
                              (readBlock 0x21585e1b85a1a82e0d3c6133c4f2836133c420080f13c4f108020)) (readBlock 0x213845103c4f2)) (readBlock
                              0x20f08020)) (readBlock 0x20f08020)) (readBlock 0x20f081f1)) (readBlock 0x20b834f23c4f1)) (readBlock 0x20b834f23c5f1)))
                              (branch 541 (branch 547 (branch 546 (branch 544 (branch 542 (branch 543 (branch 548 (branch 536 (readBlock
                              0x21a8561685e1b83c2082e0c3c644850f1840203c820912100820c850f1080200820b830f183e10080f13c60f840200802086e0f0820b830f2080200821786e0f08210080207c42085a1b85e0f0821008020080200821585a1786e0b830f183e0d3c9103c60c850f1440203c51008020)
                              (readBlock 0x21585a1a85e1b82e0c3c6143c4f2832143c420080f13c4f108020)) (readBlock 0x214841f13c4f2)) (readBlock
                              0x20f08020)) (readBlock 0x20f08020)) (readBlock 0x20f08110)) (readBlock 0x20b830f23c4f1)) (readBlock 0x20b830f23c510))
                              (readBlock 0x2198561685e1a86e0f82e0c84420834f20820d8402008020840200820b8320d3c820080203c8f208020080f2))) _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (readBlock 0x2188761e86a1b080200802008020) _ _ low high
                          decide +kernel
                      · intro low high
                        apply search_boxes x _ leaf valid (readBlock 0x21e8761885a1986c20080200802008020) _ _ low high
                        decide +kernel
                    · intro low high
                      apply search_boxes x _ leaf valid (readBlock 0x21d87a1885e1986820080200802008020) _ _ low high
                      decide +kernel
                · refine divideBox _ _ 7 4 ?_ ?_
                  · refine divideBox _ _ 5 5 ?_ ?_
                    · refine divideBox _ _ 6 5 ?_ ?_
                      · refine divideBox _ _ 4 5 ?_ ?_
                        · refine divideBox _ _ 7 2 ?_ ?_
                          · refine divideBox _ _ 9 2 ?_ ?_
                            · intro low high
                              apply search_boxes x _ leaf valid (branch 540 (branch 563 (branch 562 (branch 564 (branch 547 (branch 548 (branch 546
                                (branch 542 (branch 543 (readBlock
                                0x22186a1986c10854f2848f28501085cf2042123ca153ca1b84cf2850f23c8f286e19854f2848f284c10858f2042123ca153c8f2854f2866123c8f23ca1b8661a042140421284c103c91086a12850f284c103ca1404213440f2850f23ca1a866140421285a153c81004213040f2850f23ca143c8f2)
                                (readBlock
                                0x22186a1986c1084c1084a14040f27c61b84a133ca14040f284c10851f13ca133c8f286e1984c1084a17854f204010850103ca133c8f284cf23ca1a8661b0401004010))
                                (readBlock
                                0x2208861286a1b8641084cf2850f23ca163c8f286e173c8f23ca1a8661b0421404213040f286e1304214040787c61b8661304214040f24401086a1986c10040100421b8661a0401004010))
                                (readBlock 0x21f88221848f2858f285cf23ca1484cf23ca123c8f284e143c8f2848f23ca1286a163c8f23ca143c8f2)) (readBlock
                                0x22387e218821a854f285cf23ca173c8f286a13851f17c5f13ca1a85213040f2848f23c8f286a12858f204214040f23ca163c8f2)) (readBlock
                                0x22588e1f8822186e153ca163c8f2858f23ca1b8521344110440f286e13850103ca123c8f23ca1b84a173c81084c103c8f285cf23ca163c8f2))
                                (readBlock 0x21b8661a04110851104421404010)) (readBlock 0x21b86a19042121e010848f2042123c810)) (readBlock
                                0x21a8661b041f184df17c61304010)) (branch 553 (branch 552 (branch 554 (branch 548 (branch 547 (branch 546 (branch 533
                                (branch 532 (readBlock
                                0x2173ca1b8661a848f4850f28420f0421182cf43c8f283e11080f23ca123d2143c91086a123d2143c8f23d21a86612850f2840783ca143c8f23c8f2)
                                (readBlock
                                0x217848f286e1a86640852100420f0420c3c8f28420f082111e0f283e11080f23ca14840103c8108520c3c8783ca14830f23c8f28521083c103c8f23ca1a84a1b866143d2101e0f43d0f28521004010080f4))
                                (branch 532 (branch 538 (branch 537 (readBlock
                                0x21985e12844f48420f042401e0f29020f8501082e27040f41e2143d0f23ca4083e100821108214040f2842118501082e27040f41e214040f28460b850f43c8f23ca0f84010041f184a1184078850f40821083c203c8108420f0801004212844f4850f41e2118421489c103d0f23c8f2)
                                (readBlock 0x21984a113d2143d0f28460f82e27040f43c8f23c8f4)) (readBlock
                                0x21a866128420f042147c4f283e14040f23ca1083c207c5f13c8f2)) (readBlock
                                0x21a8661b84a1185c78042101e0108420f08010040101e074))) (readBlock 0x216856173ca123d0f2848783ca12844783c8f2)) (readBlock
                                0x216856173ca143c8f4848f43ca12844f43c8f2)) (readBlock 0x216856173ca143c8f2848f23ca1083df13c8f2)) (readBlock
                                0x21a8661b84a14858f4042101e10e8520c3c810080f23d10d)) (readBlock 0x21286e1a85a171e010040741e2148401004020)) (readBlock
                                0x21a8661b84a118561083c101e0780421083c207c5f183e10080107c5f11e074))) _ _ low high
                              decide +kernel
                            · intro low high
                              apply search_boxes x _ leaf valid (branch 540 (branch 554 (branch 552 (branch 553 (branch 547 (branch 548 (branch 546
                                (branch 534 (branch 532 (readBlock
                                0x2163ca1a8661b848f684cf28460f0421082cf63c8f283e10080f23ca123da133c9f186e123da133c8f23da1b8661284cf2844783ca133c8f23c8f2)
                                (readBlock
                                0x216848f286a1b8664084e110420f0420d3c8f28460f082101e0f283e10080f23ca13844103c81084e0d3c8783ca13834f23c8f284e1183c103c8f23ca1b84a1a866133da111e0f63d8f284e1104010080f6))
                                (branch 532 (branch 537 (branch 538 (readBlock
                                0x21985a12840f68460f042401e0f29020f84c1082e28040f61e2133d8f23ca4083e110821008213040f28461084c1082e28040f61e213040f28420b84cf63c8f23ca0f844100411084a108447884cf60821183c203c8108460f0801004212840f684cf61e210846138a0103d8f23c8f2)
                                (readBlock 0x21984a103da133d8f28420f82e28040f63c8f23c8f6)) (readBlock
                                0x21b866128460f04213440f283e13040f23ca1183c20441103c8f2)) (readBlock
                                0x21b8661a84a1085878042111e0108460f08010040101e076))) (readBlock 0x217856163ca123d8f2848783ca12840783c8f2)) (readBlock
                                0x217856163ca133c8f6848f63ca12840f63c8f2)) (readBlock 0x217856163ca133c8f2848f23ca1183d103c8f2)) (readBlock
                                0x21b8661a84a1385cf6042111e1f584e0d3c810080f23d9f6)) (readBlock 0x21286a1b85e161e010040761e2138441004020)) (readBlock
                                0x21b8661a84a108561183c101e0780421183c204411083e1108010441101e076)) (branch 547 (branch 548 (branch 546 (branch 542
                                (branch 543 (branch 544 (branch 537 (readBlock
                                0x21b8661585a17848f882e0c3ca0d3ca0f840f6080789020f842110820c3d8f28460d3d0f23ca11840783c8f23ca12840781e20f84211080204407885e12844781e20f84610080207c4780821285a171e0781e21183e10080f21e0f284a1685c781e078834f23ca198561685e123da0c3c8f23d9f53d8f6)
                                (readBlock 0x21b8661585e16848f4834f23c8f4438f43d0f2)) (readBlock 0x2128407843820)) (readBlock 0x212844787d420))
                                (readBlock 0x2121e020)) (readBlock 0x2121e0f2)) (readBlock 0x2123d8f2)) (readBlock 0x2123d0f2))) _ _ low high
                              decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 541 (branch 540 (branch 552 (branch 554 (branch 553 (branch 546 (readBlock
                              0x2248961585a173ca143c61986d1084c103ca13440f285e133c619869f1850103ca147c4f28661b84c10040100421986a1b04214042130401086e1304214040100421484c1004213040f285617858f27c6143c4f2851f17c61585a173c91084cf13ca1344110)
                              (readBlock 0x21585e163ca133c4f2850f13ca13850f13c8f2)) (readBlock 0x21986a1304010041f1)) (readBlock
                              0x21986e140401004110)) (readBlock 0x21986e1a0401004010)) (branch 543 (branch 542 (branch 548 (branch 546 (branch 547
                              (branch 544 (branch 532 (readBlock
                              0x2168661a86e1782cf283e100424085010830f2080f29020c3ca10850103c8f23ca0f8401082e0c3c8100420b830f23c8f285e0b3ca0f840203c8f23ca1b85e0b3ca0c3c8f2440f286a1786e0b3ca0c3c8f23c8f23ca1986a1b85e0f8401082e11081f104210850107c4f2041f13c8f2)
                              (readBlock 0x21986a1686e1783e10042140402084214040f23c810040103c8f2)) (readBlock 0x2148311004020)) (readBlock
                              0x20b3c8f2)) (readBlock 0x20b3c8f2)) (readBlock 0x20b3c9f1)) (readBlock 0x20f8402004010)) (readBlock 0x20f84020041f1)))
                              (branch 540 (branch 544 (branch 542 (branch 547 (branch 546 (branch 548 (branch 543 (branch 532 (readBlock
                              0x2178661b86a1682cf283e110424084c10834f2080f29020d3ca1184c103c8f23ca0f8441082e0d3c8100420b834f23c8f285a0b3ca0f844203c8f23ca1a85a0b3ca0d3c8f27c4f286e1686a0b3ca0d3c8f23c8f23ca1986e1a85a0f8441082e10081100421184c10440f2041103c8f2)
                              (readBlock 0x21986e1786a1683e11042130402084613040f23c810040103c8f2)) (readBlock 0x213835f104020)) (readBlock
                              0x20b3c8f2)) (readBlock 0x20b3c8f2)) (readBlock 0x20b3c910)) (readBlock 0x20f8442004010)) (readBlock 0x20f8442004110))
                              (readBlock 0x2158661b86a1685e0b83e10834f2844203ca11830f23c8f2830f23ca0f84211080f23c8f2080203c8f23c820))) _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (readBlock 0x21c8761e85a173c8f23c8f23c8f2) _ _ low high
                          decide +kernel
                      · intro low high
                        apply search_boxes x _ leaf valid (readBlock 0x21e8761c86a1585cf23c8f23c8f23c8f2) _ _ low high
                        decide +kernel
                    · intro low high
                      apply search_boxes x _ leaf valid (readBlock 0x21d87a1c86e15858f23c8f23c8f23c8f2) _ _ low high
                      decide +kernel
                  · intro low high
                    apply search_boxes x _ leaf valid (readBlock
                      0x21e8762387e24886258821586613042140421a85df1040f184cf13c61984c1004010040f1040f1040f1856168661a85e1b82e0c3c60f84020040f183e1008010040f1040f13c4100421d8661b8561785a1a82e0d3c60f84420040f183e1108010040f104010040f13c420)
                      _ _ low high
                    decide +kernel
              · refine divideBox _ _ 7 4 ?_ ?_
                · refine divideBox _ _ 3 4 ?_ ?_
                  · refine divideBox _ _ 2 5 ?_ ?_
                    · refine divideBox _ _ 6 5 ?_ ?_
                      · refine divideBox _ _ 8 2 ?_ ?_
                        · refine divideBox _ _ 3 2 ?_ ?_
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 563 (branch 567 (branch 539 (branch 562 (branch 566 (branch 548 (branch 547
                              (branch 543 (branch 544 (branch 546 (branch 542 (branch 534 (readBlock
                              0x2161e21b1e21586a19848f684cf68387882cf63da123da133d8f686613848f6839563ca0e84956758f63da1a8487884e0e1e0f61e076)
                              (readBlock
                              0x21b86878866168560e18213182121e20f180608386084c601821584e0e182125582084a0e5595e1806085a0e1e213848781807816216868788661583a1355a125595e84a13559565785615a1a8561984a1355a0e559d683a13559567585615956))
                              (readBlock 0x21b8687885c7884c6018216868781e2121e078)) (readBlock
                              0x21f85e161e21b1e2133d8f686a161e078838781e217858781e058)) (readBlock
                              0x22387e1b86a198585885612162111820e1602084858182161621216058866168560e182131821283d5e1815e84c6018213838605795e838581621a85a198385885612162131607815a0e1605684a135595655a0e84d565595686e1a858581606015a1a86e161605815858))
                              (branch 544 (branch 542 (branch 546 (branch 538 (branch 534 (readBlock
                              0x2198561a848788447884dd691a0e1e20b7587875a13849d684420839d63ca1284478839d675a111e1d686a111e2121e213838200807884e123d8201e21586a13848f684478839d63da121e2111e07884e123d8781e2111e0f6)
                              (readBlock 0x21986a1584a1375a111e20f759d68442084e0e081d6082110815684a137595e0821284dd61e058)) (readBlock
                              0x2178561986a1275a1375a0b759d684e12759d675a13848f63d8f684a133d8f63da1284dd6759d6)) (readBlock
                              0x21b85e13848f6838781e2121e078160f6)) (readBlock 0x21b86a111e2121e0781e076)) (readBlock
                              0x21b86a198442084a13559560805857956))) (branch 544 (branch 543 (branch 546 (branch 542 (branch 534 (branch 538
                              (readBlock
                              0x21586616838788347884d5e91a121e20f5787857a138395e834f28495e0820e834788495e57a0d1e15e85a0d1e20e1e213848781e07884e0e180781e21985a1383860834788495e1820e1e20d1e07884e0e180781e20d1e060)
                              (readBlock 0x21585a1983a1357a0d1e20b5795e8347884e123c95e1e20d3c95683a13579d63ca0e84d5e1e076)) (readBlock
                              0x21b8661585a0e57a1357a0f5795e84e0e5795e57a13838601806083a13180601820e84d5e5795e)) (readBlock
                              0x21786e1383860848781e20e1e0781d860)) (readBlock 0x21785a0d1e20e1e0781e058)) (readBlock
                              0x21786e158661383a1257a0d3c82084a11080f20820e84a0d1e15e1e0781e0787595e)) (readBlock
                              0x21b8661584e0e5795e8395e578601815e))) (branch 544 (branch 543 (branch 547 (readBlock
                              0x21f88e1785a15868768660e1da0d3da121d8f2838763da1a1da0e1d8768561a866123da133da0e82dd63d9d684cf63da13848f6759d6848761da1686a15848768660e1da131d87815a121d85683a135595655a1284d565595685e16868761d8f615a1685e1a1d87615876)
                              (readBlock 0x21785a15834f283a13559563c87675956)) (readBlock 0x2178561984e12759d6849d6758f63d9d6)) (readBlock
                              0x21686a0e15a121585655956))) (readBlock 0x21785a1a1e0781e078)) (readBlock 0x21b86a161e0781e078)) (branch 548 (branch 556
                              (branch 552 (branch 544 (branch 543 (branch 547 (branch 532 (branch 536 (readBlock
                              0x21b85e1683878868788347884c608446057a1a83878844608347884c600820e1e211180f285a1a1820e182131806086a0e18211180201821785a0e1e21a830788347882e0f84c601e0f61e20d82cf21e15e83a1a8347884c601e0f282e0d3c9d63da1683a1a1815e8320f180781e058)
                              (readBlock 0x21785a0e1e21b86878834781820d1e07886e0e1e213834781e0783da1683a1b1805884e11180781e058)) (readBlock
                              0x21986e168686085e0e1e213180781821a84460838780806085a1783878830781e0581e21b85e0e1e07816078)) (readBlock
                              0x21585e1986e1683a131820d1e20b8315e180608360b3ca133c87884e111815e57a0e84c601e02083a13180783ca0e84c601e0f283a131815e5820e84c601e060))
                              (readBlock
                              0x21b8661a856178442083a4684c2083478081d684e0d82cf2080207561108020844200821383a11081d60807883a111e0f61e20b836133c9d5759d6))
                              (readBlock 0x21686a1986c60838601620e16058838601821108060)) (readBlock 0x21b86a16838601e06018078)) (readBlock
                              0x21785a0e1e0781e058)) (readBlock
                              0x21685e1586a1983a0c1e20b834f684e26558781e20d1e0788320d1e20b83e101e0781e07882e0d3c8f63da0e830783d8f683a0c83478578f23ca0e830781e07883a0c161561e20b836133c9d5758f6)))
                              (readBlock 0x21c85e1b8561985a0d3ca0e57a135795e84e0e578f257a0d3c95e84e0e578781e20e84d5e3c8f284d5e57a0e84d6057960))
                              (readBlock 0x21c86e178661586a110821275a13759d684e127582075a11081d684e12758201e21284dd60802084dd675a11081d6)) _ _ low
                              high
                            decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 539 (branch 557 (branch 553 (branch 544 (branch 552 (branch 556 (branch 548
                              (branch 537 (branch 533 (readBlock
                              0x21585cf68661b84878840788447883e0b84cf61e0601e2123da1082cf61e078848f6840781e21986e171e2121e2111e07885e121e213834f61e0781da17848781e078)
                              (readBlock
                              0x2158661b85e121e2111e2133da0f82e0d3d9d61e0f684a111e2133d9d68460f0802075a17848f684cf63d9d685e1b8487884cf61e0f61e21b8661285c78082111e0f61e0f6))
                              (branch 536 (readBlock
                              0x21b8561785a0d3da121e24684e1183c20888603ca0f82cf21e0f28460f82d4e1e0781e06084a133da111e0f684e0d3c8201e2128460f84d5e53a13888601e07883e138895e3d8781e20f846130814e5786085e12858781e20d1e0601821785616834f6848f63c8f61d876)
                              (readBlock 0x21786e15834f6848781e0783d878))) (readBlock 0x21a85a1585cf6848f61da121d876848f63da0d3c8f6)) (readBlock
                              0x21785a1a848f61e0f63d878)) (readBlock 0x21b86a121e0781e076)) (readBlock
                              0x21a86e1985a1584a101e20f8446084e22558781e2111e078842111e20f82e0c1e0201e07883e110806018212840781806084a10844787582008212840781e07884a101d9561e20f846130814e57860))
                              (readBlock 0x21b8661a8561784a137da111e1d684e11081f608020080f63d9f6)) (readBlock
                              0x21786e198560d858f23ca1284cf25395e1e0f23c95e)) (branch 544 (branch 548 (branch 542 (branch 546 (branch 543 (branch 547
                              (branch 534 (branch 532 (branch 538 (branch 536 (readBlock
                              0x21a85a0b834f683e11182468321018222180f2842263d8200806091a1184c20840201e213898f63c8781820f8446091a0d84cf2830f21e21388860080783da0d91a133ca11888603d8781e21184c201e0788460f082130802083e0b834f2080f63da168360b3ca133c87882e0f844203c86018020)
                              (readBlock 0x21686a0d82cf684cf21e20b84e263d8601e0783c8f6)) (readBlock
                              0x21985a1a82e0d3da0f842263d8f23c8f6836133c8f61e0f23d8f6)) (readBlock
                              0x21b8661a85a1183c6084c201e20f84e22180f61e078080601e078)) (readBlock
                              0x21b8661586a1683e111820b83222180200806084613080601e020180601e078)) (readBlock 0x20d82cf218160)) (readBlock
                              0x21183c203d9f6)) (readBlock 0x20d82cf21e078)) (readBlock 0x21183c201e078)) (readBlock 0x20b834f23d8f6)) (readBlock
                              0x20f8442018060))) _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (branch 553 (branch 557 (branch 535 (branch 548 (branch 544 (branch 539 (branch 533
                            (readBlock
                            0x21a1e21787e238561986c7883478838781e21b1e07886c781e0781e2158661b91a0e82e0f57a1289d5e1e07883e1289d5e1e0781e20f82e125394e1e078579561e078)
                            (readBlock
                            0x21a86e2387e19856171e2111e2121e07885c781e2171e0781e0788661585e4684a0f82dd683a27758781e20b83a27758781e07882e0f839d5754781e1d6558781e21b85e15866111e20d1e15e1e078579d6))
                            (readBlock
                            0x21f88e1686a1b85c78866158387884078180601e2178561983878830781e0781e07885e158661b83878834781e0781e07857a1b85e158661a84478838781e0781e078181d51e078))
                            (readBlock 0x21c86a168661586e101e2121e20e1e0608407855a101e060840781e212840781806083e0b8395e538601820e18060)) (readBlock
                            0x21c85a1a85e158660c1e20e1e2121e0f6830783da0c1e07883a0c1e1561e20e830783d8f682e0f849d6754f63da0e830781e0f6)) (branch 539
                            (readBlock
                            0x2218962387e1a85a1786c788561984878830783d8f61e21b8661584878840781e0781e07886e198561784878844781e0781e07875a1786e198561683478848781e0781e0783d94e1e078848f63da12840781e060)
                            (readBlock 0x21585e1986e1686a0f82e0d830f684610080783da11840201807884610080781e20b8360c3c8781e0783c8203d8f618060)))
                            (readBlock 0x2178621c856168661b8347883a0b83d5e1e078538781e0781e0783d15e)) (readBlock
                            0x21b872188661a856178447884a0f82dd61e078754201e0781e078101d6)) _ _ low high
                          decide +kernel
                      · intro low high
                        apply search_boxes x _ leaf valid (readBlock 0x21c8761885e168561a1da0e84d561d8f61da133d9d684876158f6830763da0e830763d8f6) _ _
                          low high
                        decide +kernel
                    · intro low high
                      apply search_boxes x _ leaf valid (readBlock 0x2188761c86e1a866161621284d5616060162131815e838581586084058182128405818060) _ _
                        low high
                      decide +kernel
                  · intro low high
                    apply search_boxes x _ leaf valid (branch 539 (readBlock
                      0x2248762187e2085e2588e1586a123da163da0d3d82086e19848f6834f6440f63da1a848f6834f6080f63d8f686a1286e19856103d8f61e0f63da1083e11080f63d8204421284cf67d9f68487808212840780802085e168561a848f6834f63d8f81e0781e20d3c8f2)
                      (readBlock 0x21585e1d8661b86a1682e0d3da0f844203d8f683e11080f63d8f63c8f63d8f608020)) _ _ low high
                    decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid (branch 545 (branch 548 (branch 540 (readBlock
                    0x218882238921b8861f866168386086860844603ca178560e18211181f11806085a0e18211180f2180601821683a17856198306018078180608320b834f2180603c9d583a13181605820e1e0f2844200821b866168561786a111820f82e0d3c860180f218060180203c8f2)
                    (readBlock 0x21886e1a866168386084460180801e0781e060)) (readBlock 0x20e830783c8f2)) (readBlock 0x20f844203c8f2)) _ _ low high
                  decide +kernel
            · refine divideBox _ _ 9 4 ?_ ?_
              · refine divideBox _ _ 3 4 ?_ ?_
                · refine divideBox _ _ 7 4 ?_ ?_
                  · refine divideBox _ _ 1 5 ?_ ?_
                    · refine divideBox _ _ 5 5 ?_ ?_
                      · refine divideBox _ _ 9 2 ?_ ?_
                        · refine divideBox _ _ 7 2 ?_ ?_
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 568 (branch 564 (branch 535 (branch 562 (branch 566 (branch 543 (branch 544
                              (branch 548 (branch 547 (branch 542 (branch 546 (branch 533 (readBlock
                              0x2171e21a1e21586e19848f4850f48387882cf43d2123d2143d0f486614848f48394d3ca0e8494d534f43d21b848788520e1e0f41e074)
                              (readBlock
                              0x21a86c78866178560e10214102121e20f100408384085040102158520e102125342084a0e715c51004085e0e1e21484878100780e21786c788661583a1471612735c584a14735c5714340d21b8561984a145360e7354d83a147354d534340d14d))
                              (readBlock 0x21685c7886878850f43d21b85c781e20e1e078)) (readBlock
                              0x22386a1b1e2161e2141004085e1b1e078848781e21685c781e038)) (readBlock
                              0x21f88e1685e1586c748660e1d20c3d2121d0f2838743d21b1d20e1d0748561b866123d2143d20e82d4d3d14d850f43d214848f45354d848741d21786e15848748660e1d2141d0780d2121d03483a14735cd736128514d5354d85a1786c741d0f40d21785a1b1d0740d074))
                              (branch 547 (branch 546 (branch 542 (branch 533 (branch 537 (readBlock
                              0x215866178387883078851c5916121e20f7147871614839c5830f2849c50820e83078849c57160c1e1c585e0c1e20e1e214848781e0788520e100781e21985e148384083078849c51020e1e20c1e0788520e100781e20c1e040)
                              (readBlock 0x21585e1983a147160c1e20b715c583078852123c9c51e20c3c9cd83a147154d3ca0e851c51e074)) (readBlock
                              0x21a8661585e0e716147160f715c58520e715c571614838401004083a14100401020e851c5715c5)) (readBlock
                              0x21686a1483840848781e20e1e0781d040)) (readBlock 0x21685e0c1e20e1e0781e038)) (readBlock
                              0x21685e15830f283a14715c53c874535c5))) (branch 547 (branch 548 (branch 542 (branch 546 (branch 537 (branch 533
                              (readBlock
                              0x2198561b84878840788514d9160e1e20b53478536148494d840208394d3ca12840788394d536101e14d86e101e2121e2148382008078852123d0201e21586e14848f4840788394d3d2121e2101e078852123d0781e2101e0f4)
                              (readBlock 0x21986e1584a14536101e20f5354d840208520e0814d08210081cd84a14535c5082128514d1e038)) (readBlock
                              0x2168561986e12536145360b5354d852125354d53614848f43d0f484a143d0f43d2128514d5354d)) (readBlock
                              0x21a85a14848f4838781e2121e0780e0f4)) (readBlock 0x21a86e101e2121e0781e074)) (readBlock
                              0x21686a158661483a125360c3c82084a10080f20820e84a0c1e1c51e0781e078535c5)) (readBlock
                              0x21685619852125354d8494d534f43d14d))) (branch 547 (branch 548 (branch 544 (readBlock
                              0x22387e1a86e1985c38856120e2101020e0e02084838102170e2120e038866178560e102141021283dc5101c5850401021483840715c5838380e21b85e1983838856120e2140e0780d20e0e03484a14735cd7360e851c5715c586a1b85c380e0400d21b86a170e0380d038)
                              (readBlock 0x21a86e198402084a145354d080387154d)) (readBlock 0x21a866158520e715c5839c571440101c5)) (readBlock
                              0x21b85e120d20e0d034735cd))) (readBlock 0x21685e1b1e0781e078)) (readBlock 0x21a86e171e0781e078)) (branch 543 (branch 552
                              (branch 556 (branch 547 (branch 548 (branch 544 (branch 536 (branch 532 (readBlock
                              0x21686a1b8487885c7884078850f4830f45361784878830f484078850f41e2121e20c3d02086e173d2123d2143d0f485e123d20c3d0f23d21a86e121e217844788407883e0b850f41e0401e21083c200814d84a1784078850f41e02083e10081c51021b84a173d14d8460b3d0781e074)
                              (readBlock 0x21a86e121e21685c78840783d2101e07885a121e214840781e0781021b84a163d0748520c3d0781e074)) (readBlock
                              0x21585a1b85cf486a121e2143d0783d217830f4848781e0f486e1a84878844781e0741e21686a121e0781d078)) (readBlock
                              0x21986a1585a1b84a143d2101e20f8454d3d0f48420f08214080788520c3d14d53612850f41e02084a143d02008212850f41e02084a143d14d43612850f41e0f4))
                              (readBlock
                              0x216856178661a830f284a45850f2840781e1c58521083c203c8f27560c3c8f2830f21e21484a0c3c9c53c87884a0c1e0401e20f84214081d5715c5))
                              (readBlock 0x21b85e15858f4848f41d2121d074848f43d20c3c8f4)) (readBlock 0x21685e1b848f41e0f43d078)) (readBlock
                              0x21a86e121e0781e074)) (readBlock
                              0x21b86a1985e1584a111e20f8404085222714781e2101e078846101e20f82e0d1e0201e07883e100804010212844781004084a11840785342008212844781e07884a111d1cd1e20f84214081d571440)))
                              (readBlock 0x21886a168661586e1008212536145354d8521253420536100814d85212534201e2128514d080208514d536128510d5350d))
                              (readBlock 0x21885a1a8561985e0c3ca0e71614715c58520e714f27160c3c9c58520e714781e20e851c53c8f2851c57160c3c9c5)) _ _ low
                              high
                            decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 535 (branch 554 (branch 558 (branch 547 (branch 556 (branch 552 (branch 543
                              (branch 534 (branch 538 (readBlock
                              0x219868408561683878834788307882e0f850401e0f41e20e1020d83c401e07883840834781e21585a1a1e20e1e20c1e07886a0e1e214840401e0780e21a838781e078)
                              (readBlock
                              0x2198561686a0e1e20c1e2141020b83e10101c51e04083a0c1e214101c58320b3c8787161a8384085040101c586a1683878850401e0401e2168560e868781e20c1e0401e040))
                              (branch 532 (readBlock
                              0x2168661a86e101020e1e2458520c82cf2898f40820b83c201e0208320b83d4e1e078080f483a141020c1e04085210080f21e20e8320b8514d53a14898f41e07882e148994d100781e20b832143c94e534f486a0e86c781e2101e0f43d21a8661b8404083840080400e038)
                              (readBlock 0x21a85a1984040838780807810078))) (readBlock 0x21786e1986840838400e20e0e038838401021008040)) (readBlock
                              0x21a86e17838401e04010078)) (readBlock 0x21685e0e1e0781e038)) (readBlock
                              0x21785a1586e1983a0d1e20b830f485226534781e20c1e0788360c1e20b83e111e0781e07882e0c3c8f43d20e834783d0f483a0d83078714f23ca0e834781e07883a0d0e1cd1e20b832143c94e534f4))
                              (readBlock 0x216856178661a83a147060c1e1c58520c3c9c13c8f21e040101c1)) (readBlock
                              0x21a85a158661086c200820e850205394d080200814d)) (branch 543 (branch 547 (branch 546 (branch 542 (branch 544 (branch 548
                              (branch 533 (branch 532 (branch 537 (branch 536 (readBlock
                              0x21786e0f8404082e0c3d2458361110222100f2846263d020080409160c850f2834f21e21488840080783d20b830f49161085020844201e214898f43c8781020c916143ca10888403d0781e210850201e0788320b3ca143c87882e0f840203c8401021b8420f082140802083e0b830f2080f43d020)
                              (readBlock 0x21786e0c82cf4850f21e20b852263d0401e0783c8f4)) (readBlock
                              0x21985e1b82e0c3d20f846263d0f23c8f4832143c8f41e0f23d0f4)) (readBlock
                              0x21a8661b85e1083c40850201e20f85222100f41e078080401e078)) (readBlock
                              0x21a8661586e1783e101020b83622100200804084214080401e020100401e078)) (readBlock 0x20c82cf2101c1)) (readBlock
                              0x21083c203d10d)) (readBlock 0x21083c201e078)) (readBlock 0x20c82cf21e078)) (readBlock 0x20b830f23d0f4)) (readBlock
                              0x20f8402010040))) _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (branch 554 (branch 558 (branch 535 (branch 547 (branch 543 (branch 539 (branch 534
                            (readBlock
                            0x21b1e21687e23856198687883078838781e21a1e078868781e0781e2158661a9160e82e0f716128a1c51e07883e128a1c51e0781e20f82e12755d51e078715c51e078)
                            (readBlock
                            0x21b86a2387e19856161e2101e2121e078858781e2161e0781e0788661585a4584a0f82d4d83a28534781e20b83a28534781e07882e0f8394e538781e14d534781e21a85a198560c1e2101e14d1e0787154d))
                            (readBlock
                            0x21f88e1786e1a85878866158387884478100401e2168561983878834781e0781e07885a158661a83878830781e0781e0787161a85a158661b84078838781e0781e0781014e1e078))
                            (readBlock 0x21c86e178661586a111e2121e20e1e04084478736111e040844781e212844781004083e0b839c5754401020e10040)) (readBlock
                            0x21c85e1b85a158660d1e20e1e2121e0f4834783d20d1e07883a0d1e1cd1e20e834783d0f482e0f8494d538f43d20e834781e0f4)) (branch 539
                            (readBlock
                            0x2208922387e1b85e16868788561984878834783d0f41e21a8661584878844781e0781e07886a198561684878840781e0781e0785361686a198561783078848781e0781e0783d1d51e078848f43d212844781e040)
                            (readBlock 0x21585a1986a1786e0b83e0c834f484211080783d21084420100788320d3c8781e20f84211080781e0783c8203d0f410040)))
                            (readBlock 0x2168621c856178661a8307883a0b83dc51e078754781e0781e0783d9c5)) (readBlock
                            0x21a872188661b856168407884a0f82d4d1e078538201e0781e0781814d)) _ _ low high
                          decide +kernel
                      · intro low high
                        apply search_boxes x _ leaf valid (readBlock 0x21c87a1885a178561b1d20e851cd1d0f41d2143d14d848740d0f4834743d20e834743d0f4) _ _
                          low high
                        decide +kernel
                    · intro low high
                      apply search_boxes x _ leaf valid (readBlock 0x21887a1c86a1b866170e212851cd0e0400e214101c5838380d04084438102128443810040) _ _
                        low high
                      decide +kernel
                  · intro low high
                    apply search_boxes x _ leaf valid (branch 535 (readBlock
                      0x22187a2488e2586a2087e1985e0e1021b10210100f285a158384084040440401021783840840403c8401004085e0e85a158660d100401e0401020d82e0c3c840100f24420e85040705c1838783ca0e834783c8f286a1b866178384084040100801e0781e21008020)
                      (readBlock 0x21986a1e8561685e1b83e101020b830f21004082e0c3c8401004008040100403c8f2)) _ _ low high
                    decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid (branch 549 (branch 543 (branch 541 (readBlock
                    0x21c8961f88616892238561b848f485cf4830f40821a866123d20c3d1f13d0f486e123d20c3d0203d0f43d21b84a1a86615844f43d0783d0f48460f840203d0f4081d584a143d10d436121e020830f23ca168561b8661a85e0c3d20b83e10080f43d0203d0f43d0f208020)
                    (readBlock 0x21c85a178561b848f4830f43d0f81e0781e0f4)) (readBlock 0x2128447808020)) (readBlock 0x20b830f208020)) _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid (readBlock
                  0x22289a21882258921887e2385a1787078868781e21a870781e07885e1b870781e0781e0781e21c86a1b858781e0781e078834781e20c1e078844781e2101e07883878202121e0f8)
                  _ _ low high
                decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid (branch 545 (branch 550 (branch 551 (branch 543 (readBlock
              0x21f8861888e248961d87a190821308216838200802086e1908020838203c61e86a1908020838203c42087a1d852133c4f13c5c13c61d87a13850f13c4f1580f18761e83a1685e1308020080203c4601021d87a1986e1a080f13c4f1080208621d87a190802018020042188761e868200806010010)
              (readBlock 0x21887a1d864200804008010)) (readBlock 0x21886e1d8661683860180201808018020)) (readBlock 0x21886a1e8661783840100201008010020))
              (readBlock 0x21d87a198561404010040f108020)) _ _ low high
            decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid (branch 545 (branch 550 (branch 549 (branch 548 (branch 547 (readBlock
            0x220886188721d86a161e21b1e2123d9d685a171e20e1815e1e216868781e0788761686a1b1e0781e0781e21c8761a85a171e0781e0781e20d1e0608621d8721a86e16160581595e180781e21c8761b862178561986a111e2121e1d6758781e0587d9d61e060)
            (readBlock 0x218876178721b8661585a0d1e20e1e15e578781e0765815e1e0f6)) (readBlock 0x21c8761885a17868761d856758f61e078)) (readBlock
            0x21886e1d85a0e18060180801e060)) (readBlock 0x21c86a16860781e0781e078)) (readBlock 0x21c85e1d86a123d8f63d8f81e0f6)) _ _ low high
          decide +kernel
      · intro low high
        apply search_boxes x _ leaf valid (branch 545 (branch 551 (branch 549 (branch 543 (branch 544 (readBlock
          0x2258921c8621e86e171e21a1e2123d14d85e161e20e101c51e21786c781e07887a1b85e161e0781e0781e21887a1786e1a1e0781e0781e20c1e0408721e8621785a1b1d0740d14d3d0781e21887a168721a8661585e0c1e20e1e1c5714781e074705c51e0f4)
          (readBlock 0x21c87a1a862168561986e101e2121e14d534781e0384354d1e040)) (readBlock 0x21887a1c86e1a85c380e034714401e078)) (readBlock
          0x21886a1e85e0e10040100801e040)) (readBlock 0x21885e1b870781e0781e078)) (readBlock 0x21c85a1e86e123d0f43d0f81e0f4)) _ _ low high
        decide +kernel
    · intro low high
      apply search_boxes x _ leaf valid (branch 549 (branch 550 (branch 551 (branch 548 (readBlock
        0x2238921c87e208861d87a153ca133ca1a848f23c8f285e153c8f2848f20421e85a153c8f2848f2040f287a1d85213040100410d0421d87a1385010040107d81087a1d84a1a86e133c8f23c8f2040f43da1d87a1585e163c810040103c8f28721e876153c8f23d0f23c61c8761e858f23c8f63d0f1)
        (readBlock 0x21c8761e854f23c8f63c8f1)) (readBlock 0x21c85e1d8561a848f63d8f23d8f83d8f2)) (readBlock 0x21c85a1e8561b848f43d0f23d0f83d0f2))
        (readBlock 0x21d87a1586613040103c4103c8f2)) _ _ low high
      decide +kernel
  exact done positive cap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- The ten fibers are nonempty. Split codes encode a coordinate and a threshold.
At a nonempty leaf the ten-bit cut costs at most sixteen on the full box. -/
lemma weights_30 :
  let E : Finset (Fin 10 × Fin 10) := {(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,3),(2,6),(2,9),(3,7),(3,8),(4,7),(4,9),(5,8),(5,9)}
  let cost (x : Fin 10 → ℕ) (m : ℕ) := ∑ e∈E,
    if m.testBit e.1.val=m.testBit e.2.val then x e.1*x e.2 else 0
  ∀ x : Fin 10 → ℕ, (∀ i,1 ≤ x i) → (∑ i,x i)=22 → ∃ m,cost x m≤16 := by
  intro E cost x positive mass
  let leaf (s : ℕ) (lo hi : Fin 10 → ℕ) :=
    let sl := ∑ i,lo i
    let sh := ∑ i,hi i
    let h (i : Fin 10) := min (hi i) (22+lo i-sl)
    if s=511 then decide (22<sl ∨ sh<22) else decide (cost h s≤16)
  have valid s lo hi (low : ∀ i,lo i≤x i) (high : ∀ i,x i≤hi i) (check : leaf s lo hi=true) :
      ∃ m,cost x m≤16 := by
    by_cases empty : s=511
    · have bad : 22<(∑ i,lo i) ∨ (∑ i,hi i)<22 := of_decide_eq_true (by simpa only [leaf,empty,if_true] using check)
      have a := sum_le_sum (s:=univ) (fun i _ => low i)
      have b := sum_le_sum (s:=univ) (fun i _ => high i)
      omega
    · refine ⟨s,le_trans ?_ (of_decide_eq_true (by simpa only [leaf,empty,if_false] using check))⟩
      apply sum_le_sum; intro e _
      split
      · exact Nat.mul_le_mul (tighten x lo hi mass low high e.1).2 (tighten x lo hi mass low high e.2).2
      · exact le_rfl
  have cap (i : Fin 10) : x i≤13 := by
    have h := sum_erase_add univ x (mem_univ i)
    have low := sum_le_sum (s:=univ.erase i) (f:=fun _ => 1) (g:=x) (fun a _ => positive a)
    have size : (univ.erase i).card=9 := by simp
    simp only [sum_const,size,smul_eq_mul,mul_one] at low
    omega
  let readBlock (code : ℕ) := Nat.rec (motive := fun _ => ℕ → List (BinaryTree ℕ) → BinaryTree ℕ)
    (fun _ stk => stk.headD .nil)
    (fun _ step data stk => if data=0 then stk.headD .nil else
      let s := data%1024-1
      if s<512 then step (data >>> 10) (BinaryTree.node s .nil .nil :: stk)
      else match stk with
        | left :: right :: tail => step (data >>> 10) (BinaryTree.node s left right :: tail)
        | _ => .nil) 95 code []
  let branch := @BinaryTree.node ℕ
  let box (lo hi : Fin 10 → ℕ) :=
    (∀ i,lo i≤x i) → (∀ i,x i≤hi i) → ∃ m,cost x m≤16
  have divideBox (lo hi : Fin 10 → ℕ) (i : Fin 10) (k : ℕ)
      (left : box lo (Function.update hi i k))
      (right : box (Function.update lo i (k+1)) hi) : box lo hi := by
    intro low high
    by_cases h : x i≤k
    · apply left low
      intro a
      by_cases eq : a=i
      · subst a; simpa using h
      · rw [Function.update_of_ne eq]; exact high a
    · apply right _ high
      intro a
      by_cases eq : a=i
      · subst a; simpa using (show k+1≤x i by omega)
      · rw [Function.update_of_ne eq]; exact low a
  have done : box (fun _ => 1) (fun _ => 13) := by
    refine divideBox _ _ 0 7 ?_ ?_
    · refine divideBox _ _ 8 7 ?_ ?_
      · refine divideBox _ _ 9 7 ?_ ?_
        · refine divideBox _ _ 1 7 ?_ ?_
          · refine divideBox _ _ 2 7 ?_ ?_
            · refine divideBox _ _ 7 7 ?_ ?_
              · refine divideBox _ _ 4 7 ?_ ?_
                · refine divideBox _ _ 6 7 ?_ ?_
                  · refine divideBox _ _ 5 7 ?_ ?_
                    · refine divideBox _ _ 3 7 ?_ ?_
                      · refine divideBox _ _ 0 4 ?_ ?_
                        · refine divideBox _ _ 8 4 ?_ ?_
                          · refine divideBox _ _ 9 4 ?_ ?_
                            · refine divideBox _ _ 7 4 ?_ ?_
                              · refine divideBox _ _ 1 4 ?_ ?_
                                · refine divideBox _ _ 2 4 ?_ ?_
                                  · refine divideBox _ _ 3 4 ?_ ?_
                                    · refine divideBox _ _ 6 4 ?_ ?_
                                      · refine divideBox _ _ 5 4 ?_ ?_
                                        · refine divideBox _ _ 4 4 ?_ ?_
                                          · refine divideBox _ _ 0 2 ?_ ?_
                                            · refine divideBox _ _ 1 2 ?_ ?_
                                              · intro low high
                                                apply search_boxes x _ leaf valid (branch 534 (branch 536 (readBlock
                                                  0x2181021a1021d870798787986e0b1020d1021329e0f29c4082c408344029e1c8787986e0d1020c1e60b1021283c3f7d5f583440830791021e86e0b1020c1e60d1021483c3c29ca782c40830791021b82c408344010040)
                                                  (branch 537 (readBlock
                                                  0x2181021c874798787986e0c1020d1021045a1245840830408344045a1d8787986e0d1020b1e60c102138403e7d5f58344082c791021e86e0c1020b1e60d102148403c459168304082c791021b830408344010040)
                                                  (readBlock
                                                  0x21e87479870798621b850a782c4083040838a71020b1020c100a786e0b1e60c1e4791e61c874798621b8304082c408347984a0e0fd1645a0c1020b1007986e0d1e60c1e4791e61d8621b82c40834798304083a130f8a729e0b1020c1007986e0d1e60b1e4791e61886e0b1020c1004010040)))
                                                  (branch 535 (branch 541 (readBlock
                                                  0x2198684086ca7874a78720b1020e102141e60c1e44082c40838401e61a86d16871168760e1020c102141e60b1e44083040838401e61c86d168747983079850791021d86ca78507982c791021b850a7838a710040)
                                                  (branch 536 (readBlock
                                                  0x21a1021b874a78720e1020b1020f29e118303f459168384083ca71021d8720b1020e1020f29e0c84c381e47982c4083ca71021c8384082c4010040)
                                                  (branch 537 (readBlock
                                                  0x21b871168760e1020c1021045a0b8443e29ca7838408304045a1c8760c1020e1021045a0b848381e47983040841161021d838408304010040)
                                                  (readBlock
                                                  0x21b8721d83a0b1020c102111f61284c75458a782e0c102134da12845351e4a7832122de13844b51e516846137d5f57d60c8384082c4045a0e82c40459168760b838408304029e0e8304029ca71021d8720b83040838401e60c838401e47910040))))
                                                  (branch 541 (branch 540 (readBlock
                                                  0x21c1e61986ca786a0b1e61329e141e60c83d881004082c798507929e1b86a141e61329e0b1e60c8447a459168507982c7929e1a8507982c791e479)
                                                  (branch 539 (readBlock
                                                  0x21a86d168660c1e61245a141e60b841881004083079849161e61b866141e60c1e61245a0b8447b29ca7850798307945a1985079830791e479)
                                                  (readBlock
                                                  0x21b8661a8460f7d6107d6140f20b8307c29d1682e0c1e6141e60f6584083e107d60c85186100a78520c1e5161020b850798307929e148307929ca786a0c8507982c7945a1482c79459161e61a8660b83079850791020c85079100401e479)))
                                                  (branch 539 (branch 540 (branch 536 (readBlock
                                                  0x21a86df58321045a1245a0b6d60f84db71007984a1045a130e20b83cb81e5f584e0f29e0b29df582e0f29c401021b84ca783ca7845f582e122dc791e60b84ca783ca71e61383ca71e479)
                                                  (readBlock
                                                  0x21a86e1245a1045a117d60c84d361e4798321245a104587984a10458791e61b84e127d6117d47984a117d4791e479))
                                                  (readBlock
                                                  0x21a86e1984116845f5849168320f658401021245a10459168660c841168491610210849161004045a1986e0b83221888408a0796d62884a24658b729cb783e228844029df545a0f84627888a77d5161e51610079))
                                                  (readBlock
                                                  0x21d8661b86a0f29e117d61329e1082da71004084ca783ca729e1a82e0f29e1329c4083e1329c40100a786e1a84e0b8a2211e62329d3688e11899b50f8400fa1188e267d43e458408320b886221007a45916458791021a8661b83e107d6117d440842117d4401004010040)))))
                                                  _ _ low high
                                                decide +kernel
                                              · intro low high
                                                apply search_boxes x _ leaf valid (branch 534 (branch 536 (branch 540 (readBlock
                                                  0x2188684086ca7878a78720b1020f102131e60d1e44082c4083c401e61a86df5871f587a0b1e6131e60f1020d100408344083c401e61b871f5878a784ca783ca71021e8707984c7982c791021c8347984c7910040)
                                                  (branch 537 (readBlock
                                                  0x2181021b871f587a0f1020d102107d60b8443c29ca783c40834407d61c87a0d1020f102107d60b848301e47983440841f51021e83c408344010040)
                                                  (branch 535 (readBlock
                                                  0x21b878a78720f1020b1020e29e118343f7d5f583c4082c4029e1e8720b1020e29e0f10214834301e47982c40838a71021c82c4083c4010040)
                                                  (readBlock
                                                  0x21b8721e82e0d1020f1021475611849d629c798360f102122be11850ab7d47983e111ee128506b7d4a7846124591645a0d83c4082c407d60f82c407d5f587a0b83c408344029e0f8344029ca71021e8720d82c4083c401e60b83c401e47910040))))
                                                  (branch 540 (branch 541 (readBlock
                                                  0x21c1e61b860a786a131e60b1e61429e0d8447a7d5f584c7982c7929e1886a0b1e6131e61429e0d8395a1004082c7984c7929e1a84c7982c791e479)
                                                  (branch 539 (readBlock
                                                  0x21a86df58620d1e6127d6131e60b841751004083479849f51e61b862131e60d1e6127d60b8447d29ca784c79849f51e61884c79834791e479)
                                                  (readBlock
                                                  0x21b8621a83a1045a1145a0b5d60d84d7d100a78421145a0d56a0b84d7a101f584e0b1e60d1e4a782e0d1e4a77d60b84c798347929e138347929ca786a0d84c7982c797d61382c797d5f51e61886a0d82c7984c791020b84c79100401e479)))
                                                  (branch 539 (branch 541 (branch 537 (readBlock
                                                  0x21886d1682e1429e0e29e0d55a12841551e440836107d6127d60e851521007984a107d6140c1168520e29d161021b84916841f58451683614558791e60d849f5841f51e612841f51e479)
                                                  (readBlock
                                                  0x21886e1429e0e29e1145a0b848af1e47982e1429e0e29c798520e29c791e61b8521245a114587984a11458791e479))
                                                  (readBlock
                                                  0x21a86e1884116849f5845168360e55840102127d6107d5f58620d841f5849f510210849f5100407d61886e0d84a2788079891f52be2082e230fd56458af82e2088c401f4a729e0b83a238804029d164591610079))
                                                  (readBlock
                                                  0x21e8621b86a0e29e1429e1145a0b8415610040850a7838a729e1a82e0e29e1429c4083a1429c40100a786a1b8421189a237d6224587a88a1489d5a0f0400f20d88e201015a1e4798461488a26458a71e4401e4401e61a8621b83a1045a114584084211458401004010040))))
                                                  (branch 535 (branch 536 (branch 537 (readBlock
                                                  0x21b874a7878a78720e1020f1021045a11458408384083c4045a1d878a78720f1020b29e0e10213840387d5f583c4082ca71021e8720e1020b29e0f1021484030459168384082ca71021c8384083c4010040)
                                                  (readBlock 0x21e874a786ca78720b29e0e29ca729e1b874a78720e29e0f29ca729e1d8720f29e0b29ca729c40))
                                                  (branch 541 (readBlock
                                                  0x21b874a786a1c45a0e29e11458a78721429e11458a729e1d8721a8507982ca784c7983a122a11645a141e60b29c7986a1429e0b29ca729e1a8720e850a782ca745a1482ca74591629ca7)
                                                  (readBlock
                                                  0x21a86e1c8761145a1045a127d60e84d3629ca7845168411645a1d83a1145a10458a784610458a729d168721d82e138a2211e62329d3688612895750e0400e20e88e20100a84591683a1088223101167d4797d4401021b8761c84e117d6127d4a7846127d4a729ca729c79)))
                                                  (branch 536 (branch 540 (readBlock
                                                  0x21b878a786a1c7d60f29e1329df58721329e117d4a729e1e8721a84c7982ca78507983e122a1f57d6131e60b29c7986a1329e0b29ca729e1a8720f84ca782ca77d61382ca77d5f529ca7)
                                                  (readBlock
                                                  0x21b87a1a8721145a107d61245a0f8519629ca783e117d6107d4a7846107d4a729e1c8521145a12458a784612458a729ca786a1c845f5841f57d5f529e1a8721e842128962045a217d4a88821489d880c0400c20f886221018829c7982e1489e201e4a70c0401e44010079))
                                                  (readBlock
                                                  0x21d87a1b8721a84c798451685079849161e6131e6141e51686a1329e1429ca729e1c86a131e6141e4791e47986e1c86a127d6117d5f57d4a71e61e86e1c86a1145a1245916458a71e516))))
                                                  _ _ low high
                                                decide +kernel
                                            · refine divideBox _ _ 1 2 ?_ ?_
                                              · intro low high
                                                apply search_boxes x _ leaf valid (branch 534 (branch 537 (branch 539 (readBlock
                                                  0x2188644086d1687916876101020d1e6121e60c1004083040840401e61986df5875f587a0c1e610102121e60d1004083440840401e61b875f58791684916841161021e8747984879830791021d834798487910040)
                                                  (branch 536 (readBlock
                                                  0x2181021b875f587a101020d1020f7d60c8443c4591684040834407d61d87a0d1020f7d6101020c84c201e4798344083df51021e834408404010040)
                                                  (branch 535 (readBlock
                                                  0x21b87916876101020c1020e45a118343e7d5f5840408304045a1e8760c102101020e45a14834201e47983040839161021d830408404010040)
                                                  (readBlock
                                                  0x21b8761e8320d10210102147961184de745879836101021347a118511a7d479842111ea138505a7d51684e1129ca729e0d84040830407d610830407d5f587a0c840408344045a1083440459161021d87a0d83040840401e60c840401e47910040))))
                                                  (branch 539 (branch 540 (readBlock
                                                  0x21e1e61986df58620d1e6121e6137d60f830f51004083479848797d61b862121e60d1e6137d60c8447d459168487984df51e61884879834791e479)
                                                  (branch 541 (readBlock
                                                  0x21886d168660c1e61445a121e60d838eb10040830798487945a1b866121e61445a0c1e6118347b7d5f584879851161e61984879830791e479)
                                                  (readBlock
                                                  0x21b862198360c1e6121e60f3ae0e844ef101f5832121e60e3d60f844f71011683a0f29e1129d1683e1129df545a0c848798347945a1283479459168660d84879830797d612830797d5f51e6188660c83479848791020d84879100401e479)))
                                                  (branch 535 (branch 536 (branch 538 (readBlock
                                                  0x21e874a7838a7844a78511683e0c39c401021d83ca7844a784df583a0d39c401020e83ca7844a71020f844a710040)
                                                  (readBlock
                                                  0x21d87a1383df5835f58502083a0c480a71e61483916831168360f7847929e0d83df5830e71020c83916100408360f7d6137d44083e137d4401021e8320e45a144584083a144584010040))
                                                  (readBlock
                                                  0x21e86e1d850a783916844a78321339c791e61445a0e459168760c85116839161e614839161e47945a1b8760d8321f890408987939e2483a28478f57d4e784e2687c797d4a729e0c83a2487c40458a729ca710040))
                                                  (readBlock
                                                  0x21d87a1986e1329e0f7d61129e0d850e71e479836137d60f7d47984e0f7d4791e61b84e1429e1129c798521129c791e4798661b84df583df57d5f51e61986e1e83e1189e247d62229c7b88a14898eb0f0400f20d8921f100eb1e4798461488a2729d161e4401e44010079))))
                                                  (branch 535 (branch 537 (branch 536 (readBlock
                                                  0x21b8791687116876101021129e0e1020f29c40838408404029e1c87916876101020c45a0e1020f848387d5f5840408384045a1e8760e102101020c45a1483c2029ca783840831161021d838408404010040)
                                                  (readBlock 0x21e8711686d168760c45a0e4591645a1b871168761045a0e4591645a1c8761045a0c4591645840))
                                                  (branch 541 (readBlock
                                                  0x21b871168661d29e0e29e1129d168761429e1129d1645a1c8761985079831168487983a133e4a729e141e60c458798661445a0c4591645a198760e851168311629e148311629ca745916)
                                                  (readBlock
                                                  0x21986e1d8721129e0f29e137d60e848b745916844a783ca729e1c83a1129e0f29d168460f29d16458a78721d84a0c8a2211e624458b788613894f50e0400e213886257d43829c4083a0c8921f100f529ca729c401021b8721d84a117d6137d516846137d5164591629c79)))
                                                  (branch 537 (branch 539 (readBlock
                                                  0x21e86d168761984879831168507984e10461f57d6121e60c458798661245a0c4591645a1b8661d7d61045a117d5168761245a10459f545a198761084916831167d612831167d5f545916)
                                                  (readBlock
                                                  0x21e86e198761129e0f7d61329e10851a745916842117d60f7d5168460f7d51645a1d8521129e1329d168461329d16459168661d83e138961f29e217d51887e148998808040082108862210188458798321489a1f1e516080401e4401e61986e1d845f583df57d5f510116))
                                                  (readBlock
                                                  0x21c87a1b87619844a78507984ca7848791e6121e6141e4a78661245a144591645a1d866121e6141e4791e47986e1d866117d6137d5f57d5161e61e86e1d8661129e1329ca729ca71e4a7))))
                                                  _ _ low high
                                                decide +kernel
                                              · intro low high
                                                apply search_boxes x _ leaf valid (branch 534 (branch 536 (branch 537 (branch 535 (readBlock
                                                  0x21b871f5875f587a0e29e1129e0f102101004083c408404029e1c875f587a101020d7d60f1020e84830459168404083c407d61d87a0f102101020d7d6138382029ca783c40840407d61e83c408404010040)
                                                  (readBlock 0x21b871f5875f587a107d60f7d5f57d61c875f587a107d60d7d5f57d61d87a0f7d60d7d5f57d440))
                                                  (branch 540 (readBlock
                                                  0x21c86df587a1884c79835f58487983e143e4a729e131e6121e5f5862137d60d7d5f57d61b8621e29e0f29e1129df587a1329e1129df57d61887a0f84df5835f529e13835f529ca77d5f5)
                                                  (readBlock
                                                  0x21886e1e8721129e0e29e1445a0f848af7d5f5844a7838a729e1c83e1129e0e29df58460e29df57d4a78721e8361289e201e6247d4af88214894eb0c0400c20f8921f100eb29ca785212882254583029ca7100401021b8721e84a1145a14459f584614459f57d5f529c79)))
                                                  (branch 537 (branch 539 (readBlock
                                                  0x21b875f58621e45a1045a127d51687a1245a107d5167d61d87a188487984c79835f5842145e51645a121e6131e5f5862127d60d7d5f57d61887a10849f5835f545a12835f5459167d5f5)
                                                  (readBlock
                                                  0x21d86e1887a1129e0e45a1429e138411e7d5f58421145a0e459f58460e459f57d61e84e1129e1429df58461429df57d5f587a188361088e20102267d55a89a1387d794791647a1389a1f1e51e29ca783a148961f29d16080401e4791021886e1e84516839164591610116))
                                                  (readBlock
                                                  0x21c8761b87a18844a784c79850a7848791e6121e6131e4a7862127d6137d5f57d61e862121e6131e4791e47986e1e8621145a1445916459161e61d86e1e8621129e1429ca729ca71e4a7)))
                                                  (branch 535 (branch 536 (branch 537 (branch 538 (readBlock
                                                  0x21c875f58791684516841161021d878a783ca7844a71021e844a7838a710040) (readBlock
                                                  0x21c8761e83a0f10210102147c61284df9458a783e1010213462148490829df5842122a213850887d51684a141e4791e60f84040838407d610838407d5f587a0e8404083c4045a1083c40459161021d87a0e83c408404029e0f8404029ca710040))
                                                  (readBlock
                                                  0x21b87a1d29e1c844a7838a7458a78761c844a783ca77d4a729e1d87a1c84e141e6121e4a7852121e4a729ca729ca7))
                                                  (readBlock
                                                  0x21a86e1e871168761129e0e458a745a1c8761145a10459f5459168721e876128507984c7945a1484c79459164591629e1b87a1c8761129e1429c79458a77d479))
                                                  (readBlock
                                                  0x21986a1b8721d7d61e84516841f5459f58761e844a783df529df57d61c8761e84a131e6141e5f584e141e5f57d5f5458a786e1d8721e844a784ca71e5f529d161e61b8721d87a1a84516849161e4797d51629c79)))
                                                  _ _ low high
                                                decide +kernel
                                          · intro low high
                                            apply search_boxes x _ leaf valid (branch 539 (branch 541 (branch 533 (readBlock
                                              0x2158747985c798621a45a1b4587986a1b458791e61a8611686d1685e1d1e4791e617874798621b458791e61b861161e479)
                                              (branch 538 (readBlock
                                              0x21d85e151e61a86116849f584c7945a121e614458798621a45a15850a784c7945916856141e6124587945a18869168561445a12845165595645a1a85e1245a14845165595645956)
                                              (readBlock
                                              0x21d85e151e61a84879852131e5795e479856188507984a131e5795e4795e61585e1886a1285151835755d61482d5a569565495556571)))
                                              (branch 533 (branch 537 (readBlock
                                              0x2178621b45a158747983040841161e60c45a121e4798561d1e60c1e6124587986e1d849f583479459161e61886d168560c45a12841164d93645a1b8761245a0c841164d93645936)
                                              (readBlock
                                              0x2178561d1e6188307984a0d1e47d1f4798761b848798320d1e47d1f4791f61886e1d8561283035845754da0c82c3e0f83e1d43d0d935))
                                              (readBlock
                                              0x21d85e1586a1b8617584975834791e61883479849755e47986e1884c79849751f4791e61a86e127d610459165d47d86e1a8621584516849754d9164d9754da1a86e1885e15841168497555916459565d47d)))
                                              (branch 541 (branch 533 (branch 535 (readBlock
                                              0x21586a1b45a17874798304082c7945a0c45a141e479876171e61b850a782c794587985e0c1e6144587945a1a86d1685e0c45a14839164791e45a1b8761445a0c839164791e4591e)
                                              (readBlock
                                              0x21585e1d1e61a830798520b1e47a1e8798761b850798320b1e47a1e8791ea178761b86a148301a8455a47a0c8343e0f83e4681e0e85a))
                                              (readBlock
                                              0x215876178621b8695a8515a82c791e61a82c798515a5e47986e1a84c798515a1e8791e61886e1429e0e459165687a8621b86a17839168515a559165595a1ea1b8621a87617845168515a479164591e5691e))
                                              (readBlock
                                              0x216856178761886a1b0fa0c0fa0b1e47986e0b1e60c0f87d1e61a86e0d1e60c0f87a1e4798621a83040841164583e0fa1886a1b8760e45a0c0f9364583e0f83e86a1886e178761045a0c0f91e459160f83e0fa1a8621b85e158760b8347984c7945a0e841160f83e5591e4d9791e87d)))
                                              _ _ low high
                                            decide +kernel
                                        · intro low high
                                          apply search_boxes x _ leaf valid (branch 556 (branch 532 (branch 540 (branch 541 (readBlock
                                            0x2168707985c798621929e1b29c798661b29c791e617870798661829e1b29c798621b29c791e61886ca7864a71e61b864a71e479)
                                            (branch 536 (readBlock
                                            0x21785a1c1e61886ca782c4083ca71e60b1e61329c798621b29e0b29e131e47986e1c84df58347929ca71e61886ca785a0b29e1383ca72dcb729e1b8721329e0b83ca72dcb729cb7)
                                            (readBlock
                                            0x21785a1c1e61882c7984e0d1e47d1f4798721b84c7982e0d1e47d1f4791f61c85a1b8620b84c358303f0fe13844f52dc3f2d4371d43d)))
                                            (branch 541 (branch 533 (readBlock
                                            0x21885e1c1e61986ca782c408307929e0b1e61429c798661b29e0b29e141e4798721b851168307929c7929e17870798660b1e614830791ec7b1e61c86e141e60b830791ec7b1e47b)
                                            (readBlock
                                            0x2188661b29e1782ca78520e29caf2bca786e1c850a782e0e29caf2bca72be1c85e1b8660b8502b8343f0fe14844eb2bc3f2ac2f1ac3b))
                                            (readBlock
                                            0x21685e1c8621986c3f82c3f830791e61b8307982c3f1f4798661b8347982c3f1ec791e6188660b1020e29ca70fc3f8621986e1c838a782c3f2dca70fc3f0fe198621b85e1c83ca782c3f2bca729c3f0fc3f)))
                                            (branch 540 (branch 541 (branch 539 (readBlock
                                            0x21b85a171e618864a785116844a71e6141e61329c7985e19860a784df5844a71e6131e61429c798661829ca729e1685c79862141e613848793e4f91e617866131e614848793e4f91e4f9)
                                            (readBlock
                                            0x21b8621929e16850a784e1129ce739ca78661784ca78521129ce739ca739e1685e1886613850e1834f53d614830eb3ace738ce53a4f1))
                                            (readBlock
                                            0x21b8661885e1c858f584cf5844a729e1683ca784cf539ca787216844a784cf52dca729e17872137d60d1e47939cb78721785a188487984cf51f4791f4f51f61787216866188347984cf53e4791e4f53d4b7))
                                            (readBlock
                                            0x21e86e1886616872173ae143ae1129ca785e0e29e143ace729e1c85e1129e143acaf29ca785a1c85116830791e4e72be1c85a17866121e6143ac7b1e47b3ac7b85a1c85e188660c1e6143acf91e4793aceb2be1785a1c86e198620c848798347929e0d8487929ca71ec7d3e4e72bcb7)))
                                            (readBlock
                                            0x21e872168561d1e6171e479876171e4791e61d856171e4791e4af8561d85a171e4791e47939e1585a178761c1e47d1f4351f47d))
                                            _ _ low high
                                          decide +kernel
                                      · intro low high
                                        apply search_boxes x _ leaf valid (branch 556 (branch 557 (branch 532 (branch 534 (branch 533 (readBlock
                                          0x218864408684087a1d1e61c1e4408721d1e44010219868408761c1e61e1e4408721e1e4401021c87479878791021d8787910040)
                                          (branch 540 (readBlock
                                          0x2198721e1e61a86040835f583c401e60d1e60b100408621a1021e82ca783c401e44086a0d1020b1e4401e61e870798620b1e60d84c795e5791e61c86a0d1e60b84c795e5791e579)
                                          (readBlock
                                          0x2198621a1021e82c408360f100300c04086a1c8344082e0f100300c0400c21c87a1886a0d82d51841f10c20b850a82a0302c1d15c559)))
                                          (branch 533 (branch 535 (readBlock
                                          0x21e86a191021c8747983116838401e60c1020b1e4408761c1e61982ca7838401e4798720c1e60b1004010219868408760b1020c838400e0381021a8720c1020b838400e03810038)
                                          (readBlock
                                          0x21e8721d1e61a8307982e141e588620798761982c79832141e588620796221a8661c8760c82db8849184620b83ca80e038661a84e0b8))
                                          (readBlock
                                          0x2188661a8761e870a882ca8838401021c83c4082ca80e04087a1c8384082ca80c0401021d87a0b29e131e4790e03087a1d8721a8507982ca85e4792a0a80e21d87a1c8661a84c7982ca8620791e4a82a030)))
                                          (branch 533 (branch 534 (branch 539 (readBlock
                                          0x21a862191021e8747983116840401e60c1020d1e4408661d87879835f5840401e60d1020c1e4408761e1e4791e61d878798660d1e60c848793e4f91e61e8620c1e60d848793e4f91e4f9)
                                          (readBlock
                                          0x21a862191021e830408361010020080408661d834408321010020080400821d87a188660c834e1839180820d83df108020481e13c4e9))
                                          (readBlock
                                          0x21a862198721e8751883118838401021d84040831180e04087a1d8384083118080401021c87a0c45a121e4790e0208721e87619848798311862079461180821e8721d8621985079831183e4791e4f946038))
                                          (readBlock
                                          0x2178661a8621c8761e7c60d7c60f1004087a101020d7c4301021d87a0f1020d7c420100408721d835f584c791e4300821d8721e862131e60d7c4f91e4f97c4308721d87a1a862121e60d7c5791e4795e5f10821d8721e8621986a148487984c791020f838400e0383e5796203808030)))
                                          (readBlock
                                          0x2158761e85a171e61c1e47985e1c1e4791e61785a1c1e4401e43885a1787a1c1e440100790c21687a1c85e1d1e4f93e4e13e4f9))
                                          (readBlock
                                          0x2168921c85e1587879874791021e874791e47987a15874791e4790e21585e1e87479100401e4201e61e8561d85e1c1e5795e5515e579))
                                          _ _ low high
                                        decide +kernel
                                    · intro low high
                                      apply search_boxes x _ leaf valid (branch 556 (branch 558 (branch 557 (branch 534 (branch 539 (branch 540
                                        (readBlock
                                        0x216878798547986a197d61b7d4798661b7d4791e615878798661b7d61a7d47986a1b7d4791e619869f586df51e61b869f51e479)
                                        (branch 537 (readBlock
                                        0x2168661b7d6158787983440841f51e60d7d6121e4798561e1e60d1e6127d47986e1e84916830797d5f51e61986df58560d7d612841f5755d57d61b87a127d60d841f5755d57d5d5)
                                        (readBlock
                                        0x2168561e1e6198347984a0c1e47b1ec7987a1b848798360c1e47b1ec791ee1e8561b8660d8482b83c3c0f212845966583c7582c1ac3b)))
                                        (branch 540 (branch 532 (readBlock
                                        0x21986a1b7d616878798344083df51e60d7d6131e47985a1e1e60d1e6137d47986e1e84ca783df51e5f51e6168787986a0d1e61382c791e87a1e61e86e131e60d82c791e87a1e47a)
                                        (readBlock
                                        0x21986e1a7d61e84df58360f7d5e5795f586a16835f584e0f7d5e5795f57961b86a1e85a0d84c1a8303c0f213851a71e83c1683a79c1c))
                                        (readBlock
                                        0x21585a1e86a1986c3c8343c82c791e61b830798343c1e8798661b82c798343c1ec791e61986a0d1020f7d5f50f03c8661a86e1e83df58343c755f50f03c0f21a8661b85a1e841f58343c795f57d43c0f03c)))
                                        (branch 539 (branch 540 (branch 538 (readBlock
                                        0x21e856161e619869f584ca7845f51e6131e6127d47985a1a865f584916850797d6121e6137d47986a197d5f57d619869f5856137d612845f56d5b57d61a85a127d613845f56d5b57d5b5)
                                        (readBlock
                                        0x21e85a151e61a8487984e141e588620798561984c7984a141e588620796221585a1986a13849b882da76221283196621886ddb66a198))
                                        (readBlock
                                        0x21e85a1586a1b8659684996830791e61983079849966207986e1985079849961ec791e61a86e1245a107d5f56207b86e1a86615845f584996755f5659966221a86e1985a15841f5849966d5f57d5966587b))
                                        (readBlock
                                        0x21d8561e85a1986e1a69e1369e0b1e47986a0b1e61369d881e61b86a141e61369c7a1e4798661b84ca783df57d5881ea1986e1a85a0f7d61369db57d5a769c7a86e1986a1e85a117d61369de57d5f569da76221e8561686e1a8660c82c79850797d60f841f50f03c1e87b621d5795b5)))
                                        (readBlock
                                        0x21d8561e872171e6161e47985e161e4791e617872161e4791e4b78721787a161e4791e47939e178561687a1c1e47b1ec2b1ec7b))
                                        (readBlock
                                        0x2178921c85a1d85479878791e615878791007987615878791e4790c21585a1d87879100401e4201e61d8561e85a1c1e588621b862188))
                                        (readBlock
                                        0x21c8922585a1e876171e6151e47985e151e4791e617876151e4791e5368761787a151e4791e479558791e61785a1587a1d1e47a1e81a1e87a))
                                        _ _ low high
                                      decide +kernel
                                  · intro low high
                                    apply search_boxes x _ leaf valid (branch 558 (branch 555 (branch 556 (branch 557 (branch 535 (branch 541 (branch
                                      538 (readBlock
                                      0x215874a7864a785a1a45a1c458a786a1c458a729e1a87116859168661d29ca729e19874a785a1c458a729e1c8591629ca7) (branch
                                      532 (readBlock
                                      0x21686a1c45a19874a78384082ca745a0e45a1429ca78661d29e0e29e14458a78761c8507982ca7458a745a19874a786a0e29e1482ca72a0a829e1d8721429e0e82ca72a0a829ca8)
                                      (readBlock
                                      0x21686a1c45a19839168520c45918461168721d8511683a0c4591846116462198761c86a1483808849884620e83c380e038420180a088)))
                                      (branch 538 (branch 536 (readBlock
                                      0x21a85a1c45a15874a7838408411629e0e45a1129ca78561d29e0e29e11458a78721d845f58411629d1629e15874a785a0e29e1183ca72dcb729e1d8721129e0e83ca72dcb729cb7)
                                      (readBlock
                                      0x21a85a1c45a158391684610459364d9168721d8451683a10459364d9164da158761c85a0e8443582c380e211849b54d8384d4360dcb5))
                                      (readBlock
                                      0x2198561d85a1a870388383883ca729e1c82ca7838382dca786a1c83ca7838382a0a729e1686a0e10210459160e03886a168721d8411683838461160e0380e21686a1c8561d83116838384d916458380e038)))
                                      (branch 538 (branch 541 (branch 539 (readBlock
                                      0x21d8661529e1a85916845f58491629e1129e14458a78561686916850798491629e1429e11458a786a164591645a1a859168661145a14849166599645a168561445a11849166599645996)
                                      (readBlock
                                      0x21d8561929e16850a78461329da769ca78661a844a78521329da769ca769e198561686a148458582d8862211841b5659886199569587))
                                      (readBlock
                                      0x21a8721687619855b5845b58491645a1584916845b54d9168661584116845b56591645a1d866117d61329ca74d9968661d8561683ca7845b569ca769db54da1d866158721684ca7845b52dca729cb76d4b7))
                                      (readBlock
                                      0x21e8561d866168721a622146220b29ca786a0b29e14621a729e1c86a1329e14620a829ca7872168507983116458a8622168721a8660c45a146219645988620a88721686a1d8661245a14621184591646188462198561d86a168720b83ca784ca745a0c849164603869ca82dd9646136)))
                                      (readBlock
                                      0x21e8561d8621b29e1929c7986e1929c791e61886e1929ca729c7b86e188761929ca729ca73e615862198761b29cb72dc352dcb7))
                                      (readBlock
                                      0x21e85a1c8921886d16869161e61b869161e479851160d61886e1a458a74587a86e188721a458a729d162a2168621a86e1c459364d8354d936))
                                      (branch 541 (readBlock
                                      0x21c8761b89223856168661a6221369e146219686a1265a14621a71e61986a1369e117d58829d8886a168661265a117d588459f5622141e5b584ca765a168561986988621886218886e1686a158659665996659966221b8761586616869a769da769da761588)
                                      (readBlock 0x21c8761b8661a85a156d5b56d5b56d5b8659a7))) (branch 545 (branch 541 (readBlock
                                      0x21685623892188761c8661a0e20b2a2146203886a0c46214620381e61986a0e0e20b29d1829c3886a198720c4620e100a8101160e21c8761986988621886218882ca74620c458a88621a8721987518461184611846218856198761a870a82a0a82a0a8020a8)
                                      (readBlock 0x21585a1886a198721d0e0380e0380e1b80e038)) (readBlock 0x188))) _ _ low high
                                    decide +kernel
                                · intro low high
                                  apply search_boxes x _ leaf valid (branch 554 (branch 558 (branch 556 (branch 555 (branch 557 (branch 538 (branch
                                    536 (branch 540 (readBlock
                                    0x215860a7878a785e1a7d61c7d4a786a1c7d4a729e18878a786a1c7d6177d4a7872177d4a729e1a871f585df529e1c85df529ca7) (branch
                                    535 (readBlock
                                    0x21a85e1c7d615878a783c40841f529e0f7d61129ca78561e29e0f29e117d4a78721e84516838a77d5f529e15878a785e0f29e11838a72bcaf29e1e8721129e0f838a72bcaf29caf)
                                    (readBlock
                                    0x21a85e1c7d61583df5846107d5d5755f58721e845f583e107d5d5755f57561e8561c85e1183c2b851562be0f82c300c0307582c2ac2f)))
                                    (branch 540 (branch 541 (readBlock
                                    0x21c8561829e17869f584c79849f529e1329e117d4a785e1a7d6137d61129ca78621a84516849f529ca77d618854a786a1129e13850a75695a29e1585e1329e11850a75695a29d5a)
                                    (readBlock
                                    0x21c85e1a7d61584df5846127d5755d5f586a18845f584e127d5755d5f55d6158621786a138457e82d7956a1183956559565f5765e95e))
                                    (readBlock
                                    0x21887a1586a1c85d5684556850a729e17838a784556568a787217850a7845562bca729e1c86a1145a127d5f52bd5686a1c85e15841f5845565d5f5559562be1c86a1787a15849f584556755f57d55655956)))
                                    (branch 540 (branch 536 (branch 534 (readBlock
                                    0x2158621e29e1a871f583c4082ca77d60f29e137d4a786a1c7d60f7d61329ca78721e84c7982ca77d5f529e1a871f58620f7d613835f57c5f17d61c87a137d60f835f57c5f17d5f1)
                                    (readBlock
                                    0x2158621e29e1a83ca784e0b29ca82a0a787a1c84ca783e0b29ca82a0a72a21c86a1e8621383c08851792a20f838300c030220287e410))
                                    (readBlock
                                    0x21587a1885e1c8697984d7982ca729e1a82ca784d79568a78721a850a784d792a0a729e17872131e60d7d5f5568a885e1c86a18835f584d795d5f55d5792a21c85e1a87a18849f584d797c5f57d5795e55a))
                                    (readBlock
                                    0x2198561887a1786a1c0c20f0c20b29ca78720b29e0f0c0af29e1a8720e29e0f0c0a829ca785e1a83c40841f57d4300c21786a1c87a0d7d60f0c1d57d4300c03086a178721887a107d60f0c1f17d5f50c0300c21a85e1c8621587a12841f5835f529e0d841f529ca75d5f17555a2a0af)))
                                    (readBlock
                                    0x21d8561e8661b29e1829c7986e1829c791e61986e1829ca729c7d86e1987a1829ca729ca73e6158661887a1b29caf2bc2b2bcaf))
                                    (readBlock
                                    0x21d86e1989217871f5869f529e1c869f529ca784df50ae1c85e1a7d4797d47a85e1c8661a7d4791e5f52a2178661a86e1c7d5d57542b755d5))
                                    (branch 540 (readBlock
                                    0x21c87a1b89222856178621a55a135e6145695686a135e6125d5561e61886a1155a1429d7529d5686a178621155a127d55a7d51655a127d55a84c7955a1585e1a861795e5795e57986e1786a15861755d5755d5755d61b87a188561a85d5a5695a5695a5f95a)
                                    (readBlock 0x21e8721b8621a8561755956559565595155956))) (branch 546 (branch 540 (readBlock
                                    0x217856228921987a1c8621a0c2135e60b2a03086a0d7c6135e4301e61886a0b2a20f1017929c3086a188720d7c60f100a8101f50c21c87a18869795e5795e57984c790c2131e4308661c86a18879f17c5f17c5f15e6198561887a1a870a82a0a82a0a8020a8)
                                    (readBlock 0x21585e198621a8721e0c0300c0300c1510c030)) (readBlock 0x179))) (readBlock
                                    0x22588a238921d87a1586ca7864a72a21b8621929ca729c0886e198621529ca729d362a21b8621e8661529ca729ca7658a829e11458a7845f529ca8))
                                    _ _ low high
                                  decide +kernel
                              · intro low high
                                apply search_boxes x _ leaf valid (branch 558 (branch 555 (branch 556 (branch 554 (branch 557 (branch 553 (branch 532
                                  (branch 535 (branch 536 (readBlock
                                  0x21685c408684087a1d29e1b29c4086e1d29c4010217868408761b29e1e29c4086e1e29c401021d86ca7878a71021b878a710040) (branch
                                  533 (readBlock
                                  0x21e86a171021b874a7839168304029e0e1020b29c4086e1d29e0e29e0b100408761782c798304029ca710217868408760b1020e830400f83e1021a86e0e1020b830400f83e1003e)
                                  (readBlock
                                  0x21e86e1d29e1a838a782e1429d5a568a78761782ca783a1429d5a568a756a1786a1b8760b8397e8347a0fa0e8411e0f83e5797a1f93e)))
                                  (branch 536 (branch 540 (readBlock
                                  0x21786e1e29e1a8584083df58344029e0f29e0b1004085a1a1021e82c798344029c4087a0b29e0f100401021e86ca785a0b29e0f84ca769da729e1b86a0f29e0b84ca769da729da7)
                                  (readBlock
                                  0x21785a1a1021e82c4083e0d1003c0f04086a1b83c4082e0d1003c0f0400f21e86e1686a0b83d858507a1ea0f841e50f03c1f1c561da5))
                                  (readBlock
                                  0x21685e1a8761e86c7a82c7a834401021b8344082c7a0f84087a1b8304082c7a0f0401021d87a0b1e61329ca70f83c87a1d86e1a850a782c7a69ca71e87a0fa1d87a1b85e1a84ca782c7a568a729c7a1e83c)))
                                  (branch 535 (branch 536 (branch 538 (readBlock
                                  0x21a85e161021d878a783df58404029e0f1020e29c4085a1e874a7839168404029e0e1020f29c408761e29ca729e1d878a785e0f29e0e844a739ce729e1e85a0e29e0f844a739ce729ce7)
                                  (readBlock
                                  0x21a85a171021e8384083e10100200804085e1d83c4083a1010020080400821e8761685e0e83ce18511e39e0f835e508020481e138ce5))
                                  (readBlock
                                  0x21a85a1786e1e8751e8391e830401021d840408391e0f84087a1d830408391e080401021b87a0e45a1129ca70f82086e1e87617844a78391e568a74791e0821e86e1d85a17850a78391e39ca729ce74783e))
                                  (readBlock
                                  0x21985e1a85a1b8761e7960f7960d1004087a101020f7943c1021d87a0d1020f794201004086e1d83df5844a729c3c0821d86e1e85a1329e0f794e729ce77943c86e1d87a1a85a1129e0f795a729ca769de50821685e1a87a1b87610830408344029e13850a70f83c0f0200f8e769d5a)))
                                  (readBlock
                                  0x2198561886e1d29e1e29c408761e29c401021d86e1e29ca729c3c86e1d8621e29ca729ca70821886e1e8561d29d5a5697e5695a))
                                  (readBlock
                                  0x2158821e8621d864a786ca71e61986ca7100a78761986ca71e4790f2198621d86ca71004029c3e29e1887a1b8661d29ce739ce139ce7))
                                  (readBlock
                                  0x2188922087a1b8561929e1d29ca78661d29ca729e158661d29c4029c208661586e1d29c40100a70f8a729e1e8561d8661b29da769d8569da7))
                                  (branch 543 (branch 541 (readBlock
                                  0x218856248861686e1d85e1a0fa0b1ea145683e86a0e47a145683e29e1a85e0c0fa0e4587a4583e85e1a8760c0fa0b1e51e100790fa1b876178695a5695a5695a839161ea1429c3e85a1a86e178751e4791e4791e47a16856178761b8687a1e87a1e87a0687a)
                                  (readBlock 0x2158621685e1a86e1d0f83e0f83e0f97e0f83e)) (readBlock 0x15a))) (branch 546 (branch 544 (branch 540
                                  (readBlock
                                  0x2158821e8921b8661785a1a0f21369e0b1e83c86a0f7961369c3c29e16869a769da785e168687a1e87a1ea178661686a0b1ea0d101a71e43c1e9a784ca70f2178661a85a1b83de5834401e8407d43c1e9a784ca70f2178661b86a16879e5795e5795e5069a7)
                                  (readBlock 0x2158661786a1686e1e0f03c0f03c0f1850f03c)) (readBlock 0x1a7)) (readBlock 0x7a))) (readBlock
                                  0x2208861588a238921d87a1685e19102181004086219100406221786618100405684085e1985840100401021686219100401004082c403860b1e44082c79102168621a85e1910020080e10802082ca71020b29c40))
                                  _ _ low high
                                decide +kernel
                            · intro low high
                              apply search_boxes x _ leaf valid (branch 554 (branch 556 (branch 553 (branch 557 (branch 555 (branch 558 (branch 559
                                (branch 536 (branch 534 (branch 537 (readBlock
                                0x21585840860408761b7d61c7d44086e1c7d4401021b871f5875f586216100401021d871f585a1810040102168604010040) (branch 532
                                (readBlock
                                0x21d86e1c7d6188584083ca782c407d60f7d60d1004087216860408347982c407d60d7d60f1004085a181004010216860408720d1020f82c400fc3f1021886e0f1020d82c400fc3f1003f)
                                (readBlock
                                0x21d86e1c7d61883df5836137d4f53d5f587216835f583e137d4f53d5f53d61b8721885a0d83cff8487d1f60f838b70fc3f2fc7f3dcfd)))
                                (branch 537 (branch 535 (readBlock
                                0x21b856161021d871f583ca7845f51020f102107d44085a1c875f584116838407d6101020f7d4408721d7d5f57d615858408760f10210838400e03810216872101020f838400e03810038)
                                (readBlock
                                0x21b8761c7d61583df5842117d5b56d5f587216841f583e117d5b56d5f56d61585a1c8760f841b884cb72de10831360e0386d9b72e138))
                                (readBlock
                                0x2188561686e1d870b783cb782c401021c8384083cb70fc408761c82c4083cb70e0401021b8760f29e117d5f50fc3886e1d87216845f583cb73d5f52dcb70e21d86e1c8561684df583cb76d5f57d4b72dc3f)))
                                (branch 537 (branch 534 (branch 533 (readBlock
                                0x21c856181021d86df583479830407d60d102107d4408621b875f584116830407d6101020d7d44086e1d7d5f57d615860408760d10210830400f83e1021886e101020d830400f83e1003e)
                                (readBlock
                                0x21c86e1d7d618841f5836127d5755d5f587615835f5842127d5755d5f55d61d86e158620d8417e82c7d0fa10839360f83e1f93e5f576))
                                (readBlock
                                0x2168621586e1c8753684136830401021d83840841360f8408721d83040841360e0401021b8721045a127d5f50f8388721b87615849f5841366d5f54d9360fa1b8721d86215845f5841365d5f57d5364d838))
                                (readBlock
                                0x217856168621d8721b1f60d1f60b1004086e0b1020d1f43e1021c86e0c1020d1f43f100408721d83479849f57d43f0fa1d8721b862137d60d1f5757d47d1f43f8721d86e16862127d60d1f4f57d5f51f47d0fa1585a1886e1c87613845f5849f510211849f5100400fc3e0e1b55d4f5)))
                                (readBlock 0x2198621585e1a102161004086a16100401021a85e1610040100e785e1a85616100401004069e1a86216856171003e0f97e0f83e))
                                (readBlock
                                0x21789a1686a1586440860401021986040100408561986040100403d61986a15860401004010175102198561885a1a100380e1b80e038))
                                (readBlock
                                0x22685e1d89619869f58721b7d4797d61c86a1b7d4791e43e835f56e21a8661c86df5100407d43f86a1c86e1d865f56d5b56e1b56d60d101f5))
                                (branch 545 (branch 532 (readBlock
                                0x21985e1d8962685a1886e1c0fe0b0fe0f2dc7d8720b0fe0d1f4b71021c86e0d1f6133d43f1e43f86e1c8620f2de137d43f7d4a70fe0b100f582c403d61885a1b8703f0fc3f0fc3f8761886e16870b72dcb72dcb70fe1d85e168721886c7d1f47d1f47d0d43f)
                                (readBlock 0x2178661d8721b85a183d4f53d4f53d4ff1f4b7)) (readBlock 0x2137d43f))) (readBlock
                                0x2248961988a2685e1d8561a7d61b7d5f5869f57d61a86e1c7d4401003f86e1d86a1c7d4a729df50e20f7d57e7d61d85e1c86e1a7d5755d57e5d57583c407d60f29df5))
                                (branch 543 (branch 549 (branch 547 (branch 534 (readBlock
                                0x22588a1d8561c85a1a8621b0fa0c0fa0d1f53686e0d1f6125d43e1e61886c7d1f47d86a1b861755d5751f61686a1886c3e0f83e0f97e8721a85a1b862104da127d43e7d43e5d47d0fa1686a1c8621586e0c0fa104587d101160f83e1f575834794da0c10175)
                                (readBlock 0x2168721a86e188561d4d9364d9364d8350f936)) (readBlock 0x7d)) (readBlock 0x3e)) (readBlock 0x175))) (branch
                                546 (branch 545 (branch 548 (branch 547 (branch 543 (readBlock
                                0x22686a1886e198561d872160e20f2de116d43885a0e0e20f2dd3629e168720e0e210458b71003887216876104da117d438459f50e2168721d855364d9364d936866168561d870380e0380e0380e21986e1c87615859b56d5b56d5b56e1368661b862158761c858b72dcb72dcb72dc380d60e101b5)
                                (readBlock 0x2117d438)) (readBlock 0xb7)) (readBlock 0x38)) (readBlock 0x1b5)) (readBlock 0x136))) _ _ low high
                              decide +kernel
                          · intro low high
                            apply search_boxes x _ leaf valid (branch 561 (branch 553 (branch 555 (branch 556 (branch 554 (branch 557 (branch 558
                              (branch 559 (branch 533 (branch 535 (branch 537 (readBlock
                              0x21585c408644087a1b45a1c4584086e1c458401021b871168791686617100401021e8711685e1910040102178644010040) (branch 532
                              (readBlock
                              0x21e866171021b87116838a782c4045a0e1020c4584086e1c45a0e45a0c1004085e1c8307982c404584045a17864408720c1020e82c400fc3f1021986e0e1020c82c400fc3f1003f)
                              (readBlock
                              0x21e86e1c45a198391683214458eb3ad16872178311683a14458eb3ad163ae178661b8720c838ff8347b0fe0e83caf0fc3f3bcfb1fcbf)))
                              (branch 537 (branch 539 (readBlock
                              0x217856191021e86d16830798344045a0c10210458408661b87916841f58344045a101020c4584086e1e4591645a1e86d168560c45a10849166599645a1b8661045a0c849166599645996)
                              (readBlock
                              0x217856191021e830408420d1003c0f0408661b840408320d1003c0f0400f2158661b87a0c841858507b1ee1083dd50f03c655861f1c5))
                              (readBlock
                              0x21585e198721e86c7b8307b82c401021b834408307b0fc4087a1b82c408307b0f0401021c87a0c1e612459160fc3c87a1c86e19851168307b659161ec7b0fe1c87a1b85e19849168307b3ad164587b1ec3c)))
                              (branch 535 (branch 537 (branch 538 (readBlock
                              0x219856171021e87116838a7845161020e102104584085e1c87916841f583c4045a101020e458408721e4591645a1e871168560e45a10845165595645a1c85e1045a0e845165595645956)
                              (readBlock
                              0x219856171021e838408420f100300c04085e1c8404083a0f100300c0400c21e8721585e0e84151850af2be10835d50c0302c1d154955))
                              (readBlock
                              0x2198561786e1e870af838af82c401021c83c40838af0fc4087a1c82c40838af0c0401021b87a0e29e14459160fc3086e1e8721784516838af3ad162bcaf0c21e86e1c8561785116838af55916458af2bc3f))
                              (readBlock
                              0x21a866178561b8721e756107560d1004087a0f102107543c1021c87a0d10210754301004086e1c841f5845164583c0c21b8721e8561145a107559645996754308721b87a178561245a107555645916559d50f21585e198721b87a0d83c4082c4045a11851160fc300fc300f156658eb)))
                              (readBlock 0x2188661585a1a102171004086a17100401021a85a1710040100e785a1a85617100401004055a1585a178661a1003c0f1850f03c))
                              (readBlock
                              0x21689a1786a1885440864401021586440100408561886440100403ae1886a158644010040101881021786a1985618100300c1510c030)) (branch
                              532 (readBlock
                              0x2168621e8962685e1986e1c0fe0b0fe0e2bc7b8720b0fe0c1ecaf1021c86e0c1ee144583f1e43f86e1c8660e2be144583f458a70fe0b100eb82c403ae1985e1b8703f0fc3f0fc3f87a1c85e1986c7b1ec7b1ec7b0fe1e8621986e17870af2bcaf2bcaf0ac3f)
                              (readBlock 0x2168621e8721b85e193aceb3aceb3acff1ecaf))) (readBlock
                              0x2248961885a2687a158661b45a1a459168691645a1a4591686a1b87116100400fe0e4598586e1e86a1c458a729d160c21e85a1c86a1b4599665985659968384045a0e29d16))
                              (readBlock
                              0x22489a16886258621e8561c45a1a459168691645a1a8721b458401003f8721e86a1b458791e5160f20c4595145a1887a1b86a1c4595655951559568304045a0c1e516))
                              (branch 544 (branch 549 (branch 547 (branch 533 (readBlock
                              0x22588e1587a1c85e1a86e190f21265a0c1ec3c8660d0f20c1ed961e61986c7b1ec7b86a1b86596659961ee1786a1986c3c0f03c0f18585e1a8721986e0d0f2107d47b1003c0f07b65a1c86a1786e1987a1265a107d43c7d5160f1961ec3c830797560c1e5d5)
                              (readBlock 0x2178721a86e198561e755d5755d57542b0f196)) (readBlock 0x7b)) (readBlock 0x3c)) (readBlock 0x196))) (branch
                              545 (branch 546 (branch 548 (branch 547 (branch 544 (readBlock
                              0x22686a1986e188561e85e1c0c20f0c20e2bd568721155a0e2bc3029e178720f0c2107d4af100308721787a1075611458307d5160c2178721e855d5755d5755d5862178561e870300c0300c0300c21886e1c87a1585d565595655956545568621b8661587a17870af2bcaf2bcaf2bc300ae0e29dd5)
                              (readBlock 0x20e29dd5)) (readBlock 0xaf)) (readBlock 0x30)) (readBlock 0x156)) (readBlock 0x1d5))) (readBlock
                              0x22488222886238562589a1a85a18102171019685e19101561021785a181003f0fc3f1004086a16862178644010040100403fe104584084116102107d440841f51003f))
                              _ _ low high
                            decide +kernel
                        · intro low high
                          apply search_boxes x _ leaf valid (branch 553 (branch 555 (branch 557 (branch 554 (branch 556 (branch 558 (branch 559
                            (branch 560 (branch 561 (branch 538 (branch 537 (branch 539 (readBlock
                            0x21887916859168661d7d6177d51685e1d7d51645a19875f585df585a1e4591645a168791685e1d7d51645a1d85df545916) (branch 536
                            (readBlock
                            0x21885e1d7d6168791684040839167d6107d6114591687a1645a1d844a7839167d51685a1045a117d5167d617875f585a107d61183df5795e57d61d87a117d61083df5795e57d5e5)
                            (readBlock
                            0x21885a1e45a17841168460e4591e4791687a1d845168420e4591e4791647a1e85a1d85e118401a850e739e10830200802079c1c4681e))) (branch
                            539 (branch 540 (readBlock
                            0x21e85a1845a17865f58487984df545a1245a117d51685e197d6127d6114591686219844a784df5459167d61985df5862117d61284df53d4f57d61785a127d61184df53d4f57d4f5)
                            (readBlock
                            0x21e85a1845a178491684614458eb3ad16862198451684a14458eb3ad163ae168621985e12844ff834f93d61183ce739ce73dcfd3ecef))
                            (readBlock
                            0x219876178621e858e7844e784df57d61683df5844e73d5f587a1684df5844e7795f57d61e8621129e144591639ce78621e85a1783916844e73ad1639ce739e1e862168761785116844e747916458e739ce7)))
                            (branch 539 (branch 537 (branch 534 (readBlock
                            0x2168621e45a19875f584040831167d61045a127d5168661d7d6107d612459168761e84879831167d5f545a19875f5862107d612835f57c5f17d61d87a127d610835f57c5f17d5f1)
                            (readBlock
                            0x2168621e45a198411684a0c459184611687a1d849168420c45918461164621d8661e862128400884cf93e6108382008020420187e410))
                            (readBlock
                            0x21687a1885e1d864f9848f98511645a1983116848f93ad168761985116848f94611645a1d85e121e6137d5f53e4eb85e1d86618835f5848f93d5f53d4f93d61d85e1987a1884df5848f97c5f57d4f93e4eb))
                            (readBlock
                            0x21a85a1887a178661d082100820e459168760c45a100811e45a198760e45a10081184591685e1984040835f57d420082178661d87a0d7d610081e57d42008020866178761887a0f7d610081f17d5f508020082168621e85e198760f835f584df545a0c83916080203ad1e460f5795f1)))
                            (readBlock 0x21a85e1986e1c7d61d7d4408721d7d4401021c86e1d7d5167d43e86e1c8661d7d516459f50e21c85e1d8661b7d4f53d4ff3d4f5))
                            (readBlock
                            0x21a85a188a21b87116879161021c8791610040841163fe1c86e1e459164583c86e1c8621e45916459160c21b8621e87216458eb3acff3aceb))
                            (branch 537 (readBlock
                            0x2198621b89e2885a178761e082100820f794e787a0e47a10080e71021e8761139e0e45820458208761787a0f7961129c207d4a70820f7d51e8404039e1685e1d87820080200802086e1d85e1e859e5795e5795e50821b8621e85a1d85d1e4791e4791e06820)
                            (readBlock 0x2188661b8761e85a1739ce739ce739ce139ce7))) (branch 549 (branch 537 (readBlock
                            0x21685e278a21c862198761e082100820d7c4f987a100820c460f91021e876123e60c45820458208761987a123e60d7d4207d479082188661d878200802008020835f546210100f98721887a1d8651846118461180821c85e198761e861f17c5f17c5f102020)
                            (readBlock 0x21685e1c8761e862193e4f93e4f93e4e13e4f9)) (readBlock 0x20))) (readBlock
                            0x2268962889e1686a18871168791647a1c87a1b458794581a8721e86e18458791e47d47a1c86e1a87a1845916459165e51e45a127d516848794591e))
                            (readBlock
                            0x22589a2889e238621a86e1645a1c87916458a78721e85916021184621b87a1c8591629ca72dd1886e1c86a1e8591645916459a74611645a117d516844a745918))
                            (branch 551 (branch 549 (branch 548 (branch 550 (branch 544 (readBlock
                            0x2238761b8721e8621685e1939e123e6143ace78661139e143acf545a1985e1139e137d4eb29ce785e16866123e6137d4e71e5f539e1786616860f53d4f53d4f587a188661685ce739ce739ce739e1e8721685e18864f93e4f93e4f9384f586e1c87a1686217864eb3aceb3aceb3fce73ae14458f5)
                            (readBlock 0x214458f5)) (readBlock 0xeb)) (readBlock 0xf9)) (readBlock 0xe7)) (readBlock 0xf5))) (readBlock
                            0x226886248962788e288721685e1a86df5875f57d61d86df51e47b86a1b875f5459187d61b876177d5f57d5f585e1a86e1d865f5069e5795e5795f5849f506a12459f5848797d6121e5f5849167d5e5))
                            (readBlock
                            0x22589e2389a248862888a1b8721a875f5865f545a1d865f57d4af87619869f529d1e7d61986a1c876177d4087c5f17c5f17d5f5845f50221129df5844a77d611459f5845167d5f1))
                            _ _ low high
                          decide +kernel
                      · intro low high
                        apply search_boxes x _ leaf valid (branch 544 (branch 550 (branch 549 (readBlock
                          0x2238922587e208a21c87617865f586df51e61b87a151e5f57d47985e1686a151e5f51e5f51e61d85e15866161e5f51e5f51e47985e1c8761a7d5f57d5f56d61d85e1c86df57d5f57d5d5872178761b7d5f57d5f5796178721d854791e4791e5888761c85e1e1e4791e4791ee1c87617858791e4791e47a)
                          (readBlock 0x217876198561a86e168783c7d5f51e4797947a0f1a7)) (readBlock 0x21c85e1a85a1587a1b8643c1e4797d5f57547b6583c))
                          (readBlock 0x21d8721b87a1585a19869881e4797d5f56d58869d96)) _ _ low high
                        decide +kernel
                    · intro low high
                      apply search_boxes x _ leaf valid (branch 542 (branch 550 (branch 551 (readBlock
                        0x2218822688a23896158761e85c798587929e17866161e4a71e4a787a168621c1e4a71e4a71e61d87a1b872171e4a729c791e4798561d87a161e4791e4793e61e87615870791e4791e47d8761e8561c1e4791e4791ee158761e860a729ca729ce78761587a1b29ca729ca72be1e8761586ca729ca729cb7)
                        (readBlock 0x21d856178661c85a1886c3f1e47929ca71f4b73d43f)) (readBlock 0x21e856168621c85e1986c3f1e47929ca71ecaf3ac3f))
                        (readBlock 0x21d87a1b8721685e18864e71e47929ca739cf93d4eb)) _ _ low high
                      decide +kernel
                  · intro low high
                    apply search_boxes x _ leaf valid (branch 542 (branch 543 (branch 544 (readBlock
                      0x22488a238a22789a1785a1587079864401021c86a18100791e4408561d8661a100791e4401021585a1e86219100791e440100408561785a1810040100400821685e1586040100401003085e1585a1a10040100400e21685617870791e4791e57985e1585a1c1e4791e4796221585a17874791e4791e4f9)
                      (readBlock 0x21585a1e8621986a1d87038100401e479620382a118)) (readBlock 0x21585e1d8661886a1c87830100401e4795e4302a1f1)) (readBlock
                      0x21685e1c86a188661e87420100401e4793e420461f1)) _ _ low high
                    decide +kernel
                · intro low high
                  apply search_boxes x _ leaf valid (branch 543 (branch 551 (branch 549 (readBlock
                    0x22588a2489e1f886168721e86116854791e61786a151e5161e51687a158621d1e5161e5161e61e8721b876171e516458791e47987a168721b45916459164da1c87a1686d16459164591e85a1c87a1a459164591655a1e87216874791e4791e47d8721687a171e4791e4791ea1687a1c854791e4791e579)
                    (readBlock 0x21687a188561a86e1d85c3e459161e4794787a0f95a)) (readBlock 0x21c85a1a85e1886e158743e459161e4794d87d5d43e)) (readBlock
                    0x21c87a1d86e1585e18869561e479459165e5565d55a)) _ _ low high
                  decide +kernel
              · intro low high
                apply search_boxes x _ leaf valid (branch 542 (branch 545 (branch 546 (readBlock
                  0x220886248a22589e198621586ca7874a71021a86e16100a7100a7856178761a100a7100a7102158621687a17100a7100a710040862198561a10040100400f2158621985c401004010020866158621a10040100400fa1586219874a729ca729ce7862158661b29ca729ca769e198621586ca729ca729d5a)
                  (readBlock 0x2158621e85a1786a1d86c3e1004029ca75683e1e91e)) (readBlock 0x2158661d85e1686a1b8783c1004029ca769c3c1e9e5)) (readBlock
                  0x2188661b86a1785a1e874201004029ca739c20479e5)) _ _ low high
                decide +kernel
            · intro low high
              apply search_boxes x _ leaf valid (branch 551 (branch 548 (branch 545 (readBlock
                0x2268822489e1f88e1e86e1885916854a729e1c8761929d16458a7862168561c458a7458a729e1886e1986a1529d1629d1629ca787a1886e1c45916459164da1b87a188711645916459188621b87a1a459164591665a1e86e18874a729ca729cb786e1887a1929ca729ca72a21887a1b864a729ca729da7)
                (readBlock 0x21b87a1c87615866168698829ca745916659a76d588)) (readBlock 0x21887a16856198761c8683829ca745916460a80e188)) (readBlock
                0x21b8621a8661687215874384591629ca74d8b76d438)) _ _ low high
              decide +kernel
          · intro low high
            apply search_boxes x _ leaf valid (branch 550 (branch 546 (branch 548 (readBlock
              0x2218922687e228a21986e1d854a7871f529e1886a1529df529df58761585e1829df529df529e1b8761c87a1529df57d4a729ca78661b8761a7d5f57d5f55d61d8661b871f57d5f57d5d586e198761c7d5f57d5f57c6198761b860a729ca729d5a8761986e1e29ca729ca72be1b87619878a729ca729ca8)
              (readBlock 0x219876178561a8721e860307d5f529ca77c4a80c179)) (readBlock 0x21b8761e87215862178695629ca77d5f55697555979)) (readBlock
              0x21b8661a8621587a1c85c3029ca77d5f5754af55830)) _ _ low high
            decide +kernel
        · intro low high
          apply search_boxes x _ leaf valid (branch 544 (branch 547 (branch 546 (readBlock
            0x22589e2687e2088a178661a85440858407d61d85616101f57d44086a1c85a15101f57d4401021986a1b86215101f57d4401004085e1986a1d7d5f57d5f56d61985e1a875f57d5f57d57586a178661c7d5f57d5f53d61985e1a85440100401003e86a178661610040100400fe178661a858401004010038)
            (readBlock 0x21786a1c85a158621b8743e100407d5f55d43e1f536)) (readBlock 0x21786615876168621b8703f100407d5f50fcf51f4b7)) (readBlock
            0x21986a1b862168561c87438100407d5f56d4382dd36)) _ _ low high
          decide +kernel
      · intro low high
        apply search_boxes x _ leaf valid (branch 547 (branch 545 (branch 543 (readBlock
          0x22187e238a2268961a85a1886d16871161021c85e1510116458408621986e151011610116102168621e8561b45840458401004085a1a8621710040100400c21886a1686440100401003c86a168621910040100400fe168621a87916459164595686a168621c45916459163ae1885a1a879164591645996)
          (readBlock 0x21886a1b8661585e1c878301004045916558302bdd5)) (readBlock 0x21686a1c85e198561b8783c10040459166583c1edd5)) (readBlock
          0x2168621587a178661b8703f10040459160fceb1ecaf)) _ _ low high
        decide +kernel
    · intro low high
      apply search_boxes x _ leaf valid (branch 547 (branch 548 (branch 549 (readBlock
        0x228882228862389e1a86e1c85916879167d61886616459f5459f58721685e18459f5459f545a1b8721d87a16459f57d5164591686a1c86e1645916459163ae1c86a1b87916459164591e86e1c86a1e45916459164621c86a1b875f57d5f57d5e586e1a8721d7d5f57d5f57c61a86e1c85df57d5f57d4f5)
        (readBlock 0x21a86e188661687a1787420459167d5f5479e5080e7)) (readBlock 0x21a8721685e1d86618878207d5f545916461f1080f9)) (readBlock
        0x21b8721d87a1686217864e7459167d5f53d4eb39cf9)) _ _ low high
      decide +kernel
  exact done positive cap

/-- A cut constant on the fibers charges at most the product of the two
fiber sizes for each monochromatic template edge, in each orientation. -/
private lemma fiber_cut {V : Type*} [DecidableEq V] (W : Finset V) (G : SimpleGraph V)
    (f : V → Fin 10) (E : Finset (Fin 10 × Fin 10))
    (hom : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → (f i,f j)∈E ∨ (f j,f i)∈E)
    (m : ℕ) :
    let w (a : Fin 10) := (W.filter (fun i => f i=a)).card
    (∑ i∈W,∑ j∈W,if G.Adj i j ∧ m.testBit (f i).val=m.testBit (f j).val then (1:ℕ) else 0)
      ≤ 2*(∑ e ∈ E, if m.testBit e.1.val=m.testBit e.2.val then w e.1*w e.2 else 0) := by
  classical
  intro w
  let rect (e : Fin 10 × Fin 10) (i j : V) := if f i=e.1 ∧ f j=e.2 then (1:ℕ) else 0
  let M := E.filter (fun e => m.testBit e.1.val=m.testBit e.2.val)
  have side (e) : (∑ i∈W, ∑ j∈W,rect e i j)=w e.1*w e.2 := by
    have row (i) : (∑ j∈W,rect e i j)=if f i=e.1 then w e.2 else 0 := by
      by_cases h : f i=e.1 <;> simp only [rect,h,true_and,false_and,if_true,if_false,sum_const_zero,w,card_filter]
    simp_rw [row]
    rw [←sum_filter]
    simp [w]
  have point (i) (hi : i∈W) (j) (hj : j∈W) :
      (if G.Adj i j ∧ m.testBit (f i).val=m.testBit (f j).val then 1 else 0) ≤
        ∑ e∈M,(rect e i j+rect e j i) := by
    split
    · rename_i h
      rcases hom i hi j hj h.1 with hE|hE
      · have he : (f i,f j)∈M := mem_filter.mpr ⟨hE,h.2⟩
        apply le_trans _ (single_le_sum (f:=fun e => rect e i j+rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
      · have he : (f j,f i)∈M := mem_filter.mpr ⟨hE,h.2.symm⟩
        apply le_trans _ (single_le_sum (f:=fun e => rect e i j+rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
    · exact Nat.zero_le _
  calc
    _ ≤ ∑ i∈W, ∑ j∈W, ∑ e∈M,(rect e i j+rect e j i) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => point i hi j hj
    _ = ∑ e∈M, ∑ i∈W, ∑ j∈W,(rect e i j+rect e j i) := by
      calc
        _ = ∑ i∈W, ∑ e∈M, ∑ j∈W,(rect e i j+rect e j i) := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = ∑ e∈M, 2*(w e.1*w e.2) := by
      apply sum_congr rfl; intro e _
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => rect e j i),side]; omega
    _ = _ := by rw [←mul_sum]; simp only [M,sum_filter]

private lemma fiber_mass {V : Type*} (W : Finset V) (f : V → Fin 10) :
    (∑ a,(W.filter (fun i => f i=a)).card)=W.card :=
  (card_eq_sum_card_fiberwise (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm

/-- A class-constant cut on either of the two representatives loses at most
sixteen undirected edges after replacing its vertices by ten nonempty fibers. -/
lemma ten_class_cut (G : SimpleGraph (Fin 22))
    (sat : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G) (size : (univ.image (fun i => G.neighborFinset i)).card=10) :
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 32 := by
  obtain ⟨k,classes,f,onto,edge⟩ := two_templates G sat size
  let x (a : Fin 10) := (univ.filter (fun i => f i=a)).card
  have positive (a) : 1≤x a := by
    obtain ⟨i,hi⟩ := onto a
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have mass : ∑ a,x a=22 := (fiber_mass univ f).trans (by simp)
  rcases classes with rfl|rfl
  · let E : Finset (Fin 10 × Fin 10) := {(0,7),(0,8),(0,9),(1,6),(1,7),(1,8),(2,5),(2,7),(2,9),(3,4),(3,5),(3,6),(3,7),(4,8),(4,9),(5,8),(6,9)}
    let link (a b : Fin 10) := (0x1543303e0a433083c2a070380 : ℕ).testBit (10*a.val+b.val)
    have decode : ∀ a b,(!link a b || (decide ((a,b)∈E) || decide ((b,a)∈E)))=true := by decide +kernel
    have align : ∀ a b : Fin 10,(0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*29+10*a.val+b.val)=link a b := by decide +kernel
    have hom (i j) (h : G.Adj i j) : (f i,f j)∈E ∨ (f j,f i)∈E := by
      have he := (edge i j).1 h
      change (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*29+10*(f i).val+(f j).val)=true at he
      rw [align] at he
      simpa only [he,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] using decode (f i) (f j)
    obtain ⟨m,hm⟩ := weights_29 x positive mass
    have bound := fiber_cut univ G f E (fun i _ j _ => hom i j) m
    exact ⟨fun i => m.testBit (f i).val,bound.trans (Nat.mul_le_mul_left 2 hm)⟩
  · let E : Finset (Fin 10 × Fin 10) := {(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,3),(2,6),(2,9),(3,7),(3,8),(4,7),(4,9),(5,8),(5,9)}
    let link (a b : Fin 10) := (0xd02a06407c068261248540e0 : ℕ).testBit (10*a.val+b.val)
    have decode : ∀ a b,(!link a b || (decide ((a,b)∈E) || decide ((b,a)∈E)))=true := by decide +kernel
    have align : ∀ a b : Fin 10,(0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*30+10*a.val+b.val)=link a b := by decide +kernel
    have hom (i j) (h : G.Adj i j) : (f i,f j)∈E ∨ (f j,f i)∈E := by
      have he := (edge i j).1 h
      change (0xd02a06407c068261248540e01543303e0a433083c2a0703801941303e0a8290c3c290783800941303c0f8290c3c2d0783c00cc3303c0fc330c3c0f0f03c00b81903c0f84526f02d0b41e00a81901c0781506c10f8b41e04ca0901c0781605418f8b21f02580f9a08721e0964360d8170268079908320e0581598d8178228079d08320c8381588dc1781cc0f03e0c8320c7c1f0e03800dc0f03c0f822087c3c0f03c00cc0f03c0f8320c7c1f0f03c00c40f03c0f83a0e7c1f07c3c004c0f03c0f03e0c7c1f0f83e00440f03c0f03e0e7c1f07c3e01ec0701e0481204811f8e03800ec0701c0781204811f8f03c00e40701c0781a06819f87e3c006c0701c0701e04811f8f83e00640701c0701e06819f87e3e00240701c0701c07819f87e3f003cfe4050140501c0300c02f001cfe405014050140700c02f800cfe405014050140501c02fc07c1f07c1f07fe0f83e0f83e003c0f03c0f03c0ffc3f0fc3f001c0701c0701c0701ff8fe3f87fa01806018060180601805fe00401004010040100401007fe : ℕ).testBit (100*30+10*(f i).val+(f j).val)=true at he
      rw [align] at he
      simpa only [he,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] using decode (f i) (f j)
    obtain ⟨m,hm⟩ := weights_30 x positive mass
    have bound := fiber_cut univ G f E (fun i _ j _ => hom i j) m
    exact ⟨fun i => m.testBit (f i).val,bound.trans (Nat.mul_le_mul_left 2 hm)⟩

end TenClasses

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R1_H2_R1.H1 := by
  intro G sat _ _ _ size _
  obtain ⟨c,hc⟩ := TenClasses.ten_class_cut G sat size
  exact ⟨c,hc.trans (by norm_num)⟩
