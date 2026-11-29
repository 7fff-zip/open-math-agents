import OMAReductions.R_Erdos387_erdos_387_R1

/-! SPDX-License-Identifier: Apache-2.0
 Beta sieve adapted from louie-zhang, open-math-agents, Erdos387.erdos_387.variants.guy.R1.H2.
 Rational Weil and Kloosterman bounds from plby/lean-proofs (Boris Alexeev,
 Codex and GPT-5.6 Sol, revision 8822f7d), via Pantelis Papageorgiou, open-math-agents Erdos445.
 CRT and squarefree Kloosterman estimates from the same plby revision.
 Interval Fourier estimates from frenzymath/FormalPantheon (ffbb65c).
 Mertens estimates adapted from Sebastian Bachmaier, open-math-agents PR 1431.
 Rough-divisor, reciprocal-energy, bilinear-moment and comparable-prime estimates are adapted
 from the Apache-2.0 Erdos387 modules in the same plby revision.
 The progression and quantitative sieve conclusion are adapted here. -/
open Real renaming log->yO,exp->yR,sqrt->yV,log_le_log->yX,log_pos->zy,log_rpow->zL,log_pow->zT,pi->zU,log_div->zW,exp_pos->zX,exp_add->Ac,rpow_pos_of_pos->Ae,log_two_lt_d9->Aj,exp_le_exp->Ak,log_mul->Al,rpow_mul->Am,log_natCast_nonneg->Av,exp_neg->Ax,rpow_natCast->Ay,rpow_le_rpow_of_exponent_le->AF,one_sub_inv_le_log_of_pos->AR,exp_log->AW,exp_one_gt_d9->Bb,exp_bound->Bm,exp_nat_mul->Bn,log_lt_log->Bo,rpow_le_rpow->Bp
open ZMod renaming stdAddChar->yP,chineseRemainder->zb,natCast_eq_natCast_iff->Bk,pow_card_pow->BD,stdAddChar_coe->BH
open Finset renaming univ->yQ,mem_filter->yS,sum_congr->yT,range->yW,Ioc->yZ,sum_le_sum->zc,mul_sum->zf,mem_Icc->zo,Ico->zq,Icc->zs,card_le_card->zA,mem_univ->zC,mem_range->zN,mem_union->zS,mem_Ioc->zZ,sum_range_succ->Aa,mem_image->Af,sum_mul->Ah,sum_filter->Ai,sum_const->An,sum_insert->At,mem_Ico->Aw,prod_pos->AA,prod_ne_zero_iff->AB,mul_prod_erase->AI,mem_erase->AJ,sum_comm->AK,mem_singleton->AQ,sum_add_distrib->AS,sum_range_zero->AT,prod_le_prod->AV,prod_insert->AY,prod_congr->Bf,notMem_empty->Bl,mem_biUnion->Bs,sum_sub_distrib->Bt,induction_on->Bu,sum_boole->Bv,ne_of_mem_erase->Bw,sum_eq_single->Bx,mem_product->BR
open Fintype renaming card->yU,ofFinite->zE,mem_piFinset->zR,piFinset->AO,ofEquiv->Bz,sum_equiv->BA
open Nat renaming primesLE->yY,Prime->ze,gcdB->zh,gcd->zi,gcdA->zk,Coprime->zm,log->zt,chineseRemainder->zu,mul_le_mul_left->zv,primeCounting->zx,mul_le_mul_right->zD,pow_pos->zF,mul_pos->zH,sqrt->zI,mem_primesLE->zJ,mem_primeFactors->zK,zero_le->zM,mod_eq_of_lt->zO,cast_nonneg->zP,lt_ceil->zQ,mul_le_mul->zV,le_ceil->zY,modEq_and_modEq_iff_modEq_mul->Ag,mul_add->Ao,coprime_primes->Ap,pow_le_pow_right->Aq,mul_comm->Ar,pow_le_pow_left->As,le_induction->Au,le_of_dvd->Az,pos_of_ne_zero->AC,minFac_dvd->AD,primeFactors_mul->AE,div_eq_of_lt->AG,mod_lt->AH,div_mul_cancel->AL,add_le_add->AM,pow_lt_pow_right->AN,modEq_iff_dvd'->AP,factorial->AU,prime_dvd_prime_iff_eq->AX,mul_add_div->Bc,ModEq->Bd,cast_mul->Be,le_div_iff_mul_le->Bi,prime_of_mem_primesLE->Bj,div_add_mod->Bq,cast_add->Br,cast_zero->BB,add_sub_of_le->BE,add_le_add_right->BF,add_le_add_left->BG,gcd_eq_gcd_ab->BI,gcd_dvd_left->BJ,dvd_of_mem_primeFactors->BK,dvd_mul_right->BL,mem_divisors->BM,prime_of_mem_primeFactors->BN,primesLE_card_eq_primeCounting->BO,div_dvd_of_dvd->BP,minFac_prime->BQ
open PowerSeries renaming X->za,derivative->zj,C->zn,coeff->zB,derivative_C->By,coeff_C_mul->BC
open List renaming mem_cons_of_mem->zl,mem_cons_self->zr,mem_filter->zz,nodup_cons->Ad,pairwise_cons->AZ,mem_toFinset->Ba
open Polynomial renaming X->Bg,C->Bh
open _root_ renaming ZMod->Cn,NeZero->Co,Fact->Cp,List->Cq,Field->Cr,mul_le_mul_of_nonneg_left->Cs,congrArg->Ct,mul_le_mul_of_nonneg_right->Cu,Fintype->Cv,Algebra->Cw,IsUnit->Cx,Complex->Cy,if_pos->Cz,if_neg->CA,norm_mul->CB,pow_add->zzCC,Squarefree->CD,mul_nonneg->CE,CommRing->CF,nsmul_eq_mul->CG,norm_nonneg->zzCH,mul_comm->CI,norm_sum_le->CK,lt_of_lt_of_le->CM,mul_assoc->CN,mul_ne_zero->CO,add_le_add->CP,Bool->CQ,div_le_iff₀->CR,le_div_iff₀->CS,pow_mul->CT,mul_one->zzCU,CharP->CW,le_rfl->CX,one_mul->CY,pow_succ->CZ,pow_le_pow_left₀->Da,map_mul->Db,DecidableEq->Dc,FiniteDimensional->Dd,mul_pow->De,Multiset->Df,pow_one->Dh,le_trans->Dj,div_pos->Dm,mul_le_mul->Dn,le_max_left->Do,le_max_right->Dp,div_eq_mul_inv->Dq,zero_add->Dt,sq_nonneg->Du,ConjRootClass->Dv,one_ne_zero->Dw,pow_ne_zero->Dx,map_sum->Dy,pow_pos->DB,decide_eq_true_eq->DE,map_sub->DF,mul_add->DG,pow_zero->DH,lt_trans->DI,pow_le_pow_right₀->DJ,abs_of_nonneg->DL,div_le_div_of_nonneg_left->DM,dvd_mul_right->DN,div_nonneg->DO,add_zero->DP,smul_eq_mul->DQ,le_of_not_gt->DS,mul_le_one₀->DT,div_le_div_iff₀->DU,sub_zero->DV,lt_of_le_of_lt->DW,one_le_pow₀->DX,pow_succ'->DY,one_div->DZ,add_comm->Ea,AdjoinRoot->Ec,true_and->Eg,pow_two->Eh,dvd_mul_left->Ei,one_div_le_one_div_of_le->Ej,div_le_div_of_nonneg_right->Ek,ne_of_gt->El,inv_le_comm₀->Em,div_lt_div_iff₀->En,Irreducible->Es,map_zero->Ew,sub_eq_zero->Ex,IsSeparable->Ey,norm_sub_le->EC,abs_of_pos->ED,tendsto_natCast_atTop_atTop->EG,pow_nonneg->EJ,div_le_div_iff_of_pos_right->EM,inv_mul_cancel₀->EN,div_lt_iff₀->EP,dvd_mul_of_dvd_right->EQ,zero_lt_one->ER,sum_Ioo_inv_sq_le->ET,sub_ne_zero->EU,inv_ne_zero->EV,map_natCast->EW,div_pos_iff_of_pos_right->Fo,pow_le_pow_of_le_one->Fp,mul_lt_mul_of_pos_right->Fw,iterateFrobenius_def->FJ,add_le_add_right->FR,harmonic_eq_sum_Icc->FT,isLittleO_log_rpow_rpow_atTop->Gc,tendsto_rpow_atTop->Gd,mul_le_of_le_one_left->Gl,tendsto_pow_atTop_atTop_of_one_lt->GE
open Module renaming finrank->CJ
open FiniteField renaming Extension->CL,nonempty_algHom_of_finrank_dvd->Gu,finrank_zmod_extension->Gv,natCard_extension->Gx
open Algebra renaming trace->CV
open Chebyshev renaming theta->Dg,theta_eq_sum_primesLE_log->EL,theta_le_log4_mul_x->Fl
open AddChar renaming map_add_eq_mul->Di,map_neg_eq_conj->EH
open Fact renaming out->Dk
open Complex renaming I->Dl,norm_real->DA,exp->DC,norm_natCast->EB,norm_conj->EI,ofReal_sum->Fi,mul_conj'->Gi,ofReal_pow->Gj,norm_exp_ofReal_mul_I->GF
open Function renaming Injective->Dr,comp_apply->EX
open NeZero renaming ne->Dz,pos->EA
open Real renaming norm_eq_abs->DD,log_nonneg->Fm,log_le_sub_one_of_pos->Fs,sqrt_eq_rpow->Fu
open AdjoinRoot renaming root->DK
open Multiset renaming induction_on->DR,map_map->Et,toFinsupp->EY,map_cons->FF
open Subtype renaming ext->Eb
open ConjRootClass renaming mk->Ed,minpoly_injective->Gt
open Prod renaming ext->Ee
open Set renaming InjOn->Ef
open List renaming length_cons->Eo,length_map->Fj
open Nat renaming cast_sub->Ep,one_le_pow->zzEq,sub_le->Ev,minFac_le_of_dvd->zzEF,le_succ->EO,lt_succ_of_le->ES,gcd_dvd_right->Fb,le_of_lt->Fd,dist_eq_sub_of_le->Fe,dist_eq_sub_of_le_right->Ff,prod_primeFactors_of_squarefree->Fh,le_add_right->Fr,mul_div_cancel_left->FE,strong_induction_on->zzFG,add_pos_left->FK,mul_lt_mul_left->FN,mul_dvd_mul->FX,dvd_mul_left->FY,coprime_of_dvd->Gb,div_lt_iff_lt_mul->Ge,mod_add_div->Gf,le_mul_of_pos_left->Gh,descFactorial_eq_prod_range->Gn,descFactorial_eq_factorial_mul_choose->Go,mul_lt_mul_of_pos_left->Gw,coprime_of_squarefree_mul->GC
open Derivation renaming leibniz->Er
open UniqueFactorizationMonoid renaming normalizedFactors->Eu
open IntermediateField.AdjoinSimple renaming gen->Ez
open ArithmeticFunction renaming cardFactors->EE
open ZMod renaming natCast_eq_natCast_iff'->EK,natAbs_valMinAbs_le->EZ,isUnit_iff_coprime->Fg,isPrimitive_stdAddChar->Fy,val_natCast->zzFS,mul_inv_of_unit->FU,inv_eq_of_mul_eq_one->FV,coe_mul_inv_eq_one->Gg,valMinAbs_natCast_of_le_half->Gy,intCast_eq_intCast_iff->GD
open IsUnit renaming of_mul_eq_one->Fa
open Finset renaming sum_Ico_succ_top->Fk,sum_le_sum_of_subset_of_nonneg->Fn,disjoint_left->Fq,range_add_one->Ft,mem_sort->Fv,dvd_prod_of_mem->Fx,prod_eq_zero->Fz,sum_eq_zero->FA,mem_of_mem_erase->FI,dvd_sum->FL,sum_erase_add->FM,card_eq_sum_card_fiberwise->FO,card_image_of_injective->zzFP,card_union_le->FQ,sum_product->FW,card_le_card_of_injOn->Ga,sum_sigma->Gk,mem_finsuppAntidiag->Gq,sum_fiberwise_of_maps_to'->Gz,insert_Icc_add_one_left_eq_Icc->GA,prod_dvd_prod_of_dvd->GB
open Finsupp renaming weight_apply->FB,single->FD,toMultiset_toFinsupp->Gp
open Equiv renaming ofBijective->FC
open IsAlgClosed renaming splits->FH
open Fintype renaming card_fin->FZ
open Int renaming cast_natCast->Gm
open PowerSeries renaming coeff_zero_eq_constantCoeff_apply->Gr
open _root_ renaming Real->O,Nat->W,Int->Ii,Complex->Ic,Finset->Iz
open Int renaming cast_sub->j0
open Multiset renaming mem_map->j1,mem_toFinset->j2
open Nat renaming cast_pow->j3,chineseRemainder_modEq_unique->j4,div_le_div_right->j5,div_le_self->j6,div_mul_le_self->j7,eq_of_mul_eq_mul_left->j8,le_mul_of_pos_right->j9,log_mono_right->j10,lt_pow_succ_log_self->j11,mul_assoc->j12,mul_div_cancel'->j13,mul_left_comm->j14,pow_log_le_self->j15,primeFactors_prod->j16,prime_of_mem_primeFactorsList->j17,zero_lt_of_lt->j18
open Real renaming le_sqrt_of_sq_le->j19,rpow_one->j20
open ZMod renaming castHom->j21,inv_mul_of_unit->j22,natAbs_valMinAbs_eq_natAbs_valMinAbs->j23,natCast_eq_zero_iff->j24,natCast_zmod_val->j25,valMinAbs_eq_zero->j26
abbrev N9:=Iz W
abbrev L9:=Cq W
abbrev R9:=Iz O
abbrev F9 (k:W):=Fin k->W
abbrev P9 (p:W):=Cn p->Cn p
open Nat renaming primeFactors->pf0,primeFactorsList->pl0,divisors->dv0,factorization->ft0,minFac->mf0
open Polynomial renaming natDegree->nd0
open ZMod renaming valMinAbs->vm0
open Finset renaming powerset->ps0
open List renaming length->ln0
open Algebra renaming algebraMap->be
open Filter renaming atTop->bg,eventually_ge_atTop->fd,tendsto_pow_atTop->nj
open Polynomial renaming eval_mul->bD,hasseDeriv->eb,eval_C->ir,degreeLTEquiv->iO,eval_prod->ji,eval_sub->jp,eval_X->jy,eval_add->jz,expand_eval->jA,natDegree_sum_le_of_forall_le->jB,derivative_mul->jE,eval_pow->jF,natDegree_expand->kP,natDegree_mul_le->mZ,natDegree_finsetProd_X_sub_C_eq_card->nl,eval_finsetSum->nn,natDegree_pow_le_of_le->nt,expand_ne_zero->nu,mem_degreeLT->nD,eval_map_apply->nE,taylor_apply->nF,degree_eq_natDegree->nR
open _root_ renaming minpoly->bK,harmonic->ik,mul_pos->jd,le_of_eq->je,AddCommMonoid->jf,dif_pos->jn,abs_le->jw,le_total->jD,norm_pow->kN,map_pow->kO,add_assoc->mi,abs_mul->ni,min_le_left->nk,norm_neg->no,norm_add_le->nw,and_assoc->ny,mul_inv_rev->nC,dvd_pow_self->nK,max_eq_right->nM,mul_lt_mul_of_pos_left->nP,le_of_mul_le_mul_left->nQ,iterateFrobeniusEquiv_def->nS,gcd_mul_dvd_mul_gcd->nV,dvd_mul_of_dvd_left->nW,sq_sum_le_card_mul_sum_sq->nZ,le_of_mul_le_mul_right->oa,lt_of_mul_lt_mul_left->oc
open Finset renaming filter_subset->il,card_biUnion_le->jt,sum_image->jv,sum_coe_sort->nO,filter_mem_eq_inter->nX,filter_subset_filter->nY,sum_fiberwise_eq_sum_filter->ob,sum_fiberwise_of_maps_to->od
open Real renaming rpow_mul_natCast->nN
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace S9
open Finset Filter Real
lemma vH (n:W)(d:1<=n):Dg (n:O)-Dg ((n-1:W):O)=if (ze n) then yO (n:O) else 0:=by
 rw[EL,EL];have a:n.primesLE=(if (ze n) then {n} else ∅)∪(n-1).primesLE:=by
  ext p;split_ifs with hp
  ·simp only[zJ,zS,AQ];grind
  ·simp only[zJ,zS,Bl,false_or];grind
 rw[a];split_ifs with hp
 ·have b:n∉(n-1).primesLE:=by simp only[zJ];omega
  grind
 ·simp
lemma vn (f g:W->O)(a b:W)(d:a<=b):∑n∈yZ a b,(f n-f (n-1))*g n=f b*g b-f a*g a+∑n∈zq a b,f n*(g n-g (n+1)):=by induction b,d using Au with
 | base=>simp
 | succ m hm ih=>rw[Finset.sum_Ioc_succ_top hm,ih,Fk hm];grind
lemma vl (f:W->O)(a b:W)(c:a<=b):∑n∈zq a b,(f (n+1)-f n)=f b-f a:=by induction b,c using Au with
 | base=>simp
 | succ m hm ih=>rw[Fk hm,ih];ring
lemma vm (f:W->O)(a b:W)(c:a<=b):∑n∈zq a b,(f n-f (n+1))=f a-f b:=by induction b,c using Au with
 | base=>simp
 | succ m hm ih=>rw[Fk hm,ih];ring
lemma sA (n:W)(i:2<=n):1/(((n:O)+1)*yO (n:O))<=2*(yO (yO ((n:O)+1))-yO (yO (n:O))):=by
 have f:(0:O)<n:=mod_cast (by omega:0<n)
 have b:(0:O)<(n:O)+1:=by positivity
 have e:0<yO (n:O):=zy (mod_cast (by omega:1<n));have c:0<yO ((n:O)+1):=zy (by grind);have g:1/((n:O)+1)<=yO ((n:O)+1)-yO (n:O):=by
  rw[<-zW b.ne' f.ne'];have h:=AR (Dm b f);have a:1-(((n:O)+1)/(n:O))⁻¹=1/((n:O)+1):=by field_simp;ring
  linarith
 have m:(yO ((n:O)+1)-yO (n:O))/yO ((n:O)+1)<=yO (yO ((n:O)+1))-yO (yO (n:O)):=by
  rw[<-zW c.ne' e.ne'];have h:=AR (Dm c e);have a:1-(yO ((n:O)+1)/yO (n:O))⁻¹=(yO ((n:O)+1)-yO (n:O))/yO ((n:O)+1):=by field_simp
  linarith
 have k:yO ((n:O)+1)<=2*yO (n:O):=by
  have d:((n:O)+1)<=(n:O)^2:=by
   have:n+1<=n*n:=by nlinarith
   exact_mod_cast(by simpa[sq] using this)
  calc yO ((n:O)+1)<=yO ((n:O)^2):=yX b d
   _=2*yO (n:O):=by rw[zT];norm_num
 have l:1/(((n:O)+1)*yO ((n:O)+1))<=(yO ((n:O)+1)-yO (n:O))/yO ((n:O)+1):=by rw[<-div_div,EM c];exact g
 have j:1/(((n:O)+1)*yO (n:O))<=2*(1/(((n:O)+1)*yO ((n:O)+1))):=by rw[mul_one_div,DU (by positivity) (by positivity)];nlinarith
 linarith
lemma vt (a b:W)(P:2<=a)(c:a<=b):∑p∈(yZ a b).filter ze,(1/(p:O))<=3*yO (yO (b:O)/yO (a:O))+3/yO (a:O):=by
 have r:(0:O)<a:=mod_cast (by omega:0<a)
 have E:(0:O)<b:=mod_cast (by omega:0<b)
 have f:0<yO (a:O):=zy (mod_cast (by omega:1<a));have v:0<yO (b:O):=zy (mod_cast (by omega:1<b));have s:∑p∈(yZ a b).filter ze,(1/(p:O))=∑n∈yZ a b,(Dg (n:O)-Dg ((n-1:W):O))*(1/((n:O)*yO (n:O))):=by
  rw[Ai];refine yT rfl fun n hn=>?_;have d:2<=n:=by have:=(zZ.mp hn).1;omega
  have l:yO (n:O)≠0:=(zy (mod_cast (by omega:1<n))).ne';rw[vH n (by omega)];split_ifs with hp
  ·field_simp
  ·simp
 rw[s,vn (fun n=>Dg (n:O)) (fun n=>1/((n:O)*yO (n:O))) a b c];have o:yO 4<3/2:=by
  have t:yO 2<0.7:=by linarith[Aj]
  have x:yO (4:O)=2*yO 2:=by rw[show (4:O)=2^2 by norm_num,zT];norm_num
  linarith
 have z:0<yO 4:=zy (by norm_num);have C:0<=Dg (a:O):=by rw[EL];exact Finset.sum_nonneg fun p hp=>Av p
 have g:Dg (b:O)*(1/((b:O)*yO (b:O)))<=yO 4/yO (a:O):=by
  have k:=Fl (show (0:O)<=b by positivity);have t:Dg (b:O)*(1/((b:O)*yO (b:O)))<=(yO 4*b)*(1/((b:O)*yO (b:O))):=Cu k (by positivity);have N:(yO 4*b)*(1/((b:O)*yO (b:O)))=yO 4/yO (b:O):=by field_simp
  have x:yO 4/yO (b:O)<=yO 4/yO (a:O):=DM z.le f (yX r (mod_cast c));linarith
 have y:0<=Dg (a:O)*(1/((a:O)*yO (a:O))):=by positivity
 have e:∑n∈zq a b,Dg (n:O)*(1/((n:O)*yO (n:O)) - 1/(((n+1:W):O)*yO ((n+1:W):O)))<=yO 4*(2*yO (yO (b:O)/yO (a:O))+1/yO (a:O)):=by
  have u:∀n∈zq a b,Dg (n:O)*(1/((n:O)*yO (n:O)) - 1/(((n+1:W):O)*yO ((n+1:W):O)))<=yO 4*(2*(yO (yO (((n+1:W):O)))-yO (yO (n:O)))+(1/yO (n:O)-1/yO (((n+1:W):O)))):=by
   intro n hn;have d:2<=n:=by have:=(Aw.mp hn).1;omega
   have q:(0:O)<n:=mod_cast (by omega:0<n)
   have l:0<yO (n:O):=zy (mod_cast (by omega:1<n));have F:0<yO ((n:O)+1):=zy (by grind);have w:0<=1/((n:O)*yO (n:O)) - 1/(((n+1:W):O)*yO ((n+1:W):O)):=by push_cast;have h:(n:O)*yO (n:O)<=((n:O)+1)*yO ((n:O)+1):=Dn (by linarith) (yX q (by linarith)) l.le (by positivity);exact sub_nonneg.mpr (Ej (by positivity) h)
   have i:=Fl (show (0:O)<=n by positivity);have k:=Cu i w;have L:(n:O)*(1/((n:O)*yO (n:O)) - 1/(((n:O)+1)*yO ((n:O)+1)))<=1/(((n:O)+1)*yO (n:O))+(1/yO (n:O)-1/yO ((n:O)+1)):=by
    have j:(n:O)*(1/((n:O)*yO (n:O)) - 1/(((n:O)+1)*yO ((n:O)+1)))=1/(((n:O)+1)*yO (n:O))+((n:O)/((n:O)+1))*(1/yO (n:O)-1/yO ((n:O)+1)):=by field_simp;ring
    rw[j];have Q:0<=1/yO (n:O)-1/yO ((n:O)+1):=sub_nonneg.mpr (Ej l (yX q (by linarith)));have H:(n:O)/((n:O)+1)<=1:=(div_le_one (by positivity)).mpr (by linarith);nlinarith
   have A:=sA n d;push_cast at k ⊢;nlinarith
  calc∑n∈zq a b,Dg (n:O)*(1/((n:O)*yO (n:O)) - 1/(((n+1:W):O)*yO ((n+1:W):O))) <=∑n∈zq a b,yO 4*(2*(yO (yO (((n+1:W):O)))-yO (yO (n:O)))+(1/yO (n:O)-1/yO (((n+1:W):O)))):=zc u
   _=yO 4*(2*∑n∈zq a b,(yO (yO (((n+1:W):O)))-yO (yO (n:O)))+∑n∈zq a b,(1/yO (n:O)-1/yO (((n+1:W):O)))):=by rw[<-zf,AS,<-zf]
   _=yO 4*(2*(yO (yO (b:O))-yO (yO (a:O)))+(1/yO (a:O)-1/yO (b:O))):=by rw[vl (fun n=>yO (yO (n:O))) a b c,vm (fun n=>1/yO (n:O)) a b c]
   _<=yO 4*(2*yO (yO (b:O)/yO (a:O))+1/yO (a:O)):=by
    rw[zW v.ne' f.ne'];have B:0<=1/yO (b:O):=by positivity
    nlinarith
 have G:0<=yO (yO (b:O)/yO (a:O)):=Fm ((one_le_div f).mpr (yX r (mod_cast c)));have D:0<=1/yO (a:O):=by positivity
 have m:=g.trans (Ek o.le f.le);have K:=e.trans (Cu o.le (by positivity));have M:(3/2:O)/yO (a:O)+(3/2:O)*(1/yO (a:O))=3/yO (a:O):=by ring
 linarith
lemma jI {t:O}(c:0<=t)(d:t<=1/2):(1-t)⁻¹<=yR (2*t):=by
 have b:0<1-t:=by linarith
 rw[inv_le_iff_one_le_mul₀' b];have a:=Real.sum_le_exp_of_nonneg (show 0<=2*t by linarith) 3;simp only[Aa,AT,AU,DH,Dh] at a;norm_num at a;nlinarith
lemma uj (k a b:W)(y:1<=k)(z:2*k<a)(d:a<=b)(g:(1000:O)*k<=yO (a:O))(S:N9)(j:S⊆(yZ a b).filter ze):∏p∈S,(1-(k:O)/(p:O))⁻¹<=(101/100:O)*(yO (b:O)/yO (a:O))^(6*k):=by
 have f:0<yO (a:O):=by
   have:(0:O)<1000*k:=by positivity
   linarith
 have l:∀p∈S,(k:O)/(p:O)<=1/2:=by
   intro p hp;have n:=(zZ.mp (yS.mp (j hp)).1).1;have s:(0:O)<p:=mod_cast (by omega:0<p)
   rw[DU s (by norm_num)];exact_mod_cast(show k*2<=1*p by omega)
 have u:∏p∈S,(1-(k:O)/(p:O))⁻¹<=∏p∈S,yR (2*((k:O)/(p:O))):=by
   refine AV (fun p hp=>?_) (fun p hp=>?_)
   · have r:=l p hp;have c:0<1-(k:O)/(p:O):=by linarith
     exact inv_nonneg.mpr c.le
   · exact jI (by positivity) (l p hp)
 have o:∏p∈S,yR (2*((k:O)/(p:O)))=yR (2*(k:O)*∑p∈S,(1/(p:O))):=by rw[<-Real.exp_sum,zf];exact Ct yR (yT rfl fun p _=>by ring)
 let A:=(yO (b:O)/yO (a:O))
 have v:=vt a b (by omega) d;have x:2*(k:O)*(3*yO A+3/yO (a:O))<=(6*k:W)*yO A+(6/1000:O):=by
   have m:6*(k:O)/yO (a:O)<=6/1000:=by rw[DU f (by norm_num)];linarith
   have i:2*(k:O)*(3*yO A+3/yO (a:O))=(6*k:W)*yO A+6*(k:O)/yO (a:O):=by push_cast;ring
   linarith
 have q:yR (6/1000:O)<=101/100:=by have h:=Bm (show |(6/1000:O)|<=1 by norm_num) (show 0<2 by norm_num);simp only[Aa,AT,AU,DH,Dh] at h;norm_num[abs_le] at h;linarith
 calc∏p∈S,(1-(k:O)/(p:O))⁻¹ <=yR (2*(k:O)*∑p∈S,(1/(p:O))):=u.trans_eq o
   _<=yR ((6*k:W)*yO A+(6/1000:O)):=by apply Ak.mpr;have:2*(k:O)*∑p∈S,(1/(p:O))<=2*(k:O)*(3*yO A+3/yO (a:O)):=Cs ((Fn j (fun p _ _=>by positivity)).trans v) (by positivity);linarith
   _=yR (6/1000:O)*A^(6*k):=by rw[Ac,CI,Bn,AW (Dm (CM f (yX (mod_cast (by omega:0<a)) (mod_cast d))) f)]
   _<=(101/100:O)*A^(6*k):=Cu q (by positivity)
def ab (a:CQ)(Z:O)(D:O):L9->(W->O)->O
 | [],f=>f 1
 | p::ps,f=>match a with
  | false=>ab false Z D ps f-ab true Z (D/(p:O)) ps (fun d=>f (p*d))
  | true=>if (p:O)^(Z+2)<=D then ab true Z D ps f-ab false Z (D/(p:O)) ps (fun d=>f (p*d)) else ab true Z D ps f
def bx (a:CQ)(Z:O)(D:O):L9->(W->O)->O
 | [],f=>f 1
 | p::ps,f=>match a with
  | false=>bx false Z D ps f+bx true Z (D/(p:O)) ps (fun d=>f (p*d))
  | true=>if (p:O)^(Z+2)<=D then bx true Z D ps f+bx false Z (D/(p:O)) ps (fun d=>f (p*d)) else bx true Z D ps f
lemma gB (a:CQ)(Z D:O)(b:L9)(f g:W->O):ab a Z D b (fun d=>f d+g d)=ab a Z D b f+ab a Z D b g:=by induction b generalizing a D f g with
 | nil=>simp[ab]
 | cons p b ih=>
  cases a<;>simp only[ab]
  ·rw[ih,ih];ring
  ·split_ifs
   ·rw[ih,ih];ring
   ·exact ih true D f g
lemma eN (a:CQ)(Z D c:O)(b:L9)(f:W->O):ab a Z D b (fun d=>c*f d)=c*ab a Z D b f:=by induction b generalizing a D f with
 | nil=>simp[ab]
 | cons p b ih=>
  cases a<;>simp only[ab]
  ·rw[ih,ih];ring
  ·split_ifs
   ·rw[ih,ih];ring
   ·exact ih true D f
lemma kw (a:CQ)(Z D:O)(b:L9):ab a Z D b (fun _=>0)=0:=by have:=eN a Z D 0 b (fun _=>0);simpa using this
lemma gH (a:CQ)(Z D:O)(b:L9)(f:W->O):
 |ab a Z D b f|<=bx a Z D b (fun d=>|f d|):=by induction b generalizing a D f with
 | nil=>simp[ab,bx]
 | cons p b ih=>
  cases a<;>simp only[ab,bx]
  ·exact(abs_sub _ _).trans (CP (ih false D f) (ih true (D/p) (fun d=>f (p*d))))
  ·split_ifs
   ·exact(abs_sub _ _).trans (CP (ih true D f) (ih false (D/p) (fun d=>f (p*d))))
   ·exact ih true D f
lemma ku (Z:O)(b:L9)(a:W->Prop):let c:W->O:=fun d=>if∀q∈pf0 d,a q then 1 else 0
 (∀p∈b,ze p)->b.Nodup->(∀D:O,(if∀p∈b,¬ a p then (1:O) else 0)<=ab true Z D b c)∧(∀D:O,ab false Z D b c<=(if∀p∈b,¬ a p then (1:O) else 0)):=by intro c ao hnodup;induction b with
 | nil=>constructor<;>intro D<;>simp only[ab,c,Nat.primeFactors_one,Bl,List.not_mem_nil,IsEmpty.forall_iff,forall_const,↓reduceIte,le_refl]
 | cons p b ih=>
  have k:=ao p (zr ..);have m:=fun q hq=>ao q (zl p hq);have ⟨hp_not_mem,hps_nodup⟩:=Ad.mp hnodup;obtain⟨ih_pos,ih_neg⟩:=ih m hps_nodup;have t:∀(sign:CQ)(D:O),ab sign Z D b (fun d=>c (p*d))=if a p then ab sign Z D b c else 0:=by
   intro sign D;have o:∀(sign':CQ)(D':O)(qs:L9)(f₁ f₂:W->O),(∀d,(∀q∈pf0 d,q∈qs)->d≠0->f₁ d=f₂ d)->(∀q∈qs,ze q)->ab sign' Z D' qs f₁=ab sign' Z D' qs f₂:=by intro sign' D' qs;induction qs generalizing sign' D' with
    | nil=>
     intro f₁ f₂ h _;simp only[ab];exact h 1 (by simp) Dw
    | cons q qs ihq=>
     intro f₁ f₂ h hq;have l:=hq q (zr ..);have f:=fun r hr=>hq r (zl q hr);have n:∀d,(∀r∈pf0 d,r∈qs)->d≠0->f₁ d=f₂ d:=fun d hd hd0=>h d (fun r hr=>zl q (hd r hr)) hd0;have s:∀d,(∀r∈pf0 d,r∈qs)->d≠0->f₁ (q*d)=f₂ (q*d):=by
      intro d hd hd0;apply h (q*d) _ (CO l.ne_zero hd0);intro r hr;rw[AE l.ne_zero hd0,zS] at hr;rcases hr with hr | hr
      ·have:r=q:=by have:=zK.mp hr;exact(AX this.1 l).mp this.2.1
       subst this;exact zr ..
      ·exact zl q (hd r hr)
     cases sign'<;>simp only[ab]
     ·rw[ihq false D' f₁ f₂ n f,ihq true (D'/q) _ _ s f]
     ·split_ifs
      ·rw[ihq true D' f₁ f₂ n f,ihq false (D'/q) _ _ s f]
      ·exact ihq true D' f₁ f₂ n f
   split_ifs with hbp
   ·apply o sign D b _ _ _ m;intro d _ hd0;simp only[c,AE k.ne_zero hd0,zS];have j:(∀q,q∈pf0 p∨q∈pf0 d->a q)↔(∀q∈pf0 d,a q):=by
     constructor
     ·grind
     ·rintro h q (hq | hq)
      ·have:q=p:=by have:=zK.mp hq;exact(AX this.1 k).mp this.2.1
       subst this;exact hbp
      ·exact h q hq
    rw[if_congr j rfl rfl]
   ·rw[<-kw sign Z D b];apply o sign D b _ _ _ m;intro d _ hd0;simp only[c];rw[CA];intro h;exact hbp (h p (zK.mpr ⟨k,DN p d,CO k.ne_zero hd0⟩))
  constructor
  ·intro D;simp only[ab,t];by_cases hbp:a p
   ·have i:(if∀q∈p::b,¬ a q then (1:O) else 0)=0:=by grind
    rw[i,Cz hbp];split_ifs
    ·linarith[ih_pos D,ih_neg (D/p)]
    ·have u:(0:O)<= if∀q∈b,¬ a q then 1 else 0:=by grind
     linarith[ih_pos D]
   ·have e:(∀q∈p::b,¬ a q)↔(∀q∈b,¬ a q):=by simp[hbp]
    rw[CA hbp,if_congr e rfl rfl];by_cases hc:(p:O)^(Z+2)<=D
    ·rw[Cz hc,DV];exact ih_pos D
    ·rw[CA hc];exact ih_pos D
  ·intro D;simp only[ab,t];by_cases hbp:a p
   ·have g:(if∀q∈p::b,¬ a q then (1:O) else 0)=0:=by grind
    rw[g,Cz hbp];linarith[ih_neg D,ih_pos (D/p)]
   ·have e:(∀q∈p::b,¬ a q)↔(∀q∈b,¬ a q):=by simp[hbp]
    rw[CA hbp,DV,if_congr e rfl rfl];exact ih_neg D
def Ck (k:W)(a:L9):O:=(a.map (fun p=>1-(k:O)/(p:O))).prod
def aA (k:W)(d:W):O:=∏p∈pf0 d,(k:O)/(p:O)
lemma gy (k:W):Ck k []=1:=rfl
lemma dL (k p:W)(a:L9):Ck k (p::a)=(1-(k:O)/(p:O))*Ck k a:=rfl
lemma ui (k:W)(a b:L9):Ck k (a++b)=Ck k a*Ck k b:=by simp[Ck]
lemma bs (k:W)(a:L9)(h:∀p∈a,2*k<p):0<Ck k a:=by induction a with
 | nil=>simp[Ck]
 | cons p a ih=>
  rw[dL];have d:=h p (zr ..);have b:(0:O)<p:=mod_cast (by omega:0<p)
  have c:0<1-(k:O)/(p:O):=by rw[sub_pos,div_lt_one b];exact_mod_cast(by omega:k<p)
  exact jd c (ih fun q hq=>h q (zl p hq))
lemma dM (k:W)(a:L9)(b:a.Nodup):Ck k a=∏p∈a.toFinset,(1-(k:O)/(p:O)):=by induction a with
 | nil=>simp[Ck]
 | cons p a ih=>obtain⟨hp,hps⟩:=Ad.mp b;rw[dL,List.toFinset_cons,AY (by simpa using hp),ih hps]
lemma uY (a:CQ)(Z D:O)(b:L9)(c e:W->O)(h:∀d,(∀q∈pf0 d,q∈b)->d≠0->c d=e d)(j:∀q∈b,ze q):ab a Z D b c=ab a Z D b e:=by induction b generalizing a D c e with
 | nil=>
  simp only[ab];exact h 1 (by simp) Dw
 | cons q b ih=>
  have g:=j q (zr ..);have f:=fun r hr=>j r (zl q hr);have i:∀d,(∀r∈pf0 d,r∈b)->d≠0->c d=e d:=fun d hd hd0=>h d (fun r hr=>zl q (hd r hr)) hd0;have k:∀d,(∀r∈pf0 d,r∈b)->d≠0->c (q*d)=e (q*d):=by
   intro d hd hd0;apply h (q*d) _ (CO g.ne_zero hd0);intro r hr;rw[AE g.ne_zero hd0,zS] at hr;rcases hr with hr | hr
   ·have:r=q:=by have:=zK.mp hr;exact(AX this.1 g).mp this.2.1
    subst this;exact zr ..
   ·exact zl q (hd r hr)
  cases a<;>simp only[ab]
  ·rw[ih false D c e i f,ih true (D/q) _ _ k f]
  ·split_ifs
   ·rw[ih true D c e i f,ih false (D/q) _ _ k f]
   ·exact ih true D c e i f
lemma kv (k:W)(a:CQ)(Z D:O)(p:W)(c:L9)(f:p.Prime)(e:∀q∈c,q.Prime)(b:p∉c):ab a Z D c (fun d=>aA k (p*d))=((k:O)/(p:O))*ab a Z D c (aA k):=by rw[<-eN];apply uY a Z D c _ _ _ e;intro d hd hd0;simp only[aA];rw[AE f.ne_zero hd0,f.primeFactors];grind
def aF (k:W):L9->(W->O)->O
 | [],_=>0
 | p::qs,F=>aF k qs F+((k:O)/(p:O))*Ck k qs*F p
lemma gE (k:W)(b a:L9)(F:W->O)(M:O)(d:∀p∈b++a,2*k<p)(h:∀p∈b,F p<=M):aF k (b++a) F<=aF k a F+(Ck k a-Ck k (b++a))*M:=by induction b with
 | nil=>simp
 | cons p qs ih=>
  let A:=(qs++a);have c:=fun q hq=>d q (zl p hq);have j:=ih c (fun q hq=>h q (zl p hq));have i:=bs k A c
  have m:Ck k A-Ck k (p::A)=((k:O)/(p:O))*Ck k A:=by rw[dL];ring
  have g:((k:O)/(p:O))*Ck k A*F p<=(Ck k A-Ck k (p::A))*M:=by rw[m];exact Cs (h p (zr ..)) (CE (by positivity) i.le)
  simp only[List.cons_append,aF];linarith
lemma lu (k:W)(Z D:O)(a:L9)(F:W->O)(d:∀p∈a,ze p)(b:a.Nodup)(e:∀(j:L9)(p:W)(f:L9),a=j++p::f->(if (p:O)^(Z+2)<=D then Ck k f-ab false Z (D/(p:O)) f (aA k) else Ck k f)<=Ck k f*F p):ab true Z D a (aA k)-Ck k a<=aF k a F:=by induction a with
 | nil=>simp[ab,Ck,aA,aF]
 | cons p f ih=>
  have c:=fun q hq=>d q (zl p hq);obtain⟨hp_not,hqs_nd⟩:=Ad.mp b;have g:=ih c hqs_nd (fun j r rs heq=>e (p::j) r rs (by simp[heq]));have h:=e [] p f rfl;simp only[ab,dL,aF];rw[kv k false Z (D/(p:O)) p f (d p (zr ..)) c hp_not];have i:0<=(k:O)/(p:O):=by positivity
  split_ifs at h ⊢
  ·nlinarith
  ·nlinarith
lemma ls (k:W)(Z D:O)(a:L9)(F:W->O)(d:∀p∈a,ze p)(b:a.Nodup)(e:∀(j:L9)(p:W)(f:L9),a=j++p::f->ab true Z (D/(p:O)) f (aA k)-Ck k f<=Ck k f*F p):Ck k a-ab false Z D a (aA k)<=aF k a F:=by induction a with
 | nil=>simp[ab,Ck,aA,aF]
 | cons p f ih=>
  have c:=fun q hq=>d q (zl p hq);obtain⟨hp_not,hqs_nd⟩:=Ad.mp b;have g:=ih c hqs_nd (fun j r rs heq=>e (p::j) r rs (by simp[heq]));have h:=e [] p f rfl;simp only[ab,dL,aF];rw[kv k true Z (D/(p:O)) p f (d p (zr ..)) c hp_not];have i:0<=(k:O)/(p:O):=by positivity
  nlinarith
lemma gi (a:L9)(e:a.Pairwise (·> ·))(y:O):a=a.filter (fun p:W=>decide (y<(p:O)))++a.filter (fun p:W=>decide (¬ (y<(p:O)))):=by induction a with
 | nil=>simp
 | cons p qs ih=>
  obtain⟨hp_gt,hqs_desc⟩:=AZ.mp e;by_cases hy:y<(p:O)
  ·simp only[List.filter_cons,decide_eq_true hy,↓reduceIte,decide_eq_false (not_not.mpr hy),List.cons_append];grind
  ·have b:qs.filter (fun q:W=>decide (y<(q:O)))= []:=by rw[List.filter_eq_nil_iff];intro q hq;have d:(q:O)<(p:O):=mod_cast hp_gt q hq;simp only[DE,not_lt];linarith
   have c:qs.filter (fun q:W=>decide (¬ (y<(q:O))))=qs:=by grind
   simp only[List.filter_cons,decide_eq_false hy,decide_eq_true hy,Bool.false_eq_true,↓reduceIte,b,c,List.nil_append]
lemma dh {a:L9}(h:a.Pairwise (·> ·)):a.Nodup:=h.imp fun hab=>El hab
lemma eJ (k w:W)(S:1<=k)(hw:2*k<w)(K:(1000:O)*k<=yO (w:O))(c g:L9)(s:c.Nodup)(a b:O)(f:(w:O)<=a)(e:a<=b)(i:∀p∈c,ze p∧a<(p:O)∧(p:O)<=b)(r:∀p∈g,2*k<p):Ck k g<=(102/100:O)*(yO b/yO a)^(6*k)*Ck k (c++g):=by
 have L:=Nat.le_floor f;have H:2*k< ⌊a⌋₊:=by omega
 have G:=Nat.floor_mono e;have A:(1000:O)*k<=yO (⌊a⌋₊:O):=K.trans (yX (mod_cast (by omega:0<w)) (mod_cast L));have l:c.toFinset⊆(yZ ⌊a⌋₊ ⌊b⌋₊).filter ze:=by
  intro p hp;have t:=Ba.mp hp;obtain⟨hpr,hpa,hpb⟩:=i p t;refine yS.mpr ⟨zZ.mpr ⟨?_,?_⟩,hpr⟩
  ·exact(Nat.floor_lt' hpr.ne_zero).mpr hpa
  ·exact Nat.le_floor hpb
 have Z:=uj k ⌊a⌋₊ ⌊b⌋₊ S H G A c.toFinset l;have m:(0:O)< ⌊a⌋₊:=mod_cast (by omega:0< ⌊a⌋₊)
 have j:(0:O)<a:=CM (mod_cast (by omega:0<w)) f;have F:=CM j e;have n:0<yO (⌊a⌋₊:O):=by
  have:(0:O)<1000*k:=by positivity
  linarith
 have B:=CM n (yX m (Nat.floor_le j.le));have V:=yX (mod_cast (by omega:0< ⌊b⌋₊)) (Nat.floor_le F.le);have U:yO a/yO (⌊a⌋₊:O)<=1+1/((1000:O)*k):=by
  have X:yO a-yO (⌊a⌋₊:O)<=1:=by
   rw[<-zW j.ne' m.ne'];have d:a/(⌊a⌋₊:O)<=2:=by
    rw[CR m];have N:=Nat.lt_floor_add_one a;have q:(1:O)<=(⌊a⌋₊:O):=mod_cast (by omega:1<=⌊a⌋₊)
    linarith
   have D:yO 2<=1:=by linarith[Aj]
   exact(yX (Dm j m) d).trans D
  rw[CR n];have q:=(one_le_div (by positivity)).mpr A;have C:yO (⌊a⌋₊:O)*(1+1/((1000:O)*k))=yO (⌊a⌋₊:O)+yO (⌊a⌋₊:O)/((1000:O)*k):=by ring
  linarith
 have P:(yO a/yO (⌊a⌋₊:O))^(6*k)<=102/101:=by
  have q:yO a/yO (⌊a⌋₊:O)<=yR (1/((1000:O)*k)):=U.trans (by linarith[Real.add_one_le_exp (1/((1000:O)*k))]);have C:=Da (by positivity) q (6*k);have J:(yR (1/((1000:O)*k)))^(6*k)=yR (6/1000:O):=by
   rw[<-Bn];congr 1;have R:(k:O)≠0:=by positivity
   push_cast;field_simp
  have h4:yR (6/1000:O)<=102/101:=by have h:=Bm (show |(6/1000:O)|<=1 by norm_num) (show 0<2 by norm_num);simp only[Aa,AT,AU,DH,Dh] at h;norm_num[jw] at h;linarith
  linarith
 have Y:(yO (⌊b⌋₊:O)/yO (⌊a⌋₊:O))^(6*k)<=(102/101:O)*(yO b/yO a)^(6*k):=by
  have M:yO (⌊b⌋₊:O)/yO (⌊a⌋₊:O)<=(yO a/yO (⌊a⌋₊:O))*(yO b/yO a):=by
   have o:(yO a/yO (⌊a⌋₊:O))*(yO b/yO a)=yO b/yO (⌊a⌋₊:O):=by field_simp
   rw[o];exact Ek V n.le
  calc (yO (⌊b⌋₊:O)/yO (⌊a⌋₊:O))^(6*k) <=((yO a/yO (⌊a⌋₊:O))*(yO b/yO a))^(6*k):=Da (DO (Av _) n.le) M (6*k)
   _=(yO a/yO (⌊a⌋₊:O))^(6*k)*(yO b/yO a)^(6*k):=De _ _ _
   _<=(102/101:O)*(yO b/yO a)^(6*k):=by have wr:=CM B (yX j e);exact Cu P (by positivity)
 have Q:∀p∈c,2*k<p:=by intro p hp;have d:=DW f (i p hp).2.1;have u:w<p:=mod_cast d;omega
 have x:=bs k c Q;have T:=bs k g r;have z:(Ck k c)⁻¹=∏p∈c.toFinset,(1-(k:O)/(p:O))⁻¹:=by rw[dM k c s,Finset.prod_inv_distrib]
 have E:(Ck k c)⁻¹<=(102/100:O)*(yO b/yO a)^(6*k):=by grind
 rw[ui];have v:=Cu E (jd x T).le;have y:(Ck k c)⁻¹*(Ck k c*Ck k g)=Ck k g:=by rw[<-CN,EN x.ne',CY]
 linarith
def Z (J s:O):O:=yR ((J+2-s)/2)
lemma gr (J:O){s₁ a:O}(h:s₁<= a):Z J a<=Z J s₁:=Ak.mpr (by linarith)
lemma vk (k w:W)(hk:12<=k)(hw:2*k< w)(bk:(1000:O)*k<=yO (w:O))(z D:O)(U:(w:O)< z)(R:(400:O)*(k:O)^2<=yO D/yO z)(m j:W)(hj:1<=j)(X:yO z*(1/2:O)^(j+m)<=yO (w:O))(c:L9)(S:c.Pairwise (·>·))(e:∀q∈c,ze q∧w< q∧(q:O)<=z^((1/2:O)^j)):let β:O:=(400:O)*(k:O)^2;let s:O:=yO D/yO z
 aF k c (fun p=>Z β (yO D/yO (p:O)-1))<=Ck k c*(1/10:O)*Z β s*yR (-(((2:O)^j-1)*(s/4))):=by
 intro β s;have L:0< yO (w:O):=by
  have:(0:O)<1000*k:=by positivity
  linarith
 have x:(0:O)< w:=mod_cast (by omega:0< w)
 have C:=DI x U;have bD:=CM L (yX x U.le);have bI:=by have fY:=CM (by positivity) R;exact(Fo bD).mp fY
 induction m generalizing j c with
 | zero=>
  have B:c=[]:=by cases c with
   | nil=>rfl
   | cons q rs=>
    exfalso;obtain⟨_,hqw,hqz⟩:=e q (zr ..);have E:yO (w:O)< yO (q:O):=Bo x (mod_cast hqw);have v:=yX (mod_cast (by omega:0< q)) hqz;rw[zL C] at v;simp only[Nat.add_zero] at X;linarith
  subst B;simp only[aF,gy,CY];dsimp only[Z];positivity
 | succ f ih=>
  let y:O:=z^((1/2:O)^(j+1));let i:=c.filter (fun p:W=>decide (y<(p:O)));let d:=c.filter (fun p:W=>decide (¬ (y<(p:O))));have H:=gi c S y;have oQ:i.Nodup:=(dh S).filter _;have pB:d.Pairwise (·>·):=S.filter _;have iL:∀q∈d,ze q∧w< q∧(q:O)<=z^((1/2:O)^(j+1)):=by intro q hq;obtain⟨hqm,hqf⟩:=zz.mp hq;obtain⟨hpr,hqw,_⟩:=e q hqm;simp only[DE,not_lt] at hqf;exact⟨hpr,hqw,hqf⟩
  have P:=ih (j+1) (by omega) (by simpa[Nat.add_assoc,Nat.add_comm 1 f] using X) d pB iL;have K:∀q∈c,2*k< q:=fun q hq=>by have:=(e q hq).2.1;omega
  have V:∀q∈d,2*k< q:=fun q hq=>by have:=(iL q hq).2.1;omega
  let J:=(2:O);have nf:∀p∈i,Z β (yO D/yO (p:O)-1)<=Z β (J^j*s-1):=by
   intro p hp;obtain⟨hpm,_⟩:=zz.mp hp;obtain⟨_,hpw,hpz⟩:=e p hpm;have bC:0< yO (p:O):=CM L (yX x (mod_cast hpw.le));have dC:=by calc yO (p:O)<=yO (z^((1/2:O)^j)):=yX (mod_cast (by omega:0< p)) hpz
     _=(1/2:O)^j*yO z:=zL C _
   apply gr;have hdiv:J^j*s<=yO D/yO (p:O):=by
    dsimp only[s];rw[CS bC];have l:J^j*(yO D/yO z)*((1/2:O)^j*yO z)=yO D:=by
     have v:J^j*(1/2:O)^j=1:=by rw[<-De];norm_num
     calc J^j*(yO D/yO z)*((1/2:O)^j*yO z)=(J^j*(1/2:O)^j)*((yO D/yO z)*yO z):=by ring
      _=1*yO D:=by rw[v,div_mul_cancel₀ _ bD.ne']
      _=yO D:=CY _
    calc J^j*(yO D/yO z)*yO (p:O) <=J^j*(yO D/yO z)*((1/2:O)^j*yO z):=Cs dC (by positivity)
     _=yO D:=l
   linarith
  have eE:aF k c (fun p=>Z β (yO D/yO (p:O)-1))<=aF k d (fun p=>Z β (yO D/yO (p:O)-1))+(Ck k d-Ck k c)*Z β (J^j*s-1):=by
   conv_lhs=>rw[H]
   conv_rhs=>rw[H]
   exact gE k i d _ _ (H▸K) nf
  have jl:Ck k d<=J*J^(6*k)*Ck k c:=by
   by_cases hhi_nil:i=[]
   ·have G:c=d:=by grind
    rw[G];have vW:=bs k d V;have E:(1:O)<=J*J^(6*k):=by have:(1:O)<=J^(6*k):=DX (by norm_num);linarith
    nlinarith
   ·have Y:(w:O)< z^((1/2:O)^j):=by obtain⟨p,hp⟩:=List.exists_mem_of_ne_nil i hhi_nil;obtain⟨hpm,_⟩:=zz.mp hp;obtain⟨_,hpw,hpz⟩:=e p hpm;exact CM (mod_cast hpw) hpz
    let a:O:=max (w:O) y;let b:O:=z^((1/2:O)^j);have u:(w:O)<=a:=Do _ _;have N:=by apply max_le Y.le;apply AF (Dj (mod_cast (by omega:1<=w)) U.le);exact Fp (by norm_num) (by norm_num) (EO j)
    have ft:∀p∈i,ze p∧a<(p:O)∧(p:O)<=b:=by intro p hp;obtain⟨hpm,hpf⟩:=zz.mp hp;obtain⟨hpr,hpw,hpz⟩:=e p hpm;simp only[DE] at hpf;exact⟨hpr,max_lt (mod_cast hpw) hpf,hpz⟩
    have n:=eJ k w (by omega) hw bk i d oQ a b u N ft V;rw[<-H] at n;have cZ:yO b/yO a<=2:=by
     have pR:=CM L (yX x u);rw[CR pR];have wu:yO y<= yO a:=yX (Ae C _) (Dp _ _);have pJ:yO b=(1/2:O)^j*yO z:=zL C _;have wt:yO y=(1/2:O)^(j+1)*yO z:=zL C _;rw[pJ];have h2y:(1/2:O)^j*yO z=2*((1/2:O)^(j+1)*yO z):=by rw[CZ];ring
     linarith
    have qR:(yO b/yO a)^(6*k)<=J^(6*k):=Da (DO (Fm (Dj (mod_cast (by omega:1<=w)) Y.le)) (CM L (yX x u)).le) cZ (6*k);have Q:=bs k c K;have A:(102/100:O)*(yO b/yO a)^(6*k)<=J*J^(6*k):=by
     have:(0:O)<=J^(6*k):=by positivity
     nlinarith
    exact n.trans (Cu A Q.le)
  have h2j:J<=J^j:=by have:J^1<=J^j:=DJ (by norm_num) hj;simpa using this
  have oA:J*J^(6*k)*yR (-(J^j*(s/4)))<=1/2:=by
   have cY:yO 2<1:=by linarith[Aj]
   have h:yO (J*J^(6*k))-J^j*(s/4)<=-1:=by
    rw[Al (by norm_num) (by positivity),zT];have F:(12:O)<=k:=mod_cast hk
    have T:=R;push_cast;nlinarith
   have g:J*J^(6*k)*yR (-(J^j*(s/4)))=yR (yO (J*J^(6*k))-J^j*(s/4)):=by rw[Real.exp_sub,AW (by positivity),Ax,<-Dq]
   rw[g];have r:yR (-1:O)<=1/2:=by rw[Ax,Em (zX 1) (by norm_num)];linarith[Bb]
   exact(Ak.mpr h).trans r
  have oB:(20:O)*J^(6*k)*yR (1/2-(J^j-1)*(s/4))<=1/2:=by
   have cY:yO 2<1:=by linarith[Aj]
   have wm:yO 20<4:=by
    have:(20:O)<J^5:=by norm_num
    have h5:yO (J^5)=5*yO 2:=by rw[zT];norm_num
    have v:yO 2<0.7:=by linarith[Aj]
    linarith[Bo (by norm_num) this]
   have h:yO ((20:O)*J^(6*k))+(1/2-(J^j-1)*(s/4))<=-1:=by
    rw[Al (by norm_num) (by positivity),zT];have F:(12:O)<=k:=mod_cast hk
    have T:=R;push_cast;nlinarith
   have g:(20:O)*J^(6*k)*yR (1/2-(J^j-1)*(s/4))=yR (yO ((20:O)*J^(6*k))+(1/2-(J^j-1)*(s/4))):=by rw[Ac,AW (by positivity)]
   rw[g];have r:yR (-1:O)<=1/2:=by rw[Ax,Em (zX 1) (by norm_num)];linarith[Bb]
   exact(Ak.mpr h).trans r
  have rN:aF k d (fun p=>Z β (yO D/yO (p:O)-1))<=(1/2:O)*(Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4)))):=by
   have qS:yR (-((J^(j+1)-1)*(s/4)))=yR (-(J^j*(s/4)))*yR (-((J^j-1)*(s/4))):=by rw[<-Ac,CZ];congr 1;ring
   have E:Ck k d*(1/10:O)*Z β s*yR (-((J^(j+1)-1)*(s/4)))<=(J*J^(6*k)*yR (-(J^j*(s/4))))*(Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4)))):=by
    have o:(J*J^(6*k)*yR (-(J^j*(s/4))))*(Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4))))=(J*J^(6*k)*Ck k c)*(1/10:O)*Z β s*(yR (-(J^j*(s/4)))*yR (-((J^j-1)*(s/4)))):=by ring
    rw[qS,o];have t:0<=(1/10:O)*Z β s*(yR (-(J^j*(s/4)))*yR (-((J^j-1)*(s/4)))):=by dsimp only[Z];positivity
    have l:=Cu jl t;linarith
   have Q:=bs k c K;have M:0<=Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4))):=by dsimp only[Z];positivity
   exact P.trans (E.trans (Cu oA M))
  have rO:(Ck k d-Ck k c)*Z β (J^j*s-1)<=(1/2:O)*(Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4)))):=by
   have Q:=bs k c K;have fO:Z β (J^j*s-1)=Z β s*yR (1/2-(J^j-1)*(s/4))*yR (-((J^j-1)*(s/4))):=by dsimp only[Z];rw[<-Ac,<-Ac];congr 1;ring
   have E:(Ck k d-Ck k c)*Z β (J^j*s-1)<=Ck k d*Z β (J^j*s-1):=by
    have wK:0<=Z β (J^j*s-1):=by dsimp only[Z];positivity
    nlinarith
   have v:Ck k d*Z β (J^j*s-1)<=((20:O)*J^(6*k)*yR (1/2-(J^j-1)*(s/4)))*(Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4)))):=by
    rw[fO];have o:((20:O)*J^(6*k)*yR (1/2-(J^j-1)*(s/4)))*(Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4))))=(J*J^(6*k)*Ck k c)*(Z β s*yR (1/2-(J^j-1)*(s/4))*yR (-((J^j-1)*(s/4)))):=by ring
    rw[o];have t:0<=Z β s*yR (1/2-(J^j-1)*(s/4))*yR (-((J^j-1)*(s/4))):=by dsimp only[Z];positivity
    exact Cu jl t
   have M:0<=Ck k c*(1/10:O)*Z β s*yR (-((J^j-1)*(s/4))):=by dsimp only[Z];positivity
   exact E.trans (v.trans (Cu oB M))
  linarith
set_option maxHeartbeats 400000 in
lemma kC (k w:W)(Q:12<=k)(hw:2*k< w)(bk:(1000:O)*k<=yO (w:O))(z D:O)(G:(w:O)< z)(V:(400:O)*(k:O)^2<=yO D/yO z)(c:L9)(Y:c.Pairwise (·>·))(i:∀p∈c,ze p∧w< p∧(p:O)<=z):let β:O:=(400:O)*(k:O)^2;let s:O:=yO D/yO z
 aF k c (fun p=>Z β (yO D/yO (p:O)-1))<=Ck k c*Z β s:=by
 intro β s;have y:0< yO (w:O):=by
  have:(0:O)<1000*k:=by positivity
  linarith
 have t:(0:O)< w:=mod_cast (by omega:0< w)
 have L:=DI t G;have C:(1:O)<=z:=Dj (mod_cast (by omega:1<=w)) G.le;have B:=CM y (yX t G.le);have bI:=by have fY:=CM (by positivity) V;exact(Fo B).mp fY
 have fS:∀p∈c,2*k< p:=fun p hp=>by have:=(i p hp).2.1;omega
 have dY:=bs k c fS;have qI:0< Z β s:=zX _;let δ:O:=1/((40:O)*k);let u:O:=z^(1-δ);let A:O:=z^(1/2:O);let d:=c.filter (fun p:W=>decide (u<(p:O)));let a:=c.filter (fun p:W=>decide (¬ (u<(p:O))));have T:=gi c Y u;have iJ:a.Pairwise (·>·):=Y.filter _;let f:=a.filter (fun p:W=>decide (A<(p:O)));let b:=a.filter (fun p:W=>decide (¬ (A<(p:O))));have eB:=gi a iJ A;have X:∀p∈a,2*k< p:=fun p hp=>fS p (zz.mp hp).1;have pz:∀p∈b,2*k< p:=fun p hp=>X p (zz.mp hp).1;have jH:0<δ:=by positivity
 have sn:δ<1/2:=by
  dsimp only[δ];rw[En (by positivity) (by norm_num)];have m:(12:O)<=k:=mod_cast Q
  linarith
 have ng:∀p∈d,Z β (yO D/yO (p:O)-1)<=Z β (s-1):=by intro p hp;obtain⟨_,hpw,hpz⟩:=i p (zz.mp hp).1;have bC:0< yO (p:O):=CM y (yX t (mod_cast hpw.le));have dC:=yX (mod_cast (by omega:0< p)) hpz;apply gr;have:s<=yO D/yO (p:O):=DM bI.le bC dC;linarith
 have xd:aF k c (fun p=>Z β (yO D/yO (p:O)-1))<=aF k a (fun p=>Z β (yO D/yO (p:O)-1))+(Ck k a-Ck k c)*Z β (s-1):=by
  conv_lhs=>rw[T]
  conv_rhs=>rw[T]
  exact gE k d a _ _ (T▸fS) ng
 have wT:Ck k a<=(12/10:O)*Ck k c:=by
  let o:O:=max (w:O) u;have g:(w:O)<=o:=Do _ _;have K:=by
   apply max_le G.le;calc u=z^(1-δ):=rfl
    _<=z^(1:O):=AF C (by linarith)
    _=z:=j20 z
  have oO:∀p∈d,ze p∧o<(p:O)∧(p:O)<=z:=by intro p hp;obtain⟨hpm,hpf⟩:=zz.mp hp;obtain⟨hpr,hpw,hpz⟩:=i p hpm;simp only[DE] at hpf;exact⟨hpr,max_lt (mod_cast hpw) hpf,hpz⟩
  have e:=eJ k w (by omega) hw bk d a ((dh Y).filter _) o z g K oO X;rw[<-T] at e;have U:yO z/yO o<=(1-δ)⁻¹:=by
   have pP:=CM y (yX t g);rw[CR pP];have se:yO u<= yO o:=yX (Ae L _) (Dp _ _);have pX:yO u=(1-δ)*yO z:=zL L _;have ic:0<1-δ:=by linarith
   have:(1-δ)⁻¹*((1-δ)*yO z)=yO z:=by rw[<-CN,EN ic.ne',CY]
   have n:=Cs (pX ▸ se) (inv_nonneg.mpr ic.le);linarith
  have wM:(yO z/yO o)^(6*k)<=117/100:=by
   have oU:=jI jH.le sn.le;have F:=Da (DO B.le (CM y (yX t g)).le) (U.trans oU) (6*k);have S:(yR (2*δ))^(6*k)=yR (3/10:O):=by
    rw[<-Bn];congr 1;dsimp only[δ];have E:(k:O)≠0:=by positivity
    push_cast;field_simp;ring
   have oV:(1-δ)⁻¹<=yR (1/((39:O)*k)):=by
    have h1d:0<1-δ:=by linarith
    have P:(1-δ)⁻¹<=1+1/((39:O)*k):=by
     rw[inv_le_iff_one_le_mul₀' h1d];dsimp only[δ];have m:(12:O)<=k:=mod_cast Q;have n:(1-1/((40:O)*k))*(1+1/((39:O)*k))=1+(k-1)/((1560:O)*k^2):=by
      have E:(k:O)≠0:=by positivity
      field_simp;ring
     rw[n];have:(0:O)<=(k - 1)/((1560:O)*k^2):=DO (by linarith) (by positivity);linarith
    exact P.trans (by linarith[Real.add_one_le_exp (1/((39:O)*k))])
   have h1':=Da (DO B.le (CM y (yX t g)).le) (U.trans oV) (6*k);have h2':(yR (1/((39:O)*k)))^(6*k)=yR (2/13:O):=by
    rw[<-Bn];congr 1;have E:(k:O)≠0:=by positivity
    push_cast;field_simp;ring
   have h3':yR (2/13:O)<=117/100:=by have h:=Bm (show |(2/13:O)| <= 1 by norm_num) (show 0<3 by norm_num);simp only[Aa,AT,AU,DH,Dh] at h;norm_num[jw] at h;linarith
   linarith
  have h12:(102/100:O)*(yO z/yO o)^(6*k)<=12/10:=by linarith
  exact e.trans (Cu h12 dY.le)
 have xf:(Ck k a-Ck k c)*Z β (s-1)<=(1/2:O)*(Ck k c*Z β s):=by
  have qJ:Z β (s-1)=Z β s*yR (1/2:O):=by dsimp only[Z];rw[<-Ac];congr 1;ring
  have oC:yR (1/2:O)<=2:=by have h:=Bm (show |(1/2:O)| <= 1 by norm_num) (show 0<3 by norm_num);simp only[Aa,AT,AU,DH,Dh] at h;norm_num[jw] at h;linarith
  rw[qJ];have F:(Ck k a - Ck k c)*(Z β s*yR (1/2:O)) <= (2/10*Ck k c)*(Z β s*yR (1/2:O)):=Cu (by linarith) (by positivity);have S:(2/10*Ck k c)*(Z β s*yR (1/2:O)) <= (2/10*Ck k c)*(Z β s*2):=Cs (Cs oC qI.le) (by positivity);have h3:0<=Ck k c*Z β s:=by positivity
  linarith
 have nh:∀p∈f,Z β (yO D/yO (p:O)-1)<=Z β (s*(1+δ)-1):=by
  intro p hp;have py:=(zz.mp hp).1;obtain⟨hpm,hpf0⟩:=zz.mp py;obtain⟨_,hpw,_⟩:=i p hpm;simp only[DE,not_lt] at hpf0;have bC:0< yO (p:O):=CM y (yX t (mod_cast hpw.le));have dC:=by calc yO (p:O)<=yO u:=yX (mod_cast (by omega:0< p)) hpf0
    _=(1-δ)*yO z:=zL L _
  apply gr;have hdiv:s*(1+δ)<=yO D/yO (p:O):=by
   dsimp only[s];rw[CS bC];have fQ:(1+δ)*(1-δ)<=1:=by nlinarith
   calc yO D/yO z*(1+δ)*yO (p:O) <= yO D/yO z*(1+δ)*((1 - δ)*yO z):=Cs dC (by positivity)
    _=((1+δ)*(1-δ))*((yO D/yO z)*yO z):=by ring
    _=((1+δ)*(1-δ))*yO D:=by rw[div_mul_cancel₀ _ B.ne']
    _<=1*yO D:=Cu fQ bI.le
    _=yO D:=CY _
  linarith
 have xe:aF k a (fun p=>Z β (yO D/yO (p:O)-1))<=aF k b (fun p=>Z β (yO D/yO (p:O)-1))+(Ck k b-Ck k a)*Z β (s*(1+δ)-1):=by
  conv_lhs=>rw[eB]
  conv_rhs=>rw[eB]
  exact gE k f b _ _ (eB▸X) nh
 let J:=(2:O);have jm:Ck k b<=J*J^(6*k)*Ck k c:=by
  have js:c=(d++f)++b:=by grind
  have qn:=by have R:=dh Y;rw[js] at R;exact(List.nodup_append.mp R).1
  let x:O:=max (w:O) A;have r:(w:O)<=x:=Do _ _;have M:=by
   apply max_le G.le;calc A=z^(1/2:O):=rfl
    _<=z^(1:O):=AF C (by norm_num)
    _=z:=j20 z
  have ft:∀p∈d++f,ze p∧x<(p:O)∧(p:O)<=z:=by
   intro p hp;rcases List.mem_append.mp hp with hp0 | hp1
   ·obtain⟨hpm,hpf0⟩:=zz.mp hp0;obtain⟨hpr,hpw,hpz⟩:=i p hpm;simp only[DE] at hpf0;have sf:A<=u:=AF C (by linarith);exact⟨hpr,max_lt (mod_cast hpw) (DW sf hpf0),hpz⟩
   ·obtain⟨hlo0m,hpf1⟩:=zz.mp hp1;obtain⟨hpm,_⟩:=zz.mp hlo0m;obtain⟨hpr,hpw,hpz⟩:=i p hpm;simp only[DE] at hpf1;exact⟨hpr,max_lt (mod_cast hpw) hpf1,hpz⟩
  have e:=eJ k w (by omega) hw bk (d++f) b qn x z r M ft pz;rw[<-js] at e;have U:yO z/yO x<=2:=by have pQ:=CM y (yX t r);rw[CR pQ];have xh:yO A<= yO x:=yX (Ae L _) (Dp _ _);have wv:yO A=(1/2:O)*yO z:=zL L _;linarith
  have wN:(yO z/yO x)^(6*k)<=J^(6*k):=Da (DO B.le (CM y (yX t r)).le) U (6*k);have H:(102/100:O)*(yO z/yO x)^(6*k)<=J*J^(6*k):=by
   have:(0:O)<=J^(6*k):=by positivity
   nlinarith
  exact e.trans (Cu H dY.le)
 have rN:(Ck k b-Ck k a)*Z β (s*(1+δ)-1)<=(1/4:O)*(Ck k c*Z β s):=by
  have fO:Z β (s*(1+δ)-1)=Z β s*yR ((1-s*δ)/2):=by dsimp only[Z];rw[<-Ac];congr 1;ring
  have vV:=bs k a X;have wI:0<=Z β (s*(1+δ)-1):=(zX _).le;have aK:J*J^(6*k)*yR ((1-s*δ)/2)<=1/4:=by
   have cY:yO 2<0.7:=by linarith[Aj]
   have hsδ:(10:O)*k<= s*δ:=by
    dsimp only[δ];have E:(k:O)≠0:=by positivity
    have v:(400:O)*(k:O)^2*(1/((40:O)*k))=(10:O)*k:=by field_simp;ring
    have n:=Cu V jH.le;linarith
   have l:yO (J*J^(6*k))+(1-s*δ)/2<=-2:=by
    rw[Al (by norm_num) (by positivity),zT];have m:(12:O)<=k:=mod_cast Q
    push_cast;nlinarith
   have j:J*J^(6*k)*yR ((1-s*δ)/2)=yR (yO (J*J^(6*k))+(1-s*δ)/2):=by rw[Ac,AW (by positivity)]
   rw[j];have he2:yR (-2:O)<=1/4:=by
    rw[Ax,Em (zX 2) (by norm_num)];have:yR 2=yR 1*yR 1:=by rw[<-Ac];norm_num
    nlinarith[Bb]
   exact(Ak.mpr l).trans he2
  have F:(Ck k b-Ck k a)*Z β (s*(1+δ)-1)<=Ck k b*Z β (s*(1+δ)-1):=by nlinarith
  have S:Ck k b*Z β (s*(1+δ)-1)<=(J*J^(6*k)*yR ((1-s*δ)/2))*(Ck k c*Z β s):=by
   rw[fO];have v:(J*J^(6*k)*yR ((1-s*δ)/2))*(Ck k c*Z β s)=(J*J^(6*k)*Ck k c)*(Z β s*yR ((1-s*δ)/2)):=by ring
   rw[v];exact Cu jm (by positivity)
  exact F.trans (S.trans (Cu aK (by positivity)))
 have pA:∀q∈b,ze q∧w< q∧(q:O)<=z^((1/2:O)^1):=by grind
 obtain⟨fuel,em⟩:∃fuel:W,yO z*(1/2:O)^(1+fuel)<=yO (w:O):=by obtain⟨N,hN⟩:=exists_pow_lt_of_lt_one (Dm y B) (show (1/2:O)<1 by norm_num);refine⟨N,?_⟩;have F:(1/2:O)^(1+N)<=(1/2:O)^N:=Fp (by norm_num) (by norm_num) (Nat.le_add_left N 1);have S:=(lt_div_iff₀ B).mp hN;nlinarith
 have os:=vk k w Q hw bk z D G V fuel 1 CX em b (iJ.filter _) pA;have rO:aF k b (fun p=>Z β (yO D/yO (p:O)-1))<=(1/4:O)*(Ck k c*Z β s):=by
  have aK:J*J^(6*k)*(1/10:O)*yR (-((J^1-1)*(s/4)))<=1/4:=by
   have cY:yO 2<1:=by linarith[Aj]
   have l:yO (J*J^(6*k))-s/4<=-1:=by
    rw[Al (by norm_num) (by positivity),zT];have m:(12:O)<=k:=mod_cast Q
    have hs1:=V;have hk2:(12:O)*(k:O)<=(k:O)^2:=by
     have:0<=((k:O)-12)*(k:O):=by positivity
     linarith
    have h6k:(6*k:W)*yO 2<=(6*k:O):=by
     have hnn:(0:O)<=(6*k:W):=by positivity
     have:=Cs cY.le hnn;push_cast at this ⊢;linarith
    linarith
   have j:J*J^(6*k)*yR (-((J^1-1)*(s/4)))=yR (yO (J*J^(6*k))-s/4):=by
    have ry:-((J^1-1)*(s/4))=-(s/4):=by ring
    rw[ry,Real.exp_sub,AW (by positivity),Ax,<-Dq]
   have he1:yR (-1:O)<=1/2:=by rw[Ax,Em (zX 1) (by norm_num)];linarith[Bb]
   have P:J*J^(6*k)*yR (-((J^1-1)*(s/4)))<=1/2:=by rw[j];exact(Ak.mpr l).trans he1
   linarith
  have F:Ck k b*(1/10:O)*Z β s*yR (-((J^1-1)*(s/4)))<=(J*J^(6*k)*(1/10:O)*yR (-((J^1-1)*(s/4))))*(Ck k c*Z β s):=by
   have v:(J*J^(6*k)*(1/10:O)*yR (-((J^1-1)*(s/4))))*(Ck k c*Z β s)=(J*J^(6*k)*Ck k c)*((1/10:O)*Z β s*yR (-((J^1-1)*(s/4)))):=by ring
   rw[v,CN (Ck k b),CN (Ck k b)];exact Cu jm (by positivity)
  exact os.trans (F.trans (Cu aK (by positivity)))
 linarith
lemma kx (k w:W)(r:12<=k)(o:2*k<w)(n:(1000:O)*k<=yO (w:O)):let β:O:=(400:O)*(k:O)^2
 ∀(N:W)(J:L9),ln0 J<=N->J.Pairwise (·> ·)->(∀p∈J,ze p∧w<p)->∀(z D:O),0<D->(w:O)<z->(∀p∈J,(p:O)<=z)->((β<=yO D/yO z->ab true β D J (aA k)-Ck k J<=Ck k J*Z β (yO D/yO z))∧(β+1<=yO D/yO z->Ck k J-ab false β D J (aA k)<=Ck k J*Z β (yO D/yO z))):=by
 intro β N;have j:0<yO w:=by
  have:(0:O)<1000*k:=by positivity
  linarith
 have d:(0:O)<w:=mod_cast (by omega:0<w)
 induction N with
 | zero=>intro J hlen _ _ z D _ _ _;have h:=List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen);subst h;constructor<;>intro _<;>simp only[ab,gy,aA,Nat.primeFactors_one,Finset.prod_empty,sub_self,CY]<;>exact(zX _).le
 | succ N ih=>
  intro J hlen am hps z D bI hz hpz;have s:=fun p hp=>(hps p hp).1;have i:=dh am;have C:=DI d hz;have x:=CM j (yX d hz.le);have m:∀(hi:L9)(p:W)(qs:L9),J=hi++p::qs->ln0 qs<=N∧qs.Pairwise (·> ·)∧(∀q∈qs,ze q∧w<q)∧(w:O)<(p:O)∧(∀q∈qs,(q:O)<=(p:O))∧(p:O)<=z:=by
   intro hi p qs heq;have f:ln0 qs<=N:=by have:=Ct ln0 heq;simp only[List.length_append,Eo] at this;omega
   have A:=(List.pairwise_append.mp (heq▸am)).2.1;obtain⟨hp_gt,hqs_desc⟩:=AZ.mp A;have l:=heq▸List.mem_append_right hi (zr ..);have t:∀q∈qs,q∈J:=fun q hq=>heq▸List.mem_append_right hi (zl p hq);exact⟨f,hqs_desc,fun q hq=>hps q (t q hq),mod_cast (hps p l).2,fun q hq=>mod_cast (hp_gt q hq).le,hpz p l⟩
  constructor
  ·intro hs;apply(lu k β D J (fun p=>Z β (yO D/yO p-1)) s i _).trans
   ·exact kC k w r o n z D hz hs J am (fun p hp=>⟨(hps p hp).1,(hps p hp).2,hpz p hp⟩)
   ·intro hi p qs heq;obtain⟨f,hqs_desc,hqs_p,hwp,hqp,hpz_p⟩:=m hi p qs heq;have b:=DI d hwp;have e:=CM j (yX d hwp.le);have g:yO (D/(p:O))/yO p=yO D/yO p-1:=by rw[zW bI.ne' b.ne',sub_div,div_self e.ne']
    split_ifs with hcut
    ·have c:β+1<=yO (D/(p:O))/yO p:=by
      rw[g];have v:=by calc _=yO ((p:O)^(β+2)):=(zL b _).symm
        _<=yO D:=yX (Ae b _) hcut
      have:β+2<=yO D/yO p:=(CS e).mpr v;linarith
     have a:=(ih qs f hqs_desc hqs_p (p:O) (D/(p:O)) (Dm bI b) hwp hqp).2 c;rwa [g] at a
    ·push Not at hcut;have y:=by calc _<yO ((p:O)^(β+2)):=Bo bI hcut
       _=(β+2)*yO p:=zL b _
     have E:=(EP e).mpr y;have H:1<=Z β (yO D/yO p-1):=by dsimp only[Z];exact Real.one_le_exp (by linarith)
     have G:=bs k qs (fun q hq=>by have:=(hqs_p q hq).2;omega);nlinarith
  ·intro hs;apply(ls k β D J (fun p=>Z β (yO D/yO p-1)) s i _).trans
   ·exact kC k w r o n z D hz (by linarith) J am (fun p hp=>⟨(hps p hp).1,(hps p hp).2,hpz p hp⟩)
   ·intro hi p qs heq;obtain⟨f,hqs_desc,hqs_p,hwp,hqp,hpz_p⟩:=m hi p qs heq;have b:=DI d hwp;have e:=CM j (yX d hwp.le);have g:yO (D/(p:O))/yO p=yO D/yO p-1:=by rw[zW bI.ne' b.ne',sub_div,div_self e.ne']
    have u:=by
     have B:0<β:=by positivity
     have:0<yO D/yO z:=by linarith
     exact(Fo x).mp this
    have c:β<=yO (D/(p:O))/yO p:=by rw[g];have F:=DM u.le e (yX b hpz_p);linarith
    have a:=(ih qs f hqs_desc hqs_p (p:O) (D/(p:O)) (Dm bI b) hwp hqp).1 c;rwa [g] at a
def al (a:CQ)(Z D:O):L9->N9
 | []=>{1}
 | p::ps=>match a with
  | false=>al false Z D ps∪(al true Z (D/(p:O)) ps).image (p* ·)
  | true=>if (p:O)^(Z+2)<=D then al true Z D ps∪(al false Z (D/(p:O)) ps).image (p* ·) else al true Z D ps
lemma gm (a:CQ)(Z D:O)(b:L9)(h:∀p∈b,ze p):∀d∈al a Z D b,0<d∧∀q∈pf0 d,q∈b:=by induction b generalizing a D with
 | nil=>
  intro d hd;simp only[al,AQ] at hd;subst hd;simp
 | cons p b ih=>
  have f:=h p (zr ..);have c:=fun q hq=>h q (zl p hq);intro d hd;have g:∀(s1 s2:CQ),d∈al s1 Z D b∪(al s2 Z (D/(p:O)) b).image (p* ·)->0<d∧∀q∈pf0 d,q∈p::b:=by
   intro s1 s2 hm;rcases zS.mp hm with hm | hm
   ·obtain⟨hd0,hpf⟩:=ih s1 D c d hm;exact⟨hd0,fun q hq=>zl p (hpf q hq)⟩
   ·rcases Af.mp hm with ⟨d',hd',rfl⟩;obtain⟨hd'0,hpf⟩:=ih s2 (D/(p:O)) c d' hd';refine⟨zH f.pos hd'0,fun q hq=>?_⟩;rw[AE f.ne_zero hd'0.ne',zS] at hq;rcases hq with hq | hq
    ·have e:=zK.mp hq;have:q=p:=(AX e.1 f).mp e.2.1;subst this;exact zr ..
    ·exact zl p (hpf q hq)
  cases a
  ·exact g false true hd
  ·simp only[al] at hd;split_ifs at hd
   ·exact g true false hd
   ·obtain⟨hd0,hpf⟩:=ih true D c d hd;exact⟨hd0,fun q hq=>zl p (hpf q hq)⟩
lemma dO (c:CQ)(Z D:O)(g:L9)(f:W->O)(m:∀p∈g,ze p)(j:g.Nodup):bx c Z D g f=∑d∈al c Z D g,f d:=by induction g generalizing c D f with
 | nil=>simp[bx,al]
 | cons p g ih=>
  have k:=m p (zr ..);have e:=fun q hq=>m q (zl p hq);obtain⟨hp_not,aQ⟩:=Ad.mp j;have l:∀(s1 s2:CQ),Disjoint (al s1 Z D g) ((al s2 Z (D/(p:O)) g).image (p* ·)):=by intro s1 s2;rw[Fq];intro d hd1 hd2;rcases Af.mp hd2 with ⟨d',hd',rfl⟩;obtain⟨hd1_pos,hpf1⟩:=gm s1 Z D g e (p*d') hd1;exact hp_not (hpf1 p (zK.mpr ⟨k,DN p d',hd1_pos.ne'⟩))
  have i:Dr (p* ·):=fun a b h=>j8 k.pos h;cases c
  ·simp only[bx,al];rw[Finset.sum_union (l false true),Finset.sum_image (fun _ _ _ _ h=>i h),ih false D f e aQ,ih true (D/(p:O)) (fun d=>f (p*d)) e aQ]
  ·simp only[bx,al];split_ifs
   ·rw[Finset.sum_union (l true false),Finset.sum_image (fun _ _ _ _ h=>i h),ih true D f e aQ,ih false (D/(p:O)) (fun d=>f (p*d)) e aQ]
   ·exact ih true D f e aQ
lemma jQ (a:CQ)(Z D:O)(c:L9)(w:0<=Z)(m:∀p∈c,ze p)(t:c.Pairwise (·> ·))(i:1<=D)(l:a=false->∀p∈c,(p:O)<=D):∀d∈al a Z D c,1<=d∧(d:O)<=D:=by induction c generalizing a D with
 | nil=>intro d hd;simp only[al,AQ] at hd;simp_all
 | cons p c ih=>
  have g:=m p (zr ..);have b:=fun q hq=>m q (zl p hq);obtain⟨hp_gt,cs⟩:=AZ.mp t;have f:(0:O)<p:=mod_cast g.pos
  have v:(2:O)<=p:=mod_cast g.two_le;intro d hd;cases a
  ·simp only[al,zS] at hd;rcases hd with hd | hd
   ·exact ih false D b cs i (fun _ q hq=>l rfl q (zl p hq)) d hd
   ·rcases Af.mp hd with ⟨d',hd',rfl⟩;have k:=l rfl p (zr ..);obtain⟨hd'1,hd'D⟩:=ih true (D/(p:O)) b cs ((one_le_div f).mpr k) (fun h=>by cases h) d' hd';refine⟨zH g.pos hd'1,?_⟩;push_cast;calc (p:O)*(d':O)<=(p:O)*(D/(p:O)):=Cs hd'D f.le
     _=D:=mul_div_cancel₀ D f.ne'
  ·simp only[al] at hd;split_ifs at hd with hcut
   ·rcases zS.mp hd with hd | hd
    ·exact ih true D b cs i (fun h=>by cases h) d hd
    ·rcases Af.mp hd with ⟨d',hd',rfl⟩;have o:=by
      have j:(p:O)^(2:O)=(p:O)*(p:O):=by rw[show (2:O)=((2:W):O) by norm_num,Ay,sq]
      calc (p:O)*(p:O)=(p:O)^(2:O):=j.symm
       _<=(p:O)^(Z+2):=(AF (by linarith) (by linarith))
       _<=D:=hcut
     have u:=(CS f).mpr o;have r:∀q∈c,(q:O)<=D/(p:O):=fun q hq=>by have n:(q:O)<(p:O):=mod_cast hp_gt q hq;linarith
     obtain⟨hd'1,hd'D⟩:=ih false (D/(p:O)) b cs (by linarith) (fun _=>r) d' hd';refine⟨zH g.pos hd'1,?_⟩;push_cast;calc (p:O)*(d':O)<=(p:O)*(D/(p:O)):=Cs hd'D f.le
      _=D:=mul_div_cancel₀ D f.ne'
   ·exact ih true D b cs i (fun h=>by cases h) d hd
lemma uc (k d:W)(i:1<=k)(r:1<=d):(k:O)^d.primeFactors.card<=(k:O)^(k^4)*(d:O)^(1/4:O):=by
 let b:=d.primeFactors.filter (·<=k^4);let a:=d.primeFactors.filter (fun p=>¬ p<=k^4);have o:d.primeFactors.card=b.card+a.card:=by dsimp only[b,a];exact(Finset.card_filter_add_card_filter_not (s:=pf0 d) (p:=(·<=k^4))).symm
 have g:b.card<=k^4:=by
  have c:b⊆zs 1 (k^4):=by intro p hp;obtain⟨hpm,hple⟩:=yS.mp hp;exact zo.mpr ⟨(zK.mp hpm).1.pos,hple⟩
  calc _<=(zs 1 (k^4)).card:=zA c
   _=k^4:=by simp
 have l:(k:O)^b.card<=(k:O)^(k^4):=DJ (mod_cast i) g;have n:(k:O)^a.card<=(d:O)^(1/4:O):=by
  have j:(∏p∈a,p)∣d:=by have q:=Finset.prod_dvd_prod_of_subset a (pf0 d) id (Finset.filter_subset _ _);exact q.trans (Nat.prod_primeFactors_dvd d)
  have m:(∏p∈a,(p:O))<=(d:O):=by rw[<-Nat.cast_prod];exact_mod_cast Az (by omega) j
  have h:((k:O)^a.card)^(4:W)<=(d:O):=by calc _=((k:O)^(4:W))^a.card:=by rw[<-CT,<-CT,CI]
    _=∏_p∈a,(k:O)^(4:W):=by rw[Finset.prod_const]
    _<=∏p∈a,(p:O):=by apply AV (fun _ _=>by positivity);intro p hp;have f:k^4<p:=not_le.mp (yS.mp hp).2;exact_mod_cast f.le
    _<=(d:O):=m
  have e:0<=(k:O)^a.card:=by positivity
  calc _=(((k:O)^a.card)^(4:O))^(1/4:O):=by rw[<-Am e];norm_num
   _=(((k:O)^a.card)^(4:W))^(1/4:O):=by simp_all
   _<=(d:O)^(1/4:O):=Bp (by positivity) h (by norm_num)
 rw[o,zzCC];exact Dn l n (by positivity) (by positivity)
lemma kr (a:CQ)(k:W)(j:1<=k)(Z D:O)(h:0<=Z)(i:1<=D)(b:L9)(f:∀p∈b,ze p)(g:b.Pairwise (·> ·))(c:∀p∈b,(p:O)<=D):bx a Z D b (fun d=>(k:O)^d.primeFactors.card)<=(k:O)^(k^4)*D*D^(1/4:O):=by
 rw[dO a Z D b _ f (dh g)];have e:al a Z D b⊆zs 1 ⌊D⌋₊:=by intro d hd;obtain⟨hd1,hdD⟩:=jQ a Z D b h f g i (fun _=>c) d hd;exact zo.mpr ⟨hd1,Nat.le_floor hdD⟩
 have l:=by
  have m:=by calc _<=(zs 1 ⌊D⌋₊).card:=zA e
   _= ⌊D⌋₊:=by simp
  exact(mod_cast m:((al a Z D b).card:O)<=(⌊D⌋₊:O)).trans (Nat.floor_le (by linarith))
 calc∑d∈al a Z D b,(k:O)^d.primeFactors.card <=∑_d∈al a Z D b,((k:O)^(k^4)*D^(1/4:O)):=by apply zc;intro d hd;obtain⟨hd1,hdD⟩:=jQ a Z D b h f g i (fun _=>c) d hd;exact(uc k d j hd1).trans (Cs (Bp (by positivity) hdD (by norm_num)) (by positivity))
  _=((al a Z D b).card:O)*((k:O)^(k^4)*D^(1/4:O)):=by simp[An,CG]
  _<=D*((k:O)^(k^4)*D^(1/4:O)):=Cu l (by positivity)
  _=(k:O)^(k^4)*D*D^(1/4:O):=by ring
lemma gQ (M r:W)(a:0<M)(j:r<M):∀N:W,((zq 0 N).filter (fun n=>n % M=r)).card=(N+M-1-r)/M:=by intro N;induction N with
 | zero=>simp only[Finset.Ico_self,Finset.filter_empty,Finset.card_empty];symm;exact AG (by omega)
 | succ N ih=>
  have f:zq 0 (N+1)=insert N (zq 0 N):=by grind
  rw[f,Finset.filter_insert];have b:N∉(zq 0 N).filter (fun n=>n % M=r):=by simp
  have h:N+1+M-1-r=(N+M-1-r)+1:=by omega
  rw[h];have i:=Bq N M;split_ifs with hmod
  ·rw[Finset.card_insert_of_notMem b,ih];have c:(N+M-1-r)+1=M*(N/M+1):=by rw[Ao,zzCU];omega
   have d:N+M-1-r=M*(N/M)+(M-1):=by omega
   rw[c,Nat.mul_div_right _ a,d,Bc a,AG (by omega:M-1<M),DP]
  ·rw[ih];have g:=AH N a;by_cases hcmp:N % M<r
   ·have c:(N+M-1-r)+1=M*(N/M)+(N % M+M-r):=by omega
    have d:N+M-1-r=M*(N/M)+(N % M+M-1-r):=by omega
    rw[c,d,Bc a,Bc a,AG (by omega:N % M+M-r<M),AG (by omega:N % M+M-1-r<M)]
   ·have e:r<N % M:=by omega
    have c:(N+M-1-r)+1=M*(N/M+1)+(N % M-r):=by rw[Ao,zzCU];omega
    have d:N+M-1-r=M*(N/M+1)+(N % M-1-r):=by rw[Ao,zzCU];omega
    rw[c,d,Bc a,Bc a,AG (by omega:N % M-r<M),AG (by omega:N % M-1-r<M)]
lemma lw (x M r:W)(b:0<M):
 |(((yZ x (2*x)).filter (fun n=>n≡r [MOD M])).card:O)-(x:O)/(M:O)|<=1:=by
 let a:=r % M;have e:=AH r b;have l:(yZ x (2*x)).filter (fun n=>n≡r [MOD M])=(zq 0 (2*x+1)).filter (fun n=>n % M=a) \ (zq 0 (x+1)).filter (fun n=>n % M=a):=by ext n;rw[yS,zZ,Finset.mem_sdiff,yS,yS,Aw,Aw];dsimp only[Bd,a];omega
 have c:(zq 0 (x+1)).filter (fun n=>n % M=a)⊆(zq 0 (2*x+1)).filter (fun n=>n % M=a):=by grind
 rw[l,Finset.card_sdiff_of_subset c,gQ M a b e (2*x+1),gQ M a b e (x+1)];let u:=x+M-a;have f:x+1+M-1-a=u:=by omega
 have g:2*x+1+M-1-a=u+x:=by omega
 rw[f,g];have d:u/M<=(u+x)/M:=j5 (Fr u x);rw[Ep d];have o:(0:O)<M:=mod_cast b;have i:((u+x)/M:W)*M+(u+x) % M=u+x:=by linarith[Bq (u+x) M]
 have h:(u/M:W)*M+u % M=u:=by linarith[Bq u M]
 have j:=by have:=Ct (fun n:W=>(n:O)) i;simpa only[Br,Be] using this
 have k:=by have:=Ct (fun n:W=>(n:O)) h;simpa only[Br,Be] using this
 have m:((((u+x)/M:W):O)-((u/M:W):O)-(x:O)/(M:O))*(M:O)=((u % M:W):O)-(((u+x) % M:W):O):=by field_simp;linarith
 have q:(0:O)<=((u % M:W):O)∧((u % M:W):O)<(M:O):=⟨by positivity,mod_cast AH u b⟩;have p:(0:O)<=(((u+x) % M:W):O)∧(((u+x) % M:W):O)<(M:O):=⟨by positivity,mod_cast AH (u+x) b⟩;rw[jw];constructor
 ·nlinarith
 ·nlinarith
lemma mm (x a C k:W)(f:0<a)(B:1<=k)(e:L9)(h:e.Nodup)(o:∀p∈e,ze p∧2*k<p∧zm a p):
 |(((yZ x (2*x)).filter (fun n=>n≡C [MOD a]∧∀p∈e,n % p<k)).card:O) - ((x:O)/(a:O))*(∏p∈e.toFinset,(k:O)/(p:O))|<=(k:O)^(ln0 e):=by induction e generalizing a C with
 | nil=>
  simp only[List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true,List.toFinset_nil,Finset.prod_empty,zzCU,List.length_nil,DH];exact lw x a C f
 | cons p rs ih=>
  obtain⟨hp_not,hrs_nd⟩:=Ad.mp h;obtain⟨Ch,hpk,hQ'p⟩:=o p (zr ..);have w:(yZ x (2*x)).filter (fun n=>n≡C [MOD a]∧∀q∈p::rs,n % q<k)=(yW k).biUnion (fun r=>(yZ x (2*x)).filter (fun n=>n≡(zu hQ'p C r).val [MOD a*p]∧∀q∈rs,n % q<k)):=by
   ext n;simp only[yS,Bs,zN,List.mem_cons,forall_eq_or_imp];constructor
   ·rintro⟨hnI,hnQ,hnp,hnrs⟩;refine⟨n % p,hnp,hnI,?_,hnrs⟩;have b:=(zu hQ'p C (n % p)).property;rw[<-Ag hQ'p];exact⟨hnQ.trans b.1.symm,(Nat.mod_modEq n p).symm.trans b.2.symm⟩
   ·rintro⟨r,hrk,hnI,hnQp,hnrs⟩;have b:=(zu hQ'p C r).property;rw[<-Ag hQ'p] at hnQp;refine⟨hnI,hnQp.1.trans b.1,?_,hnrs⟩;have y:=hnQp.2.trans b.2;rw[y,zO (by omega:r<p)];exact hrk
  have u:Set.PairwiseDisjoint (↑(yW k):Set W) (fun r=>(yZ x (2*x)).filter (fun n=>n≡(zu hQ'p C r).val [MOD a*p]∧∀q∈rs,n % q<k)):=by intro r1 hr1 r2 hr2 d;dsimp only[Function.onFun];rw[Fq];intro n hn1 hn2;have s:=(yS.mp hn1).2.1;have l:=(yS.mp hn2).2.1;rw[<-Ag hQ'p] at s l;have g:=(zu hQ'p C r1).property.2;have i:=(zu hQ'p C r2).property.2;have c:r1 % p=r2 % p:=((s.2.trans g).symm.trans (l.2.trans i));have m:=zN.mp hr1;have j:=zN.mp hr2;rw[zO (by omega:r1<p),zO (by omega:r2<p)] at c;exact d c
  rw[w,Finset.card_biUnion u,Nat.cast_sum];have v:∏q∈(p::rs).toFinset,(k:O)/(q:O)=((k:O)/(p:O))*∏q∈rs.toFinset,(k:O)/(q:O):=by rw[List.toFinset_cons,AY (by simpa using hp_not)]
  rw[v];have A:((x:O)/(a:O))*(((k:O)/(p:O))*∏q∈rs.toFinset,(k:O)/(q:O))=∑_r∈yW k,(((x:O)/((a*p:W):O))*∏q∈rs.toFinset,(k:O)/(q:O)):=by rw[An,Finset.card_range,CG];push_cast;ring
  rw[A,<-Bt];calc _<=∑r∈yW k,
    |(((yZ x (2*x)).filter (fun n=>n≡(zu hQ'p C r).val [MOD a*p]∧∀q∈rs,n % q<k)).card:O) - ((x:O)/((a*p:W):O))*∏q∈rs.toFinset,(k:O)/(q:O)|:=Finset.abs_sum_le_sum_abs _ _
   _<=∑_r∈yW k,(k:O)^(ln0 rs):=by apply zc;intro r _;apply ih (a*p) (zu hQ'p C r).val (zH f Ch.pos) hrs_nd;intro q hqrs;obtain⟨bQ,hqk,hQ'q⟩:=o q (zl p hqrs);refine⟨bQ,hqk,hQ'q.mul_left ?_⟩;have d:p≠q:=fun c=>hp_not (c▸hqrs);exact(Ap Ch bQ).mpr d
   _=(k:O)^(ln0 (p::rs)):=by rw[An,Finset.card_range,CG,Eo,DY]
lemma gR (x c m k d:W)(g:0<c)(i:1<=k)(j:∀p∈pf0 d,ze p∧2*k<p∧zm c p):
 |(((yZ x (2*x)).filter (fun n=>n≡m [MOD c]∧∀p∈pf0 d,n % p<k)).card:O) - ((x:O)/(c:O))*aA k d|<=(k:O)^d.primeFactors.card:=by
 let b:=d.primeFactors.toList;have h:b.Nodup:=Finset.nodup_toList _;have a:∀p,p∈b↔p∈pf0 d:=fun p=>Finset.mem_toList;have e:ln0 b=d.primeFactors.card:=Finset.length_toList _;have f:b.toFinset=pf0 d:=by ext p;simp[b]
 have l:(yZ x (2*x)).filter (fun n=>n≡m [MOD c]∧∀p∈pf0 d,n % p<k)=(yZ x (2*x)).filter (fun n=>n≡m [MOD c]∧∀p∈b,n % p<k):=by ext n;simp[a]
 rw[l,<-e,show aA k d=∏p∈b.toFinset,(k:O)/(p:O) by rw[f];rfl];exact mm x c m k g i b h (fun p hp=>j p ((a p).mp hp))
lemma ks {α:Type*}(s:Iz α)(b:CQ)(Z D:O)(c:L9)(f:α->W->O):ab b Z D c (fun d=>∑a∈s,f a d)=∑a∈s,ab b Z D c (f a):=by
 induction s using Bu with
 | empty=>
  simp only[Finset.sum_empty];exact kw b Z D c
 | @insert a s ha ih=>simp only[At ha];rw[gB,ih]
lemma kd {a:L9}(b:a.Pairwise (·≥·))(c:a.Nodup):a.Pairwise (·> ·):=by induction a with
 | nil=>exact List.Pairwise.nil
 | cons p qs ih=>obtain⟨hp_ge,hqs_ge⟩:=AZ.mp b;obtain⟨hp_not,hqs_nd⟩:=Ad.mp c;refine AZ.mpr ⟨fun q hq=>?_,ih hqs_ge hqs_nd⟩;grind
lemma kh {n k p:W}(g:k<n)(d:ze p)(e:k<p)(f:p∣n.choose k):n % p<k:=by
 have b:p∣∏i∈yW k,(n-i):=by rw[<-Gn,Go];exact EQ f _
 obtain⟨i,hi,hpi⟩:=(d.prime.dvd_finsetProd_iff _).mp b;have c:=zN.mp hi;have a:n % p=i % p:=by
  have:n=(n-i)+i:=by omega
  conv_lhs=>rw[this]
  rw[Nat.add_mod,Nat.mod_eq_zero_of_dvd hpi,Dt,Nat.mod_mod]
 rw[a,zO (by omega:i<p)];exact c
lemma vJ (k:W)(a:12<=k):800*k^2+20<=3^k:=by induction k,a using Au with
 | base=>norm_num
 | succ m hm ih=>
  have b:800*(m+1)^2+20<=3*(800*m^2+20):=by nlinarith
  omega
lemma sB (k:W)(l:1<=k)(x:O)(d:1<=x):(yO x)^(6*k)<=((24*k:O)^(6*k))*x^(1/4:O):=by
 have a:=CM ER d;have j:=Fm d;let c:O:=24*(k:O);have e:0<c:=by positivity
 let t:O:=x^(1/c);have h:0<t:=Ae a _;have g:yO x<=c*t:=by
  have i:yO t=(1/c)*yO x:=zL a _;have b:yO t<=t:=by linarith[Fs h]
  have:yO x=c*yO t:=by rw[i];field_simp
  rw[this];exact Cs b e.le
 calc (yO x)^(6*k)<=(c*t)^(6*k):=Da j g _
  _=c^(6*k)*t^(6*k):=De c t (6*k)
  _=((24*k:O)^(6*k))*x^(1/4:O):=by
   congr 1;dsimp only[t];rw[<-Ay,<-Am a.le];congr 1;dsimp only[c];push_cast;have f:(k:O)≠0:=by positivity
   field_simp;ring
end S9
namespace OMA_M3
open Real Finset
def Sm (n:W):O:=∑p∈(range (n+1)).filter ze,yO p/p
def Lm (n:W):O:=∑p∈(range (n+1)).filter ze,-yO (1-1/(p:O))
def cM:O:=2*yO 2-1+1/12
def Hm (n:W):O:=Lm n-yO (yO n)+(yO n+cM-Sm n)/yO n+1/n
lemma hZ (n:W):(range (n+2)).filter ze=if (ze (n+1)) then insert (n+1) ((range (n+1)).filter ze) else (range (n+1)).filter ze:=by grind
lemma kb (n:W):n+1∉(range (n+1)).filter ze:=by simp
lemma lg (n:W):Sm (n+1)=Sm n+(if (ze (n+1)) then yO ((n:O)+1)/((n:O)+1) else 0):=by
 unfold Sm;rw[hZ];split_ifs
 ·rw[At (kb n)];push_cast;ring
 ·simp
lemma kK (n:W):Lm (n+1)=Lm n+(if (ze (n+1)) then -yO (1-1/((n:O)+1)) else 0):=by
 unfold Lm;rw[hZ];split_ifs
 ·rw[At (kb n)];push_cast;ring
 ·simp
lemma sz (t:W)(a:1<=t):yO (t.factorial)<=((t:O)+1)*yO t-t+1:=by induction t,a using Au with
 | base=>simp
 | succ t a ih=>
  have d:(0:O)<t:=mod_cast a;rw[Nat.factorial_succ,Be,Al (by positivity) (by positivity)];have b:=AR (x:=((t:O)+1)/t) (by positivity);rw[zW (by positivity) (by positivity),inv_div] at b;have c:1-(t:O)/(t+1)=1/(t+1):=by field_simp;ring
  rw[c] at b;have e:1<=((t:O)+1)*(yO (t+1)-yO t):=by rw[CR (by positivity)] at b;linarith
  push_cast;nlinarith
lemma vo (t:W):∑p∈(range (t+1)).filter ze,((t/p:W):O)*yO p <=yO (t.factorial):=by
 rw[Real.log_nat_eq_sum_factorization,Finsupp.sum];refine Dj ?_ (Fn (s:=(range (t+1)).filter ze) ?_ ?_)
 ·apply zc;intro p hp;have a:=(yS.mp hp).2;have b:=Nat.lt_succ_iff.mp (zN.mp (yS.mp hp).1);apply Cu _ (Av p);rw[Nat.factorization_factorial a (ES (Nat.log_le_self p t))];have c:1∈zq 1 (t+1):=by simp only[Aw];have:=a.two_le;omega
  have:=Finset.single_le_sum (f:=fun i=>t/p^i) (fun _ _=>zM _) c;simp only[Dh] at this;exact_mod_cast this
 ·intro p hp;have a:=(yS.mp hp).2;have b:=Nat.lt_succ_iff.mp (zN.mp (yS.mp hp).1);rw[Nat.support_factorization,zK];exact⟨a,Nat.dvd_factorial a.pos b,Nat.factorial_ne_zero t⟩
 ·intro p _ _;exact CE (zP _) (Av p)
lemma vI (t:W):∑p∈(range (t+1)).filter ze,yO p<=2*yO 2*t:=by
 have h:=Fl (zP t);rw[EL,Nat.primesLE_eq_filter_range] at h;have:yO 4=2*yO 2:=by rw[show (4:O)=2^2 by norm_num,zT];norm_num
 rw[this] at h;linarith
lemma sy (t:O)(c:64<=t):yO t+1<=t/12:=by
 have a:yO 64=6*yO 2:=by rw[show (64:O)=2^6 by norm_num,zT];norm_num
 have b:=Fs (x:=t/64) (by positivity);rw[zW (by positivity) (by norm_num),a] at b;have:=Aj;linarith
lemma jR (t:W)(g:64<=t):Sm t<=yO t+cM:=by
 have f:(64:O)<=t:=mod_cast g;have i:(t:O)*Sm t<=∑p∈(range (t+1)).filter ze,(((t/p:W):O)*yO p+yO p):=by
  unfold Sm;rw[zf];apply zc;intro p hp;have a:=(yS.mp hp).2;have b:(0:O)<p:=mod_cast a.pos;have e:=Nat.lt_mul_div_succ t a.pos;have j:(t:O)<=p*(((t/p:W):O)+1):=mod_cast e.le;have:(t:O)/p<=((t/p:W):O)+1:=by rw[CR b];linarith
  have h:=Av p;calc _=((t:O)/p)*yO p:=by ring
   _<=(((t/p:W):O)+1)*yO p:=Cu this h
   _=_:=by ring
 rw[AS] at i;have k:=vo t;have l:=vI t;have m:=sz t (by omega);have n:=sy t f;have d:(0:O)<t:=by linarith
 have c:(t:O)*Sm t<=t*(yO t+cM):=by unfold cM;nlinarith
 exact nQ c d
lemma sv (a b u:O)(f:0<a)(d:a<b)(j:-a<=u):u/b-yO b<=u/a-yO a:=by
 have c:0<b:=by linarith
 have e:=AR (x:=b/a) (by positivity);rw[zW c.ne' f.ne',inv_div] at e;have g:u/b-u/a= -(u*(b-a))/(a*b):=by field_simp;ring
 have h:1-a/b=(b-a)/b:=by field_simp
 have i:-(u*(b-a))/(a*b)<=(b-a)/b:=by
  rw[DU (by positivity) c];have:0<b-a:=by linarith
  have:-u*(b-a)<=a*(b-a):=Cu (by linarith) this.le;nlinarith
 linarith
lemma kJ (m:W)(d:64<= m):Hm (m+1)<= Hm m:=by
 have j:=jR m d;have g:(64:O)<= m:=mod_cast d;have h:0< yO m:=zy (by linarith);have a:yO m< yO ((m:O)+1):=Bo (by linarith) (by linarith);have k:0< yO ((m:O)+1):=by linarith
 have K:=sv _ _ (cM-Sm m) h a (by linarith);have n:-yO (1-1/((m:O)+1))<=1/m:=by
  have e:1-1/((m:O)+1)=((m:O)+1)⁻¹*m:=by field_simp;ring
  have:=Fs (x:=((m:O)+1)/m) (by positivity);rw[e,Al (by positivity) (by positivity),Real.log_inv];rw[zW (by positivity) (by positivity)] at this;have i:((m:O)+1)/m-1=1/m:=by field_simp;ring
  linarith
 have c:1/((m:O)+1)<=1/m:=Ej (by linarith) (by linarith);have l:0<=1/((m:O)+1):=by positivity
 have f:(yO m+cM-Sm m)/yO m=1+(cM-Sm m)/yO m:=by field_simp;ring
 unfold Hm;rw[kK,lg];push_cast;rw[f];split_ifs
 ·have b:(yO ((m:O)+1)+cM-(Sm m+yO ((m:O)+1)/((m:O)+1)))/yO ((m:O)+1)=1+(cM-Sm m)/yO ((m:O)+1)-1/((m:O)+1):=by field_simp;ring
  rw[b];linarith
 ·have b:(yO ((m:O)+1)+cM-(Sm m+0))/yO ((m:O)+1)=1+(cM-Sm m)/yO ((m:O)+1):=by field_simp;ring
  rw[b];linarith
lemma H_le (n:W)(a:64<=n):Hm n<=Hm 64:=by induction n,a using Au with
 | base=>exact le_refl _
 | succ n a ih=>exact Dj (kJ n a) ih
lemma sR (x:W)(a:64<=x):Lm x<=Hm 64+log (log x):=by have d:=H_le x a;have f:=jR x a;have b:(64:O)<=x:=mod_cast a;have e:0<=(log x+cM-Sm x)/log x:=DO (by linarith) (zy (by linarith:(1:O)<x)).le;unfold Hm at d ⊢;linarith[show 0<=1/(x:O) by positivity]
end OMA_M3
namespace Erdos387H2
open Real Finset
def aZ (k:W):O:=exp (-((k:O)*OMA_M3.Hm 64+4*(k:O)^2))
lemma uW (k x:W)(j:64<=x)(s:N9)(g:∀p∈s,ze p∧2*k<p∧p<=x):aZ k/(log x)^k<=∏p∈s,(1-(k:O)/p):=by
 let A:=(range (x+1)).filter ze;have e:s⊆A:=fun p hp=>yS.mpr ⟨zN.mpr (by have:=(g p hp).2.2;omega),(g p hp).1⟩;have q:∑p∈s,(1/(p:O))<=OMA_M3.Lm x:=by
  apply(Fn e (by intros;positivity)).trans;apply zc;intro p hp;have v:(2:O)<=p:=mod_cast (yS.mp hp).2.two_le
  have b:1/(p:O)<1:=by rw[div_lt_one (by linarith)];linarith
  linarith[Fs (sub_pos.mpr b)]
 have n:∑p∈s,((p:O)^2)⁻¹<=2:=by
  have o:s⊆Ioo 0 (x+1):=by grind
  exact(Fn o (by intros;positivity)).trans (by simpa using ET (α:=O) 0 (x+1))
 have d (p:W)(hp:p∈s):(k:O)/p<1/2:=by
  have h:2*(k:O)<p:=mod_cast (g p hp).2.1;have b:(0:O)<p:=by grind
  rw[EP b];linarith
 have r (p:W)(hp:p∈s):-(k:O)*(1/p)-2*(k:O)^2*((p:O)^2)⁻¹<=log (1-(k:O)/p):=by
  let u:O:=(k:O)/p;have y:=d p hp;have i:0<1-u:=by linarith
  have t:-u-2*u^2<=1-(1-u)⁻¹:=by rw[le_sub_comm,inv_eq_one_div,CR i];nlinarith[CE (Du u) (show 0<=1-2*u by linarith)]
  calc _= -u-2*u^2:=by dsimp[u];ring
   _<=1-(1-u)⁻¹:=t
   _<=_:=AR i
 have f:=zc r;rw[Bt,<-zf,<-zf] at f;have m:=OMA_M3.sR x j;have z:=Cs (q.trans m) (show (0:O)<=k by positivity);have w:=Cs n (show 0<=2*(k:O)^2 by positivity);have l:(64:O)<=x:=mod_cast j
 have c:0<log x:=zy (by linarith);have a (p:W)(hp:p∈s):0<1-(k:O)/p:=by linarith[d p hp]
 rw[<-exp_log (AA a),log_prod fun p hp=>(a p hp).ne'];change exp _/_<=_;rw[<-exp_log (DB c k),<-exp_sub,Ak,zT];linarith
def xz (k:W):W:=∏p∈(yW (k+1)).filter ze,p^(zt p k+1)
def xs (k Z x:W):N9:=(yZ x (2*x)).filter fun n=>n≡Z [MOD xz k]∧∀p:W,ze p->p∣n.choose k->(x:O)^((3:O)^k)⁻¹<=p
lemma uI (k γ:W)(hk:12<=k)(dv:∀n>k,n≡γ [MOD xz k]->∀p:W,p.Prime->p<=k->¬p∣n.choose k):∃g w b:W,0<g∧2*k<w∧xz k∣g∧b≡γ [MOD xz k]∧(1000:O)*k<=yO w∧(∀q:W,q.Prime->w<q->g.Coprime q)∧∀ᶠ x:W in Filter.atTop,let P:=(zq (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊).filter ze;let A:=(yZ x (2*x)).filter fun n=>n≡b [MOD g];let R:=A.filter fun n=>∀p∈P,¬ n % p<k
 R⊆xs k γ x∧aZ k/(yO x)^k<=(∏p∈P,(1-(k:O)/p))∧((x:O)/g)*((1/4:O)*∏p∈P,(1-(k:O)/p))<(R.card:O)∧aZ k*x/(4*g*(yO x)^k)<((xs k γ x).card:O):=by
 have r:1<=k:=by omega
 let Q:W:=∏p∈(yW (k+1)).filter ze,p^(zt p k+1);have np:0<Q:=by apply AA;intro p hp;exact DB (yS.mp hp).2.pos _
 have iq:∀q:W,q.Prime->k<q->zm Q q:=by
   intro q F hqk;apply zm.prod_left;intro p hp;obtain⟨hmem,Ch⟩:=yS.mp hp;have X:=zN.mp hmem;have hne:p≠q:=by omega
   exact((Ap Ch F).mpr hne).pow_left _
 let w:W:=⌈yR ((1000:O)*k)⌉₊+2*k+1;have gd:2*k<w:=by omega
 have J:(1000:O)*k<=yO (w:O):=by
   have fm:yR ((1000:O)*k)<=(w:O):=by
     have y:yR ((1000:O)*k)<=(⌈yR ((1000:O)*k)⌉₊:O):=zY _;have C:(⌈yR ((1000:O)*k)⌉₊:O)<=(w:O):=by grind
     linarith
   calc (1000:O)*k=yO (yR ((1000:O)*k)):=(Real.log_exp _).symm
     _<=yO (w:O):=yX (zX _) fm
 let i:=(yZ k w).filter ze;let c:W:=∏p∈i,p;have nm:0<c:=AA (fun p hp=>(yS.mp hp).2.pos);have eY:zm Q c:=by apply zm.prod_right;intro p hp;obtain⟨hI,Ch⟩:=yS.mp hp;exact iq p Ch (zZ.mp hI).1
 let g:W:=Q*c;have ip:=zH np nm;let γ':W:=(zu eY γ k).val;have gg:=(zu eY γ k).property.1;have sl:=(zu eY γ k).property.2;have im:∀q:W,q.Prime->w<q->zm g q:=by
   intro q F hqw;apply zm.mul_left
   · exact iq q F (by omega)
   · apply zm.prod_left;intro p hp;obtain⟨hI,Ch⟩:=yS.mp hp;have X:=(zZ.mp hI).2;exact(Ap Ch F).mpr (by omega)
 let a:O:=8*(g:O)*(k:O)^(k^4)*((24*k:O)^(6*k));let x0:W:=max (k+1) (max (⌈((w:O)+1)^((3:O)^k)⌉₊+1) (⌈(a+1)^(8:W)⌉₊+2));refine⟨g,w,γ',ip,gd,DN Q c,gg,J,im,?_⟩;refine Filter.eventually_atTop.mpr ⟨max 64 x0,?_⟩;intro x hx0;have hx:=(Dp ..).trans hx0;have U:=(Do ..).trans hx0;have hkx:k<x:=by omega
 have hx2:2<=x:=by omega
 have v:(0:O)<x:=by positivity
 have o:(1:O)<=x:=mod_cast (by omega:1<=x)
 have pV:0<yO (x:O):=zy (mod_cast (by omega:1<x));let β:O:=(400:O)*(k:O)^2;let z:O:=(x:O)^((3:O)^k)⁻¹;let D:O:=yV (x:O);have bI:=Real.sqrt_pos.mpr v;have hD1:1<=D:=by rw[show (1:O)=yV 1 by simp];exact Real.sqrt_le_sqrt o
 have jG:(w:O)<z:=by
   have y:((w:O)+1)^((3:O)^k)<=(x:O):=by
     have E:⌈((w:O)+1)^((3:O)^k)⌉₊<=x:=by omega
     exact(zY _).trans (mod_cast E)
   have mY:(0:O)<(3:O)^k:=by positivity
   have C:=by calc (w:O)+1=(((w:O)+1)^((3:O)^k))^((3:O)^k)⁻¹:=by rw[<-Am (by positivity),mul_inv_cancel₀ mY.ne',j20]
       _<=z:=Bp (by positivity) y (by positivity)
   linarith
 have sh:z<=D:=by
   rw[show D=(x:O)^(1/2:O) by dsimp only[D];rw[Fu]];apply AF o;have h3k:(2:O)<=(3:O)^k:=by
     have:2<=3^k:=by grind
     exact_mod_cast this
   rw[DZ];gcongr
 have bq:0<z:=Ae v _;have eu:yO z=((3:O)^k)⁻¹*yO (x:O):=zL v _;have pF:yO D=(1/2:O)*yO (x:O):=by rw[show D=(x:O)^(1/2:O) by dsimp only[D];rw[Fu],zL v _]
 have ru:yO D/yO z=(3:O)^k/2:=by grind
 have wY:β+10<=yO D/yO z:=by
   rw[ru];have F:=S9.vJ k hk;have hqr:(800:O)*(k:O)^2+20<=(3:O)^k:=mod_cast F
   dsimp only[β];linarith
 let j:=(zq (w+1) ⌈z⌉₊).filter ze;let e:=j.sort (·≥·);have Y:∀p,p∈e↔p∈j:=fun p=>Fv (·≥·);have u:=j.sort_nodup (·≥·);have cs:=S9.kd (Finset.pairwise_sort j (·≥·)) u;have s:∀p∈e,p.Prime∧w<p∧(p:O)<z:=by intro p hp;obtain⟨hI,hpr⟩:=yS.mp ((Y p).mp hp);obtain⟨hlo,hhi⟩:=Aw.mp hI;exact⟨hpr,by omega,zQ.mp hhi⟩
 have G:=fun p hp=>(s p hp).1;have fT:=fun p hp=>(s p hp).2.2.le;have jh:=fun p hp=>(fT p hp).trans sh;have wx:=(S9.kx k w hk gd J e.length e CX cs (fun p hp=>⟨(s p hp).1,(s p hp).2.1⟩) z D bI jG fT).2 (by linarith);have wJ:S9.Z β (yO D/yO z)<=1/2:=by
   dsimp only[S9.Z];have fm:yR ((β+2-yO D/yO z)/2)<=yR (-1:O):=Ak.mpr (by linarith);have he1:yR (-1:O)<=1/2:=by rw[Ax,Em (zX 1) (by norm_num)];linarith[Bb]
   exact fm.trans he1
 have dY:=S9.bs k e (fun p hp=>by have:=(s p hp).2.1;omega);have nA:(1/2:O)*S9.Ck k e<=S9.ab false β D e (S9.aA k):=by
   have:S9.Ck k e*S9.Z β (yO D/yO z)<=(1/2:O)*S9.Ck k e:=by nlinarith
   linarith
 have nB:1/(2*(yO (x:O))^(6*k))<=S9.Ck k e:=by
   have B:=S9.eJ k w r gd J e [] u (w:O) z CX jG.le (fun p hp=>⟨(s p hp).1,mod_cast (s p hp).2.1,fT p hp⟩) (fun _ h=>by cases h);simp only[List.append_nil,S9.gy] at B;have pS:(1:O)<=yO (w:O):=by
     have:(12:O)<=k:=mod_cast hk
     linarith
   have pY:yO z<=yO (x:O):=by
     rw[eu];have iG:((3:O)^k)⁻¹<=1:=by apply inv_le_one_of_one_le₀;exact_mod_cast zzEq k 3 (by norm_num)
     nlinarith
   have oJ:=by calc yO z/yO (w:O)<=yO z/1:=DM (by rw[eu];positivity) ER pS
       _=yO z:=div_one _
       _<=yO (x:O):=pY
   have qR:(yO z/yO (w:O))^(6*k)<=(yO (x:O))^(6*k):=Da (by rw[eu];positivity) oJ _;have y:(1:O)<=2*(yO (x:O))^(6*k)*S9.Ck k e:=by
     have C:(102/100:O)*(yO z/yO (w:O))^(6*k)<=2*(yO (x:O))^(6*k):=by
       have:0<=(yO (x:O))^(6*k):=by positivity
       nlinarith
     exact B.trans (Cu C dY.le)
   rw[CR (by positivity)];linarith
 let m:=(yZ x (2*x)).filter (fun n=>n≡γ' [MOD g]);let t:=m.filter (fun n=>∀p∈e,¬ (n % p<k));let l:W->W->O:=fun n d=>if∀q∈d.primeFactors,n % q<k then 1 else 0;let f:=fun d=>∑n∈m,l n d;let R:=fun d=>f d-((x:O)/(g:O))*S9.aA k d;have vU:S9.ab false β D e f<=(t.card:O):=by
   have fZ:=S9.ks m false β D e l;rw[fZ]
   calc∑n∈m,S9.ab false β D e (l n) <=∑n∈m,(if∀p∈e,¬ (n % p<k) then (1:O) else 0):=by
         apply zc;intro n _;have L:=(S9.ku β e (fun q=>n % q<k) G u).2 D;calc S9.ab false β D e (l n)=_:=by congr 1;funext d;dsimp only[l];split_ifs<;>rfl
           _<=_:=L
           _=(if∀p∈e,¬ (n % p<k) then (1:O) else 0):=by split_ifs<;>rfl
     _=(t.card:O):=by simp[t,Bv]
 have fn:f=fun d=>((x:O)/(g:O))*S9.aA k d+R d:=by ext d;dsimp only[R];ring
 have dw:S9.ab false β D e f=((x:O)/(g:O))*S9.ab false β D e (S9.aA k)+S9.ab false β D e R:=by rw[fn,S9.gB,S9.eN]
 have fa:=by
   have y:=S9.gH false β D e R;rw[S9.dO false β D e _ G u] at y;have C:∑d∈S9.al false β D e,|R d|<=∑d∈S9.al false β D e,(k:O)^d.primeFactors.card:=by
     apply zc;intro d hd;obtain⟨_,hd_pf⟩:=S9.gm false β D e G d hd;have fo:f d=(((yZ x (2*x)).filter (fun n=>n≡γ' [MOD g]∧∀p∈d.primeFactors,n % p<k)).card:O):=by dsimp only[f,l,m];rw[Bv,Finset.filter_filter]
     dsimp only[R];rw[fo];apply S9.gR x g γ' k d ip r;intro p hp;obtain⟨Ch,hpw,_⟩:=s p (hd_pf p hp);exact⟨Ch,by omega,im p Ch hpw⟩
   rw[<-S9.dO false β D e (fun d=>(k:O)^d.primeFactors.card) G u] at C;exact(y.trans C).trans (S9.kr false k r β D (by positivity) hD1 e G cs jh)
 have wy:(k:O)^(k^4)*D*D^(1/4:O)< ((x:O)/(g:O))*((1/4:O)*(1/(2*(yO (x:O))^(6*k)))):=by
   have nc:D*D^(1/4:O)=(x:O)^(5/8:O):=by rw[show D=(x:O)^(1/2:O) by dsimp only[D];rw[Fu],<-Am v.le,<-Real.rpow_add v];congr 1;norm_num
   rw[CN,nc];have nb:a<(x:O)^(1/8:O):=by
     have E:⌈(a+1)^(8:W)⌉₊<=x:=by omega
     have N:(a+1)^(8:W)<=(x:O):=(zY _).trans (mod_cast E);have vR:0<=a:=by positivity
     have y:a+1<=(x:O)^(1/8:O):=by calc a+1=((a+1)^(8:O))^(1/8:O):=by rw[<-Am (by linarith)];norm_num
         _=((a+1)^(8:W))^(1/8:O):=by rw[show (8:O)=((8:W):O) by norm_num,Ay]
         _<=(x:O)^(1/8:O):=Bp (by positivity) N (by norm_num)
     linarith
   have pK:=S9.sB k r (x:O) o;have wO:8*(g:O)*(k:O)^(k^4)*(yO (x:O))^(6*k)*(x:O)^(5/8:O)<(x:O):=by
     have y:8*(g:O)*(k:O)^(k^4)*(yO (x:O))^(6*k)*(x:O)^(5/8:O)<=a*(x:O)^(1/4:O)*(x:O)^(5/8:O):=by
       have K:a*(x:O)^(1/4:O)*(x:O)^(5/8:O)=(8*(g:O)*(k:O)^(k^4))*(((24*k:O)^(6*k))*(x:O)^(1/4:O))*(x:O)^(5/8:O):=by ring
       rw[K];exact Cu (Cs pK (by positivity)) (by positivity)
     have C:a*(x:O)^(1/4:O)*(x:O)^(5/8:O)<(x:O)^(1/8:O)*(x:O)^(1/4:O)*(x:O)^(5/8:O):=by apply Fw;apply Fw nb (by positivity);positivity
     have h3:(x:O)^(1/8:O)*(x:O)^(1/4:O)*(x:O)^(5/8:O)=(x:O):=by rw[<-Real.rpow_add v,<-Real.rpow_add v];norm_num
     linarith
   have oh:0<8*(g:O)*(yO (x:O))^(6*k):=by positivity
   rw[show ((x:O)/(g:O))*((1/4:O)*(1/(2*(yO (x:O))^(6*k))))=(x:O)/(8*(g:O)*(yO (x:O))^(6*k)) by ring];rw[lt_div_iff₀ oh];linarith
 have jj:((x:O)/g)*((1/4:O)*S9.Ck k e)<(t.card:O):=by have cG:=Cs nA (show 0<=(x:O)/g by positivity);have herr:=Cs (Cs nB (show (0:O)<=1/4 by norm_num)) (show 0<=(x:O)/g by positivity);have hneg:=(abs_le.mp fa).1;linarith
 have jo:aZ k/(yO x)^k<=S9.Ck k e:=by rw[S9.dM _ _ u];apply uW _ _ U;intro p hp;have hm:=Ba.mp hp;refine⟨G p hm,by have:=(s p hm).2.1;omega,?_⟩;exact_mod_cast(jh p hm).trans (Real.sqrt_le_self_iff.mpr (Or.inr o))
 have aK:=Cs (Cs jo (show (0:O)<=1/4 by norm_num)) (show 0<=(x:O)/g by positivity);have T:t⊆xs k γ x:=by
   intro n hn;obtain⟨hnA',hnps⟩:=yS.mp hn;obtain⟨hnI,hnQ'⟩:=yS.mp hnA';refine yS.mpr ⟨hnI,?_,?_⟩
   · have M:=DN Q c;exact(hnQ'.of_dvd M).trans gg
   · intro p hp ew;have V:=DI hkx (zZ.mp hnI).1;have hnQ:=(hnQ'.of_dvd (DN Q c)).trans gg;by_contra hlt
     push Not at hlt;by_cases hp2k:p<=k
     · exact dv n V hnQ p hp hp2k ew
     · have qi:=S9.kh V hp (by omega) ew;by_cases hpw:p<=w
       · have qD:p∈i:=yS.mpr ⟨zZ.mpr ⟨by omega,hpw⟩,hp⟩;have jb:p∣c:=Fx _ qD;have qB:=EQ jb Q;have S:=(hnQ'.of_dvd qB).trans (sl.of_dvd jb);have iV:n % p=k:=by change n % p=k % p at S;rw[S,zO (by omega:k<p)]
         omega
       · have db:p∈e:=by rw[Y];exact yS.mpr ⟨Aw.mpr ⟨by omega,zQ.mpr hlt⟩,hp⟩
         exact hnps p db qi
 have jg:e.toFinset=j:=by ext p;simpa only[Ba] using Y p
 have hR:m.filter (fun n=>∀p∈j,¬n % p<k)=t:=by ext n;simp only[t,yS];simp_rw[<-Y]
 let H:=m.filter (fun n=>∀p∈j,¬n % p<k);change H⊆_∧_∧_<(H.card:O)∧_;change H=t at hR;rw[hR];refine⟨T,?_,?_,?_⟩
 · rwa [S9.dM _ _ u,jg] at jo
 · rwa [S9.dM _ _ u,jg] at jj
 · rw[show aZ k*(x:O)/(4*g*(yO x)^k)=((x:O)/g)*((1/4:O)*(aZ k/(yO x)^k)) by ring];apply CM (aK.trans_lt jj);exact_mod_cast zA T
end Erdos387H2
noncomputable section
namespace Erdos387
namespace Q0
lemma gF (q:W)[Co q](x:Cn q):∑u:Cn q,yP (u*x)=if x=0 then (q:Ic) else 0:=by simpa using (AddChar.sum_mulShift x (Fy q))
section
variable {q:W}
variable {A:Type*}
def eP [Co q](F:Cn q->Ic)(u:Cn q):Ic:=∑v:Cn q,F v*yP (u*v)
end
end Q0
namespace Kloosterman
def cx (q:W)[Co q](b v:Cn q):Ic:=if Cx v then yP (b*v⁻¹) else 0
def sum (q:W)[Co q](a b:Cn q):Ic:=Q0.eP (cx q b) a
lemma dl (q:W)[Co q](a b:Cn q):sum q a b=∑v:Cn q,if Cx v then yP (a*v+b*v⁻¹) else 0:=by
 unfold Kloosterman.sum Q0.eP;apply yT rfl;intro v _hv;by_cases hv:Cx v
 ·simp only[cx,Cz hv];rw[Di];ring
 ·simp[cx,hv]
end Kloosterman
end Erdos387
namespace Y9
lemma go (q:W)[Co q](x:Cn q):‖yP x‖=1:=by simp_all
lemma gF {q:W}[Co q](a:Cn q):∑x:Cn q,yP (x*a)=if a=0 then q else 0:=by simpa using AddChar.sum_mulShift a (Fy q)
end Y9
namespace Erdos387.InverseRational
def o {p:W}[Co p](a:P9 p):Iz (Cn p):=by exact yQ.filter fun r=>a r≠0
@[simp] theorem xp {p:W}[Co p](a:P9 p)(r:Cn p):r∈o a↔a r≠0:=by simp[o]
def ag {p:W}[Co p](a:P9 p)(x:Cn p):Cn p:=∑r:Cn p,a r*(x-r)⁻¹
end Erdos387.InverseRational
end
open Erdos387.InverseRational renaming o-> Yo
noncomputable section
namespace Erdos387
section
open Polynomial
namespace InverseRational
section
variable {p:W}[Co p]
def cT (a:P9 p):(Cn p)[X]:=∏r∈o a,(X-C r)
def dP (a:P9 p):(Cn p)[X]:=∑r∈o a,C (a r)*∏s∈(o a).erase r,(X-C s)
lemma jW (a:P9 p):(cT a).Monic:=(monic_prod_X_sub_C (fun r:Cn p=>r) (o a))
lemma ts [Cp (ze p)](a:P9 p):nd0 (cT a)=(o a).card:=(nl (o a) (fun r:Cn p=>r))
lemma gD (a:P9 p)(x:Cn p):ag a x=∑r∈o a,a r*(x-r)⁻¹:=by unfold ag;apply(Finset.sum_subset (Finset.subset_univ (o a)) ?_).symm;simp_all
lemma gC (a:P9 p){r:Cn p}(b:r∈o a):cT a=(X-C r)*∏s∈(o a).erase r,(X-C s):=((AI (o a) (fun s:Cn p=>X-C s) b).symm)
lemma dU [Cp (ze p)](a:P9 p){r:Cn p}(_hr:r∈o a):eval r (∏s∈(o a).erase r,(X-C s))≠0:=by rw[ji,AB];intro s hs;simp only[jp,jy,ir,EU];exact(Bw hs).symm
lemma mE [Cp (ze p)](a:P9 p){r:Cn p}(c:r∈o a):eval r (dP a)=a r*eval r (∏s∈(o a).erase r,(X-C s)):=by
 rw[dP,nn];rw[Bx r]
 ·simp only[bD,ir]
 ·intro s hs hsr;have d:eval r (∏t∈(o a).erase s,(X-C t))=0:=by rw[ji];exact Fz (AJ.mpr ⟨hsr.symm,c⟩) (by simp)
  simp_all
 simp_all
lemma mF [Cp (ze p)](a:P9 p){r:Cn p}(b:r∈o a):eval r (dP a)≠0:=by rw[mE a b];exact CO ((xp a r).mp b) (dU a b)
end
end InverseRational
end
section
open Polynomial
namespace ad
def ay {p:W}[Co p](a:P9 p)(F:(Cn p)[X]):Prop:=∀r∈Yo a,eval r F≠0
def bi {p:W}[Co p](a:P9 p)(F:(Cn p)[X]):Cn p:=-∑r∈Yo a,a r*eval r F.derivative*(eval r F)⁻¹
def ac {p:W}[Co p](a:P9 p)(F:(Cn p)[X]):Ic:=by exact if ay a F then yP (bi a F) else 0
section
variable {p:W}[Co p][Cp (ze p)]
lemma eT (a:P9 p)(F G:(Cn p)[X]):ay a (F*G)↔ay a F∧ay a G:=by simp only[ay,bD,mul_ne_zero_iff,forall_and]
lemma sF (a:P9 p){F G:(Cn p)[X]}(e:ay a F)(d:ay a G):bi a (F*G)=bi a F+bi a G:=by simp only[bi,jE,jz,bD];rw[<-neg_add,<-AS];apply Ct Neg.neg;apply yT rfl;intro r hr;field_simp[(e r hr),(d r hr)]
lemma tY (a:P9 p)(F G:(Cn p)[X]):ac a (F*G)=ac a F*ac a G:=by
 by_cases hF:ay a F
 ·by_cases hG:ay a G
  ·rw[ac,ac,ac,Cz hF,Cz hG,Cz ((eT a F G).2 ⟨hF,hG⟩),sF a hF hG,Di]
  ·have b:¬ay a (F*G):=(fun h=>hG ((eT a F G).1 h).2)
   simp only[ac,hF,hG,b,if_true,if_false,mul_zero]
 ·have b:¬ay a (F*G):=(fun h=>hF ((eT a F G).1 h).1)
  simp only[ac,hF,b,if_false,zero_mul]
lemma lp (a:P9 p)(x:Cn p):ay a (X-C x)↔x∉Yo a:=by
 constructor
 ·intro h hx;exact h x hx (by simp)
 ·intro hx r hr;simp only[jp,jy,ir,EU];grind
lemma tV (a:P9 p){x:Cn p}(b:x∈Yo a):ac a (X-C x)=0:=by rw[ac,CA];exact fun h=>((lp a x).1 h) b
end
end ad
end
section
open Polynomial
namespace ad
section
variable {p:W}[Co p]
def cv (a:P9 p)(r:Cn p):(Cn p)[X]:=∏s∈(Yo a).erase r,(X-C s)
def aB (a:P9 p)(r:Cn p):(Cn p)[X]:=InverseRational.cT a*cv a r
lemma jV (a:P9 p)(r:Cn p):(cv a r).Monic:=(monic_prod_X_sub_C (fun s:Cn p=>s) ((Yo a).erase r))
lemma te (a:P9 p)(r:Cn p):(aB a r).Monic:=((InverseRational.jW a).mul (jV a r))
lemma gT (a:P9 p){r:Cn p}(b:r∈Yo a):aB a r=(X-C r)*(cv a r)^2:=by rw[aB,InverseRational.gC a b];unfold cv;ring
end
section
variable {p:W}[Co p][Cp (ze p)]
lemma gV (b:P9 p)(r:Cn p){s:Cn p}(c:s∈Yo b):eval s (aB b r)=0:=by
 rw[aB,bD];have a:eval s (InverseRational.cT b)=0:=by rw[InverseRational.gC b c,bD];simp
 rw[a,zero_mul]
lemma mt (a:P9 p){r:Cn p}(b:r∈Yo a):eval r (aB a r).derivative=eval r (cv a r)^2:=by rw[gT a b,jE,jz,bD,bD];simp
lemma mu (a:P9 p){r:Cn p}(b:r∈Yo a):eval r (aB a r).derivative≠0:=by rw[mt a b];exact Dx 2 (InverseRational.dU a b)
lemma ms (b:P9 p){r s:Cn p}(f:r∈Yo b)(d:s∈Yo b)(c:s≠r):eval s (aB b r).derivative=0:=by
 rw[gT b f,jE,jz,bD,bD];have a:eval s (cv b r)=0:=by rw[cv,ji];exact Fz (AJ.mpr ⟨c,d⟩) (by simp)
 simp[derivative_pow,jF,bD,a]
lemma gU (a:P9 p)(r t:Cn p)(F:(Cn p)[X]){s:Cn p}(b:s∈Yo a):eval s (F+C t*aB a r)=eval s F:=by rw[jz,bD,ir,gV a r b,mul_zero,DP]
lemma gI (a:P9 p)(r t:Cn p)(F:(Cn p)[X]):ay a (F+C t*aB a r)↔ay a F:=by
 simp only[ay];constructor<;>intro h s hs
 ·simpa only[gU a r t F hs] using h s hs
 ·simpa only[gU a r t F hs] using h s hs
lemma tj (a:P9 p){r:Cn p}(b:r∈Yo a):nd0 (aB a r)=2*(Yo a).card-1:=by rw[aB,Polynomial.Monic.natDegree_mul (InverseRational.jW a) (jV a r),InverseRational.ts,show (nd0 (cv a r))=((Yo a).erase r).card by exact nl ((Yo a).erase r) (fun s=>s),Finset.card_erase_of_mem b];omega
end
end ad
end
section
open Polynomial
namespace ad
def di {p:W}[Co p](a:P9 p)(F:(Cn p)[X])(r:Cn p):Cn p:=-(a r*eval r (aB a r).derivative*(eval r F)⁻¹)
section
variable {p:W}[Co p][Cp (ze p)]
lemma sC (a:P9 p)(F G:(Cn p)[X])(c:∀s∈Yo a,eval s G=0):bi a (F+G)=bi a F -∑s∈Yo a,a s*eval s G.derivative*(eval s F)⁻¹:=by
 simp only[bi,derivative_add,jz];have b:(∑s∈Yo a,a s*(eval s F.derivative+eval s G.derivative)*(eval s F+eval s G)⁻¹)=(∑s∈Yo a,a s*eval s F.derivative*(eval s F)⁻¹)+∑s∈Yo a,a s*eval s G.derivative*(eval s F)⁻¹:=by rw[<-AS];apply yT rfl;intro s hs;rw[c s hs,DP];ring
 rw[b];ring
lemma sD (a:P9 p)(F:(Cn p)[X]){r:Cn p}(c:r∈Yo a)(t:Cn p):bi a (F+C t*aB a r)=bi a F+t*di a F r:=by
 rw[sC a F (C t*aB a r) (by intro s hs;simp[gV a r hs])];have b:(∑s∈Yo a,a s*eval s (C t*aB a r).derivative*(eval s F)⁻¹)=t*a r*eval r (aB a r).derivative*(eval r F)⁻¹:=by
  rw[Bx r]
  ·simp only[jE,derivative_C,zero_mul,Dt,bD,ir];ring
  ·intro s hs hsr;simp only[jE,derivative_C,zero_mul,Dt,bD,ir,ms a c hs hsr,mul_zero,zero_mul]
  grind
 rw[b];unfold di;ring
lemma uh (a:P9 p){F:(Cn p)[X]}{r:Cn p}(b:r∈Yo a)(c:ay a F):di a F r≠0:=by unfold di;exact neg_ne_zero.mpr<| CO (CO ((InverseRational.xp a r).mp b) (mu a b)) (EV (c r b))
lemma tW (a:P9 p){F:(Cn p)[X]}{r:Cn p}(c:r∈Yo a)(b:ay a F)(t:Cn p):ac a (F+C t*aB a r)=ac a F*yP (t*di a F r):=by rw[ac,ac,Cz b,Cz ((gI a r t F).2 b),sD a F c t,Di]
lemma vz (a:P9 p)(F:(Cn p)[X]){r:Cn p}(b:r∈Yo a):∑t:Cn p,ac a (F+C t*aB a r)=0:=by
 by_cases hF:ay a F
 ·simp_rw[tW a b hF];rw[<-zf,Q0.gF p (di a F r),CA (uh a b hF),mul_zero]
 ·apply FA;intro t _ht;rw[ac,CA];exact fun h=>hF ((gI a r t F).1 h)
end
section
variable {K:Type*}[Cr K]
def bS (n:W)(c:Fin n->K):K[X]:=((iO K n).symm c).1
def bm (n:W)(c:Fin n->K):K[X]:=X^n+bS n c
lemma sI (n:W)(c d:Fin n->K):bS n (c+d)=bS n c+bS n d:=by change(((iO K n).symm (c+d)).1:K[X])=_;rw[map_add];rfl
lemma sK (n:W)(t:K)(c:Fin n->K):bS n (t • c)=C t*bS n c:=by change(((iO K n).symm (t • c)).1:K[X])=_;rw[map_smul];change t • bS n c=C t*bS n c;exact smul_eq_C_mul t
def gj (n:W)(H:K[X])(a:H∈degreeLT K n):Fin n->K:=iO K n ⟨H,a⟩
lemma sJ (n:W)(H:K[X])(a:H∈degreeLT K n):bS n (gj n H a)=H:=by change(((iO K n).symm (iO K n ⟨H,a⟩)).1:K[X])=H;simp_all
lemma tc (n:W)(c:Fin n->K)(t:K)(H:K[X])(a:H∈degreeLT K n):bm n (c+t • gj n H a)=bm n c+C t*H:=by rw[bm,bm,sI,sK,sJ n H a];ring
end
lemma vA {p:W}[Co p][Cp (ze p)](a:P9 p){n:W}(i:2*(Yo a).card<=n)(b:(Yo a).Nonempty):∑c:Fin n->Cn p,ac a (bm n c)=0:=by
 obtain⟨r,hr⟩:=b;let H:(Cn p)[X]:=aB a r;have j:=Finset.card_pos.mpr ⟨r,hr⟩;have h:nd0 H<n:=by change(nd0 (aB a r))<n;rw[tj a hr];omega
 have d:H∈degreeLT (Cn p) n:=by rw[nD,<-natDegree_lt_iff_degree_lt (te a r).ne_zero];exact h
 let v:Fin n->Cn p:=gj n H d;let w:(Fin n->Cn p)->Ic:=fun c=>ac a (bm n c);have m (t:Cn p):(∑c:Fin n->Cn p,w (c+t • v))=∑c,w c:=by let e:(Fin n->Cn p) ≃ (Fin n->Cn p):=Equiv.addRight (t • v);change(∑c,w (e c))=∑c,w c;exact e.sum_comp w
 have k (c:Fin n->Cn p):∑t:Cn p,w (c+t • v)=0:=by
  have g (t:Cn p):bm n (c+t • v)=bm n c+C t*aB a r:=by simpa only[v,H] using tc n c t H d
  simp_rw[w,g];exact vz a (bm n c) hr
 have l:(p:Ic)*(∑c:Fin n->Cn p,w c)=0:=by calc _=∑t:Cn p,∑c:Fin n->Cn p,w c:=by simp[ZMod.card]
   _=∑t:Cn p,∑c:Fin n->Cn p,w (c+t • v):=by simp_all
   _=∑c:Fin n->Cn p,∑t:Cn p,w (c+t • v):=by rw[AK]
   _=0:=by simp_all
 have f:(p:Ic)≠0:=mod_cast (Dk:ze p).ne_zero;exact mul_left_cancel₀ f (by grind)
end ad
end
section
open Polynomial
namespace ad
section
variable {p:W}[Co p][Cp (ze p)]
def bV (a:P9 p)(n:W):Ic:=∑c:Fin n->Cn p,ac a (bm n c)
def ak (a:P9 p):Ic[X]:=∑n∈yW (2*(Yo a).card),monomial n (bV a n)
lemma gN (b:P9 p)(n:W):(ak b).coeff n=if n<2*(Yo b).card then bV b n else 0:=by
 rw[ak,finsetSum_coeff];by_cases hn:n<2*(Yo b).card
 ·rw[Cz hn,Bx n]
  ·simp
  ·intro m hm a;rw[coeff_monomial];simp only[CA a]
  ·simp[hn]
 ·rw[CA hn];apply FA;intro m hm;rw[coeff_monomial];grind
lemma gO (a:P9 p)(b:(Yo a).Nonempty)(n:W):(ak a).coeff n=bV a n:=by
 rw[gN];split_ifs with hn
 ·rfl
 ·symm;unfold bV;exact vA a (Nat.le_of_not_gt hn) b
end
lemma td {K:Type*}[Cr K](c:Fin 0->K):bm 0 c=1:=by rw[bm];have a:c=0:=Subsingleton.elim _ _;subst c;simp[bS]
section
variable {p:W}[Co p][Cp (ze p)]
lemma jU (a:P9 p):bV a 0=1:=by
 rw[bV];simp only[td];have b:ay a (1:(Cn p)[X]):=by intro r hr;simp
 rw[show ac a (1:(Cn p)[X])=1 by rw[ac,Cz b];simp[bi]];simp
lemma eV (a:P9 p)(b:(Yo a).Nonempty):(ak a).coeff 0=1:=by rw[gO a b,jU]
lemma ti (a:P9 p)(b:(Yo a).Nonempty):nd0 (ak a)< 2*(Yo a).card:=by have c:=Finset.card_pos.mpr b;rw[Nat.lt_iff_le_pred (by omega:0<2*(Yo a).card)];apply natDegree_le_iff_coeff_eq_zero.mpr;intro n hn;rw[gN,CA];omega
end
end ad
end
namespace ad
variable {R:Type*} [CF R]
def ar (e:W)(z:R):PowerSeries R:=PowerSeries.subst (za^e) (PowerSeries.rescale z (PowerSeries.mk 1))
@[simp]
lemma dq (z:R){e n:W}(a:e≠0):zB n (ar e z)=if e∣n then z^(n/e) else 0:=by rw[ar,PowerSeries.coeff_subst_X_pow a,PowerSeries.coeff_rescale,PowerSeries.coeff_mk];simp
lemma jN (z:R){e:W}(g:e≠0):ar e z*(1-zn z*za^e)=1:=by have d:=Ct (PowerSeries.rescale z) (PowerSeries.mk_one_mul_one_sub_eq_one R);simp only[Db,DF,map_one,PowerSeries.rescale_X] at d;let c:=PowerSeries.HasSubst.X_pow (R:=R) g;let a:PowerSeries R→ₐ[R] PowerSeries R:=PowerSeries.substAlgHom c;have b:=Ct a d;simp only[Db,DF,map_one,a,PowerSeries.substAlgHom_X] at b;rw[PowerSeries.coe_substAlgHom c] at b;rw[PowerSeries.subst_C] at b;exact b
private theorem kW (z:R)(e:W):zj R (1-zn z*za^e)= -zn ((e:R)*z)*za^(e-1):=by rw[DF,<-map_one (zn (R:=R)),By,Er,By,PowerSeries.derivative_pow,PowerSeries.derivative_X];simp only[DQ,zzCU,zero_sub];rw[Db];simp only[EW];ring
lemma lj (z:R){e:W}(d:e≠0):za*zj R (ar e z)=zn (e:R)*ar e z*(ar e z-1):=by
 let L:=ar e z;let Q:=1-zn z*za^e;have b:=jN z d;have a:L*zj R Q+Q*zj R L=0:=by have h:=Ct (zj R) b;rw[Er,Derivation.map_one_eq_zero] at h;simpa only[DQ,Ea] using h
 have f:=kW z e;rw[f] at a;have c:za*za^(e-1)=(za:PowerSeries R)^e:=by cases e with
  | zero=>exact(d rfl).elim
  | succ e=>
   rw[Nat.succ_sub_one,CZ]
   ac_rfl
 rw[Db] at a;simp only[EW] at a;rw[EW];linear_combination (za*L)*a - (za*zj R L+(e:PowerSeries R)*L)*b+((e:PowerSeries R)*zn z*L^2)*c
end ad
section
open Polynomial
namespace ad
structure aa (K:Type*)[CF K](N:W) where
 poly:K[X]
 irreducible:Es poly
 monic:poly.Monic
 natDegree_le:nd0 poly<=N
namespace aa
variable {K:Type*} [Cr K] {N:W}
def gG (P:aa K N):degreeLT K (N+1):=⟨P.poly,by rw[nD,nR P.irreducible.ne_zero];exact_mod_cast ES P.natDegree_le⟩
lemma vK:Dr (gG:aa K N->degreeLT K (N+1)):=by intro P Q h;cases P;cases Q;simp only[gG] at h;cases h;rfl
noncomputable instance [Cv K]:Cv (aa K N):=by letI:Cv (degreeLT K (N+1)):=Bz (Fin (N+1)->K) (iO K (N+1)).toEquiv.symm;exact Fintype.ofInjective gG vK
lemma gw:Dr (aa.poly:aa K N->K[X]):=by intro P Q h;cases P;cases Q;cases h;rfl
lemma natDegree_pos (P:aa K N):0<P.poly.natDegree:=P.irreducible.natDegree_pos
end aa
variable {K:Type*} [Cr K] {N:W}
def bU (m:aa K N→₀ W):K[X]:=(m.toMultiset.map aa.poly).prod
def br:(aa K N→₀ W)→+W:=Finsupp.weight (fun P=>P.poly.natDegree)
lemma ta (m:aa K N→₀ W):(bU m).Monic:=by apply monic_multiset_prod_of_monic;intro P hP;exact P.monic
private theorem kX (m:aa K N→₀ W)(w:aa K N->W):(m.toMultiset.map w).sum=m.sum (fun P c=>c • w P):=by
 refine m.induction ?_ ?_
 ·simp[Finsupp.toMultiset_zero]
 ·intro P n f hP hn ih;rw[Finsupp.toMultiset_add,Multiset.map_add,Multiset.sum_add,ih,Finsupp.sum_add_index' (by simp) (by grind),Finsupp.sum_single_index (by simp),Finsupp.toMultiset_single,Multiset.map_nsmul,Multiset.map_singleton,Multiset.sum_nsmul,Multiset.sum_singleton]
lemma jY (m:aa K N→₀ W):nd0 (bU m)=br m:=by
 have a:∀f∈(m.toMultiset.map aa.poly),f.Monic:=by intro f hf;obtain⟨P,hP,rfl⟩:=j1.mp hf;exact P.monic
 rw[bU,natDegree_multiset_prod_of_monic _ a,br,FB];simpa only[Et,EX] using kX m (fun P=>P.poly.natDegree)
variable [Dc K]
lemma ka (m:aa K N→₀ W):Eu (bU m)=m.toMultiset.map aa.poly:=by
 let s:=m.toMultiset.map aa.poly;have a:∀f∈s,Es f:=by intro f hf;obtain⟨P,hP,rfl⟩:=j1.mp hf;exact P.irreducible
 change Eu s.prod=s;rw[UniqueFactorizationMonoid.normalizedFactors_prod_eq s a];calc _=s.map id:=by apply Multiset.map_congr rfl;intro f hf;obtain⟨P,hP,rfl⟩:=j1.mp hf;exact P.monic.normalize_eq_self
  _=s:=Multiset.map_id s
omit [Dc K] in
lemma jT:Dr (bU:(aa K N→₀ W)->K[X]):=by
 intro m r h;have a:m.toMultiset.map aa.poly=r.toMultiset.map aa.poly:=by rw[<-ka,<-ka,h]
 have b:=Multiset.map_injective aa.gw a;calc m=EY m.toMultiset:=(Gp m).symm
  _=EY r.toMultiset:=Ct EY b
  _=r:=Gp r
def lr {n:W}(b:n<=N)(F:{F:K[X] //F.Monic∧F.natDegree=n})(P:{P//P∈Eu F.1}):aa K N:=by
 have a:=(Polynomial.mem_normalizedFactors_iff F.2.1.ne_zero).mp P.2;exact
   { poly:=P.1
     irreducible:=a.1
     monic:=a.2.1
     natDegree_le:=(Polynomial.natDegree_le_of_dvd a.2.2 F.2.1.ne_zero).trans (F.2.2.le.trans b) }
def eU {n:W}(a:n<=N)(F:{F:K[X] //F.Monic∧nd0 F=n}):Df (aa K N):=(Eu F.1).attach.map (lr a F)
lemma sL {n:W}(a:n<=N)(F:{F:K[X] //F.Monic∧nd0 F=n}):(eU a F).map aa.poly=Eu F.1:=by rw[eU,Et];exact Multiset.attach_map_val _
def df {n:W}(a:n<=N)(F:{F:K[X] //F.Monic∧nd0 F=n}):aa K N→₀ W:=by exact EY (eU a F)
lemma eH {n:W}(a:n<=N)(F:{F:K[X] //F.Monic∧nd0 F=n}):bU (df a F)=F.1:=by rw[bU,df,Multiset.toFinsupp_toMultiset,sL,UniqueFactorizationMonoid.prod_normalizedFactors_eq F.2.1.ne_zero,F.2.1.normalize_eq_self]
lemma tb {n:W}(a:n<=N)(F:{F:K[X] //F.Monic∧nd0 F=n}):br (df a F)=n:=by rw[<-jY,eH a F,F.2.2]
def vM (n:W):{m:aa K N→₀ W//br m=n}->{F:K[X] //F.Monic∧nd0 F=n}:=fun m=>⟨bU m.1,ta m.1,(jY m.1).trans m.2⟩
def vL {n:W}(a:n<=N):{m:aa K N→₀ W//br m=n} ≃ {F:K[X] //F.Monic∧nd0 F=n}:=FC (vM n) ⟨by intro m r h;apply Eb;apply jT;exact Ct Subtype.val h,by intro F;let m:=df a F;have b:=tb a F;refine⟨⟨m,b⟩,?_⟩;apply Eb;exact eH a F⟩
end ad
end
section
open Polynomial
namespace ad
variable {K R:Type*} [Cr K] [Cv K] [CF R] {N n:W}
def gn {K:Type*}[Cr K](n:W):{F:K[X] //F.Monic∧nd0 F=n} ≃ (Fin n->K):=(monicEquivDegreeLT n).trans (iO K n).toEquiv
noncomputable instance instFintypeMonicNatDegree {K:Type*}[Cr K][Cv K](n:W):Cv {F:K[X] //F.Monic∧nd0 F=n}:=Bz (Fin n->K) (gn n).symm
lemma sZ {K:Type*}[Cr K](n:W)(c:Fin n->K):((gn n).symm c).1=bm n c:=by rfl
noncomputable instance weightedFactorsFintype:Cv {m:aa K N→₀ W//br m=n}:=by exact(Finsupp.finite_of_nat_weight_eq (fun P:aa K N=>P.poly.natDegree) (fun P=>P.natDegree_pos.ne') n).fintype
def cu (w:aa K N->R)(m:aa K N→₀ W):R:=∏P,w P^m P
lemma uk (w:aa K N->R)(m:aa K N→₀ W):(m.toMultiset.map w).prod=cu w m:=by rw[cu,<-Finsupp.prod_pow];induction m using Finsupp.induction with
 | zero=>simp[Finsupp.toMultiset_zero]
 | @single_add P e f hP he ih=>rw[Finsupp.toMultiset_add,Multiset.map_add,Multiset.prod_add,ih];calc _=w P^e*f.prod (fun Q a=>w Q^a):=by rw[Finsupp.toMultiset_single,Multiset.map_nsmul,Multiset.map_singleton,Multiset.prod_nsmul,Multiset.prod_singleton]
  _=(FD P e).prod (fun Q a=>w Q^a)*f.prod (fun Q a=>w Q^a):=by simp_all
  _=(FD P e+f).prod (fun Q a=>w Q^a):=by symm;exact Finsupp.prod_add_index' (fun _=>DH _) (fun _ _ _=>zzCC _ _ _)
def cU (m:aa K N→₀ W):aa K N→₀ W:=Finsupp.onFinset yQ (fun P=>P.poly.natDegree*m P) (by simp)
@[simp]
lemma mn (m:aa K N→₀ W)(P:aa K N):cU m P=P.poly.natDegree*m P:=by simp[cU]
def cy (l:aa K N→₀ W):aa K N→₀ W:=Finsupp.onFinset yQ (fun P=>l P/P.poly.natDegree) (by simp)
@[simp]
lemma gS (l:aa K N→₀ W)(P:aa K N):cy l P=l P/P.poly.natDegree:=by simp[cy]
lemma mq (m:aa K N→₀ W):cy (cU m)=m:=by ext P;simp[FE _ P.natDegree_pos]
lemma mo (l:aa K N→₀ W)(a:∀P,P.poly.natDegree∣l P):cU (cy l)=l:=by ext P;simp only[mn,gS];rw[CI,AL (a P)]
private theorem kT (m:aa K N→₀ W):∑P,cU m P=br m:=by
 rw[br,FB,Finsupp.sum_fintype]
 ·apply yT rfl;intro P hP;simp[CI]
 ·intro P;simp
private theorem kU (l:aa K N→₀ W)(a:∀P,P.poly.natDegree∣l P):br (cy l)=∑P,l P:=by
 rw[br,FB,Finsupp.sum_fintype]
 ·apply yT rfl;intro P hP;simp only[gS,CG];exact AL (a P)
 ·intro P;simp
lemma lT (w:aa K N->R):zB n (∏P:aa K N,ar P.poly.natDegree (w P))=∑m:{m:aa K N→₀ W//br m=n},cu w m.1:=by
 rw[PowerSeries.coeff_prod];let c:Iz (aa K N→₀ W):=(Finset.finsuppAntidiag yQ n).filter (fun l=>∀P,P.poly.natDegree∣l P);have e (l:aa K N→₀ W):(∏P,zB (l P) (ar P.poly.natDegree (w P)))=if (∀P,P.poly.natDegree∣l P) then∏P,w P^(l P/P.poly.natDegree) else 0:=by
  by_cases hl:∀P,P.poly.natDegree∣l P
  ·rw[Cz hl];apply Bf rfl;intro P hP;rw[dq (w P) P.natDegree_pos.ne',Cz (hl P)]
  ·rw[CA hl]
   push Not at hl;obtain⟨P,hP⟩:=hl;apply Fz (zC P);rw[dq (w P) P.natDegree_pos.ne',CA hP]
 simp_rw[e];rw[<-Ai];change(∑l∈c,∏P,w P^(l P/P.poly.natDegree))=_;symm;apply Finset.sum_bij (fun m _=>cU m.1)
 ·intro m d;simp only[c,yS,Gq];refine⟨⟨?_,Finset.subset_univ _⟩,?_⟩
  ·rw[kT];exact m.2
  ·intro P;simp
 ·intro a ha b hb hab;apply Eb;simpa only[mq] using Ct cy hab
 ·intro l hl;simp only[c,yS,Gq] at hl;let m:=cy l;have d:br m=n:=by rw[kU l hl.2,<-hl.1.1]
  refine⟨⟨m,d⟩,zC _,?_⟩;exact mo l hl.2
 ·intro m d;simp[cu,FE _ (aa.natDegree_pos _)]
variable [Dc K]
lemma lS (a:n<=N)(w:aa K N->R):zB n (∏P:aa K N,ar P.poly.natDegree (w P))=∑F:{F:K[X] //F.Monic∧nd0 F=n},cu w (df a F):=by rw[lT];apply BA (vL a);intro m;congr 1;apply jT;rw[eH];rfl
section
variable {p:W}[Co p][Cp (ze p)]
lemma ua (a:P9 p):ac a (1:(Cn p)[X])=1:=by
 have b:ay a (1:(Cn p)[X]):=by intro r hr;simp
 rw[ac,Cz b];simp[bi]
lemma tZ (a:P9 p)(s:Df (Cn p)[X]):ac a s.prod=(s.map (ac a)).prod:=by induction s using DR with
 | empty=>simp[ua]
 | cons F s ih=>rw[Multiset.prod_cons,FF,Multiset.prod_cons,tY,ih]
lemma th {N:W}(a:P9 p)(m:aa (Cn p) N→₀ W):cu (fun P=>ac a P.poly) m=ac a (bU m):=by let s:=m.toMultiset.map aa.poly;calc _=(m.toMultiset.map (fun P=>ac a P.poly)).prod:=(uk _ m).symm
 _=(s.map (ac a)).prod:=by simp only[s,Et,EX]
 _=ac a s.prod:=(tZ a s).symm
 _=ac a (bU m):=rfl
lemma vB (a:P9 p)(n:W):(∑F:{F:(Cn p)[X] //F.Monic∧nd0 F=n},ac a F.1)=bV a n:=by rw[bV];let e:=gn (K:=Cn p) n;calc _=∑c:Fin n->Cn p,ac a (e.symm c).1:=((e.symm.sum_comp (fun F=>ac a F.1)).symm)
 _=∑c:Fin n->Cn p,ac a (bm n c):=by apply yT rfl;intro c hc;rw[sZ]
lemma gP (a:P9 p){N n:W}(b:n<=N):zB n (∏P:aa (Cn p) N,ar P.poly.natDegree (ac a P.poly))=bV a n:=by
 rw[lS b];calc
  (∑F:{F:(Cn p)[X] //F.Monic∧nd0 F=n},cu (fun P=>ac a P.poly) (df b F))=∑F:{F:(Cn p)[X] //F.Monic∧nd0 F=n},ac a F.1:=by apply yT rfl;intro F hF;rw[th,eH]
  _=bV a n:=vB a n
end
end ad
end
section
open PowerSeries
open scoped PowerSeries
namespace ad
variable {R:Type*} [CommSemiring R]
lemma lV {L B:R⟦X⟧}(h:X*zj R L=L*B)(n:W):zB n L*(n:R)=∑p∈Finset.HasAntidiagonal.antidiagonal n,zB p.1 L*zB p.2 B:=by cases n with
 | zero=>have a:=Ct (zB 0) h;rw[coeff_zero_X_mul,coeff_mul] at a;simpa only[BB,mul_zero] using a
 | succ n=>have a:=Ct (zB (n+1)) h;rw[coeff_succ_X_mul,coeff_derivative,coeff_mul] at a;simpa only[Br,Nat.cast_one] using a
lemma tt {L B:R⟦X⟧}(h:X*zj R L=L*B)(n:W):(n:R)*zB n L=∑i∈yW (n+1),zB (n-i) L*zB i B:=by rw[CI];rw[lV h n];rw[<-Finset.Nat.sum_antidiagonal_swap];exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>zB j L*zB i B) n
lemma jZ {L B:R⟦X⟧}(h:X*zj R L=L*B)(a:constantCoeff B=0)(n:W):(n:R)*zB n L=∑i∈yW n,zB (n-(i+1)) L*zB (i+1) B:=by rw[tt h n,Finset.sum_range_succ'];simp only[Gr,a,mul_zero,DP]
lemma lU [IsLeftCancelAdd R]{L A B C:R⟦X⟧}{N:W}(l:X*zj R L=L*B)(d:X*zj R A=A*C)(a:constantCoeff B=0)(b:constantCoeff C=0)(f:zB 0 L=1)(m:∀j,j<=N->zB j L=zB j A){n:W}(g:n<=N):zB n B=zB n C:=by
 have e:zB 0 A=1:=by grind
 induction n using zzFG with
 | h n ih=>cases n with
  | zero=>simp only[Gr,a,b]
  | succ k=>
   have q:=jZ l a (k+1);have p:=jZ d b (k+1);have c:(∑i∈yW (k+1),zB (k+1-(i+1)) L*zB (i+1) B)=∑i∈yW (k+1),zB (k+1-(i+1)) A*zB (i+1) C:=by grind
   rw[Aa,Aa] at c;have o:(∑i∈yW k,zB (k+1-(i+1)) L*zB (i+1) B)=∑i∈yW k,zB (k+1-(i+1)) A*zB (i+1) C:=by apply yT rfl;intro i hi;rw[m _ (Nat.le_trans (Ev _ _) g)];rw[ih (i+1) (by simp only[zN] at hi;omega) (by simp only[zN] at hi;omega)]
   rw[o] at c;simp only[Nat.sub_self,f,e,CY] at c;exact add_left_cancel c
end ad
end
section
open Polynomial
namespace ad
variable {K R:Type*} [Cr K] [Cv K] [CF R] {N n:W}
def cz (w:aa K N->R):PowerSeries R:=∏P:aa K N,ar P.poly.natDegree (w P)
def cm (w:aa K N->R):PowerSeries R:=∑P:aa K N,zn (P.poly.natDegree:R)*(ar P.poly.natDegree (w P)-1)
private theorem kV {I:Type*}[Cv I](e:I->W)(b:∀i,e i≠0)(z:I->R):za*zj R (∏i:I,ar (e i) (z i))=(∏i:I,ar (e i) (z i))*(∑i:I,zn (e i:R)*(ar (e i) (z i)-1)):=by
 let s:Iz I:=yQ;change za*zj R (∏i∈s,ar (e i) (z i))=(∏i∈s,ar (e i) (z i))*(∑i∈s,zn (e i:R)*(ar (e i) (z i)-1));induction s using Bu with
 | empty=>simp
 | @insert a s ha ih=>rw[AY ha,At ha,Er];simp only[DQ];linear_combination ar (e a) (z a)*ih+(∏i∈s,ar (e i) (z i))*(lj (z a) (b a))
lemma li (w:aa K N->R):za*zj R (cz w)=cz w*cm w:=by rw[cz,cm];exact kV (fun P:aa K N=>P.poly.natDegree) (fun P=>P.natDegree_pos.ne') w
lemma lP (a:n≠0)(w:aa K N->R):zB n (cm w)=∑P:aa K N,if P.poly.natDegree∣n then (P.poly.natDegree:R)*w P^(n/P.poly.natDegree) else 0:=by rw[cm,Dy];apply yT rfl;intro P hP;rw[BC,DF,dq (w P) P.natDegree_pos.ne',PowerSeries.coeff_one,CA a];simp only[DV];split_ifs<;>simp
lemma mj (w:aa K N->R):PowerSeries.constantCoeff (cm w)=0:=by rw[<-Gr,cm,Dy];apply FA;intro P hP;rw[BC,DF,dq (w P) P.natDegree_pos.ne',PowerSeries.coeff_one];simp
end ad
end
section
open Polynomial PowerSeries
open scoped PowerSeries
namespace ad
lemma uH {R:Type*}[Semiring R]{A:R[X]}(a:A.coeff 0≠0):A.reverse.reverse=A:=by rw[reverse,reverse_natDegree,(natTrailingDegree_eq_zero.mpr (Or.inr a)),Nat.sub_zero];exact reflect_reflect
lemma tf {p:W}[Co p][Cp (ze p)](b:P9 p)(a:(Yo b).Nonempty):(ak b).reverse.Monic:=by rw[Monic,reverse_leadingCoeff,trailingCoeff_eq_coeff_zero (by rw[eV b a];exact Dw),eV b a]
lemma uG {R:Type*}[CF R][IsDomain R](s:Df R[X]):s.prod.reverse=(s.map reverse).prod:=by induction s using DR with
 | empty=>simp[reverse]
 | cons F s ih=>simp[reverse_mul_of_domain,ih]
lemma uF (a:Ic):(Bg-Bh a:Ic[X]).reverse=1-Bh a*Bg:=by rw[reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,Dh]
lemma ln {p:W}[Co p][Cp (ze p)](b:P9 p)(c:(Yo b).Nonempty):ak b=((ak b).reverse.roots.map (fun a=>(1:Ic[X])-Bh a*Bg)).prod:=by
 let A:=ak b;let Q:=A.reverse;have e:A.coeff 0≠0:=by change(ak b).coeff 0≠0;rw[eV b c];exact Dw
 have h:=tf b c;have g:=FH Q;have f:=g.eq_prod_roots_of_monic h;have d:=Ct reverse f;rw[uH e] at d;rw[uG] at d;simpa only[Q,A,Et,EX,uF] using d
lemma lG {p:W}[Co p][Cp (ze p)](a:P9 p)(b:(Yo a).Nonempty):Multiset.card (ak a).reverse.roots< 2*(Yo a).card:=by rw[Polynomial.splits_iff_card_roots.mp (FH (ak a).reverse)];exact(reverse_natDegree_le _).trans_lt (ti a b)
def bc (a:Ic):PowerSeries Ic:=1-zn a*za
def bM (a:Ic):PowerSeries Ic:=zn (-a)*za*ar 1 a
def bd (s:Df Ic):PowerSeries Ic:=(s.map bc).prod
def bo (s:Df Ic):PowerSeries Ic:=(s.map bM).sum
@[simp]
lemma uE (a:Ic)(s:Df Ic):bd (a::ₘ s)=bc a*bd s:=by simp[bd]
@[simp]
lemma gA (a:Ic)(s:Df Ic):bo (a::ₘ s)=bM a+bo s:=by simp[bo]
lemma ll (a:Ic):za*zj Ic (bc a)=bc a*bM a:=by
 have c:ar 1 a*bc a=1:=by simpa only[bc,Dh] using (jN (R:=Ic) a (e:=1) Dw)
 have b:zj Ic (bc a)=zn (-a):=by change zj Ic (1-zn a*za)=_;rw[DF,<-map_one (zn (R:=Ic)),By,Er,By,PowerSeries.derivative_X];simp only[DQ,mul_zero,DP,zzCU,zero_sub,map_neg]
 rw[b];calc _=zn (-a)*za:=CI _ _
  _=zn (-a)*za*(ar 1 a*bc a):=by rw[c,zzCU]
  _=bc a*bM a:=by
   simp only[bM]
   ac_rfl
lemma lX (a:Ic){n:W}(b:n≠0):zB n (bM a)= -(a^n):=by obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero b;rw[bM];rw[show zn (-a)*za*ar 1 a=zn (-a)*(za*ar 1 a) by rw[CN]];rw[BC,PowerSeries.coeff_succ_X_mul,dq a Dw,Cz (one_dvd k)];grind
lemma lm (s:Df Ic):za*zj Ic (bd s)=bd s*bo s:=by induction s using DR with
 | empty=>simp[bd,bo]
 | cons a s ih=>rw[uE,gA];rw[Er];simp only[DQ];calc
  za*(bc a*zj Ic (bd s)+bd s*zj Ic (bc a))=bc a*(za*zj Ic (bd s))+bd s*(za*zj Ic (bc a)):=by rw[DG];congr 1<;>ac_rfl
  _=bc a*(bd s*bo s)+bd s*(bc a*bM a):=by rw[ih,ll]
  _=bc a*bd s*(bM a+bo s):=by
   rw[DG]
   ac_rfl
lemma lW (s:Df Ic){n:W}(b:n≠0):zB n (bo s)= -(s.map (fun a=>a^n)).sum:=by induction s using DR with
 | empty=>simp[bo]
 | cons a s ih=>rw[gA,FF,Multiset.sum_cons];change zB n (bM a+bo s)= -(a^n+(s.map (fun z=>z^n)).sum);rw[map_add,lX a b,ih];rw[neg_add]
lemma ml (s:Df Ic):PowerSeries.constantCoeff (bo s)=0:=by rw[<-Gr];induction s using DR with
 | empty=>simp[bo]
 | cons a s ih=>rw[gA,map_add,ih,DP,bM];rw[show zn (-a)*za*ar 1 a=zn (-a)*(za*ar 1 a) by rw[CN],BC,PowerSeries.coeff_zero_X_mul,mul_zero]
lemma lO {p:W}[Co p][Cp (ze p)](b:P9 p)(c:(Yo b).Nonempty):(ak b:PowerSeries Ic)=bd (ak b).reverse.roots:=by let s:=(ak b).reverse.roots;calc _=(((s.map (fun a=>1-Bh a*Bg)).prod:Polynomial Ic):PowerSeries Ic):=Ct (fun F:Polynomial Ic=>(F:PowerSeries Ic)) (ln b c)
 _=(s.map (fun a=>((((1:Polynomial Ic) - Bh a*Bg):Polynomial Ic):PowerSeries Ic))).prod:=by induction s using DR with
  | empty=>simp
  | cons a s ih=>simp[ih]
 _=bd s:=by rw[bd];apply Ct Multiset.prod;apply Multiset.map_congr rfl;intro a ha;rw[Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one,Polynomial.coe_C,Polynomial.coe_X];rfl
lemma lk {p:W}[Co p][Cp (ze p)](a:P9 p)(b:(Yo a).Nonempty):za*zj Ic (ak a:PowerSeries Ic)=(ak a:PowerSeries Ic)*bo (ak a).reverse.roots:=by rw[lO a b];exact lm _
end ad
end
section
open Polynomial PowerSeries
open scoped PowerSeries
namespace ad
section
variable {p:W}[Co p][Cp (ze p)]
lemma lR (a:P9 p)(b:(Yo a).Nonempty){N j:W}(c:j<=N):zB j (cz (fun P:aa (Cn p) N=>ac a P.poly))=zB j (ak a:PowerSeries Ic):=by rw[cz,gP a c,Polynomial.coeff_coe,gO a b]
lemma lZ (a:P9 p){N:W}:zB 0 (cz (fun P:aa (Cn p) N=>ac a P.poly))=1:=by rw[cz,gP a (zM N),jU]
lemma lQ (b:P9 p)(c:(Yo b).Nonempty){N n:W}(d:n<=N)(e:n≠0):zB n (cm (fun P:aa (Cn p) N=>ac b P.poly))= -((ak b).reverse.roots.map (fun a=>a^n)).sum:=by let w:aa (Cn p) N->Ic:=fun P=>ac b P.poly;calc _=zB n (bo (ak b).reverse.roots):=(lU (li w) (lk b c) (mj w) (ml _) (lZ b) (fun j hj=>lR b c hj) d)
 _= -((ak b).reverse.roots.map (fun a=>a^n)).sum:=lW _ e
lemma jJ (b:P9 p)(d:(Yo b).Nonempty){N n:W}(c:n<=N)(e:n≠0):(∑P:aa (Cn p) N,if P.poly.natDegree∣n then (P.poly.natDegree:Ic)*ac b P.poly^(n/P.poly.natDegree) else 0)= -((ak b).reverse.roots.map (fun a=>a^n)).sum:=by rw[<-lP e];exact lQ b d c e
end
end ad
end
section
open Polynomial
namespace ad
section
variable {p:W}[Co p]{E:Type*}[Cr E][Cw (Cn p) E]
def aj (a:P9 p)(x:E):E:=∑r∈Yo a,be (Cn p) E (a r)*(x-be (Cn p) E r)⁻¹
lemma tu (a:P9 p)(b:Df E):-(∑r∈Yo a,be (Cn p) E (a r)*(b.map fun x=>(be (Cn p) E r-x)⁻¹).sum)=(b.map (aj a)).sum:=by
 induction b using DR with
 | empty=>simp
 | @cons x b ih=>
  simp only[FF,Multiset.sum_cons,aj,DG,AS];rw[neg_add,ih];congr 1;rw[<-Finset.sum_neg_distrib];apply yT rfl;intro r hr;rw[show be (Cn p) E r-x= -(x-be (Cn p) E r) by ring,inv_neg];ring
end
lemma sM {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][Cw (Cn p) E](a:P9 p){F:(Cn p)[X]}(c:ay a F)(d:(F.map (be (Cn p) E)).Splits):be (Cn p) E (bi a F)=(((F.map (be (Cn p) E)).roots.map (aj a)).sum):=by
 let f:=mapRingHom (be (Cn p) E);have e (r:Cn p)(hr:r∈Yo a):be (Cn p) E (eval r F.derivative*(eval r F)⁻¹)=(((F.map (be (Cn p) E)).roots.map fun x=>(be (Cn p) E r-x)⁻¹).sum):=by
  have b:eval (be (Cn p) E r) (F.map (be (Cn p) E))≠0:=by rw[nE];intro bH;apply c r hr;simp_all
  calc _=eval (be (Cn p) E r) (F.map (be (Cn p) E)).derivative/eval (be (Cn p) E r) (F.map (be (Cn p) E)):=by simp only[Db,map_inv₀,Dq,derivative_map,nE]
   _=_:=by simpa only[DZ] using d.eval_derivative_div_eval_of_ne_zero b
 rw[bi,map_neg,Dy];simp only[Db];calc
  -(∑r∈Yo a,be (Cn p) E (a r)*be (Cn p) E (eval r F.derivative)*be (Cn p) E (eval r F)⁻¹)= -(∑r∈Yo a,be (Cn p) E (a r)*(((F.map (be (Cn p) E)).roots.map fun x=>(be (Cn p) E r-x)⁻¹).sum)):=by
   congr 1;apply yT rfl;intro r hr;calc _=be (Cn p) E (a r)*be (Cn p) E (eval r F.derivative*(eval r F)⁻¹):=by rw[Db];ring
    _=_:=by rw[e r hr]
  _=_:=tu a _
end ad
end
section
open IntermediateField Polynomial
namespace ad
section
variable {p:W}[Co p]
section
variable {E S:Type*}[Cr E][Cr S][Cw (Cn p) E][Cw (Cn p) S]
lemma jP (f:E→+*S)(c:∀a:Cn p,f (be (Cn p) E a)=be (Cn p) S a)(b:P9 p)(x:E):f (aj b x)=aj b (f x):=by rw[aj,aj,Dy];apply yT rfl;intro r hr;simp only[Db,map_inv₀,DF];rw[c,c]
lemma sO (f:E→ₐ[Cn p] S)(a:P9 p)(x:E):f (aj a x)=aj a (f x):=jP f.toRingHom f.commutes a x
end
section
variable [Cp (ze p)]
section
variable {L:Type*}[Cr L][Cw (Cn p) L]
lemma gJ (d:P9 p)(x:L)(f:IsIntegral (Cn p) x)(h:∀r∈Yo d,x≠be (Cn p) L r):ay d (bK (Cn p) x):=by
 intro r hr heval;have b:=minpoly.eq_of_irreducible_of_monic (x:=be (Cn p) L r) (p:=bK (Cn p) x) (minpoly.irreducible f) (by simp_all) (minpoly.monic f);have a:=b.symm;rw[minpoly.eq_X_sub_C] at a;have e:=minpoly.aeval (Cn p) x;rw[<-a] at e
 exact h r hr (by simpa only[aeval_sub,aeval_X,aeval_C,Ex] using e)
lemma sE
  
  
  (a:P9 p)(x:L)
  (f:IsIntegral (Cn p) x)(b:Ey (Cn p) x)
  (h:∀r∈Yo a,x≠be (Cn p) L r):
  bi a (bK (Cn p) x)=CV (Cn p) (Cn p)⟮x⟯
    (aj a
     (Ez (Cn p) x)):=by
 let E:=AlgebraicClosure L;let:Dd (Cn p) (Cn p)⟮x⟯:=
  IntermediateField.adjoin.finiteDimensional f
 let:Algebra.IsSeparable (Cn p) (Cn p)⟮x⟯:=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
   (Cn p) L).2 b
 let A:=(Cn p);apply(be A E).injective;rw[sM a (gJ a x f h)
   (FH _),trace_eq_sum_embeddings E]
 have d:
   (∑σ:A⟮x⟯→ₐ[Cn p] E,σ (aj a
     (Ez A x)))=∑y:{y//y∈(bK A x).aroots E},aj a (y:E):=by
  let e:=IntermediateField.algHomAdjoinIntegralEquiv
   A (K:=E) f
  apply BA e;intro σ;have c:(e σ:E)=σ (Ez A x):=by
   symm
   simpa [e] using
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen
     A f (e σ)
  rw[sO σ a];rw[c]
 rw[d];rw[Finset.sum_mem_multiset,Finset.sum_eq_multiset_sum,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr
   (nodup_roots ((Polynomial.separable_map _).mpr b))]
 intro y
 rfl
lemma tX
  
  
  (a:P9 p)(x:L)
  (c:IsIntegral (Cn p) x)(b:Ey (Cn p) x)
  (d:∀r∈Yo a,x≠be (Cn p) L r):
  ac a (bK (Cn p) x)=yP
    (CV (Cn p) (Cn p)⟮x⟯
     (aj a
      (Ez (Cn p) x))):=by
 rw[ac,Cz (gJ a x c d),sE
   a x c b d]
section
variable [Dd (Cn p) L]
lemma lJ
  
  
  
  (c:P9 p)(x:L)
  (b:Ey (Cn p) x)
  (f:∀r∈Yo c,x≠be (Cn p) L r):
  yP
    (CV (Cn p) L (aj c x))=ac c (bK (Cn p) x)^
    CJ (Cn p)⟮x⟯ L:=by
 let A:=(Cn p);let y:A⟮x⟯:=
  aj c
   (Ez A x)
 have d:be A⟮x⟯ L y=aj c x:=by
  dsimp only[y];rw[jP
   (be A⟮x⟯ L)
   (fun a=>IsScalarTower.algebraMap_apply A A⟮x⟯ L a)
   c]
  congr 1
 have e:
   CV A L (be A⟮x⟯ L y)=CJ A⟮x⟯ L •
     CV A A⟮x⟯ y:=by
  calc
   CV A L (be A⟮x⟯ L y)=CV A A⟮x⟯
      (CV A⟮x⟯ L
       (be A⟮x⟯ L y)):=by rw[Algebra.trace_trace]
   _=CV A A⟮x⟯
     (CJ A⟮x⟯ L • y):=by rw[Algebra.trace_algebraMap]
   _=CJ A⟮x⟯ L •
     CV A A⟮x⟯ y:=by exact map_nsmul (CV A A⟮x⟯) _ _
 rw[<- d,e,AddChar.map_nsmul_eq_pow,
  <- tX
   c x b.isIntegral b f]
lemma lK
  
  
  
  (b:P9 p)(x:L)
  (a:Ey (Cn p) x)
  (d:∀r∈Yo b,x≠be (Cn p) L r):
  yP
    (CV (Cn p) L (aj b x))=ac b (bK (Cn p) x)^
    (CJ (Cn p) L/
     (nd0 (bK (Cn p) x))):=by
 have c:
   CJ (Cn p)⟮x⟯ L=CJ (Cn p) L/
     (nd0 (bK (Cn p) x)):=by
  rw[<- IntermediateField.adjoin.finrank a.isIntegral,
   <- Module.finrank_mul_finrank (Cn p) (Cn p)⟮x⟯ L,FE _ Module.finrank_pos]
 rw[<- c];exact lJ
  b x a d
def ca (a:P9 p)(x:L):Ic:=ac a (bK (Cn p) x)^(CJ (Cn p) L/nd0 (bK (Cn p) x))
lemma mM (b:P9 p)(x:L)(a:Ey (Cn p) x)(c:∀r∈Yo b,x≠be (Cn p) L r):ca b x=yP (CV (Cn p) L (aj b x)):=((lK b x a c).symm)
end
end
end
def bO {L:Type*}[Cr L][Cw (Cn p) L](a:P9 p)(x:L):Prop:=∃r∈Yo a,x=be (Cn p) L r
section
variable [Cp (ze p)]{L:Type*}[Cr L][Cw (Cn p) L]
def aH [Dd (Cn p) L](a:P9 p)(x:L):Ic:=by exact if bO a x then 0 else yP (CV (Cn p) L (aj a x))
lemma mN [Dd (Cn p) L](a:P9 p){x:L}(c:bO a x):ca a x=0:=by obtain⟨r,hr,rfl⟩:=c;rw[ca,minpoly.eq_X_sub_C,tV a hr];rw[natDegree_X_sub_C,Nat.div_one,zero_pow (Module.finrank_pos).ne']
lemma hX [Finite L][Dd (Cn p) L](a:P9 p)(x:L):ca a x=aH a x:=by
 by_cases hx:bO a x
 ·rw[aH,Cz hx,mN a hx]
 ·rw[aH,CA hx];apply mM a x (Algebra.IsSeparable.isSeparable (Cn p) x);intro r hr hxr;apply hx;exact⟨r,hr,hxr⟩
end
end
end ad
end
section
open Polynomial
namespace ad
def aD (K:Type*)[Cr K](n:W):={P:aa K n//P.poly.natDegree∣n}
namespace aD
variable {K:Type*} [Cr K] {n:W}
def poly (P:aD K n):K[X]:=P.1.poly
lemma monic (P:aD K n):P.poly.Monic:=P.1.monic
lemma irreducible (P:aD K n):Es P.poly:=P.1.irreducible
lemma jX (P:aD K n):P.poly.natDegree∣n:=P.2
end aD
variable (K:Type*) [Cr K] [Cv K]
variable (p n:W) [Cp (ze p)] [CW K p] [Co n]
noncomputable local instance:Cv (CL K p n):=zE _
section
variable (L:Type*) [Cr L] [Finite L] [Cw K L]
variable [Dd K L]
noncomputable local instance:Cv L:=zE _
private def eS (b:CJ K L=n)(c:Dv K L):aD K n:=by
 let P:=c.minpoly;have a:P.natDegree∣n:=by rw[<-b];exact c.irreducible_minpoly.natDegree_dvd_finrank c.splits_minpoly
 exact
   ⟨{ poly:=P
      irreducible:=c.irreducible_minpoly
      monic:=c.monic_minpoly
      natDegree_le:=Az (EA n) a },a⟩
omit [Cv K] [Dd K L] in
private theorem kR (a:CJ K L=n):Dr (eS K n L a):=by intro c d h;apply Gt;exact Ct (fun P:aD K n=>P.poly) h
omit [Cv K] [Co n] [Dd K L] in
private theorem kQ (a:CJ K L=n)(P:aD K n):∃x:L,bK K x=P.poly:=by
 let:Cp (Es P.poly):=⟨P.irreducible⟩;have c:CJ K (Ec P.poly)=P.poly.natDegree:=by rw[(AdjoinRoot.powerBasis P.irreducible.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
 have b:CJ K (Ec P.poly)∣CJ K L:=by rw[c,a];exact P.jX
 let f:=(Gu b).some;let x:L:=f (DK P.poly);refine⟨x,?_⟩;have e:aeval (DK P.poly) P.poly=0:=by simp_all
 have d:=by have h:=minpoly.eq_of_irreducible P.irreducible e;simpa[P.monic.leadingCoeff] using h.symm
 calc _=bK K (DK P.poly):=minpoly.algHom_eq f f.injective _
  _=P.poly:=d
omit [Cv K] [Dd K L] in
private theorem kS (a:CJ K L=n):Function.Surjective (eS K n L a):=by intro P;obtain⟨x,hx⟩:=kQ K n L a P;refine⟨Ed K x,?_⟩;apply Eb;apply aa.gw;exact hx
def ia (a:CJ K L=n):Dv K L ≃ aD K n:=FC (eS K n L a) ⟨kR K n L a,kS K n L a⟩
noncomputable local instance:Cv (aD K n):=by
 unfold aD
 infer_instance
noncomputable local instance (c:Dv K L):Cv c.carrier:=zE _
omit [Cv K] [Dd K L] in
lemma lz (c:Dv K L):yU c.carrier=c.minpoly.natDegree:=by calc yU c.carrier=yU (c.minpoly.rootSet L):=Fintype.card_congr (Equiv.setCongr c.rootSet_minpoly_eq_carrier).symm
 _=c.minpoly.natDegree:=Polynomial.card_rootSet_eq_natDegree c.separable_minpoly c.splits_minpoly
omit [Cv K] [Co n] in
lemma vs (_hfin:CJ K L=n)[Cv (Dv K L)]{A:Type*}[AddCommMonoid A](f:K[X]->A):(∑x:L,f (minpoly K x))=∑c:Dv K L,c.minpoly.natDegree • f c.minpoly:=by
 rw[<-Fintype.sum_fiberwise (Ed K) (fun x:L=>f (minpoly K x))];apply yT rfl;intro c hc;calc
   (∑x:{x:L//Ed K x=c},f (minpoly K x.1))=∑_x:{x:L//Ed K x=c},f c.minpoly:=by apply Fintype.sum_congr;intro x;rw[<-ConjRootClass.minpoly_mk (K:=K) x.1,x.2]
   _=yU {x:L//Ed K x=c} • f c.minpoly:=by simp
   _=yU c.carrier • f c.minpoly:=by congr 1;apply Fintype.card_congr;exact
       { toFun:=fun x=>⟨x.1,x.2⟩
         invFun:=fun x=>⟨x.1,x.2⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
   _=c.minpoly.natDegree • f c.minpoly:=by rw[lz K L c]
lemma kD (a:CJ K L=n){A:Type*}[jf A](f:K[X]->A):(∑x:L,f (bK K x))=∑P:aa K n,if P.poly.natDegree∣n then P.poly.natDegree • f P.poly else 0:=by
 let:Cv (Dv K L):=Bz (aD K n) (ia K n L a).symm;rw[vs K n L a];calc
  (∑c:Dv K L,c.minpoly.natDegree • f c.minpoly)=∑P:aD K n,P.poly.natDegree • f P.poly:=((ia K n L a).sum_comp (fun P=>P.poly.natDegree • f P.poly))
  _=∑P∈(yQ:Iz (aa K n)).filter (fun P=>P.poly.natDegree∣n),P.poly.natDegree • f P.poly:=by symm;apply Finset.sum_subtype;intro P;simp
  _=∑P:aa K n,if P.poly.natDegree∣n then P.poly.natDegree • f P.poly else 0:=(Ai _ _)
end
lemma vr (p n:W)[Co p][Cp (ze p)][Co n](a:P9 p):(∑x:CL (Cn p) p n,ca a x)=∑P:aa (Cn p) n,if P.poly.natDegree∣n then (P.poly.natDegree:Ic)*ac a P.poly^(n/P.poly.natDegree) else 0:=by
 have b:CJ (Cn p) (CL (Cn p) p n)=n:=by rw[Gv];simp
 have c:=kD (Cn p) n (CL (Cn p) p n) b (fun P:(Cn p)[X]=>ac a P^(n/nd0 P));calc (∑x:CL (Cn p) p n,ca a x)=∑x:CL (Cn p) p n,ac a (bK (Cn p) x)^(n/nd0 (bK (Cn p) x)):=by apply yT rfl;intro x hx;rw[ca];rw[b]
  _=_:=by simp_all
lemma mO (p n:W)[Co p][Cp (ze p)][Co n](a:P9 p):(∑x:CL (Cn p) p n,aH a x)=∑P:aa (Cn p) n,if P.poly.natDegree∣n then (P.poly.natDegree:Ic)*ac a P.poly^(n/P.poly.natDegree) else 0:=by
 calc
  (∑x:CL (Cn p) p n,aH a x)=∑x:CL (Cn p) p n,ca a x:=by apply yT rfl;intro x hx;exact(hX a x).symm
  _=_:=vr p n a
lemma mP (p n:W)[Co p][Cp (ze p)][Co n](b:P9 p)(c:(Yo b).Nonempty):(∑x:CL (Cn p) p n,aH b x)= -((ak b).reverse.roots.map (fun a=>a^n)).sum:=by rw[mO p n b];exact jJ b c CX (Dz n)
end ad
end
end Erdos387
namespace Y9.Weil
lemma tH {N:W}(z w:Fin N->Cy)(x:Dr z)(u:∀i,w i≠0)(C:O)(a:W)(d:∀n,a<=n->norm (∑i,w i*z i^n)<=C):∀i,norm (z i)<=1:=by
 let V:=Matrix.vandermonde z;have b:=(Matrix.det_vandermonde_ne_zero_iff.mpr x);intro i;have y:=(zzCH (∑k,w k*z k^a)).trans (d a CX);let D:O:=∑j:Fin N,C*norm (V.adjugate j i);have o (n:W):(fun j:Fin N=>∑k,w k*z k^(n+(j:W)))=Matrix.vecMul (fun k=>w k*z k^n) V:=by funext j;simp only[Matrix.vecMul_apply_eq_sum,V,Matrix.vandermonde_apply];apply yT rfl;intro k _;rw[zzCC];ring
 have h (n:W):Matrix.vecMul (fun j:Fin N=>∑k,w k*z k^(n+(j:W))) V.adjugate i=V.det*(w i*z i^n):=by rw[o,Matrix.vecMul_vecMul,Matrix.mul_adjugate];rw[Matrix.vecMul_smul,Matrix.vecMul_one];rfl
 have p (n:W):V.det*(w i*z i^n)=∑j:Fin N,(∑k,w k*z k^(n+(j:W)))*V.adjugate j i:=by rw[<-h n];rfl
 have v (n:W)(hn:a<=n):norm (V.det*(w i*z i^n))<=D:=by
  rw[p];calc norm (∑j:Fin N,(∑k,w k*z k^(n+(j:W)))*V.adjugate j i)<=∑j:Fin N,norm ((∑k,w k*z k^(n+(j:W)))*V.adjugate j i):=CK _ _
   _=∑j:Fin N,norm (∑k,w k*z k^(n+(j:W)))*norm (V.adjugate j i):=by simp_all
   _<=∑j:Fin N,C*norm (V.adjugate j i):=by apply zc;intro j _;exact Cu (d (n+(j:W)) (by omega)) (zzCH _)
   _=D:=rfl
 by_contra hi;have e:=lt_of_not_ge hi;have f:=norm_pos_iff.mpr b;have g:=norm_pos_iff.mpr (u i);have l:=jd f g;have A:0<=D:=by dsimp[D];positivity
 obtain⟨m,hm⟩:=pow_unbounded_of_one_lt (D/(norm V.det*norm (w i))) e;let n:=m+a;have s:m<=n:=by omega
 have r:a<=n:=by omega
 have c:=DJ e.le s;have B:D<(norm V.det*norm (w i))*norm (z i)^n:=by have q:=(EP l).mp hm;nlinarith
 have t:=v n r;rw[CB,CB,kN] at t;nlinarith
lemma tI {Z:Type*}[Cv Z](z w:Z->Cy)(p:Dr z)(l:∀i,w i≠0)(C:O)(k:W)(o:∀n,k<=n->norm (∑i,w i*z i^n)<=C):∀i,norm (z i)<=1:=by
 let e:=Fintype.equivFin Z;let c:=fun j=>z (e.symm j);let d:=fun j=>w (e.symm j);have g:Dr c:=by intro a b hab;exact e.symm.injective (p hab)
 have m:∀n,k<=n->norm (∑j,d j*c j^n)<=C:=by intro n hn;rw[<-(e.sum_comp (fun j=>d j*c j^n))];simpa[c,d] using o n hn
 have q:=tH c d g (fun j=>l (e.symm j)) C k m;intro i;simpa[c] using q (e i)
lemma tG (s:Df Cy)(C:O)(a:W)(d:∀n,a<=n->norm ((s.map fun z=>z^n).sum)<=C):∀z∈s,norm z<=1:=by
 let t:=s.toFinset;let w:t->Cy:=fun z=>(s.count (z:Cy):Cy);have b:∀z:t,w z≠0:=by intro z;dsimp[w];exact Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr (j2.mp z.property)).ne'
 have c:∀n,a<=n->norm (∑z:t,w z*(z:Cy)^n)<=C:=by
  intro n hn;have e:=by simpa[CG] using (Finset.sum_multiset_map_count s (fun z:Cy=>z^n)).symm
  rw[show (∑z:t,w z*(z:Cy)^n)=∑z∈s.toFinset,(s.count z:Cy)*z^n by simpa[t,w] using (s.toFinset.sum_attach (fun z=>(s.count z:Cy)*z^n))];rw[e];exact d n hn
 intro z hz;exact tI (fun z:t=>(z:Cy)) w Subtype.val_injective b C a c ⟨z,j2.mpr hz⟩
lemma tJ (s:Df Cy){q C:O}(a:0< q)(b:W)(d:∀m,b<= m->norm ((s.map fun z=>z^(2*m)).sum)<= C*q^m):∀z∈s,norm z<=yV q:=by
 let u:=s.map fun z=>z^2/(q:Cy);have g:∀m,b<= m->norm ((u.map fun z=>z^m).sum)<= C:=by
  intro m hm;have e:(u.map fun z=>z^m).sum=(s.map fun z=>z^(2*m)).sum/(q:Cy)^m:=by dsimp[u];rw[Et];rw[show ((fun z:Cy=>z^m) ∘ fun z=>z^2/(q:Cy))=fun z=>z^(2*m)/(q:Cy)^m by funext z;rw[EX,div_pow,<-CT]];exact Multiset.sum_map_div s (fun z=>z^(2*m)) ((q:Cy)^m)
  rw[e,norm_div,kN,DA,Real.norm_of_nonneg a.le];rw[CR (DB a m)];simpa[CI] using d m hm
 intro z hz;have c:=(tG u C b g) _ ((j1.mpr ⟨z,hz,rfl⟩));rw[norm_div,kN,DA,Real.norm_of_nonneg a.le] at c;exact j19 ((div_le_one₀ a).mp c)
end Y9.Weil
namespace Erdos387
section
open Polynomial
namespace ad
def dS {p:W}[Co p][Cp (ze p)](a:P9 p):Prop:=∃C:O,∀(m:W) (b:3<= m),letI:Co (2*m):=⟨by omega⟩;let E:=CL (Cn p) p (2*m)
 letI:Cv E:=zE E
 ‖∑x:E,aH a x‖<=C*(p:O)^m
lemma tK {p:W}[Co p][Cp (ze p)](b:P9 p)(c:(Yo b).Nonempty)(d:dS b):∀z∈(ak b).reverse.roots,‖z‖<=yV (p:O):=by
 obtain⟨C,hC⟩:=d;let roots:=(ak b).reverse.roots;have f:∀m,3<= m->‖(roots.map fun z=>z^(2*m)).sum‖<=C*(p:O)^m:=by
  intro m hm;let:Co (2*m):=⟨by omega⟩;let E:=CL (Cn p) p (2*m);let:Cv E:=zE E;have a:=hC m hm;dsimp only at a;calc _=‖-((roots.map fun z=>z^(2*m)).sum)‖:=(no _).symm
   _=‖∑x:E,aH b x‖:=(Ct norm (mP p (2*m) b c).symm)
   _<=C*(p:O)^m:=a
 have e:=Y9.Weil.tJ roots (mod_cast (Dk:ze p).pos) 3 f;exact e
lemma mW (p n:W)[Co p][Cp (ze p)][Co n](L:Type*)[Cr L][Finite L][Cw (Cn p) L][Dd (Cn p) L](c:CJ (Cn p) L=n)(b:P9 p)(d:(Yo b).Nonempty):letI:Cv L:=zE L
 (∑x:L,aH b x)= -((ak b).reverse.roots.map (fun a=>a^n)).sum:=by
 let:Cv L:=zE L;calc
  (∑x:L,aH b x)=∑x:L,ac b (bK (Cn p) x)^(n/nd0 (bK (Cn p) x)):=by apply yT rfl;intro x hx;rw[<-hX b x];simp only[ca,c]
  _=∑P:aa (Cn p) n,if P.poly.natDegree∣n then (P.poly.natDegree:Ic)*ac b P.poly^(n/P.poly.natDegree) else 0:=by simpa only[CG] using (kD (Cn p) n L c (fun P:(Cn p)[X]=>ac b P^(n/nd0 P)))
  _= -((ak b).reverse.roots.map (fun a=>a^n)).sum:=jJ b d CX (Dz n)
section
variable {p:W}[Co p][Cp (ze p)]
lemma sQ (a:P9 p)(x:Cn p):aj a x=InverseRational.ag a x:=by rw[InverseRational.gD];simp[aj]
lemma jL (b:P9 p)(x:Cn p):bO b x↔x∈Yo b:=by
 constructor
 ·rintro⟨r,hr,hxr⟩;simp_all
 ·intro hx;exact⟨x,hx,by simp⟩
lemma vO (a:P9 p)(x:Cn p):aH a x=if x∈Yo a then 0 else yP (InverseRational.ag a x):=by
 rw[aH];by_cases hx:x∈Yo a
 ·rw[Cz ((jL a x).2 hx),Cz hx]
 ·rw[CA (fun h=>hx ((jL a x).1 h)),CA hx,Algebra.trace_self_apply,sQ]
lemma lq (d:P9 p)(e:(Yo d).Nonempty):(∑x:Cn p,aH d x)= -(ak d).reverse.roots.sum:=by
 have h:=mW p 1 (Cn p) (by simp) d e;let a:=zE (Cn p)
 let b:=@yQ (Cn p) (ZMod.fintype p);have g:b=(@yQ (Cn p) a):=by grind
 change b.sum (fun x=>aH d x)=_;rw[g];exact by simp_all
lemma tw (a:P9 p)(b:(Yo a).Nonempty)(c:dS a):‖∑x:Cn p,aH a x‖<=((2*(Yo a).card-1:W):O)*yV (p:O):=by
 let roots:=(ak a).reverse.roots;have h:∀z∈roots,‖z‖<=yV (p:O):=tK a b c;have i:roots.card< 2*(Yo a).card:=by simpa only[roots] using lG a b
 have f:roots.card<=2*(Yo a).card-1:=by omega
 have d:(roots.map fun z=>‖z‖).sum<=roots.card • yV (p:O):=by have g:=Multiset.sum_le_card_nsmul (roots.map fun z=>‖z‖) (yV (p:O)) (by simp_all);simpa only[Multiset.card_map] using g
 have e:=lq a b;rw[e,no];calc ‖roots.sum‖<=(roots.map fun z=>‖z‖).sum:=norm_multiset_sum_le roots
  _<=roots.card • yV (p:O):=d
  _=(roots.card:O)*yV (p:O):=by rw[CG]
  _<=((2*(Yo a).card-1:W):O)*yV (p:O):=(Cu (by exact_mod_cast f) (Real.sqrt_nonneg _))
lemma tR (a:P9 p)(b:(Yo a).Nonempty)(c:dS a):‖∑x:Cn p,if x∈Yo a then 0 else yP (InverseRational.ag a x)‖<=((2*(Yo a).card-1:W):O)*yV (p:O):=by simpa only[vO] using (tw a b c)
end
end ad
end
section
open Polynomial
namespace aJ
section
variable {p:W}[Co p]{E:Type*}[Cr E][Cw (Cn p) E]
def aE (a:P9 p):E[X]:=∏r∈Yo a,(X-C (be (Cn p) E r))
def aS (a:P9 p):E[X]:=∑r∈Yo a,C (be (Cn p) E (a r))*∏s∈(Yo a).erase r,(X-C (be (Cn p) E s))
end
section
variable {E:Type*}[CF E]
def af (p m:W)(B:E[X]):E[X]:=∏t∈yW m,expand E (p^t) B
def ai (p m:W)(A B:E[X]):E[X]:=∑t∈yW m,expand E (p^t) A*∏u∈(yW m).erase t,expand E (p^u) B
def cF (p m:W)(A B:E[X]):E[X]:=expand E (p^m) (ai p m A B)
def bB (p m:W)(B:E[X]):E[X]:=expand E (p^m) (af p m B)
def cB (p m:W)(A B:E[X]):E[X]:=ai p m A B*bB p m B+cF p m A B*af p m B
def cA (p m:W)(B:E[X]):E[X]:=af p m B*bB p m B
lemma ds (p m:W)(B:E[X])(x:E):(af p m B).eval x=∏t∈yW m,B.eval (x^(p^t)):=by rw[af,ji];simp_all
lemma mD (p m:W)(A B:E[X])(x:E):(ai p m A B).eval x=∑t∈yW m,A.eval (x^(p^t))*∏u∈(yW m).erase t,B.eval (x^(p^u)):=by rw[ai,nn];apply yT rfl;intro t ht;rw[bD,jA,ji];simp_all
end
lemma kE {E:Type*}[Cr E]{I:Type*}[Dc I](s:Iz I)(a b:I->E)(c:∀i∈s,b i≠0):(∑i∈s,a i*∏j∈s.erase i,b j)*(∏j∈s,b j)⁻¹=∑i∈s,a i*(b i)⁻¹:=by
 rw[Ah];apply yT rfl;intro i hi;have e:(∏j∈s.erase i,b j)≠0:=by apply AB.mpr;intro j hj;exact c j (FI hj)
 rw[<-((AI s b hi))];field_simp[c i hi,e]
section
variable {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E]
lemma sN [Cw (Cn p) E](a:P9 p){x:E}(b:∀r∈Yo a,x≠be (Cn p) E r):ad.aj a x=(aS a).eval x*((aE a).eval x)⁻¹:=by rw[ad.aj,aS,nn,aE,ji];simp only[bD,ir,ji,jp,jy];exact(kE (Yo a) (fun r=>be (Cn p) E (a r)) (fun r=>x-be (Cn p) E r) (by grind)).symm
lemma eX [Cw (Cn p) E](a:P9 p){x:E}(b:∀r∈Yo a,x≠be (Cn p) E r):(aE a).eval x≠0:=by rw[aE,ji,AB];intro r hr;simpa only[jp,jy,ir,EU] using b r hr
lemma sP [CW E p][Cw (Cn p) E](a:P9 p)(x:E)(t:W):ad.aj a x^(p^t)=ad.aj a (x^(p^t)):=by rw[ad.aj,ad.aj];calc _=∑r∈Yo a,(be (Cn p) E (a r)*(x-be (Cn p) E r)⁻¹)^(p^t):=by simpa using sum_pow_char_pow p t (Yo a) (fun r=>be (Cn p) E (a r)*(x-be (Cn p) E r)⁻¹)
 _=∑r∈Yo a,be (Cn p) E (a r)*(x^(p^t)-be (Cn p) E r)⁻¹:=by apply yT rfl;intro r hr;rw[De,inv_pow,sub_pow_expChar_pow,<-kO,<-kO,BD,BD]
lemma ib [CW E p][PerfectRing E p][Cw (Cn p) E]{x:E}(a:P9 p)(b:∀r∈Yo a,x≠be (Cn p) E r)(t:W):∀r∈Yo a,x^(p^t)≠be (Cn p) E r:=by intro r hr hpow;apply b r hr;apply(iterateFrobeniusEquiv E p t).injective;rw[nS,nS,hpow,<-kO,BD]
end
section
variable {E:Type*}
lemma gY [Cr E](p m:W)(A B:E[X])(x:E)(a:∀t< m,B.eval (x^(p^t))≠0):(ai p m A B).eval x*((af p m B).eval x)⁻¹=∑t∈yW m,A.eval (x^(p^t))*(B.eval (x^(p^t)))⁻¹:=by rw[mD,ds];exact kE (yW m) (fun t=>A.eval (x^(p^t))) (fun t=>B.eval (x^(p^t))) (by grind)
lemma eW [CF E](p m:W)(A B:E[X])(x:E):(cF p m A B).eval x=(ai p m A B).eval (x^(p^m)):=(jA (p^m) (ai p m A B) x)
lemma dr [CF E](p m:W)(B:E[X])(x:E):(bB p m B).eval x=(af p m B).eval (x^(p^m)):=(jA (p^m) (af p m B) x)
lemma gX [CF E](p m:W)(A B:E[X])(x:E):(cB p m A B).eval x=(ai p m A B).eval x*(af p m B).eval (x^(p^m))+(ai p m A B).eval (x^(p^m))*(af p m B).eval x:=by rw[cB,jz,bD,bD,eW,dr]
lemma gW [CF E](p m:W)(B:E[X])(x:E):(cA p m B).eval x=(af p m B).eval x*(af p m B).eval (x^(p^m)):=by rw[cA,bD,dr]
lemma mv [Cr E](p m:W)(A B:E[X])(x:E)(d:∀t<2*m,B.eval (x^(p^t))≠0):(cB p m A B).eval x*((cA p m B).eval x)⁻¹=∑t∈yW (2*m),A.eval (x^(p^t))*(B.eval (x^(p^t)))⁻¹:=by
 have c:∀t< m,B.eval (x^(p^t))≠0:=by grind
 have b:∀t< m,B.eval ((x^(p^m))^(p^t))≠0:=by intro t ht;rw[<-CT,<-zzCC];exact d (m+t) (by omega)
 let D:=(af p m B);have e:D.eval x≠0:=by rw[ds];apply AB.mpr;intro t ht;exact c t (zN.mp ht)
 have f:D.eval (x^(p^m))≠0:=by rw[ds];apply AB.mpr;intro t ht;exact b t (zN.mp ht)
 rw[gX,gW];have a:((ai p m A B).eval x*D.eval (x^(p^m))+(ai p m A B).eval (x^(p^m))*D.eval x)*(D.eval x*D.eval (x^(p^m)))⁻¹=(ai p m A B).eval x*(D.eval x)⁻¹+(ai p m A B).eval (x^(p^m))*(D.eval (x^(p^m)))⁻¹:=by field_simp[e,f]
 rw[a,gY p m A B x c,gY p m A B (x^(p^m)) b];rw[show 2*m=m+m by omega,Finset.sum_range_add];congr 1;apply yT rfl;intro t ht;rw[<-CT,<-zzCC]
end
lemma mw {p m:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][Finite E][Cw (Cn p) E][CW E p][Dd (Cn p) E](b:CJ (Cn p) E=2*m)(a:P9 p)(x:E)(d:∀r∈Yo a,x≠be (Cn p) E r):(cB p m (aS a) (aE a)).eval x*((cA p m (aE a)).eval x)⁻¹=be (Cn p) E (CV (Cn p) E (ad.aj a x)):=by
 let A:E[X]:=aS a;let B:E[X]:=aE a;have c (t:W):∀r∈Yo a,x^(p^t)≠be (Cn p) E r:=ib a d t
 calc _=∑t∈yW (2*m),A.eval (x^(p^t))*(B.eval (x^(p^t)))⁻¹:=mv p m A B x (by intro t ht;exact eX a (c t))
  _=∑t∈yW (2*m),ad.aj a (x^(p^t)):=by apply yT rfl;intro t ht;exact(sN a (c t)).symm
  _=∑t∈yW (2*m),ad.aj a x^(p^t):=by apply yT rfl;intro t ht;exact(sP a x t).symm
  _=be (Cn p) E (CV (Cn p) E (ad.aj a x)):=by rw[FiniteField.algebraMap_trace_eq_sum_pow,b,Nat.card_zmod]
section
variable {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][Cw (Cn p) E]
lemma tm (a:P9 p):nd0 (aE (E:=E) a)=(Yo a).card:=(nl (Yo a) (fun r:Cn p=>be (Cn p) E r))
lemma tn (a:P9 p):nd0 (aS (E:=E) a)<=(Yo a).card-1:=by rw[aS];apply jB;intro r hr;calc _<=nd0 (∏s∈(Yo a).erase r,(X-C (be (Cn p) E s))):=natDegree_C_mul_le _ _
 _=((Yo a).erase r).card:=nl ((Yo a).erase r) (fun s=>be (Cn p) E s)
 _=(Yo a).card-1:=Finset.card_erase_of_mem hr
end
lemma tk {E:Type*}[CF E]{p m d:W}{B:E[X]}(a:nd0 B<=d):nd0 (af p m B)<=d*∑t∈yW m,p^t:=by calc _<=∑t∈yW m,nd0 (expand E (p^t) B):=(natDegree_prod_le _ _)
 _<=∑t∈yW m,d*p^t:=by apply zc;intro t ht;rw[kP];exact zD _ a
 _=d*∑t∈yW m,p^t:=by rw[zf]
lemma tl {E:Type*}[CF E]{p m d:W}{A B:E[X]}(b:nd0 A<=d)(f:nd0 B<=d):nd0 (ai p m A B)<=d*∑t∈yW m,p^t:=by
 rw[ai];apply jB;intro t ht;have c:=by calc _<=∑u∈(yW m).erase t,nd0 (expand E (p^u) B):=natDegree_prod_le _ _
   _<=∑u∈(yW m).erase t,d*p^u:=by apply zc;intro u hu;rw[kP];exact zD _ f
 have e:nd0 (expand E (p^t) A*∏u∈(yW m).erase t,expand E (p^u) B)<=d*p^t+∑u∈(yW m).erase t,d*p^u:=by exact natDegree_mul_le.trans (AM (by rw[kP];exact zD _ b) c)
 calc _<=d*p^t+∑u∈(yW m).erase t,d*p^u:=e
  _=∑u∈yW m,d*p^u:=(Finset.add_sum_erase (yW m) (fun u=>d*p^u) (ht))
  _=d*∑u∈yW m,p^u:=by rw[zf]
end aJ
end
section
open Polynomial
namespace aJ
def ae (p m:W):W:=∑t∈yW m,p^t
lemma cV (p m:W):ae p (m+1)=ae p m+p^m:=by simp[ae,Aa]
section
variable {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][Cw (Cn p) E]
lemma gk (a:P9 p):aE (E:=E) a=(InverseRational.cT a).map (be (Cn p) E):=by rw[aE,InverseRational.cT];change(∏r∈Yo a,(X-C (be (Cn p) E r)))=(mapRingHom (be (Cn p) E)) (∏r∈Yo a,(X-C r));rw[map_prod];apply Bf rfl;intro r hr;simp
lemma gl (a:P9 p):aS (E:=E) a=(InverseRational.dP a).map (be (Cn p) E):=by rw[aS,InverseRational.dP];change(∑r∈Yo a,C (be (Cn p) E (a r))*∏s∈(Yo a).erase r,(X-C (be (Cn p) E s)))=(mapRingHom (be (Cn p) E)) (∑r∈Yo a,C (a r)*∏s∈(Yo a).erase r,(X-C s));simp only[coe_mapRingHom,Dy,Db,map_C,map_prod,DF,map_X]
end
lemma gh {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][CW E p][Cw (Cn p) E](t:W)(x:Cn p):iterateFrobenius E p t (be (Cn p) E x)=be (Cn p) E x:=by rw[FJ,<-kO,BD]
lemma hV {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][CW E p][Cw (Cn p) E](t:W)(f:(Cn p)[X]):expand E (p^t) (f.map (be (Cn p) E))=(f.map (be (Cn p) E))^(p^t):=by
 have a:expand (Cn p) (p^t) f=f^(p^t):=by induction t generalizing f with
  | zero=>simp
  | succ t ih=>
   rw[CZ,expand_mul,ih,ZMod.expand_card];simp only[<-CT,Ar]
 rw[<-map_expand,a,Polynomial.map_pow]
section
variable {K:Type*}[Cr K]{P Q:K[X]}{r:K}
lemma uJ (k:P≠0)(n:Q≠0)(g:P.rootMultiplicity r<Q.rootMultiplicity r):(P+Q).rootMultiplicity r=P.rootMultiplicity r:=by
 let a:=taylor r P;let b:=taylor r Q;have d:a≠0:=by intro h;apply k;apply taylor_injective r;simpa only[a,Ew] using h
 have l:b≠0:=by intro h;apply n;apply taylor_injective r;simpa only[b,Ew] using h
 have i:a.natTrailingDegree<b.natTrailingDegree:=by simpa only[a,b,taylor_apply,<-rootMultiplicity_eq_natTrailingDegree] using g
 have o:=coeff_natTrailingDegree_ne_zero.mpr d;have p:=coeff_eq_zero_of_lt_natTrailingDegree i;have f:(a+b).coeff a.natTrailingDegree≠0:=by simp_all
 have c:a+b≠0:=by intro h;simp_all
 have e:(a+b).natTrailingDegree=a.natTrailingDegree:=by
  apply le_antisymm
  ·exact natTrailingDegree_le_of_ne_zero f
  ·exact le_natTrailingDegree c (by intro j hj;rw[coeff_add,coeff_eq_zero_of_lt_natTrailingDegree hj,coeff_eq_zero_of_lt_natTrailingDegree (hj.trans i),Dt])
 rw[rootMultiplicity_eq_natTrailingDegree,rootMultiplicity_eq_natTrailingDegree,add_comp];assumption
lemma km (b:P≠0)(c:Q≠0)(a:Q.rootMultiplicity r<P.rootMultiplicity r):(P+Q).rootMultiplicity r=Q.rootMultiplicity r:=by rw[Ea];exact uJ c b a
end
lemma sG {E:Type*}[CF E](p m:W)(B:E[X]):af p (m+1) B=af p m B*expand E (p^m) B:=by simp[af,Finset.prod_range_succ]
lemma sH {E:Type*}[CF E](p m:W)(A B:E[X]):ai p (m+1) A B=ai p m A B*expand E (p^m) B+expand E (p^m) A*af p m B:=by
 rw[ai,Aa,ai,af];congr 1
 ·rw[Ah];apply yT rfl;intro t ht;have b:=zN.mp ht;rw[CN];apply Ct ((expand E (p^t) A)*·);rw[Ft,Finset.erase_insert_of_ne (by omega),AY]
  ·ring
  simp_all
 ·rw[Ft,Finset.erase_insert (s:=yW m) (a:=m) Finset.notMem_range_self]
lemma gZ {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][Cw (Cn p) E](a:P9 p){r:Cn p}(b:r∈Yo a):(aS (E:=E) a).eval (be (Cn p) E r)≠0:=by rw[gl,nE];intro h;apply InverseRational.mF a b;simp_all
section
variable {p:W}[Co p][Cp p.Prime]{E:Type*}[Cr E]
lemma uK [Cw (Cn p) E](a:P9 p){r:Cn p}(b:r∈Yo a):(aS (E:=E) a).rootMultiplicity (algebraMap (Cn p) E r)=0:=by apply rootMultiplicity_eq_zero;simpa only[IsRoot] using gZ (E:=E) a b
lemma kp [Cw (Cn p) E](c:P9 p){r:Cn p}(d:r∈Yo c):(aE (E:=E) c).rootMultiplicity (algebraMap (Cn p) E r)=1:=by
 rw[gk,<-eq_rootMultiplicity_map (algebraMap (Cn p) E).injective r,InverseRational.gC c d];have b:(∏s∈(Yo c).erase r,(X-C s:(Cn p)[X]))≠0:=by intro h;exact(InverseRational.dU c d) (by simpa using (Ct (eval r) h))
 rw[rootMultiplicity_mul (CO (X_sub_C_ne_zero r) b),rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero (by simpa only[IsRoot] using InverseRational.dU c d)]
lemma jO [CW E p][Cw (Cn p) E](a:P9 p){r:Cn p}(i:r∈Yo a)(m:W)(D:0< m):let A:=aS (E:=E) a;let B:=aE (E:=E) a
 af p m B≠0∧(af p m B).rootMultiplicity (algebraMap (Cn p) E r)=ae p m∧ai p m A B≠0∧(ai p m A B).rootMultiplicity (algebraMap (Cn p) E r)=ae p (m-1):=by
 dsimp only;let A:=aS (E:=E) a;let B:=aE (E:=E) a;have w:A≠0:=by intro h;have y:=Ct (eval (algebraMap (Cn p) E r)) h;exact(gZ (E:=E) a i) (by simpa[A] using y)
 have u:B≠0:=by intro h;have s:=kp (E:=E) a i;change B.rootMultiplicity (algebraMap (Cn p) E r)=1 at s;simp_all
 have d:A.rootMultiplicity (algebraMap (Cn p) E r)=0:=uK (E:=E) a i;have c:B.rootMultiplicity (algebraMap (Cn p) E r)=1:=kp (E:=E) a i;induction m using Nat.twoStepInduction with
 | zero=>omega
 | one=>simp[af,ai,ae,A,B,w,u,d,c]
 | more m ih0 ih1=>
  have l:0< m+1:=by omega
  obtain⟨hLD,hLDord,hLN,hLNord⟩:=ih1 l;have k:expand E (p^(m+1)) A≠0:=by change expand E (p^(m+1)) (aS (E:=E) a)≠0;rw[gl,hV];exact Dx _ (by simpa[A,gl] using w)
  have b:expand E (p^(m+1)) B≠0:=by change expand E (p^(m+1)) (aE (E:=E) a)≠0;rw[gk,hV];exact Dx _ (by simpa[B,gk] using u)
  have z:(expand E (p^(m+1)) A).rootMultiplicity (algebraMap (Cn p) E r)=0:=by rw[rootMultiplicity_expand_pow,<-FJ,gh,d,mul_zero]
  have t:(expand E (p^(m+1)) B).rootMultiplicity (algebraMap (Cn p) E r)=p^(m+1):=by rw[rootMultiplicity_expand_pow,<-FJ,gh,c,zzCU]
  let P:=ai p (m+1) A B*expand E (p^(m+1)) B;let Q:=expand E (p^(m+1)) A*af p (m+1) B;have j:P≠0:=CO hLN b;have n:Q≠0:=CO k hLD;have C:P.rootMultiplicity (algebraMap (Cn p) E r)=ae p m+p^(m+1):=by dsimp only[P];rw[rootMultiplicity_mul j,hLNord,t];simp only[show m+1-1=m by omega]
  have o:Q.rootMultiplicity (algebraMap (Cn p) E r)=ae p (m+1):=by dsimp only[Q];rw[rootMultiplicity_mul n,z,hLDord,Dt]
  have f:Q.rootMultiplicity (algebraMap (Cn p) E r) < P.rootMultiplicity (algebraMap (Cn p) E r):=by rw[o,C,cV];have x:1< p:=(Dk:p.Prime).one_lt;have v:p^m< p^(m+1):=AN x (by omega);omega
  have g:P+Q≠0:=by
   intro bH;have e:=km j n f;rw[bH,rootMultiplicity_zero,o] at e;have q:0< ae p (m+1):=by rw[cV];exact Nat.add_pos_right _ (zF (Dk:p.Prime).pos)
   omega
  change af p (m+2) B≠0∧_;rw[show m+2=(m+1)+1 by omega,sG,sH];refine⟨CO hLD b,?_,g,?_⟩
  ·rw[rootMultiplicity_mul (CO hLD b),hLDord,t,cV p (m+1),cV p m]
  ·change(P+Q).rootMultiplicity (algebraMap (Cn p) E r)=_;rw[km j n f,o];congr 2
end
end aJ
end
end Erdos387
namespace Y9
section
open Polynomial
namespace W5
private theorem lh {R:Type*}[CommSemiring R]{F G:R[X]}{r:W}(b:∀j,0< j->j<=r->G.coeff j=0):(F*G).coeff r=F.coeff r*G.coeff 0:=by
 rw[coeff_mul,Bx (r,0)]
 ·intro ij hij hne;have d:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij;have a:ij.2<=r:=by omega
  grind
 ·simp
section
variable {E:Type*}[CF E]
lemma kG {p n:W}[Cp (ze p)][CW E p](x:E)(g:E[X]):taylor x (expand E (p^n) g)=expand E (p^n) (taylor (x^(p^n)) g):=by simp only[nF,expand_eq_comp_X_pow,comp_assoc,X_pow_comp,add_comp,X_comp,C_comp];rw[add_pow_char_pow];rw[<-kO]
lemma lY {p n r:W}[Cp (ze p)][CW E p](a:0<p)(x:E)(g:E[X])(b:0<r)(c:r<p^n):(taylor x (expand E (p^n) g)).coeff r=0:=by rw[kG x g,coeff_expand (zF a),CA (Nat.not_dvd_of_pos_of_lt b c)]
lemma ma {p n:W}[Cp (ze p)][CW E p](a:0<p)(x:E)(g:E[X]):(taylor x (expand E (p^n) g)).coeff 0=g.eval (x^(p^n)):=by rw[kG x g,coeff_expand (zF a),Cz (dvd_zero (p^n))];simp
lemma my {p n r:W}[Cp (ze p)][CW E p](a:0<p)(x:E)(e g:E[X])(b:r<p^n):(eb r (e*expand E (p^n) g)).eval x=(eb r e).eval x*g.eval (x^(p^n)):=by rw[<-taylor_coeff,taylor_mul];calc (taylor x e*taylor x (expand E (p^n) g)).coeff r=(taylor x e).coeff r*(taylor x (expand E (p^n) g)).coeff 0:=by apply lh;intro j fz hjr;exact lY a x g fz (hjr.trans_lt b)
 _=(taylor x e).coeff r*g.eval (x^(p^n)):=by rw[ma a x g]
 _=(eb r e).eval x*g.eval (x^(p^n)):=by rw[taylor_coeff]
end
end W5
end
namespace W5
def S (p h:W):W:=p^(2*h+4)
def K (p h:W):W:=p^h
def R (p h:W):W:=p^(h+1)
def A (p h d:W):W:=d*(p-1)*p^(h+2)
def D (p h d:W):W:=S p h+A p h d+K p h
lemma lf (p h:W):S p h=K p h*p^(h+4):=by simp only[S,K,<-zzCC];congr 1;omega
lemma kM (p h:W):R p h*p^(h+4)=p*S p h:=by simp only[R,S];ring
lemma kL {p h:W}(a:1<p):R p h<p^(h+3):=by rw[R];exact AN a (by omega)
end W5
section
open Polynomial
namespace W5
abbrev aN (E:Type*)(p h:W):=Fin p->Fin (K p h+1)->Fin (S p h)->E
def aw {E:Type*}[Cr E]{p h:W}(a:aN E p h)(i:Fin p)(k:Fin (K p h+1)):E[X]:=((iO E (S p h)).symm (a i k)).1
lemma eI {E:Type*}[Cr E]{p h:W}(c:0<p)(a:aN E p h)(i:Fin p)(k:Fin (K p h+1)):nd0 (aw a i k)<S p h:=by
 let q:=(iO E (S p h)).symm (a i k);by_cases hq:(q.1:E[X])=0
 ·change q.1.natDegree<S p h;rw[hq,natDegree_zero];exact zF c
 have b:=q.2;rw[nD,nR hq,Nat.cast_lt] at b;exact b
end W5
end
end Y9
namespace Erdos387
section
open Y9.W5
namespace aJ
def an (p h s:W):W:=(p-1)*s*ae p (h+3)
def bW (p h s:W):W:=S p h+an p h s+K p h
lemma kf {p m:W}(a:0<p):(p-1)*ae p m+1=p^m:=by induction m with
 | zero=>simp[ae]
 | succ m ih=>
  rw[show m+1=m+1 by rfl,cV,Ao,CZ];calc _=((p-1)*ae p m+1)+(p-1)*p^m:=by ring
   _=p^m+(p-1)*p^m:=by rw[ih]
   p^m+(p-1)*p^m=(1+(p-1))*p^m:=by ring
   _=p*p^m:=by rw[BE a]
   _=p^m*p:=Ar _ _
lemma uq {p h s:W}(d:1<p)(n:s<p):an p h s+K p h<p^(h+4):=by
 have a:=d.trans_le' (zM _);have l:=kf (p:=p) (m:=h+3) a;have g:K p h<=p^(h+3):=by unfold K;exact Aq a (by omega)
 have f:an p h s<=(p-1)*(p^(h+3)-1):=by
  unfold an;have e:(p-1)*ae p (h+3)=p^(h+3)-1:=by omega
  calc (p-1)*s*ae p (h+3)=s*((p-1)*ae p (h+3)):=by ring
   _=s*(p^(h+3)-1):=by rw[e]
   _<=(p-1)*(p^(h+3)-1):=zD _ (by omega)
 have k:0<p^(h+3):=zF a;have i:=by calc (p-1)*(p^(h+3)-1)+p^(h+3)< (p-1)*p^(h+3)+p^(h+3):=Nat.add_lt_add_right (Gw (Nat.sub_lt k ER) (Nat.sub_pos_of_lt d)) _
   _=((p-1)+1)*p^(h+3):=by ring
   _=p*p^(h+3):=by rw[Nat.sub_add_cancel d.le]
 grind
lemma up {p h s:W}(c:1<p)(d:s<p):R p h*bW p h s< p*S p h*(K p h+1):=by
 have b:0<p:=by omega
 have f:S p h+(an p h s+K p h)< S p h+p^(h+4):=Nat.add_lt_add_left (uq c d) _;have e:0<R p h:=zF b;have a:=Gw f e;rw[<-mi] at a;change R p h*bW p h s< R p h*(S p h+p^(h+4)) at a;calc R p h*bW p h s< R p h*(S p h+p^(h+4)):=a
  _=R p h*(p^(h+4)*K p h+p^(h+4)):=by rw[lf];ring
  _=(R p h*p^(h+4))*(K p h+1):=by ring
  _=(p*S p h)*(K p h+1):=by rw[kM]
  _=p*S p h*(K p h+1):=rfl
end aJ
end
section
open Polynomial
open Y9.W5
namespace aJ
def cS {E:Type*}[CF E](p _h:W)(c pole:E)(r i k:W)(e b a:E[X]):E[X]:=((eb r e*(C c*a-b)^i)*a^(p-1-i))*(X-C pole)^k
lemma tr {E:Type*}[CF E]{p h s r i k:W}(o:0< p)(c pole:E){e b a:E[X]}(t:nd0 e< S p h)(g:nd0 b<= s*ae p (h+3))(f:nd0 a<= s*ae p (h+3))(q:i< p)(y:k<= K p h):nd0 (cS p h c pole r i k e b a) < bW p h s:=by
 let L:=s*ae p (h+3);have n:nd0 (C c*a-b)<=L:=by
  exact(natDegree_sub_le _ _).trans <| by
   apply max_le
   ·exact(natDegree_C_mul_le _ _).trans f
   ·exact g
 have v:=(natDegree_hasseDeriv_le e r).trans (Ev _ _);have m:=nt i n;have j:nd0 (a^(p-1-i))<=(p-1-i)*L:=nt _ f;have u:=by calc (nd0 ((X-C pole)^k:E[X]))<=k*nd0 (X-C pole:E[X]):=natDegree_pow_le
   _<=k*1:=zv k (natDegree_X_sub_C_le pole)
   _=k:=Nat.mul_one k
 have w:nd0 (cS p h c pole r i k e b a)<=nd0 e+i*L+(p-1-i)*L+k:=by
  unfold cS;calc
   (nd0 (((eb r e*(C c*a-b)^i)*a^(p-1-i))*(X-C pole)^k))<=(nd0 (eb r e)+nd0 ((C c*a-b)^i))+nd0 (a^(p-1-i))+nd0 ((X-C pole)^k):=by have A:nd0 (eb r e*(C c*a-b)^i)<=nd0 (eb r e)+nd0 ((C c*a-b)^i):=mZ;have x:nd0 ((eb r e*(C c*a-b)^i)*a^(p-1-i))<=nd0 (eb r e*(C c*a-b)^i)+nd0 (a^(p-1-i)):=mZ;have z:nd0 (((eb r e*(C c*a-b)^i)*a^(p-1-i))*(X-C pole)^k)<=nd0 ((eb r e*(C c*a-b)^i)*a^(p-1-i))+nd0 ((X-C pole)^k):=mZ;omega
   _<=nd0 e+i*L+(p-1-i)*L+k:=by omega
 have d:i<=p-1:=by omega
 have l:i*L+(p-1-i)*L=an p h s:=by unfold an L;rw[<-Nat.add_mul,BE d];ring
 unfold bW;rw[<-l];omega
abbrev eQ (E:Type*)(p h s:W):=Fin (R p h)->Fin (bW p h s)->E
section
variable {E:Type*}[Cr E]
def bu (p h:W)(c pole:E)(r:W)(d b:E[X])(a:aN E p h):E[X]:=∑i:Fin p,∑k:Fin (K p h+1),cS p h c pole r i k (aw a i k) d b
private theorem kY {p h:W}(a b:aN E p h)(i:Fin p)(k:Fin (K p h+1)):aw (a+b) i k=aw a i k+aw b i k:=by simp[aw]
private theorem kZ {p h:W}(z:E)(a:aN E p h)(i:Fin p)(k:Fin (K p h+1)):aw (z • a) i k=z • aw a i k:=by simp[aw]
private theorem lc (p h:W)(c pole:E)(r:W)(e d:E[X])(a b:aN E p h):bu p h c pole r e d (a+b)=bu p h c pole r e d a+bu p h c pole r e d b:=by simp only[bu,kY,cS,map_add,add_mul,AS]
private theorem ld (p h:W)(c pole:E)(r:W)(d b:E[X])(z:E)(a:aN E p h):bu p h c pole r d b (z • a)=z • bu p h c pole r d b a:=by simp only[bu,kZ,cS,LinearMap.map_smul_of_tower,smul_mul_assoc,Finset.smul_sum]
def eK (p h s:W)(c pole:E)(e d:E[X]):aN E p h→ₗ[E] eQ E p h s where
 toFun a r j:=(bu p h c pole r e d a).coeff j
 map_add' a b:=by funext r j;rw[lc,coeff_add];rfl
 map_smul' z a:=by funext r j;rw[ld,coeff_smul];rfl
private theorem la (p h:W):CJ E (aN E p h)=p*S p h*(K p h+1):=by simp[aN,Module.finrank_pi_fintype];ring
private theorem lb (p h s:W):CJ E (eQ E p h s)=R p h*bW p h s:=by simp[eQ,Module.finrank_pi_fintype]
lemma mI {p h s:W}(i:1<p)(j:s<p)(c pole:E)(g f:E[X]):∃a:aN E p h,a≠0∧eK p h s c pole g f a=0:=by
 let T:=eK p h s c pole g f;have b:LinearMap.ker T≠⊥:=by intro hbot;have d:=LinearMap.ker_eq_bot.mp hbot;have e:=T.finrank_le_finrank_of_injective d;rw[la p h,lb p h s] at e;exact(not_le_of_gt (up i j)) e
 obtain⟨a,ha,hane⟩:=(LinearMap.ker T).ne_bot_iff.mp b;exact⟨a,hane,ha⟩
lemma us {p h s:W}(e:0< p)(c pole:E){d b:E[X]}(g:nd0 d<= s*ae p (h+3))(l:nd0 b<= s*ae p (h+3)){a:aN E p h}(m:eK p h s c pole d b a=0){r:W}(n:r< R p h):bu p h c pole r d b a=0:=by
 have q:nd0 (bu p h c pole r d b a)< bW p h s:=by refine(jB _ _ ?_).trans_lt (Nat.pred_lt ((FK (FK (zF e) _) _)).ne');intro i hi;apply jB;intro k hk;exact Nat.le_pred_of_lt <| tr e c pole (eI e a i k) g l i.isLt (by omega)
 ext j;by_cases hj:j< bW p h s
 ·have f:=congrFun (congrFun m ⟨r,n⟩) ⟨j,hj⟩;assumption
 ·rw[coeff_eq_zero_of_natDegree_lt (q.trans_le (Nat.le_of_not_gt hj)),coeff_zero]
end
end aJ
end
section
open Polynomial
open Y9.W5
namespace aJ
section
variable {E:Type*}
def bt [Cr E](p h:W)(pole:E)(i k:W)(e b a:E[X]):E[X]:=e*expand E (p^(h+3)) (b^i*a^(p-1-i)*expand E (p^(h+3)) ((X-C pole)^k))
def bn [Cr E](p h:W)(pole:E)(c b:E[X])(a:aN E p h):E[X]:=∑i:Fin p,∑k:Fin (K p h+1),bt p h pole i k (aw a i k) c b
lemma mA [Cr E]{p h r i k:W}[Cp (ze p)][CW E p](d:1<p)(x pole:E)(e c b:E[X])(g:r<p^(h+3))(f:x^(p^(2*(h+3)))=x):(eb r (bt p h pole i k e c b)).eval x=(eb r e).eval x*(c.eval (x^(p^(h+3)))^i*b.eval (x^(p^(h+3)))^(p-1-i)*(x-pole)^k):=by
 unfold bt;rw[Y9.W5.my d.pos x e _ g];simp only[bD,jF,jA,jp,jy,ir];have a:(x^(p^(h+3)))^(p^(h+3))=x:=by rw[<-CT,<-zzCC];simpa only[show (h+3)+(h+3)=2*(h+3) by omega] using f
 rw[a]
lemma mB [CF E](p m:W)(A B:E[X])(x:E):(cF p m A B).eval x=(ai p m A B).eval (x^(p^m)):=eW p m A B x
lemma mC [Cr E](p m:W)(A B:E[X])(x c:E)(a:(af p m B).eval x≠0)(d:(bB p m B).eval x≠0)(b:(cB p m A B).eval x*((cA p m B).eval x)⁻¹=c):(cF p m A B).eval x*(af p m B).eval x=(c*(af p m B).eval x - (ai p m A B).eval x)*(bB p m B).eval x:=by rw[gX,gW,<-mB,<-dr] at b;field_simp[a,d] at b;calc _=((ai p m A B).eval x*(bB p m B).eval x+(cF p m A B).eval x*(af p m B).eval x) - (ai p m A B).eval x*(bB p m B).eval x:=by ring
 _=((bB p m B).eval x*(af p m B).eval x*c) - (ai p m A B).eval x*(bB p m B).eval x:=by rw[b]
 _=(c*(af p m B).eval x - (ai p m A B).eval x)*(bB p m B).eval x:=by ring
lemma qu [Cr E]{p i:W}(l:i<p)(d e c b w a:E)(f:e*b=w*c):(d*(e^i*c^(p-1-i)*a))*b^(p-1)=c^(p-1)*(d*(w^i*b^(p-1-i)*a)):=by
 have k:i<=p-1:=by omega
 let A:=(p-1-i);have m:p-1=i+A:=by omega
 have h:e^i*b^i=w^i*c^i:=by rw[<-De,f,De]
 have j:b^(p-1)=b^i*b^A:=by grind
 have g:c^(p-1)=c^i*c^A:=by grind
 rw[j,g];calc (d*(e^i*c^A*a))*(b^i*b^A)=d*(e^i*b^i)*c^A*b^A*a:=by ring
  _=d*(w^i*c^i)*c^A*b^A*a:=by rw[h]
  _=(c^i*c^A)*(d*(w^i*b^A*a)):=by ring
lemma mz [Cr E]{p h r:W}[Cp (ze p)][CW E p](j:1<p)(x c pole:E)(d b g f:E[X])(a:aN E p h)(o:r<p^(h+3))(l:x^(p^(2*(h+3)))=x)(n:g.eval x=d.eval (x^(p^(h+3))))(m:f.eval x=b.eval (x^(p^(h+3))))(e:g.eval x*b.eval x=(c*b.eval x-d.eval x)*f.eval x):(eb r (bn p h pole d b a)).eval x*(b.eval x)^(p-1)=(f.eval x)^(p-1)*(bu p h c pole r d b a).eval x:=by change(evalRingHom x) (eb r (bn p h pole d b a))*b.eval x^(p-1)=_;simp only[bn,bu,Dy,nn,Ah,zf];apply yT rfl;intro i hiMem;apply yT rfl;intro k hkMem;change(eb r (bt p h pole (i:W) (k:W) (aw a i k) d b)).eval x*b.eval x^(p-1)=_;rw[mA j x pole (aw a i k) d b o l,cS,bD,bD,bD,jF,jp,bD,ir,jF,jF,jp,jy,ir,<-n,<-m];simpa only[CN] using (qu i.isLt (eval x (eb r (aw a i k))) (g.eval x) (f.eval x) (b.eval x) (c*b.eval x-d.eval x) ((x-pole)^(k:W)) e)
lemma nI [Cr E]{p h s:W}[Cp (ze p)][CW E p](i:1< p)(c pole:E){d b k j:E[X]}(u:nd0 d<= s*ae p (h+3))(w:nd0 b<= s*ae p (h+3)){a:aN E p h}(q:eK p h s c pole d b a=0){x:E}(o:x^(p^(2*(h+3)))=x)(g:b.eval x≠0)(v:k.eval x=d.eval (x^(p^(h+3))))(t:j.eval x=b.eval (x^(p^(h+3))))(e:k.eval x*b.eval x=(c*b.eval x-d.eval x)*j.eval x){r:W}(m:r< R p h):(eb r (bn p h pole d b a)).eval x=0:=by have l:=mz i x c pole d b k j a (m.trans (kL i)) o v t e;rw[(us i.pos c pole u w q m),eval_zero,mul_zero] at l;exact(mul_eq_zero.mp l).resolve_right (Dx _ g)
end
end aJ
end
section
open Polynomial
open Y9.W5
namespace aJ
def cw (p h s:W):W:=S p h+p^(h+3)*(an p h s+p^(h+3)*K p h)
def ci (p h s:W):W:=p^(2*(h+3)-1)+p^(h+3)+p^2*an p h s
lemma um (p h s:W):cw p h s=R p h*ci p h s:=by
 unfold cw ci;unfold S K R;simp only[Ao];have c:p^(2*h+4)=p^(h+1)*p^(h+3):=by ring
 grind
lemma tq {E:Type*}[Cr E]{p h s i k:W}(t:0< p){e b a:E[X]}(w:nd0 e< S p h)(m:nd0 b<= s*ae p (h+3))(o:nd0 a<= s*ae p (h+3))(v:i< p)(j:k<= K p h)(pole:E):nd0 (bt p h pole i k e b a) < cw p h s:=by
 let L:=s*ae p (h+3);have g:i<=p-1:=by omega
 have d:nd0 (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C pole)^k)) <= an p h s+p^(h+3)*k:=by
  have l:nd0 (b^i)<= i*L:=nt i m;have r:nd0 (a^(p-1-i))<=(p-1-i)*L:=nt _ o;have n:nd0 ((X-C pole)^k:E[X])<=k:=by simp_all
  have u:nd0 (expand E (p^(h+3)) ((X - C pole)^k)) <= p^(h+3)*k:=by
   rw[kP];calc (nd0 ((X-C pole)^k:E[X]))*p^(h+3)<=k*p^(h+3):=zD _ n
    _=p^(h+3)*k:=Ar _ _
  have c:i*L+(p-1-i)*L=an p h s:=by unfold an L;rw[<-Nat.add_mul,BE g];ring
  calc (nd0 (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C pole)^k))) <= (nd0 (b^i))+nd0 (a^(p - 1 - i))+nd0 (expand E (p^(h+3)) ((X - C pole)^k)):=((natDegree_mul_le.trans (BF mZ _)))
   _<= i*L+(p - 1 - i)*L+p^(h+3)*k:=by omega
   _=an p h s+p^(h+3)*k:=by rw[c]
 unfold bt cw;have q:nd0 (expand E (p^(h+3)) (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C pole)^k))) <= p^(h+3)*(an p h s+p^(h+3)*k):=by
  rw[kP];calc (nd0 (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C pole)^k)))*p^(h+3) <= (an p h s+p^(h+3)*k)*p^(h+3):=zD _ d
   _=p^(h+3)*(an p h s+p^(h+3)*k):=Ar _ _
 have f:p^(h+3)*k<=p^(h+3)*K p h:=zv _ j;calc (nd0 (e*expand E (p^(h+3)) (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C pole)^k)))) <= (nd0 e)+nd0 (expand E (p^(h+3)) (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C pole)^k))):=mZ
  _<=nd0 e+p^(h+3)*(an p h s+p^(h+3)*k):=BG q _
  _< S p h+p^(h+3)*(an p h s+p^(h+3)*K p h):=by have:=zv (p^(h+3)) (BG f (an p h s));omega
lemma tp {E:Type*}[Cr E]{p h s:W}(b:0< p){d c:E[X]}(e:nd0 d<= s*ae p (h+3))(f:nd0 c<= s*ae p (h+3))(pole:E)(a:aN E p h):nd0 (bn p h pole d c a) < cw p h s:=by
 have g:0< cw p h s:=by unfold cw S;exact FK (zF b) _
 refine(jB _ _ ?_).trans_lt (Nat.pred_lt g.ne');intro i hiMem;apply jB;intro k hkMem;exact Nat.le_pred_of_lt <| tq b (eI b a i k) e f i.isLt (by omega) pole
end aJ
end
section
open Polynomial
open Y9.W5
namespace aJ
lemma kq {E:Type*}[Cr E]{P:E[X]}(a:P≠0)(r:E)(n:W):(P^n).rootMultiplicity r=n*P.rootMultiplicity r:=by induction n with
 | zero=>simp
 | succ n ih=>rw[CZ,rootMultiplicity_mul (CO (Dx _ a) a),ih];ring
lemma uL {E:Type*}[Cr E]{p h i k:W}[Cp p.Prime][CW E p](c:0<p)(pole:E)(e b a:E[X])(n:e≠0)(g:b≠0)(j:a≠0)(d:pole^(p^(h+3))=pole):(bt p h pole i k e b a).rootMultiplicity pole=e.rootMultiplicity pole+p^(h+3)*(i*b.rootMultiplicity pole+(p-1-i)*a.rootMultiplicity pole+p^(h+3)*k):=by rw[bt];have o:((X-C pole)^k:E[X])≠0:=Dx _ (X_sub_C_ne_zero pole);have m:expand E (p^(h+3)) ((X-C pole)^k)≠0:=(expand_ne_zero (zF c)).mpr o;have f:b^i*a^(p-1-i)≠0:=CO (Dx _ g) (Dx _ j);have l:=CO f m;have q:expand E (p^(h+3)) (b^i*a^(p-1-i)*expand E (p^(h+3)) ((X-C pole)^k))≠0:=(expand_ne_zero (zF c)).mpr l;rw[rootMultiplicity_mul (CO n q),rootMultiplicity_expand_pow,d,rootMultiplicity_mul l,rootMultiplicity_mul f,kq g,kq j,rootMultiplicity_expand_pow,d,rootMultiplicity_X_sub_C_pow]
def dj (p h a i k:W):W:=p^(h+3)*((p-1)*ae p (h+2))+a+p^(2*(h+3)-1)*((p-1-i)+p*k)
lemma uN {p h i k:W}[Co p][Cp p.Prime]{E:Type*}[Cr E][CW E p][Cw (Cn p) E](a:P9 p){r:Cn p}(m:r∈Yo a)(w:i<p)(e:E[X])(q:e≠0):let pole:=algebraMap (Cn p) E r;let c:=ai p (h+3) (aS (E:=E) a) (aE (E:=E) a);let b:=af p (h+3) (aE (E:=E) a)
 (bt p h pole i k e c b).rootMultiplicity pole=dj p h (e.rootMultiplicity pole) i k:=by
 dsimp only;let pole:=algebraMap (Cn p) E r;let A:=aS (E:=E) a;let B:=aE (E:=E) a;let c:=ai p (h+3) A B;let b:=af p (h+3) B;have n:0<h+3:=by omega
 obtain⟨hD,hDord,hN,hNord⟩:=jO (E:=E) a m (h+3) n;change b≠0 at hD;change b.rootMultiplicity pole=ae p (h+3) at hDord;change c≠0 at hN;change c.rootMultiplicity pole=ae p (h+2) at hNord;have g:pole^(p^(h+3))=pole:=by change iterateFrobenius E p (h+3) pole=pole;exact gh (h+3) r
 have d:=uL (p:=p) (h:=h) (i:=i) (k:=k) (Dk:p.Prime).pos pole e c b q hN hD g;rw[d,hNord,hDord];unfold dj;rw[cV p (h+2)];have u:p^(h+3)*p^(h+2)=p^(2*(h+3)-1):=by rw[<-zzCC];congr 1;omega
 have l:p^(h+3)*((p-1-i)*p^(h+2))=p^(2*(h+3)-1)*(p-1-i):=by grind
 have v:p^(h+3)*p^(h+3)=p^(2*(h+3)-1)*p:=by grind
 have o:p^(h+3)*(p^(h+3)*k)=p^(2*(h+3)-1)*(p*k):=by grind
 have f:i<=p-1:=by omega
 have t:=BE f;have j:i*ae p (h+2)+(p-1-i)*(ae p (h+2)+p^(h+2))=(p-1)*ae p (h+2)+(p-1-i)*p^(h+2):=by grind
 have s:e.rootMultiplicity pole+p^(h+3)*(i*ae p (h+2)+(p-1-i)*(ae p (h+2)+p^(h+2))+p^(h+3)*k)=p^(h+3)*((p-1)*ae p (h+2))+e.rootMultiplicity pole+p^(2*(h+3)-1)*((p-1-i)+p*k):=by rw[j,Ao,Ao,l,o];ring
 exact s
section
variable {E:Type*}[Cr E]
lemma mJ {p h:W}{a:aN E p h}(b:a≠0):∃i:Fin p,∃k:Fin (K p h+1),aw a i k≠0:=by
 by_contra hall
 push Not at hall;apply b
 funext i k;change a i k=0;apply(iO E (S p h)).symm.injective;rw[Ew];apply Eb;exact hall i k
lemma ko {P:E[X]}(_hP:P≠0)(r:E):P.rootMultiplicity r<=P.natDegree:=by rw[rootMultiplicity_eq_natTrailingDegree];calc _<=(taylor r P).natDegree:=natTrailingDegree_le_natDegree _
 _=P.natDegree:=natDegree_taylor P r
lemma ub {I:Type*}(r:E)(u:Iz I)(F:I->E[X])(k:u.Nonempty)(h:∀z∈u,F z≠0)(d:Ef (fun z=>(F z).rootMultiplicity r) (u:Set I)):∑z∈u,F z≠0:=by
 obtain⟨z,hz,hmin⟩:=u.exists_min_image (fun w=>(F w).rootMultiplicity r) k;let n:=(F z).rootMultiplicity r;have e:(X-C r)^(n+1)∣∑w∈u.erase z,F w:=by
  apply FL;intro w hw;have a:=FI hw;have j:=hmin w a;have i:(F w).rootMultiplicity r≠n:=by intro heq;exact(Bw hw) (d a hz (by simpa only[n] using heq))
  apply(le_rootMultiplicity_iff (h w a)).mp;omega
 intro hsum;have g:=FM u F hz;rw[hsum] at g;have c:(X-C r)^(n+1)∣F z:=by rw[(eq_neg_of_add_eq_zero_right g)];exact dvd_neg.mpr e
 exact(pow_rootMultiplicity_not_dvd (h z hz) r) (by simpa only[n] using c)
end
lemma ur {p h g e c b d f:W}(o:1<p)(k:g<S p h)(l:e<S p h)(u:c<p)(y:b<p)(i:dj p h g c d=dj p h e b f):g=e∧c=b∧d=f:=by
 let a:=p^(2*(h+3)-1);have z:0<a:=zF (by omega);have m:S p h<a:=by unfold S a;exact AN o (by omega)
 have r:=k.trans m;have B:=l.trans m;have s:g+a*((p-1-c)+p*d)=e+a*((p-1-b)+p*f):=by unfold dj at i;grind
 have w:=Ct (fun n=>n % a) s;have t:=by simpa[Nat.add_mod,Nat.mul_mod,zO r,zO B] using w
 have j:a*((p-1-c)+p*d)=a*((p-1-b)+p*f):=by omega
 have A:=Nat.mul_left_cancel z j;have D:p-1-c<p:=by omega
 have E:p-1-b<p:=by omega
 have x:=Ct (fun n=>n % p) A;have C:=by simpa[Nat.add_mod,Nat.mul_mod,zO D,zO E] using x
 have q:c=b:=by omega
 have v:p*d=p*f:=by omega
 exact⟨t,q,Nat.mul_left_cancel (by omega) v⟩
lemma uo {E:Type*}[Cr E]{p h i k:W}(a:0<p)(pole:E){e c b:E[X]}(d:e≠0)(f:c≠0)(g:b≠0):bt p h pole i k e c b≠0:=by
 unfold bt;apply CO d;apply(nu (zF a)).mpr;apply CO
 ·exact CO (Dx _ f) (Dx _ g)
 ·apply(nu (zF a)).mpr;exact Dx _ (X_sub_C_ne_zero pole)
lemma un {p h:W}[Co p][Cp p.Prime]{E:Type*}[Cr E][CW E p][Cw (Cn p) E](c:P9 p){r:Cn p}(o:r∈Yo c){a:aN E p h}(C:a≠0):let pole:=algebraMap (Cn p) E r;let j:=ai p (h+3) (aS (E:=E) c) (aE (E:=E) c);let d:=af p (h+3) (aE (E:=E) c)
 bn p h pole j d a≠0:=by
 dsimp only;let pole:=algebraMap (Cn p) E r;let B:=aE (E:=E) c;let j:=ai p (h+3) (aS (E:=E) c) B;let d:=af p (h+3) B;let I:=Fin p×Fin (K p h+1);let b:I->E[X]:=fun z=>bt p h pole z.1 z.2 (aw a z.1 z.2) j d;let u:Iz I:=yQ.filter fun z=>aw a z.1 z.2≠0
 obtain⟨hD,hDord,hN,hNord⟩:=jO (E:=E) c o (h+3) (by omega);change d≠0 at hD;change j≠0 at hN;obtain⟨i,k,hik⟩:=mJ C;have y:u.Nonempty:=by refine Finset.filter_nonempty_iff.mpr ?_;exact⟨(i,k),zC _,hik⟩
 have x:∀z∈u,b z≠0:=by intro z hz;exact uo (Dk:p.Prime).pos pole ((yS.mp hz).2) hN hD
 have n:∀z∈u,(b z).rootMultiplicity pole=dj p h ((aw a z.1 z.2).rootMultiplicity pole) z.1 z.2:=by intro z hz;exact uN (E:=E) c o z.1.isLt _ ((yS.mp hz).2)
 have f:Ef (fun z:I=>(b z).rootMultiplicity pole) (u:Set I):=by intro z hz w hw hzw;have m:=(yS.mp hz).2;have l:=(yS.mp hw).2;change(b z).rootMultiplicity pole=(b w).rootMultiplicity pole at hzw;rw[n z hz,n w hw] at hzw;obtain⟨heq,hiq,hkq⟩:=ur (Dk:p.Prime).one_lt ((ko m pole).trans_lt (eI (Dk:p.Prime).pos a z.1 z.2)) ((ko l pole).trans_lt (eI (Dk:p.Prime).pos a w.1 w.2)) z.1.isLt w.1.isLt hzw;exact Ee (Fin.ext hiq) (Fin.ext hkq)
 have g:(∑z∈u,b z)=bn p h pole j d a:=by
  rw[bn];change(∑z∈u,b z)=∑i:Fin p,∑k:Fin (K p h+1),b (i,k);rw[<-Fintype.sum_prod_type];apply Finset.sum_subset (Finset.filter_subset _ _);intro z hzuniv hznot;have q:aw a z.1 z.2=0:=by by_contra e;exact hznot (yS.mpr ⟨hzuniv,e⟩)
  simp[b,q,bt]
 rw[<-g];exact ub pole u b y x f
end aJ
end
end Erdos387
namespace Y9
open Polynomial
namespace W5
lemma sx {K:Type*}[CF K][IsDomain K]{F:K[X]}{x:K}{r:W}(b:F≠0)(a:(k:W)->k<r->(hasseDeriv k F).eval x=0):r<=F.rootMultiplicity x:=by
 rw[Polynomial.rootMultiplicity_eq_natTrailingDegree];apply Polynomial.le_natTrailingDegree
 ·exact(Polynomial.taylor_eq_zero x F).not.mpr b
 ·intro k hk;change(Polynomial.taylor x F).coeff k=0;rw[Polynomial.taylor_coeff];exact a k hk
lemma tg {K:Type*}[CF K][IsDomain K]{F:K[X]}{points:Iz K}{r:W}(c:F≠0)(d:(x:K)->x∈points->(k:W)->k<r->(hasseDeriv k F).eval x=0):r*points.card<=F.natDegree:=by
 by_cases hr:r=0
 ·simp[hr]
 have a:(x:K)->x∈points->r<=F.rootMultiplicity x:=by intro x hx;exact sx c (d x hx)
 have b:points<=F.roots.toFinset:=by intro x hx;rw[j2,<-Multiset.count_pos];rw[Polynomial.count_roots];exact(AC hr).trans_le (a x hx)
 calc _=∑x∈points,r:=by simp[Ar]
  _<=∑x∈points,F.rootMultiplicity x:=zc a
  _=∑x∈points,F.roots.count x:=by simp_all
  _<=∑x∈F.roots.toFinset,F.roots.count x:=Finset.sum_le_sum_of_subset b
  _=F.roots.card:=Multiset.toFinset_sum_count_eq F.roots
  _<=F.natDegree:=Polynomial.card_roots' F
end W5
end Y9
namespace Erdos387
open Polynomial
open Y9.W5
namespace aJ
def cQ {p:W}[Co p][Cp (ze p)]{E:Type*}[Cr E][Cv E][Cw (Cn p) E][Dd (Cn p) E](a:P9 p)(c:Cn p):Iz E:=by exact yQ.filter fun x:E=>¬ ad.bO a x∧CV (Cn p) E (ad.aj a x)=c
lemma lA {E:Type*}[Cr E]{p h s:W}(d:0< p){c b:E[X]}(g:nd0 c<= s*ae p (h+3))(i:nd0 b<= s*ae p (h+3))(pole:E)(a:aN E p h)(k:bn p h pole c b a≠0)(points:Iz E)(e:∀x∈points,∀r< R p h,(eb r (bn p h pole c b a)).eval x=0):points.card<=ci p h s:=by
 have f:=by calc _<=nd0 (bn p h pole c b a):=(tg (points:=points) (r:=R p h) k e)
  _< cw p h s:=(tp d g i pole a)
  _=R p h*ci p h s:=um p h s
 exact(FN (zF d)).mp f |>.le
lemma lC {p:W}[Co p][Cp (ze p)](j:1<p)(b:P9 p)(i:(Yo b).Nonempty)(C:(Yo b).card<p)(h:W)(c:Cn p):let E:=CL (Cn p) p (2*(h+3))
 letI:Cv E:=zE E
 (cQ (E:=E) b c).card<=ci p h (Yo b).card:=by
 let E:=CL (Cn p) p (2*(h+3));let:CW E p:=(Algebra.charP_iff (Cn p) E p).mp (ZMod.charP p);let:Cv E:=zE E;let A:E[X]:=aS b;let B:E[X]:=aE b;let g:=ai p (h+3) A B;let e:=af p (h+3) B;let K:=cF p (h+3) A B;let m:=bB p (h+3) B;let points:Iz E:=cQ b c;obtain⟨poleBase,hpoleBase⟩:=i;let pole:E:=be (Cn p) E poleBase;have v:nd0 A<=(Yo b).card:=(tn (E:=E) b).trans (Ev _ _);have s:nd0 B<=(Yo b).card:=(tm (E:=E) b).le;have k:nd0 g<=(Yo b).card*ae p (h+3):=(tl v s);have n:nd0 e<=(Yo b).card*ae p (h+3):=(tk s);obtain⟨a,hane,hakernel⟩:=mI j C (be (Cn p) E c) pole g e;have H:bn p h pole g e a≠0:=(un (E:=E) b hpoleBase hane)
 have w:CJ (Cn p) E=2*(h+3):=by simpa[E] using Gv (Cn p) p (2*(h+3))
 have u:yU E=p^(2*(h+3)):=by rw[Fintype.card_eq_nat_card];change Nat.card (CL (Cn p) p (2*(h+3)))=_;rw[Gx,Nat.card_zmod]
 have D:∀x∈points,∀r<R p h,(eb r (bn p h pole g e a)).eval x=0:=by
  intro x hx r hr;have q:¬ ad.bO b x∧CV (Cn p) E (ad.aj b x)=c:=by simpa only[points,cQ,yS,zC,Eg] using hx
  have l:∀y∈Yo b,x≠be (Cn p) E y:=by intro y hy hxy;exact q.1 ⟨y,hy,hxy⟩
  have z:x^(p^(2*(h+3)))=x:=by rw[<-u];exact FiniteField.pow_card x
  have F:(cB p (h+3) A B).eval x*((cA p (h+3) B).eval x)⁻¹=be (Cn p) E c:=by rw[mw w b x l,q.2]
  have o (t:W):∀y∈Yo b,x^(p^t)≠be (Cn p) E y:=ib b l t;have d:e.eval x≠0:=by change(af p (h+3) B).eval x≠0;rw[ds];apply AB.mpr;intro t ht;exact eX b (o t)
  have G:m.eval x≠0:=by change(bB p (h+3) B).eval x≠0;rw[dr,ds];apply AB.mpr;intro t ht;rw[<-CT,<-zzCC];exact eX b (o (h+3+t))
  have f:K.eval x*e.eval x=(be (Cn p) E c*e.eval x-g.eval x)*m.eval x:=(mC p (h+3) A B x (be (Cn p) E c) d G F);apply nI j (be (Cn p) E c) pole k n hakernel z d
  ·exact eW p (h+3) A B x
  ·exact dr p (h+3) B x
  ·exact f
  ·exact hr
 change points.card<=ci p h (Yo b).card;exact lA (Dk:ze p).pos k n pole a H points D
end aJ
end Erdos387
namespace Y9
lemma ty {X Y:Type*}[Cv X][Cv Y][Dc Y](g:X->Y)(a:Y->Cy)(A E:W)(d:∀y:Y,(yQ.filter fun x:X=>g x=y).card<=A+E)(i:yU X=yU Y*A)(l:∑y:Y,a y=0)(j:∀y:Y,‖a y‖<=1):‖∑x:X,a (g x)‖<=(yU Y*E:W):=by
 let N:=fun y=>(yQ.filter fun x:X=>g x=y).card;have b (y:Y):N y<=A+E:=d y;have e:=by simpa only[Finset.card_univ,N] using (FO (s:=(yQ:Iz X)) (t:=(yQ:Iz Y)) (f:=g) (by intro x hx;simp)).symm
 have h:∑y:Y,(A+E-N y)=yU Y*E:=by
  rw[Finset.sum_tsub_distrib]
  ·have m:(∑_y:Y,(A+E))=yU Y*(A+E):=by simp
   rw[m,e,i];calc _=yU Y*(A+E-A):=(Nat.mul_sub_left_distrib _ _ _).symm
    _=yU Y*E:=by simp
  ·intro y hy;exact b y
 have k:(∑x:X,a (g x))=∑y:Y,(N y:Cy)*a y:=by rw[<-Finset.sum_fiberwise' (yQ:Iz X) g a];apply yT rfl;intro y hy;simp only[An,CG,N]
 have c:(∑y:Y,(N y:Cy)*a y)= -∑y:Y,((A+E-N y:W):Cy)*a y:=by calc
   (∑y:Y,(N y:Cy)*a y)=∑y:Y,(((A+E:W):Cy)*a y - ((A+E-N y:W):Cy)*a y):=by apply yT rfl;intro y hy;rw[Ep (b y)];ring
   _=((A+E:W):Cy)*(∑y:Y,a y) -∑y:Y,((A+E-N y:W):Cy)*a y:=by rw[Bt,zf]
   _= -∑y:Y,((A+E-N y:W):Cy)*a y:=by rw[l];simp
 rw[k,c,no];calc _<=∑y:Y,‖((A+E-N y:W):Cy)*a y‖:=CK _ _
  _<=∑y:Y,((A+E-N y:W):O):=by apply zc;intro y hy;rw[CB,EB];simpa using Cs (j y) (zP (A+E-N y))
  _=(yU Y*E:W):=mod_cast h
end Y9
namespace Erdos387
namespace aJ
lemma jK {p:W}[Co p]{E:Type*}[Cr E][Dc E][Cw (Cn p) E](a:P9 p)(x:E):ad.bO a x↔x∈(Yo a).image (be (Cn p) E):=by
 constructor
 ·rintro⟨r,hr,rfl⟩;exact Af.mpr ⟨r,hr,rfl⟩
 ·intro hx;obtain⟨r,hr,rfl⟩:=Af.mp hx;exact⟨r,hr,rfl⟩
section
variable {p:W}[Co p][Cp (ze p)]
lemma tx (o:1<p)(e:P9 p)(j:(Yo e).Nonempty)(D:(Yo e).card<p)(h:W):let E:=CL (Cn p) p (2*(h+3))
 letI:Cv E:=zE E
 ‖∑x:E,ad.aH e x‖<=((p*(p^(h+3)+p^2*an p h (Yo e).card+(Yo e).card)+(Yo e).card:W):O):=by
 let E:=CL (Cn p) p (2*(h+3));let:CW E p:=(Algebra.charP_iff (Cn p) E p).mp (ZMod.charP p);let:Cv E:=zE E;let f:E->Cn p:=fun x=>CV (Cn p) E (ad.aj e x);let b:Iz E:=(Yo e).image (be (Cn p) E);let g:W:=p^(2*(h+3)-1);let d:W:=p^(h+3)+p^2*an p h (Yo e).card+(Yo e).card;have n:b.card=(Yo e).card:=(zzFP _ (be (Cn p) E).injective)
 have G (c:Cn p):(yQ.filter fun x:E=>f x=c).card<=g+d:=by
  let k:Iz E:=yQ.filter fun x:E=>f x=c;have q:k⊆cQ e c∪b:=by
   intro x hx;have i:f x=c:=(yS.mp hx).2;by_cases Ci:ad.bO e x
   ·exact Finset.mem_union_right _<| (jK e x).mp Ci
   ·apply Finset.mem_union_left;simp only[cQ,yS,zC,Eg];exact⟨Ci,i⟩
  have A:=lC o e j D h c;change k.card<=g+d;calc _<=(cQ e c∪b).card:=zA q
   _<=(cQ e c).card+b.card:=FQ _ _
   _<=ci p h (Yo e).card+b.card:=BF A _
   _=g+d:=by rw[n];unfold ci g d;omega
 have F:yU E=p^(2*(h+3)):=by rw[Fintype.card_eq_nat_card];change Nat.card (CL (Cn p) p (2*(h+3)))=_;rw[Gx,Nat.card_zmod]
 have s:yU E=yU (Cn p)*g:=by
  rw[F,ZMod.card];unfold g;calc _=p^((2*(h+3)-1)+1):=by congr 1
   _=p^(2*(h+3)-1)*p:=by rw[zzCC,Dh]
   _=p*p^(2*(h+3)-1):=Ar _ _
 have u:(yP:AddChar (Cn p) Ic)≠1:=by intro gc;have r:=Fy p;have l:=r (a:=1) Dw;simp_all
 have z:=AddChar.sum_eq_zero_of_ne_one u;have y (c:Cn p):‖yP c‖<=1:=by rw[Y9.go]
 have v:‖∑x:E,yP (f x)‖<=(p*d:W):=by have t:=Y9.ty f (fun c=>yP c) g d G s z y;simpa only[ZMod.card] using t
 have m (x:E):ad.bO e x↔x∈b:=(jK e x);have w:(∑x:E,ad.aH e x)=(∑x:E,yP (f x)) -∑x∈b,yP (f x):=by calc
   (∑x:E,ad.aH e x)=∑x:E,(yP (f x) - if x∈b then yP (f x) else 0):=by
    apply yT rfl;intro x hx;by_cases Ci:ad.bO e x
    ·simp[ad.aH,Ci,(m x).mp Ci]
    ·have B:x∉b:=fun sc=>Ci ((m x).mpr sc);simp[ad.aH,Ci,B,f]
   _=(∑x:E,yP (f x)) -∑x:E,if x∈b then yP (f x) else 0:=by rw[Bt]
   _=(∑x:E,yP (f x)) -∑x∈b,yP (f x):=by congr 1;simp
 have C:‖∑x∈b,yP (f x)‖<=((Yo e).card:W):=by calc _<=∑x∈b,‖yP (f x)‖:=CK _ _
   _=∑_x∈b,(1:O):=by simp_all
   _=b.card:=by simp
   _=(Yo e).card:=by rw[n]
 dsimp only;rw[w];calc _<= ‖∑x:E,yP (f x)‖+ ‖∑x∈b,yP (f x)‖:=EC _ _
  _<=(p*d:W)+(Yo e).card:=CP v C
  _=((p*(p^(h+3)+p^2*an p h (Yo e).card+(Yo e).card)+(Yo e).card:W):O):=by simp[d]
lemma nH (j:1< p)(b:P9 p)(d:(Yo b).Nonempty)(l:(Yo b).card< p):ad.dS b:=by
 let s:=(Yo b).card;let a:=p*(1+p^2*((p-1)*s)+s)+s;refine⟨(a:O),?_⟩;intro m hm;let:Co (2*m):=⟨by omega⟩;let E:=CL (Cn p) p (2*m);let:Cv E:=zE E;let h:=m-3;have g:h+3=m:=by omega
 have e:=tx j b d l h;dsimp only at e ⊢;rw[g] at e;refine e.trans ?_;have c:0< p:=by omega
 have r:1<=p^m:=DX (by omega:1<=p);have n:=kf (p:=p) (m:=m) c;have k:ae p m<=p^m:=by
  have t:1<=p-1:=by omega
  calc ae p m<=(p-1)*ae p m:=by nlinarith
   _<=(p-1)*ae p m+1:=Fr _ _
   _=p^m:=n
 have o:an p h s<=((p-1)*s)*p^m:=by unfold an;rw[g];exact zv ((p-1)*s) k
 have i:s<= s*p^m:=by simpa only[Nat.mul_one] using zv s r
 have q:p^m+p^2*an p h s+s<=(1+p^2*((p-1)*s)+s)*p^m:=by calc p^m+p^2*an p h s+s<=p^m+p^2*(((p-1)*s)*p^m)+s*p^m:=AM (BG (zv (p^2) o) _) i
   _=(1+p^2*((p-1)*s)+s)*p^m:=by ring
 have f:p*(p^m+p^2*an p h s+s)+s<=a*p^m:=by calc p*(p^m+p^2*an p h s+s)+s<=p*((1+p^2*((p-1)*s)+s)*p^m)+s*p^m:=AM (zv p q) i
   _=a*p^m:=by unfold a;ring
 norm_cast
lemma gq (c:1<p)(a:P9 p)(b:(Yo a).Nonempty)(d:(Yo a).card<p):‖∑x:Cn p,if x∈Yo a then 0 else yP (InverseRational.ag a x)‖<=((2*(Yo a).card-1:W):O)*yV (p:O):=(ad.tR a b (nH c a b d))
end
end aJ
namespace Kloosterman
def bj {p:W}[Co p](t:Cn p):Cn p:=t*(t+1)⁻¹
def bT {p:W}[Co p](x:Cn p):Cn p:=x*(1-x)⁻¹
lemma sW {p:W}[Co p][Cp (ze p)]{t:Cn p}(a:t≠0)(b:t≠-1):bj t≠0:=by unfold bj;exact CO a (EV (by grind))
lemma sV {p:W}[Co p][Cp (ze p)]{t:Cn p}(c:t≠-1):bj t≠1:=by
 have b:t+1≠0:=by grind
 unfold bj;intro h;field_simp[b] at h;have a:(1:Cn p)=0:=by simpa using Ct (fun z=>z-t) h.symm
 exact Dw a
lemma sY {p:W}[Co p][Cp (ze p)]{x:Cn p}(b:x≠0)(a:x≠1):bT x≠0:=by unfold bT;positivity
lemma sX {p:W}[Co p][Cp (ze p)]{x:Cn p}(c:x≠1):bT x≠-1:=by
 have b:=EU.mpr c.symm;unfold bT;intro h;field_simp[b] at h;have d:=by simpa using Ct Neg.neg h
 have a:(1:Cn p)=0:=by grind
 exact Dw a
lemma jS {p:W}[Co p][Cp (ze p)]{t:Cn p}(b:t≠-1):bT (bj t)=t:=by
 have a:t+1≠0:=by grind
 unfold bT bj;field_simp[a];ring
lemma sU {p:W}[Co p][Cp (ze p)]{x:Cn p}(b:x≠1):bj (bT x)=x:=by unfold bT bj;field_simp[(EU.mpr b.symm)];ring
def ax {p:W}[Co p](a b r:Cn p):Cn p:=if r=0 then b else if r= -1 then -a else 0
section
variable {p:W}[Co p][Cp (ze p)]
lemma gv {a b:Cn p}(d:a≠0)(c:b≠0):Yo (ax a b)={0,-1}:=by
 ext r;simp only[InverseRational.xp,Finset.mem_insert,AQ];unfold ax;by_cases hr0:r=0
 ·simp[hr0,c]
 simp_all
lemma ve {a b:Cn p}(e:a≠0)(d:b≠0)(t:Cn p):InverseRational.ag (ax a b) t=b*t⁻¹-a*(t+1)⁻¹:=by rw[InverseRational.gD,gv e d];simp[ax,(neg_ne_zero.mpr Dw)];ring
lemma sw {a b t:Cn p}(g:a≠0)(f:b≠0)(d:t≠0)(e:t≠-1):a*bj t+b*(bj t)⁻¹=a+b+InverseRational.ag (ax a b) t:=by
 have c:t+1≠0:=by grind
 rw[ve g f];unfold bj;field_simp[d,c];ring
end
def bL (p:W)[Co p]:Iz (Cn p):=by exact yQ.filter fun t=>t≠0∧t≠-1
def ct (p:W)[Co p]:Iz (Cn p):=by exact yQ.filter fun x=>x≠0∧x≠1
section
variable {p:W}[Co p][Cp (ze p)]
lemma vx (f:Cn p->Ic):(∑t∈bL p,f (bj t))=∑x∈ct p,f x:=by
 apply Finset.sum_bij (fun t _ht=>bj t)
 ·intro t ht;rw[bL,yS] at ht;rw[ct,yS];exact⟨zC _,sW ht.2.1 ht.2.2,sV ht.2.2⟩
 ·intro t ht u hu htu;rw[bL,yS] at ht hu;simpa[jS ht.2.2,jS hu.2.2] using (Ct bT htu)
 ·intro x hx;rw[ct,yS] at hx;refine⟨bT x,?_,?_⟩
  ·rw[bL,yS];exact⟨zC _,sY hx.2.1 hx.2.2,sX hx.2.2⟩
  ·exact sU hx.2.2
 ·intro t ht;rfl
lemma vP {a b:Cn p}(d:a≠0)(c:b≠0):(∑t:Cn p,if t∈Yo (ax a b) then 0 else yP (InverseRational.ag (ax a b) t))=∑t∈bL p,yP (InverseRational.ag (ax a b) t):=by rw[gv d c];rw[bL,Ai];apply yT rfl;intro t _ht;by_cases ht0:t=0<;>by_cases ht1:t= -1<;>simp[ht0,ht1]
lemma vq (a b:Cn p):sum p a b=yP (a+b)+∑x∈ct p,yP (a*x+b*x⁻¹):=by
 rw[dl];let U:=(yQ:Iz (Cn p)).filter Cx;have c:(1:Cn p)∈U:=by simp[U]
 calc _=∑x∈U,yP (a*x+b*x⁻¹):=by rw[Ai]
  _=yP (a+b)+∑x∈U.erase 1,yP (a*x+b*x⁻¹):=by simp_all
  _=yP (a+b)+∑x∈ct p,yP (a*x+b*x⁻¹):=by
   congr 1;apply yT
   ·ext x;simp[U,ct,isUnit_iff_ne_zero,and_comm]
   ·intro x hx;rfl
lemma vp {a b:Cn p}(d:a≠0)(c:b≠0):sum p a b=yP (a+b)*(1+∑t:Cn p,if t∈Yo (ax a b) then 0 else yP (InverseRational.ag (ax a b) t)):=by
 rw[vq];let R:=∑t:Cn p,if t∈Yo (ax a b) then 0 else yP (InverseRational.ag (ax a b) t);have e:=by calc _=∑t∈bL p,yP (a*bj t+b*(bj t)⁻¹):=(vx (fun x=>yP (a*x+b*x⁻¹))).symm
  _=∑t∈bL p,yP (a+b+InverseRational.ag (ax a b) t):=by apply yT rfl;intro t ht;rw[bL,yS] at ht;rw[sw d c ht.2.1 ht.2.2]
  _=∑t∈bL p,yP (a+b)*yP (InverseRational.ag (ax a b) t):=by apply yT rfl;intro t _ht;rw[Di]
  _=yP (a+b)*∑t∈bL p,yP (InverseRational.ag (ax a b) t):=by rw[zf]
  _=yP (a+b)*R:=by rw[<-vP d c]
 rw[e];ring
lemma tN (l:2<p){a b:Cn p}(i:a≠0)(h:b≠0):‖sum p a b‖<=3*yV (p:O)+1:=by
 let d:=ax a b;let c:=Yo d;have f:c={0,-1}:=by simpa only[c,d] using gv i h
 have g:(-1:Cn p)≠0:=neg_ne_zero.mpr Dw;have k:c.Nonempty:=by rw[f];simp
 have j:c.card<p:=by rw[f];simp;omega
 have e:1<p:=(Dk:ze p).one_lt;have o:‖∑t:Cn p,if t∈c then 0 else yP (InverseRational.ag d t)‖<=((2*c.card-1:W):O)*yV (p:O):=by simpa only[c] using aJ.gq e d k j
 have n:c.card=2:=by rw[f];simp
 have m:‖∑t:Cn p,if t∈c then 0 else yP (InverseRational.ag d t)‖<=3*yV (p:O):=by simp_all
 rw[vp i h,CB,AddChar.norm_apply,CY];calc ‖1+∑t:Cn p,if t∈Yo (ax a b) then 0 else yP (InverseRational.ag (ax a b) t)‖<=1+ ‖∑t:Cn p,if t∈Yo (ax a b) then 0 else yP (InverseRational.ag (ax a b) t)‖:=by simpa using nw (1:Ic) (∑t:Cn p,if t∈Yo (ax a b) then 0 else yP (InverseRational.ag (ax a b) t))
  _<=1+3*yV (p:O):=by grind
  _=3*yV (p:O)+1:=by ring
end
end Kloosterman
end Erdos387
end
namespace Y9
def av {q:W}[Co q](M:Ii)(m:W)(h:Cn q):Cy:=∑x∈yZ M (M+m),yP (-(h*(x:Cn q)))
lemma iv (n:W):(ik n:O)<=yO (2*n+1):=by induction n with
 | zero=>norm_num
 | succ n ih=>
  have a:(0:O)<2*n+1:=by positivity
  have c:=by calc
    ((n+1:W):O)⁻¹=2*(2/(2*n+1))/(2/(2*n+1)+2):=by grind
    _<=yO (1+2/(2*n+1)):=Real.le_log_one_add_of_nonneg (by positivity)
  simp only[harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast];calc _<=yO (2*n+1)+yO (1+2/(2*n+1)):=CP ih c
   _=yO ((2*n+1)*(1+2/(2*n+1))):=by rw[Al (El a) (by positivity)]
   _=yO (2*(((n+1:W):O))+1):=by grind
lemma nG (n:W):(ik n:O)+((2*(n+1):W):O)⁻¹<=yO ((2*(n+1):W):O):=by
 have a:(0:O)<2*n+1:=by positivity
 have d:(0:O)<2*(n+1):=by positivity
 have c:(0:O)<(2*(n+1))/(2*n+1):=by positivity
 have e:=by calc
   ((2*(n+1):W):O)⁻¹=1-((2*(n+1):O)/(2*n+1))⁻¹:=by grind
   _<=yO ((2*(n+1))/(2*n+1)):=AR c
 calc _<=yO (2*n+1)+yO ((2*(n+1))/(2*n+1)):=CP (iv n) e
  _=yO ((2*n+1)*((2*(n+1))/(2*n+1))):=by rw[Al (El a) (El c)]
  _=yO ((2*(n+1):W):O):=by grind
section
variable {q:W}[Co q]
lemma sr (M:Ii)(m:W)(h:Cn q):av M (m+1) h=av M m h+yP (-(h*((M+(m+1:W):Ii):Cn q))):=by
 have b:M<=M+(m:Ii):=by omega
 have a:M+((m+1:W):Ii)=(M+(m:Ii))+1:=by push_cast;ring
 unfold av;rw[a,<-Finset.insert_Ioc_right_eq_Ioc_add_one b];rw[At]
 ·ac_rfl
 ·simp
lemma sp (M:Ii)(m:W)(h:Cn q):av M m h*(yP (-h)-1)=yP (-(h*((M+(m:Ii)+1:Ii):Cn q))) - yP (-(h*((M+1:Ii):Cn q))):=by induction m with
 | zero=>simp[av]
 | succ m ih=>
  rw[sr];have a:yP (-(h*((M+((m+1:W):Ii):Ii):Cn q)))*yP (-h)=yP (-(h*((M+((m+1:W):Ii)+1:Ii):Cn q))):=by rw[<-yP.map_add_eq_mul];congr 1;push_cast;ring
  calc _=av M m h*(yP (-h)-1)+yP (-(h*((M+((m+1:W):Ii):Ii):Cn q)))*(yP (-h)-1):=by ring
   _=(yP (-(h*((M+(m:Ii)+1:Ii):Cn q))) - yP (-(h*((M+1:Ii):Cn q))))+yP (-(h*((M+((m+1:W):Ii):Ii):Cn q)))*(yP (-h)-1):=by rw[ih]
   _=yP (-(h*((M+((m+1:W):Ii)+1:Ii):Cn q))) - yP (-(h*((M+1:Ii):Cn q))):=by grind
lemma tD (M:Ii)(m:W)(h:Cn q):‖av M m h‖* ‖yP (-h)-1‖<=2:=by have a:=Ct norm (sp M m h);rw[CB] at a;rw[a];calc _<= ‖yP (-(h*((M+(m:Ii)+1:Ii):Cn q)))‖+ ‖yP (-(h*((M+1:Ii):Cn q)))‖:=EC _ _
 _=2:=by norm_num
lemma tC (M:Ii)(m:W){h:Cn q}(d:h≠0):‖av M m h‖<=2/‖yP (-h)-1‖:=by
 have c:yP (-h)≠1:=by
  intro heq;have b:yP (-h)=yP (0:Cn q):=by simpa using heq
  have a:=ZMod.injective_stdAddChar b;exact d (neg_eq_zero.mp a)
 have e:=norm_pos_iff.mpr (EU.mpr c);apply(CS e).2;exact tD M m h
lemma tB (M:Ii)(m:W)(h:Cn q):‖av M m h‖ <= m:=by unfold av;calc _<=∑x∈yZ M (M+m),‖yP (-(h*(x:Cn q)))‖:=CK _ _
 _=m:=by simp
lemma tL (h:Cn q):‖yP (-h)-1‖=2* |Real.sin (zU*(vm0 h:O)/q)|:=by
 have a:yP (-h)=DC (2*zU*Dl*(-vm0 h)/q):=by calc
  yP (-h)=yP ((-vm0 h:Ii):Cn q):=by simp_all
  _=DC (2*zU*Dl*(-vm0 h)/q):=by simpa only[Int.cast_neg] using BH (N:=q) (-vm0 h)
 rw[a];rw[show (2*(zU:Cy)*Dl*(-vm0 h)/q)=Dl*(-(2*zU*(vm0 h:O)/q):O) by push_cast;ring];rw[Complex.norm_exp_I_mul_ofReal_sub_one];rw[show (-(2*zU*(vm0 h:O)/q):O)/2= -(zU*(vm0 h:O)/q) by ring];rw[Real.sin_neg,DD,ni,DL (by norm_num:(0:O)<=2),abs_neg]
lemma tA (M:Ii)(m:W){h:Cn q}(j:h≠0):‖av M m h‖<=(q:O)/(2*(h.valMinAbs.natAbs:O)):=by
 have k:=EA q;have a:(0:O)<q:=mod_cast k;have e:vm0 h≠0:=by simp_all
 have d:=Int.natAbs_pos.mpr e;have o:(0:O)<h.valMinAbs.natAbs:=mod_cast d;have l:2*h.valMinAbs.natAbs<=q:=by have:=EZ h;omega
 have n:(2:O)*h.valMinAbs.natAbs<=q:=mod_cast l;let x:O:=zU*(vm0 h:O)/q;have c:|x|=zU*h.valMinAbs.natAbs/q:=by dsimp[x];rw[abs_div,ni,ED Real.pi_pos,ED a,<-Int.cast_abs,Int.abs_eq_natAbs];norm_num
 have f:|x|<=zU/2:=by rw[c];apply(CR a).2;nlinarith[Real.pi_pos]
 have b:=Real.mul_abs_le_abs_sin f;have i:(4:O)*h.valMinAbs.natAbs/q<= ‖yP (-h)-1‖:=by rw[tL h];calc _=2*((2/zU)* |x|):=by rw[c];field_simp[Real.pi_ne_zero,El a];ring
   _<=2* |Real.sin x|:=by gcongr
 have g:0<(4:O)*h.valMinAbs.natAbs/q:=by positivity
 calc _<=2/‖yP (-h)-1‖:=tC M m j
  _<=2/((4:O)*h.valMinAbs.natAbs/q):=DM (by norm_num) g i
  _=(q:O)/(2*(h.valMinAbs.natAbs:O)):=by field_simp;ring
end
def cg (q d:W)[Co q]:Iz (Cn q):=yQ.filter (fun h ↦ h.valMinAbs.natAbs=d)
lemma gL {q d:W}[Co q](f:d<=q/2):(cg q d).card<=2:=by
 let a:Cn q:=d;have e:a.valMinAbs.natAbs=d:=by dsimp[a];rw[Gy f];simp
 calc
  (cg q d).card<=({a,-a}:Iz (Cn q)).card:=by
   apply zA;intro h hh;have c:=by simpa[cg] using hh
   simp[(j23.mp (c.trans e.symm))]
  _<=2:=Finset.card_le_two
lemma lB {q d:W}[Co q](k:0<d)(i:2*d=q):(cg q d).card<=1:=by
 have f:d<=q/2:=by omega
 let a:Cn q:=d;have j:a.valMinAbs.natAbs=d:=by dsimp[a];rw[Gy f];simp
 have e:d<q:=by omega
 have g:=by apply(ZMod.neg_eq_self_iff a).2;right;dsimp[a];simp[zzFS,zO e,i]
 calc
  (cg q d).card<=({a}:Iz (Cn q)).card:=by
   apply zA;intro h hh;have c:=by simpa[cg] using hh
   have b:=j23.mp (c.trans j.symm);simp_all
  _=1:=by simp
def aX (q:W)[Co q](h:Cn q):O:=(q:O)/(2*(h.valMinAbs.natAbs:O))
lemma vw (n:W):(∑h:Cn (2*n+1),aX (2*n+1) h)<=(2*n+1:W)*(ik n:O):=by
 let q:W:=2*n+1;have:Co q:=⟨by dsimp[q];omega⟩;let a:Cn q->W:=fun h=>h.valMinAbs.natAbs;have c:q/2=n:=by dsimp[q];omega
 have b:∀h∈(yQ:Iz (Cn q)),a h∈zs 0 n:=by intro h _;simp only[zo,zM,Eg];rw[<-c];exact EZ h
 change(∑h:Cn q,aX q h)<=(q:O)*(ik n:O);simp only[aX];rw[<-Gz b (fun d=>(q:O)/(2*(d:O)))];calc
  (∑d∈zs 0 n,∑_h∈(yQ:Iz (Cn q)) with a _h=d,(q:O)/(2*(d:O)))<=∑d∈zs 0 n,(q:O)/d:=by
   refine zc (fun d hd=>?_);simp only[An,CG]
   have f:=by simpa[cg,a] using (gL (q:=q) (d:=d) (by rw[c];exact(zo.mp hd).2))
   calc _<=2*((q:O)/(2*(d:O))):=Cu (mod_cast f) (by positivity)
    _=(q:O)/d:=by ring
  _=(q:O)*(ik n:O):=by rw[<-GA (zM n)];rw[At (by simp)];simp only[BB,div_zero,Dt];rw[FT];push_cast;rw[zf];apply yT rfl;intro d hd;ring
lemma vu (n:W):(∑h:Cn (2*(n+1)),aX (2*(n+1)) h)<=(2*(n+1):W)*(ik n:O)+1:=by
 let q:W:=2*(n+1);have:Co q:=⟨by dsimp[q];omega⟩;let a:Cn q->W:=fun h=>h.valMinAbs.natAbs;have f:q/2=n+1:=by dsimp[q];omega
 let A:=(yQ:Iz (Cn q));have b:∀h∈A,a h∈zs 0 (n+1):=by intro h _;simp only[zo,zM,Eg];rw[<-f];exact EZ h
 change(∑h:Cn q,aX q h)<=(q:O)*(ik n:O)+1;simp only[aX];rw[<-Gz b (fun d=>(q:O)/(2*(d:O)))];rw[<-Finset.insert_Icc_right_eq_Icc_add_one (zM (n+1))];rw[At (by simp)];have k:(A.filter (fun h=>a h=n+1)).card<=1:=by simpa[cg,a] using (lB (q:=q) (d:=n+1) (by omega) (by dsimp[q]))
 have c:(∑_h∈A with a _h=n+1,(q:O)/(2*((n+1:W):O)))<=1:=by simp only[An,CG];calc ((A.filter (fun h=>a h=n+1)).card:O)*((q:O)/(2*((n+1:W):O)))<=1*((q:O)/(2*((n+1:W):O))):=Cu (mod_cast k) (by positivity)
   _=1:=by grind
 have j:(∑d∈zs 0 n,∑_h∈A with a _h=d,(q:O)/(2*(d:O)))<=∑d∈zs 0 n,(q:O)/d:=by
  refine zc (fun d hd=>?_);simp only[An,CG]
  have g:(A.filter (fun h=>a h=d)).card<=2:=by simpa[cg,a] using (gL (q:=q) (d:=d) (by grind))
  calc ((A.filter (fun h=>a h=d)).card:O)*((q:O)/(2*(d:O)))<=2*((q:O)/(2*(d:O))):=Cu (mod_cast g) (by positivity)
   _=(q:O)/d:=by ring
 calc (∑_h∈A with a _h=n+1,(q:O)/(2*((n+1:W):O)))+∑d∈zs 0 n,∑_h∈A with a _h=d,(q:O)/(2*(d:O))<=1+∑d∈zs 0 n,(q:O)/d:=CP c j
  _=(q:O)*(ik n:O)+1:=by rw[<-GA (zM n)];rw[At (by simp)];simp only[BB,div_zero,Dt];rw[FT];push_cast;rw[zf];rw[Ea];apply Ct (fun z:O=>z+1);apply yT rfl;intro d hd;ring
lemma vv (q:W)[Co q]:(∑h:Cn q,aX q h)<=(q:O)*yO q:=by
 rcases q.even_or_odd' with ⟨n,hq | hq⟩
 ·subst q;cases n with
  | zero=>
   exact((Dz (2*0)) rfl).elim
  | succ n=>
   calc _<=(2*(n+1):W)*(ik n:O)+1:=vu n
    _=((2*(n+1):W):O)*((ik n:O)+((2*(n+1):W):O)⁻¹):=by field_simp
    _<=((2*(n+1):W):O)*yO ((2*(n+1):W):O):=Cs (nG n) (by positivity)
 ·subst q;calc _<=(2*n+1:W)*(ik n:O):=vw n
   _<=((2*n+1:W):O)*yO ((2*n+1:W):O):=Cs (by calc _<=yO (2*(n:O)+1):=iv n
     _=yO ((2*n+1:W):O):=by congr 1;push_cast;norm_num) (by positivity)
lemma vy (q:W)[Co q](M:Ii)(m:W):(∑h:Cn q,‖av M m h‖) <= m+(q:O)*yO q:=by
 let a:Iz (Cn q):=yQ;have b:(0:Cn q)∈a:=by simp[a]
 rw[<-FM a (fun h=>‖av M m h‖) b]
 have c:aX q (0:Cn q)=0:=by simp[aX]
 have d:(∑h∈a.erase 0,aX q h)=∑h:Cn q,aX q h:=by rw[<-FM a (aX q) b];simp only[c,DP]
 calc (∑h∈a.erase 0,‖av M m h‖)+‖av M m (0:Cn q)‖<=(∑h∈a.erase 0,aX q h)+m:=CP (by apply zc;intro h hh;exact tA M m (Bw hh)) (tB M m 0)
  _=(m:O)+∑h:Cn q,aX q h:=by rw[d];ring
  _<=_:=CP CX (vv q)
end Y9
namespace Erdos387
namespace Q0
variable {q:W}
lemma vE [Co q](F:Cn q->Ic)(x:Cn q):∑u:Cn q,yP (-(u*x))*eP F u=(q:Ic)*F x:=by
 simp_rw[eP,zf];rw[AK];calc
  ∑v:Cn q,∑u:Cn q,yP (-(u*x))*(F v*yP (u*v))=∑v:Cn q,F v*∑u:Cn q,yP (u*(v-x)):=by
   apply yT rfl;intro v _hv;rw[zf];apply yT rfl;intro u _hu;calc _=F v*(yP (-(u*x))*yP (u*v)):=by ring
    _=F v*yP (-(u*x)+u*v):=by rw[Di]
    _=F v*yP (u*(v-x)):=by congr 2;ring
  _=∑v:Cn q,F v*(if v-x=0 then (q:Ic) else 0):=by apply yT rfl;intro v _hv;rw[gF]
  _=(q:Ic)*F x:=by simp only[Ex];simp;ring
end Q0
namespace Q5
lemma kB (b c:W)[Co b][Co c](d:zm b c)(a:Ii):yP (a:Cn (b*c))=yP ((a*zk b c:Ii):Cn c)*yP ((a*zh b c:Ii):Cn b):=by
 rw[BH,BH,BH,<-Complex.exp_add];apply Ct DC;have e:=by simpa[d.gcd_eq_one] using BI b c
 have g:(b:Ic)≠0:=mod_cast Dz b;have h:(c:Ic)≠0:=mod_cast Dz c;have f:(1:Ic)=(b:Ic)*(zk b c:Ic)+(c:Ic)*(zh b c:Ic):=mod_cast e;grind
lemma vj (a c:W)[Co a][Co c](b:zm a c)(x:Cn (a*c)):yP x=yP ((zb b x).2*(zk a c:Cn c))*yP ((zb b x).1*(zh a c:Cn a)):=by calc yP x=yP ((x.val:Ii):Cn (a*c)):=by simp
 _=yP (((x.val:Ii)*zk a c:Ii):Cn c)*yP (((x.val:Ii)*zh a c:Ii):Cn a):=kB a c b (x.val:Ii)
 _=_:=by congr 2<;>simp[zb,ZMod.castHom_apply]
end Q5
namespace Kloosterman
def eG (q:W)[Co q](b:Cn q)(M:Ii)(m:W):Ic:=∑x∈yZ M (M+m),cx q b (x:Cn q)
lemma so (q:W)[Co q](b:Cn q)(M:Ii)(m:W):eG q b M m=(q:Ic)⁻¹*∑a:Cn q,Y9.av M m a*sum q a b:=by unfold eG Y9.av;symm;calc _=(q:Ic)⁻¹*∑a:Cn q,∑x∈yZ M (M+m),yP (-(a*(x:Cn q)))*sum q a b:=by simp_rw[Ah]
 _=(q:Ic)⁻¹*∑x∈yZ M (M+m),∑a:Cn q,yP (-(a*(x:Cn q)))*sum q a b:=by congr 1;rw[AK]
 _=(q:Ic)⁻¹*∑x∈yZ M (M+m),(q:Ic)*cx q b (x:Cn q):=by apply Ct ((q:Ic)⁻¹* ·);apply yT rfl;intro x _hx;exact Q0.vE (cx q b) (x:Cn q)
 _=∑x∈yZ M (M+m),cx q b (x:Cn q):=by rw[<-zf];have c:(q:Ic)≠0:=mod_cast Dz q;rw[<-CN,EN c,CY]
lemma tz (q:W)[Co q](b:Cn q)(M:Ii)(m:W)(B:O)(c:0<=B)(d:∀a:Cn q,‖sum q a b‖<=B):‖eG q b M m‖<=(yO q+(m:O)/q)*B:=by
 rw[so];have e:(q:O)≠0:=mod_cast Dz q
 calc _=(q:O)⁻¹* ‖∑a:Cn q,Y9.av M m a*sum q a b‖:=by rw[CB,norm_inv,EB]
  _<=(q:O)⁻¹*∑a:Cn q,‖Y9.av M m a*sum q a b‖:=(Cs (CK _ _) (by positivity))
  _=(q:O)⁻¹*∑a:Cn q,‖Y9.av M m a‖* ‖sum q a b‖:=by simp only[CB]
  _<=(q:O)⁻¹*∑a:Cn q,‖Y9.av M m a‖*B:=by apply Cs _ (by positivity);exact zc fun a _=>Cs (d a) (zzCH _)
  _=(q:O)⁻¹*(∑a:Cn q,‖Y9.av M m a‖)*B:=by rw[<-Ah];ring
  _<=(q:O)⁻¹*((m:O)+q*yO q)*B:=by apply Cu _ c;exact Cs (Y9.vy q M m) (by positivity)
  _=(yO q+(m:O)/q)*B:=by field_simp;ring
lemma jM (m n:W)[Co n](b:zm m n):Cx (zk m n:Cn n):=by
 have a:=by simpa[b.gcd_eq_one] using BI m n
 have c:=by calc
  ((m:Ii):Cn n)*((zk m n:Ii):Cn n)=(((m:Ii)*zk m n+(n:Ii)*zh m n:Ii):Cn n):=by push_cast;simp
  _=1:=by rw[<-a];simp
 exact Fa (((m:Ii):Cn n)) (by simpa[CI] using c)
lemma su (m n:W)[Co m](b:zm m n):Cx (zh m n:Cn m):=by
 have a:=by simpa[b.gcd_eq_one] using BI m n
 have c:=by calc
  ((n:Ii):Cn m)*((zh m n:Ii):Cn m)=(((m:Ii)*zk m n+(n:Ii)*zh m n:Ii):Cn m):=by push_cast;simp[Ea]
  _=1:=by rw[<-a];simp
 exact Fa (((n:Ii):Cn m)) (by simpa[CI] using c)
lemma lL {m n:W}(a:zm m n)(x:Cn (m*n))(f:Cx x):zb a x⁻¹=((zb a x).1⁻¹,(zb a x).2⁻¹):=by
 let e:=zb a;have b:e x*e x⁻¹=1:=by rw[<-e.map_mul];simpa using Ct e (FU x f)
 apply Ee
 ·
  exact(FV m (e x).1 (e x⁻¹).1 ((Ct Prod.fst b))).symm
 ·
  exact(FV n (e x).2 (e x⁻¹).2 ((Ct Prod.snd b))).symm
lemma mh (m n:W)[Co m][Co n](c:zm m n)(a b x:Cn (m*n)):(if Cx x then yP (a*x+b*x⁻¹) else 0)=(if Cx (zb c x).2 then yP (((zb c a).2*(zk m n:Cn n))*(zb c x).2+((zb c b).2*(zk m n:Cn n))*(zb c x).2⁻¹) else 0)*(if Cx (zb c x).1 then yP (((zb c a).1*(zh m n:Cn m))*(zb c x).1+((zb c b).1*(zh m n:Cn m))*(zb c x).1⁻¹) else 0):=by
 let e:=zb c;by_cases hx:Cx x
 ·have f:Cx (e x):=hx.map e.toRingHom;have h:Cx (e x).1∧Cx (e x).2:=Prod.isUnit_iff.mp f;rw[Cz hx,Cz h.2,Cz h.1];rw[Q5.vj m n c];have g:=lL c x hx;change yP ((e (a*x+b*x⁻¹)).2*(zk m n:Cn n))*yP ((e (a*x+b*x⁻¹)).1*(zh m n:Cn m))=_;rw[e.map_add,e.map_mul,e.map_mul,g];apply congrArg₂ (·* ·)
  ·congr 1;simp only[Prod.snd_add,Prod.snd_mul];ring
  ·congr 1;simp only[Prod.fst_add,Prod.fst_mul];ring
 ·rw[CA hx];by_cases hfst:Cx (e x).1
  ·have d:¬Cx (e x).2:=by intro d;have f:Cx (e x):=Prod.isUnit_iff.mpr ⟨hfst,d⟩;simp_all
   rw[CA d,zero_mul]
  ·rw[CA hfst,mul_zero]
lemma sum_product (m n:W)[Co m][Co n](c:zm m n)(a b:Cn (m*n)):sum (m*n) a b=sum n ((zb c a).2*(zk m n:Cn n)) ((zb c b).2*(zk m n:Cn n))*sum m ((zb c a).1*(zh m n:Cn m)) ((zb c b).1*(zh m n:Cn m)):=by let e:=zb c;let f:=fun v=>if Cx v then yP (((e a).2*(zk m n:Cn n))*v+((e b).2*(zk m n:Cn n))*v⁻¹) else 0;let d:=fun u=>if Cx u then yP (((e a).1*(zh m n:Cn m))*u+((e b).1*(zh m n:Cn m))*u⁻¹) else 0;rw[dl];calc _=∑x:Cn (m*n),f (e x).2*d (e x).1:=by apply yT rfl;intro x _hx;exact mh m n c a b x
 _=∑y:Cn m×Cn n,f y.2*d y.1:=(e.sum_comp (fun y=>f y.2*d y.1))
 _=∑u:Cn m,∑v:Cn n,f v*d u:=by rw[show (yQ:Iz (Cn m×Cn n))=(yQ:Iz (Cn m))×ˢ (yQ:Iz (Cn n)) by ext;simp];exact FW _ _ _
 _=∑u:Cn m,(∑v:Cn n,f v)*d u:=by apply yT rfl;intro u _hu;rw[Ah]
 _=(∑v:Cn n,f v)*∑u:Cn m,d u:=by rw[zf]
 _=sum n ((e a).2*(zk m n:Cn n)) ((e b).2*(zk m n:Cn n))*sum m ((e a).1*(zh m n:Cn m)) ((e b).1*(zh m n:Cn m)):=by rw[dl,dl]
def cR {p:W}[Co p](b r:Cn p):Cn p:=if r=0 then b else 0
section
variable {p:W}[Co p][Cp (ze p)]
lemma gs {b:Cn p}(a:b≠0):Yo (cR b)={0}:=by ext r;simp only[InverseRational.xp,AQ];unfold cR;by_cases hr:r=0<;>simp[hr,a]
lemma vc {b:Cn p}(a:b≠0)(t:Cn p):InverseRational.ag (cR b) t=b*t⁻¹:=by rw[InverseRational.gD,gs a];simp[cR]
lemma vF {b:Cn p}(a:b≠0):sum p 0 b=∑t:Cn p,if t∈Yo (cR b) then 0 else yP (InverseRational.ag (cR b) t):=by rw[dl,gs a];apply yT rfl;intro t _ht;rw[vc a];by_cases ht0:t=0<;>simp[ht0]
lemma tQ (j:2<p){b:Cn p}(f:b≠0):‖sum p 0 b‖<=yV (p:O):=by
 let c:=cR b;let a:=Yo c;have e:a={0}:=by simpa only[a,c] using gs f
 have i:a.Nonempty:=by rw[e];simp
 have h:a.card<p:=by rw[e];simp;omega
 have d:1<p:=(Dk:ze p).one_lt;have l:‖∑t:Cn p,if t∈a then 0 else yP (InverseRational.ag c t)‖<=((2*a.card-1:W):O)*yV p:=by simpa only[a] using aJ.gq d c i h
 rw[vF f];have k:a.card=1:=by rw[e];simp
 have g:‖∑t:Cn p,if t∈a then 0 else yP (InverseRational.ag c t)‖<=yV p:=by simp_all
 simpa only[a,c] using g
end
lemma gp (q:W)[Co q](a b:Cn q):‖sum q a b‖<=q:=by rw[dl];calc _<=∑v:Cn q,‖if Cx v then yP (a*v+b*v⁻¹) else 0‖:=CK _ _
 _<=∑_v:Cn q,(1:O):=by apply zc;intro v _hv;by_cases hv:Cx v<;>simp[hv,AddChar.norm_apply]
 _=q:=by simp
lemma tM {p:W}[Co p][Cp (ze p)](c:2<p)(a b:Cn p):‖sum p a b‖<=4*yV (p:O)*(if b=0 then yV (p:O) else 1):=by
 by_cases hb:b=0
 ·rw[Cz hb];have d:yV (p:O)*yV (p:O)=p:=by grind
  calc ‖sum p a b‖<=p:=gp p a b
   _<=4*yV (p:O)*yV (p:O):=by nlinarith
 ·rw[CA hb];by_cases ha:a=0
  ·rw[ha,zzCU];exact(tQ c hb).trans (by have d:0<=yV (p:O):=Real.sqrt_nonneg _;linarith)
  ·rw[zzCU];have f:=tN c ha hb;have e:1<=yV (p:O):=((Real.one_le_sqrt).2 (by exact_mod_cast(show 1<=p by omega)))
   linarith
private theorem mX {x m n:W}(a:zm m n):zi x (m*n)=zi x m*zi x n:=by
 apply Nat.dvd_antisymm
 ·exact nV x m n
 ·apply Nat.dvd_gcd
  ·exact(a.gcd_both x x).mul_dvd_of_dvd_of_dvd (BJ x m) (BJ x n)
  ·exact FX (Fb x m) (Fb x n)
private theorem uf {p B:W}(a:ze p):zi B p=if p∣B then p else 1:=by
 by_cases hdiv:p∣B
 ·rw[Cz hdiv];exact Nat.gcd_eq_right_iff_dvd.mpr hdiv
 ·rw[CA hdiv];exact Nat.coprime_iff_gcd_eq_one.mp ((a.coprime_iff_not_dvd).mpr hdiv).symm
private theorem tP:∀q:W,∀hq0:q≠0,∀B:W,CD q->(∀p∈q.primeFactors,2< p)->∀(a u:Cn q),Cx u->‖@sum q ⟨hq0⟩ a ((B:Cn q)*u)‖<=(4:O)^q.primeFactors.card*yV (q:O)*yV (zi B q:O):=by intro q;induction q using zzFG with
 | h q ih=>
  intro hq0 B hsq eo a u hu;let:Co q:=⟨hq0⟩;by_cases hq1:q=1
  ·subst q;have N:=gp 1 a ((B:Cn 1)*u);simpa using N
  ·obtain⟨p,bE,fM⟩:=Nat.exists_prime_and_dvd hq1;obtain⟨m,hqm⟩:=fM;have Y:0< p:=bE.pos;have i:q=m*p:=by simpa[CI] using hqm
   clear hqm;have k:m*p≠0:=by rw[<-i];exact hq0
   have d:m≠0:=(Nat.mul_ne_zero_iff.mp k).1;have H:0< m:=AC d;subst q;have n:m< m*p:=by simpa using (FN H).2 bE.one_lt
   have V:CD (m*p):=hsq;have E:=Nat.squarefree_mul_iff.mp V;have b:zm m p:=E.1;have o:CD m:=E.2.1;have X:p∈(m*p).primeFactors:=by simp_all
   have K:2< p:=eo p X;have U:∀r∈m.primeFactors,2< r:=by intro r hr;apply eo r;exact zK.mpr ⟨(zK.mp hr).1,(BK hr).trans ((BL m p)),hq0⟩
   let:Co m:=⟨d⟩;let:Co p:=⟨bE.ne_zero⟩;let:Cp p.Prime:=⟨bE⟩;let e:=zb b;let t:Cn p:=(e a).2*(zk m p:Cn p);let A:Cn m:=(e a).1*(zh m p:Cn m);let c:Cn p:=(e u).2*(zk m p:Cn p);let l:Cn m:=(e u).1*(zh m p:Cn m);have v:Cx (e u):=hu.map e.toRingHom;have D:Cx (e u).1∧Cx (e u).2:=Prod.isUnit_iff.mp v;have s:Cx c:=D.2.mul (jM m p b);have x:Cx l:=D.1.mul (su m p b);have w:(e ((B:Cn (m*p))*u)).2*(zk m p:Cn p)=(B:Cn p)*c:=by simp only[e,c,Db,Prod.snd_mul];rw[show (zb b (B:Cn (m*p))).2=(B:Cn p) by simp[zb]];ring
   have y:(e ((B:Cn (m*p))*u)).1*(zh m p:Cn m)=(B:Cn m)*l:=by simp only[e,l,Db,Prod.fst_mul];rw[show (zb b (B:Cn (m*p))).1=(B:Cn m) by simp[zb]];ring
   have G:=tM K t ((B:Cn p)*c);have C:((B:Cn p)*c=0)↔p∣B:=by rw[mul_eq_zero];have f:c≠0:=IsUnit.ne_zero s;simp[f,j24]
   have R:(if (B:Cn p)*c=0 then yV (p:O) else 1)=yV (zi B p:O):=by
    rw[uf bE];by_cases hpB:p∣B
    ·rw[Cz hpB,Cz (C.mpr hpB)]
    ·rw[CA hpB,CA (not_congr C |>.mpr hpB)];simp
   have P:‖sum p t ((B:Cn p)*c)‖<=4*yV (p:O)*yV (zi B p:O):=by simpa only[R] using G
   have g:=ih m n d B o U A l x;have z:=sum_product m p b a ((B:Cn (m*p))*u);rw[w,y] at z;simp only[Be];rw[z,CB];calc ‖sum p t ((B:Cn p)*c)‖*‖sum m A ((B:Cn m)*l)‖ <= (4*yV (p:O)*yV (zi B p:O))*((4:O)^m.primeFactors.card*yV (m:O)*yV (zi B m:O)):=Dn P g (zzCH _) (by positivity)
    _=(4:O)^(m*p).primeFactors.card*yV (m*p:O)*yV (zi B (m*p):O):=by
     have Q:p∉m.primeFactors:=by intro hpm;have S:=BK hpm;exact bE.ne_one (b.symm.eq_one_of_dvd S)
     have T:(m*p).primeFactors=m.primeFactors ∪ {p}:=by rw[AE d bE.ne_zero,bE.primeFactors]
     have F:(m*p).primeFactors.card=m.primeFactors.card+1:=by rw[T];simp[Q]
     have M:yV (m*p:O)=yV (m:O)*yV (p:O):=by rw[Real.sqrt_mul (zP m)]
     have j:zi B (m*p)=zi B m*zi B p:=(mX b);have L:yV (zi B (m*p):O)=yV (zi B m:O)*yV (zi B p:O):=by rw[j];push_cast;rw[Real.sqrt_mul (zP (zi B m))]
     rw[F,CZ,M,L]
     ring_nf
lemma tO (q B:W)[Co q](b:CD q)(c:∀p∈pf0 q,2<p)(a u:Cn q)(d:Cx u):‖sum q a ((B:Cn q)*u)‖<=(4:O)^q.primeFactors.card*yV (q:O)*yV (zi B q:O):=tP q (Dz q) B b c a u d
end Kloosterman
end Erdos387
namespace Erdos387H2
open Finset OMA.R_Erdos387_erdos_387_R1
lemma vg {k n p:W}(d:k<=n)(c:ze p)(a:k<=p)(f:p^2∣n.choose k):∃i:Fin k,p^2∣n-i:=by
 have h:p^2∣∏i:Fin k,(n-i):=by rw[Fin.prod_univ_eq_prod_range (fun i=>n-i),<-Gn,Go];exact EQ f _
 obtain⟨i,_,hi⟩:=(c.prime.dvd_finsetProd_iff _).mp ((nK p (by decide:2≠0)).trans h);refine⟨i,?_⟩;have e:zm p (∏j∈univ.erase i,(n-j.val)):=by apply zm.prod_right;intro j hj;exact c.coprime_iff_not_dvd.mpr fun hj'=>(AJ.mp hj).1 (distinct_shift d a j i hj' hi)
 rw[<-AI _ _ (zC i)] at h;exact(e.pow_left 2).dvd_of_dvd_mul_right h
lemma tv {S:N9}{k N z:W}(u:0< z)(e:k<=z)(l:∀n∈S,k<=n∧n<=N∧∀p:W,ze p->p∣n.choose k->z<=p):(((S.filter fun n=>¬CD (n.choose k)).card:W):O)<=2*k*N/z:=by
 let C (i:Fin k)(p:W):=(zs 1 (N/p^2)).image fun m=>p^2*m+i.val;have c:(S.filter fun n=>¬CD (n.choose k))⊆univ.biUnion (fun i=>(zs z N).biUnion (C i)):=by
  intro n hn;obtain⟨hmem,hbad⟩:=yS.mp hn;obtain⟨hkn,hN,aC⟩:=l n hmem;rw[Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad;obtain⟨p,hp,hp2⟩:=hbad;have j:p^2∣n.choose k:=by simpa[Eh] using hp2
  have b:=aC p hp ((nK p (by decide:2≠0)).trans j);obtain⟨i,m,hm⟩:=vg hkn hp (e.trans b) j
  have a:0< m:=by grind
  have g:=calc p<=p^2:=Nat.le_self_pow (by decide) _
   _<=p^2*m:=j9 _ a
   _<=N:=by omega
  apply Bs.mpr;refine⟨i,zC _,Bs.mpr ⟨p,zo.mpr ⟨b,g⟩,?_⟩⟩;apply Af.mpr;refine⟨m,zo.mpr ⟨a,(Bi (DB hp.pos 2)).mpr ?_⟩,(by omega)⟩;rw[CI];omega
 have h:=(zA c).trans (card_biUnion_le.trans (zc fun i _=>card_biUnion_le.trans (zc fun p _=>(card_image_le (s:=zs 1 (N/p^2)) (f:=fun m=>p^2*m+(i:Fin k).val)).trans_eq (by simp:(zs 1 (N/p^2)).card=N/p^2))));simp only[An,card_univ,FZ,DQ] at h;have r:(((S.filter fun n=>¬CD (n.choose k)).card:W):O)<=(k:O)*∑p∈zs z N,((N/p^2:W):O):=mod_cast h
 apply r.trans;have o:zs z N=Ioo (z-1) (N+1):=by ext p;simp;omega
 have t:(∑p∈zs z N,((p:O)^2)⁻¹)<=2/(z:O):=by
  rw[o];have q:((z-1:W):O)+1=z:=mod_cast (by omega:z-1+1=z)
  simpa only[q] using ET (α:=O) (z-1) (N+1)
 calc
  _<=(k:O)*∑p∈zs z N,((N:O)/(p:O)^2):=by gcongr with p;exact_mod_cast(Nat.cast_div_le (α:=O) (m:=N) (n:=p^2))
  _=k*((N:O)*∑p∈zs z N,((p:O)^2)⁻¹):=by simp only[Dq,zf]
  _<=k*((N:O)*(2/z)):=by gcongr
  _=_:=by ring
end Erdos387H2
namespace Erdos387
namespace InverseRational
section
variable {p:W}[Co p]
lemma mH [Cp (ze p)](P:Iz (Cn p))(c:P.Nonempty)(h:P≠yQ){d:Cn p}(i:d≠0):∃r,r∈P∧r-d∉P:=by
 by_contra hnone;have f:∀r,r∈P->r - d∈P:=by grind
 obtain⟨r,hr⟩:=c;have g:∀n:W,r-(n:Cn p)*d∈P:=by intro n;induction n with
  | zero=>simpa using hr
  | succ n ih=>
   convert (f (r-(n:Cn p)*d) ih) using 1;push_cast;ring
 apply h;apply Finset.eq_univ_of_forall;intro x;let z:=(r-x)*d⁻¹;have b:=g z.val;rw[j25] at b;have a:r-z*d=x:=by grind
 rwa [a] at b
def aG (a:P9 p)(t r:Cn p):Cn p:=a (r+t)
def bZ (a:P9 p)(b c r:Cn p):Cn p:=aG a b r-aG a c r
lemma gu (a:P9 p)(t:Cn p):o (aG a t)=(o a).image (fun r=>r-t):=by
 ext r;rw[xp,Af];constructor
 ·intro hr;refine⟨r+t,?_,by ring⟩;simpa[aG] using hr
 ·rintro⟨s,hs,rfl⟩;simpa[aG] using hs
lemma ke (a:P9 p)(b c:Cn p):o (bZ a b c)⊆o (aG a b)∪ o (aG a c):=by
 intro r hr;rw[xp] at hr;by_cases h₁:a (r+b)=0
 ·rw[zS];right;rw[xp];intro h₂;apply hr;have d:aG a b r=0:=by simpa[aG] using h₁
  rw[bZ,d,h₂,sub_self]
 ·rw[zS];left;simpa[aG] using h₁
lemma lD (a:P9 p)(b d:Cn p):(o (bZ a b d)).card<=2*(o a).card:=by
 have c (t:Cn p):Dr (fun r=>r-t):=by intro r s hrs;simp_all
 have e (t:Cn p):(o (aG a t)).card=(o a).card:=by rw[gu,zzFP _ (c t)]
 calc _<=(o (aG a b)∪ o (aG a d)).card:=zA (ke a b d)
  _<=(o (aG a b)).card+(o (aG a d)).card:=FQ _ _
  _=2*(o a).card:=by rw[e,e];omega
lemma tS [Cp (ze p)](b:P9 p)(i:(o b).Nonempty)(f:(o b).card<p)(a c:Cn p)(e:a≠c):(o (bZ b a c)).Nonempty:=by
 have j:o b≠yQ:=by intro fr;rw[fr] at f;simp at f
 obtain⟨r,hr,hrsub⟩:=mH (o b) i j (EU.mpr e);have h:b (r-(a-c))=0:=by simp_all
 refine⟨r-a,?_⟩;rw[xp];simp only[bZ,aG];rw[show r-a+a=r by ring,show r-a+c=r-(a-c) by ring,h,DV];exact(xp b r).mp hr
def aR (a:P9 p):Cq (Cn p×Cn p)->P9 p
 | [],r=>a r
 | shifts::rest,r=>bZ (aR a rest) shifts.1 shifts.2 r
lemma gM (b:P9 p)(a:Cq (Cn p×Cn p)):(o (aR b a)).card<=2^(ln0 a)*(o b).card:=by induction a with
 | nil=>simp[aR]
 | cons t a ih=>calc _<=2*(o (aR b a)).card:=(lD (aR b a) t.1 t.2)
  _<=2*(2^(ln0 a)*(o b).card):=zv 2 ih
  _=2^(ln0 (t::a))*(o b).card:=by simp[CZ];ring
lemma tT [Cp (ze p)](b:P9 p)(g:(o b).Nonempty)(a:Cq (Cn p×Cn p))(e:∀t∈a,t.1≠t.2)(f:2^(ln0 a)*(o b).card<p):(o (aR b a)).Nonempty:=by induction a with
 | nil=>simpa[aR] using g
 | cons t a ih=>
  have c:2^(ln0 a)*(o b).card<p:=by apply DW _ f;simp only[Eo,CZ];grind
  have i:=ih (by simp_all) c
  exact tS (aR b a) i (((gM b a).trans_lt c)) t.1 t.2 (e t (by simp))
def bN (c pole r:Cn p):Cn p:=if r=pole then c else 0
lemma gt {c pole:Cn p}(a:c≠0):o (bN c pole)={pole}:=by ext r;simp[bN,a]
lemma vf [Cp (ze p)]{c pole:Cn p}(e:c≠0)(a:Cq (Cn p×Cn p))(f:∀t∈a,t.1≠t.2)(b:2^(ln0 a)<p):(o (aR (bN c pole) a)).Nonempty:=by
 have d:=gt (pole:=pole) e;apply tT (bN c pole)
 ·rw[d];simp
 ·exact f
 ·rw[d];simpa using b
lemma ky (a:P9 p)(t x:Cn p):ag (aG a t) x=ag a (x+t):=by unfold ag;refine BA (Equiv.addRight t) _ _ ?_;intro r;change a (r+t)*(x-r)⁻¹=a (r+t)*(x+t-(r+t))⁻¹;congr 2;ring
lemma va (a:P9 p)(b c x:Cn p):ag (bZ a b c) x=ag a (x+b) - ag a (x+c):=by change(∑r:Cn p,(aG a b r - aG a c r)*(x-r)⁻¹)=_;simp_rw[sub_mul];rw[Bt];change ag (aG a b) x - ag (aG a c) x=_;rw[ky,ky]
lemma vd (c a x:Cn p):ag (bN c (-a)) x=c*(a+x)⁻¹:=by simp[ag,bN];congr 2;ring
def bR (f:P9 p):Cq (Cn p×Cn p)->P9 p
 | [],x=>f x
 | shifts::rest,x=>bR f rest (x+shifts.1) - bR f rest (x+shifts.2)
lemma vb (b:P9 p)(a:Cq (Cn p×Cn p))(x:Cn p):ag (aR b a) x=bR (ag b) a x:=by induction a generalizing x with
 | nil=>rfl
 | cons t a ih=>change ag (bZ (aR b a) t.1 t.2) x=bR (ag b) a (x+t.1) - bR (ag b) a (x+t.2);rw[va,ih,ih]
lemma tE [Cp (ze p)]{c pole:Cn p}(d:c≠0)(a:Cq (Cn p×Cn p))(g:∀t∈a,t.1≠t.2)(e:2^(ln0 a)<p):let b:=aR (bN c pole) a
 ‖∑x:Cn p,if x∈o b then 0 else yP (ag b x)‖<=((2*2^(ln0 a)-1:W):O)*yV p:=by
 intro b;have h:=by simpa only[gt d,Finset.card_singleton,zzCU,b] using gM (bN c pole) a
 apply(aJ.gq (Dk:ze p).one_lt b (vf (pole:=pole) d a g e) (h.trans_lt e)).trans;gcongr
end
end InverseRational
def bh (z m:W):Prop:=∀p:W,ze p->p<z->¬p∣m
def dm (n:W):Prop:=∀p:W,ze p->p∣n->p^2∣n
section
variable {ι:Type*} [Cv ι] [Dc ι]
def aY (A:Iz ι)(s:ι->W):W:=∑i∈A,∏j∈(yQ:Iz ι).erase i,s j
def bX (A:Iz ι)(s:ι->W):ℚ:=∑i∈A,(s i:ℚ)⁻¹
lemma ul (s:ι->W){i:ι}(b:0<s i):((∏j:ι,s j:W):ℚ)*(s i:ℚ)⁻¹=((∏j∈(yQ:Iz ι).erase i,s j:W):ℚ):=by rw[(((AI (yQ:Iz ι) s (zC i)).symm))];push_cast;field_simp
lemma kk (A:Iz ι)(s:ι->W)(a:∀i,0<s i):((∏j:ι,s j:W):ℚ)*bX A s=(aY A s:W):=by simp_rw[bX,zf];unfold aY;push_cast;apply yT rfl;intro i hi;simpa using ul s (a i)
lemma uD (A:Iz ι)(s:ι->W)(b:∀i,0<s i)(c:bX A s=bX ((yQ:Iz ι) \ A) s):aY A s=aY ((yQ:Iz ι) \ A) s:=by have a:=Ct (fun x:ℚ=>((∏j:ι,s j:W):ℚ)*x) c;rw[kk A s b,kk ((yQ:Iz ι) \ A) s b] at a;exact_mod_cast a
lemma kg (s:ι->W){p:W}(_hp:ze p){i j:ι}(b:p∣s i)(a:j≠i):p∣∏t∈(yQ:Iz ι).erase j,s t:=(b.trans (Fx s (AJ.mpr ⟨a.symm,zC i⟩)))
lemma ki (A:Iz ι)(s:ι->W){p:W}(b:ze p){i:ι}(a:p∣s i):p∣aY (A.erase i) s:=by unfold aY;apply FL;intro j hj;rw[AJ] at hj;exact kg s b a hj.1
lemma kj (A:Iz ι)(s:ι->W){p:W}(b:ze p){i:ι}(a:p∣s i)(c:i∉A):p∣aY A s:=by unfold aY;apply FL;intro j hj;exact kg s b a (by grind)
lemma kl (A:Iz ι)(s:ι->W){i:ι}(a:i∈A):aY A s=(∏j∈(yQ:Iz ι).erase i,s j)+aY (A.erase i) s:=by rw[show A=insert i (A.erase i) by simp_all];simp[aY]
lemma mK (A:Iz ι)(s:ι->W)(d:aY A s=aY ((yQ:Iz ι) \ A) s){p:W}(c:ze p){i:ι}(b:p∣s i):∃j:ι,j≠i∧p∣s j:=by
 by_contra hno
 push Not at hno;have e:¬p∣∏j∈(yQ:Iz ι).erase i,s j:=by apply c.prime.not_dvd_finsetProd;grind
 by_cases hiA:i∈A
 ·have l:=ki A s c b
  have m:=kj ((yQ:Iz ι) \ A) s c b (by simp[hiA]);have a:p∣(∏j∈(yQ:Iz ι).erase i,s j)+aY (A.erase i) s:=by rw[<-kl A s hiA,d];exact m
  exact e ((Nat.dvd_add_left l).mp a)
 ·have f:i∈(yQ:Iz ι) \ A:=by simp[hiA]
  let B:=((yQ:Iz ι) \ A);have k:=ki B s c b;have a:p∣(∏j∈(yQ:Iz ι).erase i,s j)+aY (B.erase i) s:=by rw[<-kl B s f,<-d];exact kj A s c b hiA
  exact e ((Nat.dvd_add_left k).mp a)
omit [Dc ι] in
lemma ug (s:ι->W){p:W}{i j:ι}(b:i≠j)(a:p∣s i)(c:p∣s j):p^2∣∏t:ι,s t:=by
 let T:=(yQ.erase i).erase j;have f:(∏t:ι,s t)=s i*s j*∏t∈T,s t:=by rw[<-AI (yQ:Iz ι) s (zC i)];rw[<-AI ((yQ:Iz ι).erase i) s (AJ.mpr ⟨b.symm,zC j⟩)];dsimp[T];ring
 rw[f];simpa[Eh] using nW (FX a c) (∏t∈T,s t)
lemma ss (A:Iz ι)(s:ι->W)(a:aY A s=aY ((yQ:Iz ι) \ A) s):dm (∏i:ι,s i):=by intro p hp hpProd;obtain⟨i,_hi,hpi⟩:=(hp.prime.dvd_finsetProd_iff s).mp hpProd;obtain⟨j,hji,hpj⟩:=mK A s a hp hpi;exact ug s hji.symm hpi hpj
lemma st (A:Iz ι)(s:ι->W)(a:∀i,0<s i)(b:bX A s=bX ((yQ:Iz ι) \ A) s):dm (∏i:ι,s i):=(ss A s (uD A s a b))
section
def aT (A:Iz ι)(U:N9):Iz (ι->W):=by exact(AO fun _:ι=>U).filter fun s=>bX A s=bX ((yQ:Iz ι) \ A) s
section
variable {A:Iz ι}{U:N9}
lemma eL {s:ι->W}(a:s∈aT A U)(i:ι):s i∈U:=by rw[aT,yS] at a;exact zR.mp a.1 i
lemma ut {s:ι->W}(a:s∈aT A U):bX A s=bX ((yQ:Iz ι) \ A) s:=by rw[aT,yS] at a;exact a.2
lemma uw (b:∀u∈U,0<u){s:ι->W}(a:s∈aT A U):0<∏i:ι,s i:=by apply AA;intro i hi;exact b (s i) (eL a i)
lemma uu {T:W}(a:∀u∈U,u<=T){s:ι->W}(b:s∈aT A U):(∏i:ι,s i)<=T^yU ι:=by calc
 (∏i:ι,s i)<=∏_i:ι,T:=by
  apply AV
  ·intro i hi;omega
  ·intro i hi;exact a (s i) (eL b i)
 _=T^yU ι:=by simp
lemma uy (b:∀u∈U,0<u){s:ι->W}(a:s∈aT A U):dm (∏i:ι,s i):=by
 apply st A s
 ·intro i;exact b (s i) (eL a i)
 ·exact ut a
end
lemma uB (A:Iz ι)(U:N9){N:W}(a:N≠0):(aT A U).filter (fun s=>(∏i:ι,s i)=N)⊆AO (fun _:ι=>dv0 N):=by intro s hs;rw[yS] at hs;rw[zR];intro i;rw[BM];refine⟨?_,a⟩;rw[<-hs.2];exact Fx s (zC i)
lemma uA (A:Iz ι)(U:N9){N:W}(a:N≠0):((aT A U).filter (fun s=>(∏i:ι,s i)=N)).card<=N.divisors.card^yU ι:=by
 calc _<=(AO (fun _:ι=>dv0 N)).card:=zA (uB A U a)
  _=N.divisors.card^yU ι:=by simp
end
end
section
open scoped ArithmeticFunction.Omega
lemma ly {n:W}(a:n≠0):n.divisors.card<=2^EE n:=by rw[Nat.card_divisors a,ArithmeticFunction.cardFactors_eq_sum_factorization];calc
 ∏p∈pf0 n,(ft0 n p+1)<=∏p∈pf0 n,2^(ft0 n) p:=by
  apply AV
  ·intro p hp;omega
  ·intro p hp;exact Nat.succ_le_iff.mpr (ft0 n p).lt_two_pow_self
 _=2^n.factorization.sum (fun _ e=>e):=by rw[Finsupp.sum];exact Finset.prod_pow_eq_pow_sum (pf0 n) (fun p=>ft0 n p) 2
lemma vN {z n:W}(b:n≠0)(c:bh z n):z^EE n<=n:=by rw[ArithmeticFunction.cardFactors_apply];calc _<=n.primeFactorsList.prod:=by apply List.pow_card_le_prod;intro p hp;by_contra hpz;exact c p (j17 hp) (Nat.lt_of_not_ge hpz) (Nat.dvd_of_mem_primeFactorsList hp)
 _=n:=Nat.prod_primeFactorsList b
lemma lv {z n L:W}(d:1<z)(c:n≠0)(e:bh z n)(f:n<z^(L+1)):EE n<=L:=by
 by_contra hnot;have a:L+1<=EE n:=by omega
 have b:=Aq d.le a;have g:=vN c e;omega
lemma gK {z n L:W}(c:1<z)(a:n≠0)(d:bh z n)(b:n<z^(L+1)):n.divisors.card<=2^L:=((ly a).trans (Aq (by omega) (lv c a d b)))
def aU (n:W):W:=∏p∈pf0 n,p^(ft0 n p/2)
def bz (n:W):W:=∏p∈pf0 n,p^(ft0 n p % 2)
lemma dV {n:W}(a:n≠0):aU n^2*bz n=n:=by rw[aU,bz,<-Finset.prod_pow,<-Finset.prod_mul_distrib];calc _=∏p∈pf0 n,p^(ft0 n) p:=by apply Bf rfl;intro p hp;rw[<-CT,<-zzCC];congr 1;omega
 _=n:=(Nat.prod_primeFactors_pow_factorization a).symm
lemma hY (n:W):0<aU n:=by unfold aU;apply AA;intro p hp;exact DB (BN (by simpa using hp)).pos _
lemma mR (n:W):0<bz n:=by unfold bz;apply AA;intro p hp;exact DB (BN (by simpa using hp)).pos _
lemma mQ {n:W}(g:n≠0)(b:dm n):bz n∣aU n:=by unfold bz aU;apply GB;intro p hp;have e:=BN (by simpa using hp);have a:=b p e (BK (by simpa using hp));have d:=(e.pow_dvd_iff_le_factorization g).mp a;apply pow_dvd_pow p;omega
lemma mS {n:W}(b:n≠0):aU n∣n:=by have a:=nW (nK (aU n) (by omega:(2:W)≠0)) (bz n);rw[dV b] at a;exact a
lemma mV {n R:W}(c:n≠0)(b:n<=R):aU n^2<=R:=by rw[<-dV c] at b;exact(j9 _ (mR n)).trans b
lemma mT {n R:W}(b:n≠0)(a:n<=R):aU n<=zI R:=by rw[Nat.le_sqrt'];exact mV b a
lemma mU {z n:W}(a:n≠0)(b:bh z n):bh z (aU n):=by intro p hp hpz hpd;exact b p hp hpz (hpd.trans (mS a))
def cj (z R:W):N9:=by exact(zs 1 R).filter (bh z)
def bw (z R:W):N9:=by exact(zs 1 R).filter fun n=>dm n∧bh z n
def eO (n:W):Σ _a:W,W:=⟨aU n,bz n⟩
lemma vi:Ef eO (Set.Ici 1:Set W):=by
 intro m hm n hn hpair;change 1<= m at hm;change 1<=n at hn;have a:m≠0:=by omega
 have b:n≠0:=by omega
 have d:aU m=aU n:=Ct Sigma.fst hpair;have c:bz m=bz n:=by simpa[eO] using Ct Sigma.snd hpair
 rw[<-dV a,<-dV b,d,c]
lemma uT (z R:W):(bw z R).card<=∑a∈cj z (zI R),a.divisors.card:=by
 let A:=cj z (zI R);let T:=A.sigma fun a=>dv0 a;calc
  (bw z R).card<=T.card:=by
   apply Ga eO
   ·intro n hn;change n∈bw z R at hn;rw[bw,yS,zo] at hn;change eO n∈A.sigma (fun a=>dv0 a);rw[Finset.mem_sigma];have b:n≠0:=by omega
    refine⟨?_,?_⟩
    ·change aU n∈cj z (zI R);rw[cj,yS,zo];exact⟨⟨hY n,mT b hn.1.2⟩,mU b hn.2.2⟩
    ·rw[BM];exact⟨mQ b hn.2.1,(hY n).ne'⟩
   ·apply vi.mono;intro n hn;change n∈bw z R at hn;rw[bw,yS,zo] at hn;exact hn.1.1
  _=∑a∈cj z (zI R),a.divisors.card:=by simp[T,A]
lemma uU {z R L:W}(d:1<z)(c:R<z^(L+1)):(bw z R).card<=zI R*2^L:=by
 let A:=cj z (zI R);calc _<=∑a∈A,a.divisors.card:=(uT z R)
  _<=∑_a∈A,2^L:=by apply zc;intro a ha;have b:=ha;change a∈cj z (zI R) at b;rw[cj,yS,zo] at b;apply gK d (by omega) b.2;exact DW (b.1.2.trans (Nat.sqrt_le_self R)) c
  _=A.card*2^L:=by simp
  _<=zI R*2^L:=by gcongr;dsimp[A];exact zA (by intro a ha;rw[cj,yS] at ha;exact ha.1) |>.trans (by simp)
section
variable {ι:Type*}[Cv ι][Dc ι]
lemma ux {A:Iz ι}{U:N9}{z:W}(a:∀u∈U,bh z u){s:ι->W}(b:s∈aT A U):bh z (∏i:ι,s i):=by intro p hp hpz hpProd;obtain⟨i,_hi,hpi⟩:=(hp.prime.dvd_finsetProd_iff s).mp hpProd;exact a (s i) (eL b i) p hp hpz hpi
lemma uv {A:Iz ι}{U:N9}{z T:W}(c:∀u∈U,0<u)(a:∀u∈U,u<=T)(d:∀u∈U,bh z u){s:ι->W}(b:s∈aT A U):(∏i:ι,s i)∈bw z (T^yU ι):=by rw[bw,yS,zo];exact⟨⟨uw c b,uu a b⟩,uy c b,ux d b⟩
lemma uz (A:Iz ι)(U:N9){z T L:W}(e:1<z)(h:∀u∈U,0<u)(a:∀u∈U,u<=T)(g:∀u∈U,bh z u)(d:T^yU ι<z^(L+1)):(aT A U).card<=zI (T^yU ι)*2^L*(2^L)^yU ι:=by
 let R:=T^yU ι;let Q:=bw z R;let P:(ι->W)->W:=fun s=>∏i:ι,s i
 calc _=∑N∈Q,((aT A U).filter (fun s=>P s=N)).card:=FO (by intro s hs;exact uv h a g hs)
  _<=∑_N∈Q,(2^L)^yU ι:=by apply zc;intro N hN;have c:=hN;change N∈bw z R at c;rw[bw,yS,zo] at c;exact(uA A U (by omega)).trans (As (by apply gK e (by omega) c.2.2;exact DW c.1.2 d) (yU ι))
  _=Q.card*(2^L)^yU ι:=by simp
  _<=(zI R*2^L)*(2^L)^yU ι:=by gcongr;exact uU e d
  _=zI (T^yU ι)*2^L*(2^L)^yU ι:=by rfl
end
lemma vh (T ell:W):zI (T^(2*ell))=T^ell:=by rw[show T^(2*ell)=(T^ell)^2 by rw[<-CT];congr 1;omega];exact Nat.sqrt_eq' _
open Finset Nat Real
namespace au
lemma mL:∃C:O,0<C∧∃N:W,∀t:W,N<=t->(zx t:O)<=C*t/yO t:=by
 obtain⟨x,hx⟩:=Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=(1:O)) (by norm_num));obtain⟨N,hxN⟩:=exists_nat_ge x;refine⟨yO 4+1,?_,N,?_⟩
 ·positivity
 ·intro t hNt;simpa only[Nat.floor_natCast] using hx (t:O) (hxN.trans (mod_cast hNt))
lemma gx (t:W):zx t<=t:=by rw[<-BO];calc _<=(zs 1 t).card:=by apply zA;intro p hp;exact zo.mpr ⟨(Bj hp).one_lt.le,(zJ.mp hp).1⟩
 _<=t:=by simp
lemma hU:∃C:O,0<C∧∀t:W,2<=t->(zx t:O)<=C*t/yO t:=by
 obtain⟨C,hC,N,ba⟩:=mL;let a:=C+yO (N+1:W)+1;have d:0<a:=by positivity
 refine⟨a,d,?_⟩;intro t ht;have e:0<yO t:=(zy (by exact_mod_cast(show 1<t by omega)))
 by_cases hNt:N<=t
 ·have c:C<=a:=by dsimp[a];have b:=Av (N+1);linarith
  exact(ba t hNt).trans (by apply(EM e).2;exact Cu c (by positivity))
 ·have h:t<=N:=by omega
  have i:yO t<=yO (N+1:W):=by
   apply Real.strictMonoOn_log.monotoneOn
   ·exact Set.mem_Ioi.mpr (by positivity)
   ·exact Set.mem_Ioi.mpr (by positivity)
   ·exact_mod_cast(show t<=N+1 by omega)
  have j:yO t<=a:=by dsimp[a];linarith
  have f:(zx t:O)<=t:=mod_cast gx t;refine f.trans ?_;apply(CS e).2;nlinarith
def aq (z j:W):N9:=by exact(yY z).filter fun p=>zt 2 p=j
lemma vC (z j:W):(∑p∈aq z j,(1:O)/p)<=(aq z j).card/(2:O)^j:=by
 calc
  (∑p∈aq z j,(1:O)/p)<=∑_p∈aq z j,(1:O)/(2:O)^j:=by
   apply zc;intro p hp;have b:=yS.mp (show p∈(yY z).filter (fun q=>zt 2 q=j) by simpa[aq] using hp);have d:2^j<=p:=by rw[<-b.2];exact j15 2 ((Bj b.1).ne_zero)
   exact Ej (by positivity) (mod_cast d)
  _=(aq z j).card/(2:O)^j:=by simp[Dq]
lemma lF (z j:W):(aq z j).card<=zx (2^(j+1)):=by rw[<-BO];apply zA;intro p hp;rw[aq,yS] at hp;rw[zJ];refine⟨?_,Bj hp.1⟩;have a:p<2^(zt 2 p).succ:=j11 (by omega) p;grind
lemma vD (z j:W):(∑p∈aq z j,(1:O)/p)<=(zx (2^(j+1)):O)/(2:O)^j:=by
 refine(vC z j).trans ?_;apply Ek
 ·exact_mod_cast lF z j
 ·positivity
lemma ue {C:O}(g:0<C)(c:∀t:W,2<=t->(zx t:O)<=C*t/yO t){j:W}(e:1<=j):(zx (2^(j+1)):O)/(2:O)^j<=(2*C/yO 2)*(j:O)⁻¹:=by
 have f:0<yO 2:=zy (by norm_num)
 have h:(0:O)<j+1:=by positivity
 have b:=c (2^(j+1)) (by grind);calc _<=(C*(2^(j+1):W)/yO (2^(j+1):W))/(2:O)^j:=by apply Ek b;positivity
  _=(2*C/yO 2)*((j+1:W):O)⁻¹:=by rw[show ((2^(j+1):W):O)=(2:O)^(j+1) by norm_cast,zT,CZ];push_cast;field_simp
  _<=(2*C/yO 2)*(j:O)⁻¹:=by
   apply Cs
   ·exact inv_anti₀ (mod_cast (show 0<j by omega)) (by norm_num)
   ·positivity
end au
namespace W7
def dT (b a medium:W):Iz (W×W):=by exact((yY medium).product (yY medium)).filter fun qr=>b<qr.2∧qr.2<qr.1∧qr.1<a*qr.2
def bY (b a medium:W):O:=∑qr∈dT b a medium,(1:O)/(qr.1*qr.2:W)
lemma mf (c b medium:W):bY c b medium=∑q∈yY medium,(1:O)/q*∑r∈(yY medium).filter (fun r=>c<r∧r<q∧q<b*r),(1:O)/r:=by
 unfold bY dT;rw[Ai];rw[show (∑a∈(yY medium).product (yY medium),if c<a.2∧a.2<a.1∧a.1<b*a.2 then (1:O)/(a.1*a.2:W) else 0)=∑q∈yY medium,∑r∈yY medium,if c<r∧r<q∧q<b*r then (1:O)/(q*r:W) else 0 by exact FW _ _ _];apply yT rfl;intro q hq;rw[zf];rw[Ai];apply yT rfl;intro r hr;by_cases h:c<r∧r<q∧q<b*r
 ·simp only[Cz h];push_cast;field_simp
 ·simp[h]
lemma kc (z:W)(J:N9):(↑J:Set W).PairwiseDisjoint (au.aq z):=by intro i hi j hj hij;change Disjoint (au.aq z i) (au.aq z j);rw[Fq];intro p hpi hpj;rw[au.aq,yS] at hpi hpj;omega
lemma kF {C:O}(b:0<C)(c:∀t:W,2<=t->(zx t:O)<=C*t/yO t){z j:W}(a:1<=j):(∑p∈au.aq z j,(1:O)/p)<=(2*C/yO 2)*(j:O)⁻¹:=(au.vD z j).trans (au.ue b c a)
def cl (R G a:W):N9:=(zs R a).filter fun jr=>a<=jr+G+1
lemma lx (R G a:W):(cl R G a).card<=G+2:=by calc _<=(zs (a-(G+1)) a).card:=by apply zA;intro jr hjr;rw[cl,yS,zo] at hjr;grind
 _<=G+2:=by simp;omega
lemma mc {e b medium R G q:W}(k:2^R<=e)(g:b<=2^G):(yY medium).filter (fun r=>e<r∧r<q∧q<b*r)⊆(cl R G (zt 2 q)).biUnion (au.aq medium):=by
 intro r hr;rw[yS] at hr;have n:=(Bj hr.1).ne_zero;let a:=zt 2 r;let f:=zt 2 q;have l:a<=f:=j10 (Fd hr.2.2.1);have i:=by calc q<b*r:=hr.2.2.2
   _<=2^G*r:=zD r g
   _<2^G*2^(a+1):=(FN (show 0<2^G by positivity)).2 (by simpa[a] using j11 (by norm_num:1<2) r)
   _=2^(G+(a+1)):=(zzCC 2 G (a+1)).symm
 have d:f<=a+G+1:=by have j:=Nat.log_lt_of_lt_pow' (by omega:G+(a+1)≠0) i;omega
 rw[Bs];refine⟨a,?_,?_⟩
 ·rw[cl,yS,zo];exact⟨⟨(by apply Nat.le_log_of_pow_le (by norm_num);exact k.trans (Fd hr.2.1)),l⟩,d⟩
 ·rw[au.aq,yS];exact⟨hr.1,rfl⟩
lemma mb {C:O}(j:0<C)(o:∀t:W,2<=t->(zx t:O)<=C*t/yO t){d b medium R G q:W}(f:1<=R)(w:2*(G+1)<=R)(k:2^R<=d)(i:b<=2^G)(e:R<=zt 2 q):(∑r∈(yY medium).filter (fun r=>d<r∧r<q∧q<b*r),(1:O)/r)<=2*(2*C/yO 2)*(G+2:W)*(zt 2 q:O)⁻¹:=by
 let a:=zt 2 q;let J:=cl R G a;let A:O:=2*C/yO 2;have y:(0:O)<a:=mod_cast (f.trans e)
 calc _<=∑r∈J.biUnion (au.aq medium),(1:O)/r:=Fn (by simpa[J,a] using mc k i) (by intro r _ _;positivity)
  _=∑jr∈J,∑r∈au.aq medium jr,(1:O)/r:=by rw[Finset.sum_biUnion (kc medium J)]
  _<=∑jr∈J,A*(jr:O)⁻¹:=by
   apply zc;intro jr hjr;have g:R<=jr∧jr<=a∧a<=jr+G+1:=by dsimp[J] at hjr;rw[cl,yS,zo] at hjr;omega
   simpa[A] using kF j o (f.trans g.1)
  _<=∑_jr∈J,2*A*(a:O)⁻¹:=by
   apply zc;intro jr hjr;have g:R<=jr∧jr<=a∧a<=jr+G+1:=by dsimp[J] at hjr;rw[cl,yS,zo] at hjr;omega
   have x:(0:O)<jr:=mod_cast (f.trans g.1);have c:=by
    have v:=by exact(CR (by norm_num:(0:O)<2)).2 (by
      have:(a:O)<=2*(jr:O):=mod_cast (by omega)
      simpa[CI] using this)
    calc _<=((a:O)/2)⁻¹:=inv_anti₀ (by positivity) v
     _=2*(a:O)⁻¹:=by field_simp
   calc _<=A*(2*(a:O)⁻¹):=Cs c (by dsimp[A];positivity)
    _=2*A*(a:O)⁻¹:=by ring
  _=(J.card:O)*(2*A*(a:O)⁻¹):=by simp
  _<=(G+2:W)*(2*A*(a:O)⁻¹):=by gcongr;exact_mod_cast lx R G a
  _=2*(2*C/yO 2)*(G+2:W)*(zt 2 q:O)⁻¹:=by dsimp[A,a];ring
lemma me (b a medium:W):bY b a medium=∑q∈(yY medium).filter (b< ·),(1:O)/q*∑r∈(yY medium).filter (fun r=>b<r∧r<q∧q<a*r),(1:O)/r:=by
 rw[mf,Ai];apply yT rfl;intro q hq;by_cases hsecondQ:b<q
 ·simp only[Cz hsecondQ]
 ·have c:(yY medium).filter (fun r=>b<r∧r<q∧q<a*r)= ∅:=by grind
  rw[c];simp[hsecondQ]
lemma md {c medium R Q:W}(d:2^R<=c)(e:medium<=2^Q):(yY medium).filter (c< ·)⊆(zs R Q).biUnion (au.aq medium):=by
 intro q hq;rw[yS] at hq;have f:=Bj hq.1;have b:R<=zt 2 q:=by apply Nat.le_log_of_pow_le (by norm_num);exact d.trans (Fd hq.2)
 have a:zt 2 q<=Q:=by calc _<=zt 2 (2^Q):=j10 ((zJ.mp hq.1).1.trans e)
   _=Q:=Nat.log_pow (by norm_num) Q
 rw[Bs];refine⟨zt 2 q,zo.mpr ⟨b,a⟩,?_⟩;rw[au.aq,yS];exact⟨hq.1,rfl⟩
lemma mg {C:O}(i:0<C)(l:∀t:W,2<=t->(zx t:O)<=C*t/yO t){e c medium R G Q:W}(g:1<=R)(p:2*(G+1)<=R)(k:2^R<=e)(o:c<=2^G)(w:medium<=2^Q):bY e c medium<=4*(2*C/yO 2)^2*(G+2:W)/R:=by
 let A:O:=2*C/yO 2;let J:=zs R Q;let b:=(yY medium).filter (e< ·);let a:=fun q=>∑r∈(yY medium).filter (fun r=>e<r∧r<q∧q<c*r),(1:O)/r;let F:=fun q=>(1:O)/q*a q;have y:0<=A:=by dsimp[A];positivity
 have v:=by simpa[b,J] using md k w
 have z:(∑j∈J,(((j:O)^2)⁻¹))<=2/(R:O):=by
  have s:J=Finset.Ioo (R-1) (Q+1):=by grind
  rw[s];have d:(((R-1:W):O)+1)=(R:O):=by rw[Ep g];norm_num
  simpa[d] using (ET (α:=O) (R-1) (Q+1))
 rw[me];change(∑q∈b,F q)<=_;calc _<=∑q∈J.biUnion (au.aq medium),F q:=Fn v (by intro q _ _;dsimp[F,a];positivity)
  _=∑jq∈J,∑q∈au.aq medium jq,F q:=by rw[Finset.sum_biUnion (kc medium J)]
  _<=∑jq∈J,2*A^2*(G+2:W)*(((jq:O)^2)⁻¹):=by
   apply zc;intro jq hjq;have n:=by dsimp[J] at hjq;exact zo.mp hjq
   have u:=g.trans n.1;have x:∀q∈au.aq medium jq,a q<=2*A*(G+2:W)*(jq:O)⁻¹:=by
    intro q hq;have m:=by rw[au.aq,yS] at hq;exact hq.2
    have f:R<=zt 2 q:=by simpa[m] using n.1
    have h:=mb i l (medium:=medium) g p k o f;dsimp[a];rw[m] at h;simpa[A] using h
   calc
    (∑q∈au.aq medium jq,F q)<=∑q∈au.aq medium jq,(1:O)/q*(2*A*(G+2:W)*(jq:O)⁻¹):=by apply zc;intro q hq;dsimp[F];exact Cs (x q hq) (by positivity)
    _=(∑q∈au.aq medium jq,(1:O)/q)*(2*A*(G+2:W)*(jq:O)⁻¹):=by rw[Ah]
    _<=(A*(jq:O)⁻¹)*(2*A*(G+2:W)*(jq:O)⁻¹):=by gcongr;simpa[A] using kF i l u
    _=2*A^2*(G+2:W)*(((jq:O)^2)⁻¹):=by rw[<-inv_pow];ring
  _=(2*A^2*(G+2:W))*(∑jq∈J,(((jq:O)^2)⁻¹)):=by rw[zf]
  _<=(2*A^2*(G+2:W))*(2/(R:O)):=by gcongr
  _=4*(2*C/yO 2)^2*(G+2:W)/R:=by dsimp[A];ring
end W7
end
end Erdos387
namespace S9
open Finset Real
lemma kH (x Q b k w:W)(E:12<=k)(C:2*k<w)(F:(1000:O)*k<=log w)(a:L9)(m:a.Pairwise (·> ·))(e:∀p∈a,ze p∧w<p∧zm Q p)(B:0<Q)(z D:O)(l:(w:O)<z)(h:∀p∈a,(p:O)<=z)(u:1<=D)(i:z<=D)(N:400*(k:O)^2+2<=log D/log z):let A:=(yZ x (2*x)).filter fun n=>n≡b [MOD Q]
 ((A.filter fun n=>∀p∈a,¬ n % p<k).card:O)<=((x:O)/Q)*(2*Ck k a)+(k:O)^(k^4)*D*D^(1/4:O):=by
 intro A;let β:O:=400*(k:O)^2;have bb p (hp:p∈a):=(e p hp).1;have j:=dh m;let c:W->W->O:=fun n d=>if∀q∈pf0 d,n % q<k then 1 else 0;let f:=fun d=>∑n∈A,c n d;let R:=fun d=>f d-((x:O)/Q)*aA k d;have o:((A.filter fun n=>∀p∈a,¬ n % p<k).card:O)<=ab true β D a f:=by
  rw[show ab true β D a f=∑n∈A,ab true β D a (c n) from ks A true β D a c,<-Bv];apply zc;intro n _;calc _=_:=by split_ifs<;>rfl
   _<=_:=((ku β a (fun p=>n % p<k) bb j).1 D)
   _=_:=by grind
 have H:f=fun d=>((x:O)/(Q:O))*aA k d+R d:=by ext d;dsimp only[R];ring
 have v:ab true β D a f=((x:O)/(Q:O))*ab true β D a (aA k)+ab true β D a R:=by rw[H,gB,eN]
 have K:=by
  have s:=gH true β D a R;rw[dO true β D a _ bb j] at s;have r:∑d∈al true β D a,|R d|<=∑d∈al true β D a,(k:O)^d.primeFactors.card:=by
   apply zc;intro d hd;obtain⟨_,hd_pf⟩:=gm true β D a bb d hd;have y:f d=(((yZ x (2*x)).filter (fun n=>n≡b [MOD Q]∧∀p∈pf0 d,n % p<k)).card:O):=by dsimp only[f,c,A];rw[Bv,Finset.filter_filter]
   dsimp only[R];rw[y];apply gR x Q b k d B (by omega);intro p hp;obtain⟨Ch,hpw,_⟩:=e p (hd_pf p hp);exact⟨Ch,by omega,(e p (hd_pf p hp)).2.2⟩
  rw[<-dO true β D a (fun d=>(k:O)^d.primeFactors.card) bb j] at r;exact(s.trans r).trans (kr true k (by omega) β D (by dsimp[β];positivity) u a bb m (fun p hp=>(h p hp).trans i))
 have M:=(kx k w E C F (ln0 a) a CX m (fun p hp=>⟨(e p hp).1,(e p hp).2.1⟩) z D (by linarith) l h).1 (by linarith);have L:=bs k a (fun p hp=>by have:=(e p hp).2.1;omega);have t:Z β (log D/log z)<=1:=by apply Real.exp_le_one_iff.mpr;dsimp[β];linarith
 rw[v] at o;exact o.trans (CP (Cs (by nlinarith) (by positivity)) (abs_le.mp K).2)
end S9
namespace Erdos387H2
open Finset OMA.R_Erdos387_erdos_387_R1
lemma vG {B n k L:W}{g u:F9 k}(i:Fin k)(x:2*k<=n)(q:∀j,B<=g j)(t:∏j,g j=k.factorial)(e:∀j:Fin k,g j∣n-j)(f:∀j:Fin k,u j∣(n-j)/g j)(w:n< B*(∏j,u j))(o:(∏j,u j)<=n)(c:L< u i)(v:CD (n.choose k)):let D:=∏j∈univ.erase i,u j
 ∃m:W,n-i=g i*(u i*m)∧0< m∧m< D∧D<=2*g i*m∧(L+1)*D<=n∧zm m D∧m*D∣n.choose k:=by
 intro D;obtain⟨m,hm⟩:=f i;have l:u i*D=∏j,u j:=AI _ _ (zC i);have a:=hm▸(j13 (e i)).symm;have p:=i.isLt;have d:m< D:=by by_contra! h;rw[<-l] at w;have H:B*(u i*D)<= g i*(u i*m):=zV (q i) (zv _ h);omega
 have b:=l.trans_le o;have r:D<=2*g i*m:=by apply Nat.le_of_mul_le_mul_left _ (show 0< u i by omega);grind
 have H:m*D∣n.choose k:=by rw[cofactorization n k g t e,<-AI univ (fun j:Fin k=>(n-j)/g j) (zC i)];exact FX (hm ▸ Ei _ _) (GB _ _ fun j _=>f j)
 exact⟨m,a,(by grind),d,r,(zD D c).trans b,GC (v.squarefree_of_dvd H),H⟩
end Erdos387H2
namespace Erdos387.InverseRational
open Finset
def bp {p:W}[Co p](pole:Cn p):Cq (Cn p×Cn p)->Iz (Cn p)
 | []=>{pole}
 | t::rest=>((bp pole rest).image (·-t.1))∪ ((bp pole rest).image (·-t.2))
lemma mr {p:W}[Co p](pole:Cn p)(s:Cq (Cn p×Cn p)):(bp pole s).card<=2^(ln0 s):=by induction s with
 | nil=>simp[bp]
 | cons t s ih=>calc _<=_:=FQ _ _
  _<=_:=CP (card_image_le.trans ih) (card_image_le.trans ih)
  _=_:=by simp[CZ];omega
lemma tU {p:W}[Co p]{c pole:Cn p}(a:c≠0)(s:Cq (Cn p×Cn p)):o (aR (bN c pole) s)⊆bp pole s:=by induction s with
 | nil=>simp[aR,gt a,bp]
 | cons t s ih=>apply(ke _ _ _).trans;rw[gu,gu];exact union_subset_union (image_mono _ ih) (image_mono _ ih)
lemma tF {p:W}[Co p][Cp (ze p)]{c pole:Cn p}(e:c≠0)(s:Cq (Cn p×Cn p))(h:∀t∈s,t.1≠t.2)(i:2^(ln0 s)<p):‖∑x:Cn p,if x∈bp pole s then 0 else yP (bR (fun y=>c*(y-pole)⁻¹) s x)‖<=((2*2^(ln0 s)-1:W):O)*yV p+(2:O)^(ln0 s):=by
 let a:=aR (bN c pole) s;let f:=fun x=>yP (ag a x);let P:=o a;let R:=bp pole s;have g:P⊆R:=tU e s;have b:ag (bN c pole)=fun y=>c*(y-pole)⁻¹:=by funext y;simpa[sub_eq_add_neg,Ea] using vd c (-pole) y
 have d (x):ag a x=bR (fun y=>c*(y-pole)⁻¹) s x:=by rw[<-b];exact vb _ _ _
 simp_rw[<-d];change ‖∑x:Cn p,if x∈R then 0 else f x‖<=_;have j (x:Cn p):(if x∈R then 0 else f x)=(if x∈P then 0 else f x)-(if x∈R \ P then f x else 0):=by grind
 simp_rw[j];rw[Bt];apply(EC _ _).trans;apply CP (tE e s h i);rw[<-Ai,nX,univ_inter];apply(CK _ _).trans;simp only[f,Y9.go,An,CG,zzCU];exact_mod_cast(zA (sdiff_subset:R \ P⊆R)).trans (mr pole s)
end Erdos387.InverseRational
namespace Erdos387H2
open Finset Real S9
open Erdos387.W7
lemma lN:∃C:O,0<C∧∀(k:W),3<=k->∀(N:W),1<=N->bY ((2^N)^(300*k^99)) ((2^N)^(600*k^96)) ((2^N)^(202*k^100))<=C/(k:O)^3:=by
 obtain⟨H,hH,hπ⟩:=Erdos387.au.hU;let A:=4*(2*H/log 2)^2;refine⟨3*A,by dsimp[A];positivity,?_⟩;intro k hk N hN;let J:=N*(300*k^96);have e:2<=J:=by have g:1<=k^96:=DX (by omega);dsimp[J];nlinarith
 have h:=((by norm_num:8<=3^3).trans (As hk 3))
 have a:N*(300*k^99)=J*k^3:=by dsimp[J];ring
 have b:N*(600*k^96)=2*J:=by dsimp[J];ring
 simp only[<-CT];refine(mg hH hπ (R:=N*(300*k^99)) (G:=N*(600*k^96)) (Q:=N*(202*k^100)) (by rw[a];nlinarith) (by rw[a,b];nlinarith) CX CX CX).trans ?_;rw[a,b];change A*((2*J+2:W):O)/((J*k^3:W):O)<=_;push_cast;have d:(2:O)<=J:=mod_cast e
 have f:0<=A:=by dsimp[A];positivity
 have c:0<(k:O)^3:=by positivity
 apply(DU (jd (by linarith) c) c).2;nlinarith[CE (CE f (sub_nonneg.mpr d)) c.le]
def io (x Q b k:W)(a:L9):N9:=((yZ x (2*x)).filter fun n=>n≡b [MOD Q]).filter fun n=>∀p∈a,¬ n % p<k
def dp (S:N9)(k a V U:W):=S.filter fun n=>∃qr∈dT a V U,∃i j:Fin k,n≡i.val [MOD qr.1]∧n≡j.val [MOD qr.2]
lemma lM (x Q b k w d V U:W)(Y:12<=k)(X:2*k<w)(Z:(1000:O)*k<=log w)(e:L9)(T:e.Pairwise (·> ·))(H:∀p∈e,ze p∧w<p∧zm Q p)(R:0<Q)(g:∀q:W,ze q->d<q->zm Q q)(z D:O)(y:(w:O)<z)(l:∀p∈e,(p:O)<=z)(B:z<=d)(G:1<=D)(v:z<=D)(M:400*(k:O)^2+2<=log D/log z):((dp (io x Q b k e) k d V U).card:O)<=(k:O)^2*(((x:O)/Q)*(2*Ck k e)*bY d V U+(U:O)^2*((k:O)^(k^4)*D*D^(1/4:O))):=by
 let P:=dT d V U;let I:Iz (Fin k×Fin k):=univ;let S:=io x Q b k e;let C:=fun (qr:W×W)(ij:Fin k×Fin k)=>S.filter fun n=>n≡ij.1.val [MOD qr.1]∧n≡ij.2.val [MOD qr.2];let A:=((x:O)/Q)*(2*Ck k e);let L:=(k:O)^(k^4)*D*D^(1/4:O);have K (qr:W×W)(hqr:qr∈P)(ij:Fin k×Fin k):((C qr ij).card:O)<=A*(1/((qr.1*qr.2:W):O))+L:=by
  obtain⟨hp,hW,hrq,_⟩:=yS.mp hqr;obtain⟨hq,hr⟩:=BR.mp hp;have o:=(zJ.mp hq).2;have r:=(zJ.mp hr).2;have h:=(Ap o r).mpr hrq.ne';have E:=(g _ o (hW.trans hrq)).mul_right (g _ r hW);let c:=zu h ij.1.val ij.2.val;let a:=zu E b c.val;have f:C qr ij⊆io x (Q*(qr.1*qr.2)) a.val k e:=by intro n hn;obtain⟨hn,h1,h2⟩:=yS.mp hn;obtain⟨hn,rough⟩:=yS.mp hn;obtain⟨hx,hb⟩:=yS.mp hn;refine yS.mpr ⟨yS.mpr ⟨hx,(Ag E).mp ⟨hb.trans a.property.1.symm,?_⟩⟩,rough⟩;exact((Ag h).mp ⟨h1.trans c.property.1.symm,h2.trans c.property.2.symm⟩).trans a.property.2.symm
  let J:=(Q*(qr.1*qr.2));have F (p)(hm:p∈e):ze p∧w<p∧zm J p:=by obtain⟨pp,wp,Qp⟩:=H p hm;have pW:p<=d:=mod_cast (l p hm).trans B;exact⟨pp,wp,Qp.mul_left (((Ap o pp).mpr (by omega)).mul_left ((Ap r pp).mpr (by omega)))⟩
  have u:=kH x J a.val k w Y X Z e T F (zH R (zH o.pos r.pos)) z D y l G v M;calc _<=((io x J a.val k e).card:O):=mod_cast zA f
   _<=_:=u
   _=_:=by grind
 have f:dp S k d V U⊆P.biUnion (fun qr=>I.biUnion (C qr)):=by intro n hn;obtain⟨hn,qr,hqr,i,j,hi,hj⟩:=yS.mp hn;exact Bs.mpr ⟨qr,hqr,Bs.mpr ⟨(i,j),zC _,yS.mpr ⟨hn,hi,hj⟩⟩⟩
 have N:P.card<=U^2:=by have u:=zA (il (s:=(yY U)×ˢ (yY U)) (fun qr=>d<qr.2∧qr.2<qr.1∧qr.1<V*qr.2));rw[card_product,BO] at u;exact u.trans (by simpa[Eh] using zV (Erdos387.au.gx U) (Erdos387.au.gx U))
 have m:=(zA f).trans (card_biUnion_le.trans (zc fun qr _=>jt (s:=I) (t:=C qr)));calc _<=∑qr∈P,∑ij∈I,((C qr ij).card:O):=mod_cast m
  _<=∑qr∈P,∑_ij∈I,(A*(1/((qr.1*qr.2:W):O))+L):=zc fun qr hqr=>zc fun ij _=>K qr hqr ij
  _=(k:O)^2*(A*bY d V U+P.card*L):=by simp only[I,An,card_univ,Fintype.card_prod,FZ,CG,Be,<-zf,AS];simp[bY,P,Eh]
  _<=_:=by change _<=(k:O)^2*(A*_+(U:O)^2*L);gcongr;exact_mod_cast N
open Finset Erdos387.W7
lemma az {S:N9}{n k T U V a:W}(p:n∈S)(s:k<=n)(x:1<=a){g u f q:F9 k}(w:∀l:Fin k,u l∣(n-l)/g l)(r:∀l:Fin k,g l∣n-l)(o:∀l,u l=f l*q l∧f l<=T^3∧(q l=1∨ze (q l)∧T<q l))(i j:Fin k)(v:a<q j)(m:q j<q i)(c:q i<=U)(b:q i<V*q j):n∈dp S k a V U:=by
 have e (l:Fin k)(h:1<q l):ze (q l):=((o l).2.2.resolve_left h.ne').1;have d (l:Fin k):n≡l.val [MOD q l]:=by exact((AP (l.isLt.le.trans s)).mpr (((o l).1▸FY _ _).trans ((w l).trans (BP (r l))))).symm
 refine yS.mpr ⟨p,(q i,q j),yS.mpr ⟨BR.mpr ⟨?_,?_⟩,v,m,b⟩,i,j,d i,d j⟩
 ·exact zJ.mpr ⟨c,e i (by omega)⟩
 ·exact zJ.mpr ⟨m.le.trans c,e j (by omega)⟩
end Erdos387H2
namespace Erdos387
section
open Finset
def bv (n z:W):Ii:=if bh z n then 1 else 0
lemma uV {n p:W}(j:0<n)(b:ze p)(d:p∣n):bh p (n/p)↔p=mf0 n:=by
 have f:n≠1:=by rintro rfl;exact b.not_dvd_one d
 have e:=BQ f;have g:=AD n;have i:=zzEF b.two_le d;constructor
 ·intro h;by_contra ne;have a:mf0 n<p:=by omega
  have c:mf0 n∣n/p*p:=by rwa [AL d]
  rcases e.dvd_mul.mp c with hq|hq
  ·exact h _ e a hq
  ·exact ne ((AX e b).mp hq).symm
 ·rintro rfl q hq a hdiv;have:=zzEF hq.two_le (hdiv.trans (BP g));omega
lemma yN (n w z:W)(d:0<n)(g:w<=z):bv n z=bv n w -∑p∈(zq w z).filter (fun p=>ze p∧p∣n),bv (n/p) p:=by
 let P:=(zq w z).filter (fun p=>ze p∧p∣n);have b:(∑p∈P,bv (n/p) p)=if (mf0 n)∈P then (1:Ii) else 0:=by calc
   _=∑p∈P,if p=mf0 n then (1:Ii) else 0:=by apply yT rfl;intro p hp;obtain⟨_,hp,hd⟩:=yS.mp hp;simp only[bv,uV d hp hd]
   _=_:=by simp
 change _=_-∑p∈P,_;rw[b];by_cases h1:n=1
 ·subst n;have e:1∉P:=fun h=>Nat.not_prime_one (yS.mp h).2.1;have f (v:W):bh v 1:=fun _ hp _=>hp.not_dvd_one;simp only[bv,f,if_true,Nat.minFac_one,CA e,DV]
 ·have c:=BQ h1;have a (v:W):bh v n↔v<=mf0 n:=by
   constructor
   ·intro h;by_contra! lt;exact h _ c lt (AD n)
   ·intro le p hp lt hd;have:=zzEF hp.two_le hd;omega
  simp only[P,yS,Aw,c,AD,and_true,bv,a];split_ifs<;>omega
def dQ (R r n z:W):Ii×Ii:=(1,0)-∑p∈(range z).filter (fun p=>ze p∧p∣n),if p<z∧r*p<=R then dQ R (r*p) (n/p) p else (0,bv (n/p) p)
termination_by z
decreasing_by omega
lemma aL (R r n z:W)(a:0<n):(dQ R r n z).1+(dQ R r n z).2=bv n z:=by
 induction z using zzFG generalizing r n with
 | h z ih=>
  rw[dQ,yN n 0 z a (zM _)];simp only[Nat.Ico_zero_eq_range];let P:=(range z).filter (fun p=>ze p∧p∣n);let F:=fun p=>if p<z∧r*p<=R then dQ R (r*p) (n/p) p else (0,bv (n/p) p);have c:bv n 0=1:=by simp[bv,bh]
  change((1,0)-∑p∈P,F p).1+((1,0)-∑p∈P,F p).2=_-_;rw[c];simp only[Prod.fst_sub,Prod.snd_sub,Prod.fst_sum,Prod.snd_sum,zero_sub];have b:(∑p∈P,(F p).1)+(∑p∈P,(F p).2)=∑p∈P,bv (n/p) p:=by
   rw[<-AS];apply yT rfl;intro p hp;obtain⟨h,pp,hd⟩:=yS.mp hp;dsimp[F];split_ifs
   ·exact ih p (zN.mp h) (r*p) (n/p) (Nat.div_pos (Az a hd) pp.pos)
   ·simp
  linarith
def ck (z T:W):N9:=by exact(zs 1 T).filter (bh z)
lemma dK {z T m:W}:m∈ck z T↔0< m∧m<=T∧bh z m:=by rw[ck,yS,zo];grind
def dR (z T:W):O:=∑m∈ck z T,(1:O)/m
open Finset Real
namespace RoughHarmonic
def dx (z A U:W):N9:=by exact(yZ A U).filter (bh z)
lemma dJ {z A U m:W}:m∈dx z A U↔A< m∧m<=U∧bh z m:=by simp[dx,ny]
def dN (z U:W):Iz (W×W):=by exact(ck z (U/z)).biUnion fun a=>((yY (U/a)).filter fun p=>z<=p).image fun p=>(a,p)
private theorem sS {z A U m:W}(l:0< z)(o:1<=A)(h:m∈dx z A U):(m/mf0 m,mf0 m)∈dN z U:=by
 rw[dJ] at h;obtain⟨hAm,hmU,aC⟩:=h;have n:m≠1:=by omega
 have k:0< m:=by omega
 let p:=mf0 m;let a:=m/p;have g:=BQ n;have b:=AD m;have f:=AL b;have e:z<=p:=by by_contra hnot;exact aC p g (Nat.lt_of_not_ge hnot) b
 have i:=Nat.div_pos (Az k b) g.pos;have d:a<=U/z:=by
  apply(Bi l).2;calc a*z<=a*p:=zv a e
   _=m:=f
   _<=U:=hmU
 have j:bh z a:=by intro q hq hqz hqa;exact aC q hq hqz (hqa.trans (BP b))
 have c:p<=U/a:=by apply(Bi i).2;grind
 change(a,p)∈dN z U;rw[dN,Bs];refine⟨a,?_,?_⟩
 ·rw[dK];exact⟨i,d,j⟩
 ·rw[Af];refine⟨p,?_,rfl⟩;rw[yS,zJ];exact⟨⟨c,g⟩,e⟩
private theorem sT {z A U:W}(e:1<=A):Ef (fun m:W=>(m/mf0 m,mf0 m)) (dx z A U:Set W):=by
 intro m hm n hn heq;have f:=(dJ.mp hm);have c:=(dJ.mp hn);have g:m≠1:=by omega
 have d:n≠1:=by omega
 calc m=(m/mf0 m)*mf0 m:=(AL (AD m)).symm
  _=(n/mf0 n)*mf0 n:=by grind
  _=n:=AL (AD n)
lemma lH {z A U:W}(e:0<z)(b:1<=A):(dx z A U).card<=∑a∈ck z (U/z),((yY (U/a)).filter fun p=>z<=p).card:=by
 let f:W->W×W:=fun m=>(m/mf0 m,mf0 m);have d:((dx z A U).image f).card=(dx z A U).card:=Finset.card_image_of_injOn (sT b);have c:(dx z A U).image f⊆dN z U:=by intro ap hap;rw[Af] at hap;obtain⟨m,hm,rfl⟩:=hap;exact sS e b hm
 calc (dx z A U).card=((dx z A U).image f).card:=d.symm
  _<=(dN z U).card:=zA c
  _<=∑a∈ck z (U/z),(((yY (U/a)).filter fun p=>z<=p).image fun p=>(a,p)).card:=(Finset.card_biUnion_le)
  _=∑a∈ck z (U/z),((yY (U/a)).filter fun p=>z<=p).card:=by apply yT rfl;intro a ha;rw[zzFP];intro p q hpq;exact Ct Prod.snd hpq
lemma lE {C:O}{N z U a:W}(c:0<C)(m:∀t:W,N<=t->(zx t:O)<=C*t/yO t)(b:N<=z)(n:2<=z)(o:0<a):((((yY (U/a)).filter fun p=>z<=p).card:W):O)<=C*((U:O)/a)/yO z:=by
 by_cases hzt:z<=U/a
 ·have l:((yY (U/a)).filter fun p=>z<=p).card<=zx (U/a):=by calc ((yY (U/a)).filter fun p=>z<=p).card<=(yY (U/a)).card:=Finset.card_filter_le _ _
    _=zx (U/a):=BO _
  have f:((((yY (U/a)).filter fun p=>z<=p).card:W):O)<=(zx (U/a):O):=mod_cast l
  have g:=m (U/a) (b.trans hzt);have d:0<yO (z:O):=by apply zy;exact_mod_cast(show 1<z by omega)
  have i:yO (z:O)<=yO (U/a:W):=by gcongr
  have h:((U/a:W):O)<=(U:O)/a:=Nat.cast_div_le;have j:C*(U/a:W)/yO (U/a:W)<=C*(U/a:W)/yO z:=(DM (CE c.le (by positivity)) d i)
  have k:C*(U/a:W)/yO z<=C*((U:O)/a)/yO z:=by apply(EM d).2;exact Cs h c.le
  exact f.trans (g.trans (j.trans k))
 ·have e:(yY (U/a)).filter (fun p=>z<=p)= ∅:=by ext p;simp only[yS,Bl,iff_false];rintro⟨hp,hzp⟩;exact hzt (hzp.trans (zJ.mp hp).1)
  rw[e];simp only[Finset.card_empty,BB];positivity
lemma lI {C:O}{N z A U:W}(e:0<C)(i:∀t:W,N<=t->(zx t:O)<=C*t/yO t)(b:N<=z)(f:2<=z)(d:1<=A):((dx z A U).card:O)<=(C*(U:O)/yO z)*dR z (U/z):=by
 let R:=ck z (U/z);have h:=lH (z:=z) (A:=A) (U:=U) (by omega) d
 calc _<=∑a∈R,((((yY (U/a)).filter fun p=>z<=p).card:W):O):=(mod_cast h)
  _<=∑a∈R,C*((U:O)/a)/yO z:=by apply zc;intro a haR;exact lE e i b f ((dK.mp haR).1)
  _=(C*(U:O)/yO z)*dR z (U/z):=by unfold dR;change(∑a∈R,C*((U:O)/a)/yO z)=(C*(U:O)/yO z)*∑a∈R,(1:O)/a;rw[zf];apply yT rfl;intro a ha;ring
def eM (z A U:W):O:=∑m∈dx z A U,(1:O)/m
lemma uR {z A U:W}(b:1<=A):eM z A U<=((dx z A U).card:O)/A:=by unfold eM;calc _<=∑_m∈dx z A U,(1:O)/A:=by apply zc;intro m hm;have a:=(dJ.mp hm).1.le;gcongr
 _=((dx z A U).card:O)/A:=by simp only[An,CG];ring
lemma uS {C:O}{N z A U:W}(e:0<C)(h:∀t:W,N<=t->(zx t:O)<=C*t/yO t)(a:N<=z)(f:2<=z)(b:1<=A):eM z A U<=(C*((U:O)/A)/yO z)*dR z (U/z):=by
 have c:=lI (U:=U) e h a f b;have g:=uR (z:=z) (U:=U) b;have i:0<(A:O):=mod_cast (show 0<A by omega)
 have d:=(EM i).2 c;grind
end RoughHarmonic
lemma kA {a b z:W}(e:0<a)(c:a<z)(d:bh z b):zm a b:=Gb fun p hp hpa hpb=>d p hp ((Az e hpa).trans_lt c) hpb
lemma uO (z T:W):(ik (z-1):O)*dR z T<=(ik ((z-1)*T):O):=by
 let A:=zs 1 (z-1);let B:=ck z T;let P:=A×ˢ B;let f:=fun v:W×W=>v.1*v.2;have j:Ef f (P:Set (W×W)):=by rintro⟨a,b⟩ hab ⟨c,d⟩ hcd eqn;obtain⟨ha,hb⟩:=BR.mp hab;obtain⟨hc,hd⟩:=BR.mp hcd;obtain⟨ha,haz⟩:=zo.mp ha;obtain⟨hc,hcz⟩:=zo.mp hc;obtain⟨_,_,hrb⟩:=dK.mp hb;obtain⟨_,_,hrd⟩:=dK.mp hd;change a*b=c*d at eqn;obtain rfl:=Nat.dvd_antisymm ((kA ha (by omega) hrd).dvd_of_dvd_mul_right (eqn▸BL a b)) ((kA hc (by omega) hrb).dvd_of_dvd_mul_right (eqn.symm▸BL c d));exact Ee rfl (j8 ha eqn)
 have i:P.image f⊆zs 1 ((z-1)*T):=by intro n hn;obtain⟨⟨a,b⟩,h,rfl⟩:=Af.mp hn;obtain⟨ha,hb⟩:=BR.mp h;obtain⟨ha,haz⟩:=zo.mp ha;obtain⟨hb,hbT,_⟩:=dK.mp hb;exact zo.mpr ⟨zH ha hb,zV haz hbT⟩
 simp only[FT,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,dR,DZ];change(∑a∈A,(a:O)⁻¹)*(∑b∈B,(b:O)⁻¹)<=_;calc
  _=∑v∈P,((f v:W):O)⁻¹:=by rw[Ah];simp[P,f,sum_product,zf,CI]
  _=∑n∈P.image f,(n:O)⁻¹:=(jv (f:=fun n:W=>(n:O)⁻¹) j).symm
  _<=_:=Fn i (by intros;positivity)
lemma uQ (z T:W)(b:2<=z):dR z T<=(1+log ((z-1)*T:W))/log z:=by apply(CS (zy (mod_cast b.trans_lt' (by decide:1<2)))).2;have h:=log_add_one_le_harmonic (z-1);rw[show z-1+1=z by omega] at h;rw[CI];exact(Cu h (sum_nonneg (fun _ _=>by positivity))).trans ((uO z T).trans (harmonic_le_one_add_log _))
end
namespace Kloosterman
lemma xQ (M q h:W)[Co M][Co q](c:zm M q)(f:CD q)(d:∀r∈pf0 q,2<r)(b:Cn (M*q))(u:Cn q)(g:Cx u)(e:(zb c b).2=(h:Cn q)*u)(L:Ii)(m:W):‖eG (M*q) b L m‖<=(yO (M*q:W)+(m:O)/(M*q:W))*((4:O)^q.primeFactors.card*yV q*yV (h.gcd q)*M):=by apply tz _ _ _ _ _ (by positivity);intro a;rw[sum_product M q c,CB,e,CN];exact Dn (tO q h f d _ _ (g.mul (jM M q c))) (gp M _ _) (zzCH _) (by positivity)
lemma yM (M d:W)[Co M][Co d](b:zm M d)(a c i:W)(j:a≡c [MOD M])(f:a≡i [MOD d])(h:Ii):yP ((h*a:Ii):Cn (M*d))=yP ((h:Cn M)*((c:Cn M)-(i:Cn M))*(d:Cn M)⁻¹)*yP ((h*i:Ii):Cn (M*d)):=by
 have g:(d:Cn M)⁻¹=(zh M d:Cn M):=by apply FV;have H:=BI M d;rw[b.gcd_eq_one] at H;have e:=Ct (fun x:Ii=>(x:Cn M)) H;push_cast at e;simpa using e.symm
 rw[show h*(a:Ii)=h*(a-i)+h*i by ring,Int.cast_add,Di];congr 1;rw[Q5.kB M d b];push_cast;rw[(Bk a i d).mpr f,(Bk a c M).mpr j,g];simp
lemma aM {k:W}{u:F9 k}{b:W}(i:Fin k)(f:∀j,b≡j.val [MOD u j])(e:∀j,∀p:W,ze p->p∣u j->k<=p):zm (b.dist i.val) (∏j∈yQ.erase i,u j):=by
 apply zm.prod_right;intro j hj;apply Gb;intro p pp hb hjp;have c:=e j p pp hjp;have d:b≡i.val [MOD p]:=by
  rcases jD b i.val with hi|hi
  ·rw[Fe hi] at hb;exact(AP hi).mpr hb
  ·rw[Ff hi] at hb;exact((AP hi).mpr hb).symm
 have H:=((f j).of_dvd hjp).symm.trans d;change j.val % p=i.val % p at H;rw[zO (j.isLt.trans_le c),zO (i.isLt.trans_le c)] at H;exact Bw hj (Fin.ext H)
end Kloosterman
end Erdos387
namespace Erdos387H2
open Filter Real Finset S9
lemma mG (k Z:W)(t:12<=k)(c:O)(u:0<c):∀ᶠ x:W in bg,(((xs k Z x).filter fun n=>¬CD (n.choose k)).card:O)<=c*x/(log x)^k:=by
 let r:O:=((3:O)^k)⁻¹;have i:0<r:=by positivity
 have e:=((Gc (k:O) i).tendsto_div_nhds_zero).comp EG;have l:=e.eventually_lt_const (show 0<c/(4*k) by positivity);have q:=((Gd i).comp EG).eventually_ge_atTop (k:O);filter_upwards [l,q,fd (max 2 k)] with x heps hzlarge hx;change(log (x:O))^(k:O)/(x:O)^r<c/(4*k) at heps;rw[Ay] at heps;change(k:O)<=(x:O)^r at hzlarge;have o:=(Dp ..).trans hx;have j:=(Do ..).trans hx;have g:(1:O)<x:=mod_cast (by omega:1<x)
 have s:=DB (zy g) k;have b:=Ae (show (0:O)<x by linarith) r;let z:=⌈(x:O)^r⌉₊;have f:k<=z:=mod_cast hzlarge.trans (zY _)
 have a:=tv (S:=xs k Z x) (N:=2*x) (z:=z) (by omega) f (by intro n hn;obtain⟨hnI,_,aC⟩:=yS.mp hn;obtain⟨hl,hu⟩:=zZ.mp hnI;exact⟨by omega,hu,fun p hp hd=>Nat.ceil_le.mpr (aC p hp hd)⟩);have d:2*(k:O)*(2*x)/z<=c*x/(log x)^k:=by apply(DM (by positivity) b (zY _)).trans;rw[DU b s];have h:=(En b (show (0:O)<4*k by positivity)).mp heps;nlinarith[Cu h.le (show (0:O)<=x by positivity)]
 push_cast at a;have m:=a.trans d;exact m
lemma xI (k Z:W)(d:12<=k)(g:∀n>k,n≡Z [MOD xz k]->∀p:W,ze p->p<=k->¬p∣n.choose k):∃Q w b:W,0<Q∧2*k<w∧xz k∣Q∧b≡Z [MOD xz k]∧(1000:O)*k<=log w∧(∀p:W,ze p->w<p->zm Q p)∧∀ᶠ x:W in bg,let P:=(zq (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊).filter ze;let S:=(io x Q b k (P.sort (·≥·))).filter (fun n=>CD (n.choose k));let v:=∏p∈P,(1-(k:O)/p)
 S⊆xs k Z x∧aZ k/(log x)^k<=v∧((x:O)/Q)*(v/8)<(S.card:O):=by
 obtain⟨Q,w,b,hQ,hw,hM,hb,cf,hcop,hh⟩:=uI k Z d g;refine⟨Q,w,b,hQ,hw,hM,hb,cf,hcop,?_⟩;let c:=aZ k/(8*Q);filter_upwards [hh,mG k Z d c (Dm (zX _) (by positivity))] with x h hbad;intro P S v;obtain⟨hsub,hdens,hraw,_⟩:=h;let R:=io x Q b k (P.sort (·≥·));have a:R=((yZ x (2*x)).filter (fun n=>n≡b [MOD Q])).filter (fun n=>∀p∈P,¬n % p<k):=by simp[R,io]
 rw[<-a] at hsub hraw;refine⟨(il _ _).trans hsub,hdens,?_⟩;have f:=(show (((R.filter (fun n=>¬CD (n.choose k))).card:W):O)<=_ by exact_mod_cast zA (nY _ hsub)).trans hbad;have o:c*x/(log x)^k<=((x:O)/Q)*(v/8):=by calc _=((x:O)/Q)/8*(aZ k/(log x)^k):=by dsimp[c];ring
  _<=((x:O)/Q)/8*v:=(Cs hdens (show 0<=((x:O)/Q)/8 by positivity))
  _=_:=by ring
 have m:(S.card:O)+((R.filter (fun n=>¬CD (n.choose k))).card:O)=R.card:=mod_cast (card_filter_add_card_filter_not _)
 change((x:O)/Q)*((1/4:O)*v)<_ at hraw;linarith
end Erdos387H2
namespace Erdos387.InverseRational
open Finset
def dk {p:W}(f:Cn p->Ic):Cq (Cn p×Cn p)->Cn p->Ic
 | [],x=>f x
 | t::s,x=>dk f s (x+t.1)*conj (dk f s (x+t.2))
lemma uX {p:W}[Co p](c pole:Cn p)(s:Cq (Cn p×Cn p))(x:Cn p):dk (fun y=>if y=pole then 0 else yP (c*(y-pole)⁻¹)) s x=if x∈bp pole s then 0 else yP (bR (fun y=>c*(y-pole)⁻¹) s x):=by induction s generalizing x with
 | nil=>simp[dk,bp,bR]
 | cons t s ih=>
  have b (a:Cn p):x∈(bp pole s).image (·-a)↔x+a∈bp pole s:=by grind
  simp only[dk,ih,bp,zS,b,bR];split_ifs<;>simp_all[sub_eq_add_neg,Di,EH]
lemma yb {p:W}[Co p][Cp (ze p)]{c pole:Cn p}(b:c≠0)(s:Cq (Cn p×Cn p))(d:∀t∈s,t.1≠t.2)(a:2^(ln0 s)<p):‖∑x:Cn p,dk (fun y=>if y=pole then 0 else yP (c*(y-pole)⁻¹)) s x‖<=((2*2^(ln0 s)-1:W):O)*yV p+(2:O)^(ln0 s):=by simp_rw[uX];exact tF b s d a
end Erdos387.InverseRational
namespace Erdos387H2
open Finset Real S9
lemma yu (x k w:W)(C:12<=k)(B:2*k<w)(E:(1000:O)*k<=log w)(c:L9)(A:c.Pairwise (·> ·))(i:∀p∈c,ze p∧w<p)(z D:O)(h:(w:O)<z)(j:∀p∈c,(p:O)<z)(s:1<=D)(g:z<=D)(u:400*(k:O)^2+2<=log D/log z)(a:L9)(f:a.Nodup)(Q b:W)(o:0<Q)(d:∀p∈c,zm Q p)(m:∀q∈a,ze q∧z<=q∧zm Q q):(((io x Q b k c).filter (fun n=>∀q∈a,n % q<k)).card:O)<=(k:O)^(ln0 a)*(((x:O)/(Q*a.prod:W))*(2*Ck k c)+(k:O)^(k^4)*D*D^(1/4:O)):=by
 induction a generalizing Q b with
 | nil=>simpa[io] using kH x Q b k w C B E c A (fun p hp=>⟨(i _ hp).1,(i _ hp).2,d p hp⟩) o z D h (fun p hp=>(j p hp).le) s g u
 | cons q a ih=>
  obtain⟨pq,hzq,cq⟩:=m q (zr ..);let F:=fun r=>(io x (Q*q) (zu cq b r).val k c).filter (fun n=>∀v∈a,n % v<k);have l:((io x Q b k c).filter (fun n=>∀p∈q::a,n % p<k))⊆(range k).biUnion F:=by intro n hn;obtain⟨hn,hres⟩:=yS.mp hn;obtain⟨hn,hps⟩:=yS.mp hn;obtain⟨hI,hb⟩:=yS.mp hn;let r:=n%q;have e:=(zu cq b r).property;refine Bs.mpr ⟨r,zN.mpr (hres _ (zr ..)),yS.mpr ⟨yS.mpr ⟨yS.mpr ⟨hI,?_⟩,hps⟩,fun p hp=>hres _ (zl _ hp)⟩⟩;exact(Ag cq).mp ⟨hb.trans e.1.symm,(Nat.mod_modEq n q).symm.trans e.2.symm⟩
  have y (r:W):=ih (Ad.mp f).2 (Q*q) (zu cq b r).val (zH o pq.pos) (fun p hp=>(d p hp).mul_left ((Ap pq (i p hp).1).mpr (by grind))) (fun p hp=>by obtain⟨pp,zp,Qp⟩:=m p (zl _ hp);exact⟨pp,zp,Qp.mul_left ((Ap pq pp).mpr (fun eq=>(Ad.mp f).1 (eq▸hp)))⟩);have t:(((io x Q b k c).filter (fun n=>∀q'∈q::a,n % q'<k)).card:O) <=∑r∈range k,((F r).card:O):=mod_cast (zA l).trans jt
  apply t.trans;apply(zc (fun r (_:r∈range k)=>y r)).trans_eq;simp[DY,CN]
end Erdos387H2
namespace Erdos387.RoughHarmonic
open Finset Real
lemma ys:∃C:O,0<C∧∀(z D g a:W),3<=z->0<g->8*g<=D->D<=z^a->(∑m∈(zs 1 D).filter (fun m=>bh z m∧D<=2*g*m),(1:O)/m)<=C*g*(2+(a:O))/log z:=by
 obtain⟨H,hH,ao⟩:=au.hU;refine⟨8*H,by positivity,?_⟩;intro z D g a hz hg hgD hD;let A:=D/(4*g);have j:0<4*g:=by omega
 have i:1<=A:=(Bi j).mpr (by omega);have c:(zs 1 D).filter (fun m=>bh z m∧D<=2*g*m)⊆dx z A D:=by intro m hm;obtain⟨h,hr,hmD⟩:=yS.mp hm;refine dJ.mpr ⟨(Ge j).mpr ?_,(zo.mp h).2,hr⟩;nlinarith[zH hg ((zo.mp h).1)]
 have r:(D:O)/A<=8*g:=by apply(CR (mod_cast i:(0:O)<A)).mpr;have k:=AH D j;have e:=Gf D (4*g);change D % (4*g)+4*g*A=D at e;exact_mod_cast(by nlinarith[zv (4*g) i]:D<=8*g*A)
 have p:1<=log (z:O):=by
  apply Real.le_log_iff_exp_le (by positivity) |>.mpr;have o:(3:O)<=z:=mod_cast hz
  exact Real.exp_one_lt_d9.le.trans (by linarith)
 have q:dR z (D/z)<=2+(a:O):=by
  apply(uQ _ _ (by omega)).trans;apply(CR (by linarith:0<log (z:O))).mpr
  by_cases bH:(z-1)*(D/z)=0
  ·rw[bH];simp;nlinarith[CE (zP (α:=O) a) (by linarith:0<=log (z:O))]
  ·have b:=yX (show (0:O)<((z-1)*(D/z):W) by exact_mod_cast AC bH) (show (((z-1)*(D/z):W):O)<=(z:O)^(a+1) by exact_mod_cast(by rw[CZ,CI (z^a) z];exact zV (by omega) ((j6 _ _).trans hD)));rw[zT] at b;push_cast at b ⊢;linarith
 apply(Fn (f:=fun m:W=>(1:O)/m) c (by intros;positivity)).trans;apply(uS (N:=2) (U:=D) (A:=A) hH ao (by omega:2<=z) (by omega) i).trans;calc
  _<=(H*(8*g)/log z)*(2+(a:O)):=by gcongr;exact sum_nonneg (fun _ _=>by positivity)
  _=_:=by ring
end Erdos387.RoughHarmonic
namespace Erdos387H2
open Finset Erdos387 S9
lemma yz {B n k L z:W}{g u:F9 k}(i:Fin k)(e:2*k<=n)(f:∀j,B<=g j)(r:∏j,g j=k.factorial)(o:∀j:Fin k,g j∣n-j)(t:∀j:Fin k,u j∣(n-j)/g j)(s:n< B*(∏j,u j))(l:(∏j,u j)<=n)(b:L< u i)(d:CD (n.choose k))(a:bh z (n.choose k))(q:k< z):∃m D:W,0< m∧m< D∧D<=2*g i*m∧(L+1)*D<=n∧zm m D∧CD D∧bh z m∧bh z D∧n≡i.val [MOD m]∧∀p∈pf0 D,n % p< k:=by
 obtain⟨m,eqn,hm,hmd,hr,hl,hcop,hd⟩:=vG i e f r o t s l b d;let D:=∏j∈univ.erase i,u j;change m*D∣n.choose k at hd;have c:=(FY D m).trans hd;have H:bh z D:=fun p hp hpz hd=>a p hp hpz (hd.trans c);refine⟨m,D,hm,hmd,hr,hl,hcop,d.squarefree_of_dvd c,fun p hp hpz hpm=>a p hp hpz ((hpm.trans (BL m D)).trans hd),H,?_,?_⟩
 ·apply((AP (by have:=i.isLt;omega:i.val<=n)).mpr ?_).symm;rw[eqn];exact EQ (Ei _ _) _
 ·intro p hp;obtain⟨pp,pd,_⟩:=zK.mp hp;apply kh (by have:=i.isLt;omega) pp _ (pd.trans c);exact q.trans_le (DS (fun h=>H _ pp h pd))
end Erdos387H2
namespace Erdos387
namespace Kloosterman
open Finset Real
lemma yL (h Y:W)(g:h≠0):(∑d∈zs 1 Y,sqrt (h.gcd d))<=(Y:O)*∑r∈dv0 h,1/sqrt r:=by
 let w:=fun (d r:W)=>if r∣d then sqrt (r:O) else 0;have c (d):sqrt (h.gcd d)<=∑r∈dv0 h,w d r:=by exact(show sqrt (h.gcd d)=w d (h.gcd d) by simp[w,Fb]).trans_le (single_le_sum (f:=w d) (by intro _ _;dsimp[w];split<;>positivity) (BM.mpr ⟨BJ h d,g⟩))
 calc _<=_:=zc (fun d (_:d∈zs 1 Y)=>c d)
  _=∑r∈dv0 h,∑d∈zs 1 Y,w d r:=AK
  _<=_:=by rw[zf];apply zc;intro r hr;have b:0<sqrt (r:O):=sqrt_pos_of_pos (mod_cast (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr) (AC g)));simp only[w,<-Ai,An,CG];rw[show zs 1 Y=yZ 0 Y by ext d;simp;omega,Nat.Ioc_filter_dvd_card_eq_div];rw[mul_one_div,CS b,CN,Real.mul_self_sqrt (by positivity)];exact mod_cast j7 Y r
end Kloosterman
section
variable {q:W}
variable {ι:Type*} [Cv ι] [Dc ι]
def ch (q:W)(A:Iz ι)(s:ι->W):Cn q:=∑i∈A,(s i:Cn q)⁻¹
theorem xP (s:ι->W){i:ι}(a:zm (s i) q):((∏j:ι,s j:W):Cn q)*(s i:Cn q)⁻¹=((∏j∈(yQ:Iz ι).erase i,s j:W):Cn q):=by
 rw[(((AI (yQ:Iz ι) s (zC i)).symm))];push_cast;calc _=((s i:Cn q)*(s i:Cn q)⁻¹)*∏j∈(yQ:Iz ι).erase i,(s j:Cn q):=by ring
  _=∏j∈(yQ:Iz ι).erase i,(s j:Cn q):=by rw[Gg _ a,CY]
theorem xm (A:Iz ι)(s:ι->W)(a:∀i,zm (s i) q):((∏j:ι,s j:W):Cn q)*ch q A s=(aY A s:Cn q):=by simp_rw[ch,zf];unfold aY;push_cast;apply yT rfl;intro i hi;simpa using xP s (a i)
omit [Dc ι] in theorem yB (s:ι->W)(a:∀i,zm (s i) q):Cx (((∏i:ι,s i:W):Cn q)):=by apply(Fg _ _).2;exact Nat.coprime_fintype_prod_left_iff.mpr a
theorem xE (A B:Iz ι)(s:ι->W)(a:∀i,zm (s i) q):ch q A s=ch q B s↔(aY A s:Cn q)=(aY B s:Cn q):=by
 constructor
 ·intro fN;calc _=((∏i:ι,s i:W):Cn q)*ch q A s:=(xm A s a).symm
  _=((∏i:ι,s i:W):Cn q)*ch q B s:=by rw[fN]
  _=(aY B s:Cn q):=xm B s a
 ·intro hnum;apply(yB s a).mul_left_cancel;rw[xm A s a,xm B s a,hnum]
theorem xJ (A B:Iz ι)(s:ι->W)(a:∀i,zm (s i) q):ch q A s=ch q B s↔Bd q (aY A s) (aY B s):=by rw[xE A B s a,Bk]
section
def aI (q:W)(A:Iz ι)(U:N9):Iz (ι->W):=by exact(AO fun _:ι=>U).filter fun s=>ch q A s=ch q ((yQ:Iz ι) \ A) s
def uZ (q:W)(A:Iz ι)(U:N9):Iz (ι->W):=by exact(aI q A U).filter fun s=>aY A s≠aY ((yQ:Iz ι) \ A) s
theorem xq {A:Iz ι}{U:N9}{s:ι->W}(a:s∈aI q A U)(i:ι):s i∈U:=by rw[aI,yS] at a;exact zR.mp a.1 i
theorem ya {A:Iz ι}{U:N9}{s:ι->W}(a:s∈aI q A U):ch q A s=ch q ((yQ:Iz ι) \ A) s:=by rw[aI,yS] at a;exact a.2
theorem yd (A B:Iz ι)(s:ι->W)(a:∀i,0<s i):bX A s=bX B s↔aY A s=aY B s:=by
 constructor
 ·intro hsum;have b:=Ct (fun x:ℚ=>((∏i:ι,s i:W):ℚ)*x) hsum;rw[kk A s a,kk B s a] at b;exact_mod_cast b
 ·intro hnum;have c:((∏i:ι,s i:W):ℚ)≠0:=mod_cast (AA fun i _hi=>a i).ne'
  apply mul_left_cancel₀ c;rw[kk A s a,kk B s a,hnum]
theorem xt (q:W)(A:Iz ι)(U:N9)(c:∀u∈U,0<u):aI q A U⊆aT A U∪ uZ q A U:=by
 intro s hs;have b:=fun i=>xq hs i;by_cases hnum:aY A s=aY ((yQ:Iz ι) \ A) s
 ·apply Finset.mem_union_left;rw[aT,yS];exact⟨zR.mpr b,(yd A ((yQ:Iz ι) \ A) s (fun i=>c (s i) (b i))).2 hnum⟩
 ·apply Finset.mem_union_right;rw[uZ,yS];exact⟨hs,hnum⟩
theorem xu (q:W)(A:Iz ι)(U:N9)(a:∀u∈U,0<u):(aI q A U).card<=(aT A U).card+(uZ q A U).card:=by calc _<=(aT A U∪ uZ q A U).card:=zA (xt q A U a)
 _<=(aT A U).card+(uZ q A U).card:=FQ _ _
end
end
namespace Q0
section
variable {q:W}
variable {A:Type*}
def xr (s:Iz A)(phase:A->Cn q)(u:Cn q):Iz A:=by exact s.filter fun a=>phase a=u
def el (s:Iz A)(phase:A->Cn q):Iz (A×A):=by exact(s×ˢ s).filter fun ab=>phase ab.1=phase ab.2
theorem yr [Co q](s:Iz A)(phase:A->Cn q):(∑u:Cn q,(xr s phase u).card^2)=(el s phase).card:=by
 let a:A×A->Cn q:=fun ab=>phase ab.1;have c:(((el s phase:Iz (A×A)):Set (A×A))).MapsTo a ((yQ:Iz (Cn q)):Set (Cn q)):=by intro ab hab;exact zC _
 rw[FO c];apply yT rfl;intro u _hu;have b:(el s phase).filter (fun ab=>a ab=u)=xr s phase u×ˢ xr s phase u:=by ext ab;simp only[el,xr,a,yS,BR];aesop
 rw[b,Finset.card_product];simp[Eh]
def fh (s:Iz A)(phase:A->Cn q)(b:A->Ic)(u:Cn q):Ic:=∑a∈xr s phase u,b a
theorem xF [Co q](s:Iz A)(phase:A->Cn q)(b:A->Ic)(c:∀a∈s,‖b a‖<=1):(∑u:Cn q,‖fh s phase b u‖^2)<=((el s phase).card:O):=by calc (∑u:Cn q,‖fh s phase b u‖^2)<=∑u:Cn q,((xr s phase u).card:O)^2:=by apply zc;intro u _hu;apply Da (zzCH _) _ 2;calc ‖fh s phase b u‖<=∑a∈xr s phase u,‖b a‖:=by exact CK _ _
  _<=∑_a∈xr s phase u,(1:O):=by apply zc;intro a ha;apply c a;exact(yS.mp ha).1
  _=((xr s phase u).card:O):=by simp
 _=((∑u:Cn q,(xr s phase u).card^2:W):O):=by push_cast;rfl
 _=((el s phase).card:O):=by rw[yr]
end
end Q0
namespace Q6
def xn (ell:W)(U:N9):Iz (F9 ell):=by exact AO fun _:Fin ell=>U
def xo (q:W){ell:W}(s:F9 ell):Cn q:=ch q yQ s
def xC {ell:W}(ab:(F9 ell)×(F9 ell)):(Fin ell ⊕ Fin ell)->W:=Sum.elim ab.1 ab.2
def xw (ell:W):Iz (Fin ell ⊕ Fin ell):=by exact yQ.map ⟨Sum.inl,Sum.inl_injective⟩
def yG (ell:W):Iz (Fin ell ⊕ Fin ell):=by exact yQ.map ⟨Sum.inr,Sum.inr_injective⟩
theorem yD (ell:W):(yQ:Iz (Fin ell ⊕ Fin ell)) \ xw ell=yG ell:=by ext i;cases i<;>simp[xw,yG]
theorem yw {ell:W}:Dr (xC (ell:=ell)):=by
 intro ab cd h;apply Ee
 ·funext i;exact congrFun h (Sum.inl i)
 ·funext i;exact congrFun h (Sum.inr i)
theorem xM (q ell:W)(ab:(F9 ell)×(F9 ell)):ch q (xw ell) (xC ab)=xo q ab.1:=by simp[ch,xw,xC,xo]
theorem xL (q ell:W)(ab:(F9 ell)×(F9 ell)):ch q ((yQ:Iz (Fin ell ⊕ Fin ell)) \ xw ell) (xC ab)=xo q ab.2:=by rw[yD];simp[ch,yG,xC,xo]
theorem xW (q ell:W)(U:N9):((Q0.el (xn ell U) (xo q):Iz ((F9 ell)×(F9 ell))):Set ((F9 ell)×(F9 ell))).MapsTo (xC (ell:=ell)) (aI q (xw ell) U:Set ((Fin ell ⊕ Fin ell)->W)):=by
 intro ab hab;change ab∈Q0.el (xn ell U) (xo q) at hab;change xC ab∈aI q (xw ell) U;rw[Q0.el,yS,BR] at hab;rw[aI,yS];constructor
 ·rw[zR];intro i;cases i with
  | inl i=>exact zR.mp hab.1.1 i
  | inr i=>exact zR.mp hab.1.2 i
 ·rw[xM,xL];exact hab.2
theorem xS (q ell:W)(U:N9):(Q0.el (xn ell U) (xo q)).card<=(aI q (xw ell) U).card:=by apply Ga (xC (ell:=ell)) (xW q ell U);exact yw.injOn
theorem xD (q ell:W)[Co q](U:N9)(a:(F9 ell)->Ic)(b:∀s∈xn ell U,‖a s‖<=1):(∑u:Cn q,‖Q0.fh (xn ell U) (xo q) a u‖^2)<=((aI q (xw ell) U).card:O):=((Q0.xF (xn ell U) (xo q) a b).trans (by exact_mod_cast xS q ell U))
end Q6
section
variable {ι:Type*} [Cv ι] [Dc ι]
theorem xy (A:Iz ι)(s:ι->W){T:W}(a:1<=T)(b:∀i,s i<=T):aY A s<=yU ι*T^yU ι:=by
 unfold aY;calc
  ∑i∈A,∏j∈(yQ:Iz ι).erase i,s j<=∑_i∈A,T^yU ι:=by
   apply zc;intro i hi;calc
    ∏j∈(yQ:Iz ι).erase i,s j<=∏_j∈(yQ:Iz ι).erase i,T:=by
     apply AV
     ·intro j hj;omega
     ·intro j hj;exact b j
    _=T^((yQ:Iz ι).erase i).card:=by simp
    _<=T^yU ι:=by apply Aq a;exact Finset.card_le_univ _
  _=A.card*T^yU ι:=by simp
  _<=yU ι*T^yU ι:=by gcongr;exact Finset.card_le_univ A
theorem xN (A:Iz ι)(s:ι->W){T:W}(b:1<=T)(a:∀i,s i<=T):Nat.dist (aY A s) (aY ((yQ:Iz ι) \ A) s)<=2*yU ι*T^yU ι:=by calc _<=aY A s+aY ((yQ:Iz ι) \ A) s:=by unfold Nat.dist;omega
 _<=yU ι*T^yU ι+yU ι*T^yU ι:=AM (xy A s b a) (xy ((yQ:Iz ι) \ A) s b a)
 _=2*yU ι*T^yU ι:=by ring
end
section
open Finset
lemma yJ {z F L:W}(n:1<z)(l:F≠0)(e:F<z^(L+1))(D:N9)(o:∀d∈D,bh z d)(k:∀d∈D,d∣F):D.card<=2^L:=by
 let m:=D.lcm id;have j:m∣F:=Finset.lcm_dvd k;have g:m≠0:=by intro h;simp_all
 have c (P:N9)(h:∀a∈P,bh z a):bh z (P.lcm id):=by induction P using Bu with
  | empty=>simpa using (show bh z 1 from fun p hp _=>hp.not_dvd_one)
  | @insert a P ha ih=>
   rw[Finset.lcm_insert];intro p hp hpz hdiv;rcases hp.dvd_mul.mp (hdiv.trans (lcm_dvd (DN ..) (Ei ..))) with hpa|hpp
   ·exact h a (mem_insert_self ..) p hp hpz hpa
   ·exact ih (fun b hb=>h b (mem_insert_of_mem hb)) p hp hpz hpp
 have i:D⊆dv0 m:=fun d h=>BM.mpr ⟨Finset.dvd_lcm (f:=id) h,g⟩;exact(zA i).trans (gK n g (c D o) ((Az (AC l) j).trans_lt e))
lemma yx {Z:Type*}[Cv Z][Dc Z](A:Iz Z)(U Q:N9)(q:W->W)(V:W->N9)(b:∀d∈Q,V d⊆U)(g:∀d∈Q,∀u∈V d,zm u (q d))(r:∀d∈Q,d∣q d){z L T:W}(t:1<z)(p:∀d∈Q,bh z d)(j:∀u∈U,0<u)(v:1<=T)(l:∀u∈U,u<=T)(e:2*yU Z*T^yU Z<z^(L+1)):∑d∈Q,(aI (q d) A (V d)).card<=Q.card*(aT A U).card+U.card^yU Z*2^L:=by
 let B:=(univ \ A);let P:=AO (fun _:Z=>U);let a:=fun d=>uZ (q d) A (V d);let F:=fun s:Z->W=>Nat.dist (aY A s) (aY B s);have c (d)(hdQ:d∈Q):a d⊆P:=by intro s hs;exact zR.mpr fun i=>b d hdQ (xq (yS.mp hs).1 i)
 have f (s)(hs:s∈P):(Q.filter fun d=>s∈a d).card<=2^L:=by
  by_cases he:aY A s=aY B s
  ·have m:(Q.filter fun d=>s∈a d)= ∅:=eq_empty_iff_forall_notMem.mpr (fun d h=>(yS.mp (yS.mp h).2).2 he);simp[m]
  ·apply yJ (F:=F s) t (fun h=>he (Nat.eq_of_dist_eq_zero h)) ((xN A s v (fun i=>l _ (zR.mp hs i))).trans_lt e)
   ·grind
   ·intro d h;obtain⟨hQ,m⟩:=yS.mp h;have o:=(yS.mp m).1;have n:=(xJ A B s (fun i=>g d hQ _ (xq o i))).mp (ya o);apply(r d hQ).trans;dsimp only[F];rcases jD (aY A s) (aY B s) with h|h
    ·rw[Fe h];exact(AP h).mp n
    ·rw[Ff h];exact(AP h).mp n.symm
 have k:∑d∈Q,(a d).card<=U.card^yU Z*2^L:=by calc
   _=∑d∈Q,∑s∈P,if s∈a d then 1 else 0:=by apply yT rfl;intro d h;rw[<-Ai];simp[nX,inter_eq_right.mpr (c d h)]
   _=∑s∈P,(Q.filter fun d=>s∈a d).card:=by rw[AK];simp only[card_filter]
   _<=∑_s∈P,2^L:=zc f
   _=_:=by simp[P]
 calc
  _<=∑d∈Q,((aT A U).card+(a d).card):=by apply zc;intro d h;apply(xu _ _ _ (fun u hu=>j u (b d h hu))).trans;apply BF;apply zA;intro s hs;exact yS.mpr ⟨zR.mpr fun i=>b d h (zR.mp (yS.mp hs).1 i),(yS.mp hs).2⟩
  _=Q.card*(aT A U).card+∑d∈Q,(a d).card:=by simp[AS]
  _<=_:=BG k _
end
namespace Q6
open Finset
lemma aO (x k ell T:W)(o:2<=x)(E:0<ell)(m:4*ell<=x)(D:1<=T)(n:T<=2*x)(U Q:N9)(q:W->W)[∀d,Co (q d)](V:W->N9)(C:∀d∈Q,d∣q d)(w:∀d∈Q,V d⊆U)(y:∀d∈Q,∀u∈V d,zm u (q d))(j:∀u∈U,0<u)(l:∀u∈U,u<=T)(a:W->(F9 ell)->Ic)(B:∀d∈Q,∀s∈xn ell (V d),‖a d s‖<=1)(A:∀u∈U,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ u)(p:∀d∈Q,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d):let L:=3^k*(4*ell+1)
 (∑d∈Q,∑v:Cn (q d),‖Q0.fh (xn ell (V d)) (xo (q d)) (a d) v‖^2)<=((Q.card*(T^ell*2^L*(2^L)^(2*ell))+U.card^(2*ell)*2^L:W):O):=by
 intro L;let z:=⌈(x:O)^((3:O)^k)⁻¹⌉₊;have i:1<z:=zQ.mpr (by simpa using (Real.one_lt_rpow (mod_cast (show 1<x by omega)) (show 0<((3:O)^k)⁻¹ by positivity)));have f:=by
  let r:=((3:O)^k)⁻¹;have t:((x:O)^r)^(3^k:W)=x:=by rw[<-Ay,<-Am (by positivity)];simp[r]
  have h:=Da (le_of_lt (Ae (by positivity:0<(x:O)) _)) (zY ((x:O)^r)) (3^k);rw[t] at h;exact_mod_cast h
 have c:yU (Fin ell ⊕ Fin ell)=2*ell:=by simp[two_mul]
 have sz:2*(2*ell)*T^(2*ell)<z^(L+1):=by calc _<=x*(x^2)^(2*ell):=zV (by omega) (As (n.trans (by rw[Eh];exact zD _ o)) _)
   _=x^(4*ell+1):=by ring
   _<=(z^(3^k))^(4*ell+1):=As f _
   _=z^L:=(CT ..).symm
   _<_:=AN i (by omega)
 have g:=DW (Gh _ (by positivity)) sz
 have b:=yx (xw ell) U Q q V w y C i p j D l (by simpa[c] using sz);rw[c] at b;calc _<=∑d∈Q,((aI (q d) (xw ell) (V d)).card:O):=zc fun d h=>xD _ _ _ _ (B d h)
  _=((∑d∈Q,(aI (q d) (xw ell) (V d)).card:W):O):=by simp
  _<=_:=mod_cast b.trans (BF (zv _ (by simpa[c,vh] using (uz (xw ell) U i j l A (by simpa[c] using g)))) _)
end Q6
end Erdos387
namespace Erdos387H2
open Erdos387 S9 Finset Real
lemma yA (x k w Q b m D i:W)(H:12<=k)(F:2*k< w)(f:(1000:O)*k<=log w)(c:L9)(d:c.Pairwise (·>·))(e:∀p∈c,ze p∧w< p)(z G:O)(g:(w:O)< z)(j:∀p∈c,(p:O)< z)(t:1<=G)(l:z<=G)(y:400*(k:O)^2+2<=log G/log z)(E:0< Q)(B:0< m)(cm:zm Q m)(A:zm m D)(K:CD D)(r:∀p:W,ze p->w< p->zm Q p)(v:bh ⌈z⌉₊ m)(u:bh ⌈z⌉₊ D):(((io x Q b k c).filter fun n=>n≡i [MOD m]∧∀p∈pf0 D,n % p< k).card:O)<=(k:O)^D.primeFactors.card*((x:O)/(Q*m*D:W)*(2*Ck k c)+(k:O)^(k^4)*G*G^(1/4:O)):=by
 let a:=zu cm b i;let ds:=D.primeFactors.toList;have q:((io x Q b k c).filter fun n=>n≡i [MOD m]∧∀p∈pf0 D,n % p< k)⊆((io x (Q*m) a.val k c).filter fun n=>∀p∈ds,n % p< k):=by intro n hn;obtain⟨hn,hi,o⟩:=yS.mp hn;obtain⟨hn,hp'⟩:=yS.mp hn;obtain⟨hI,hb⟩:=yS.mp hn;exact yS.mpr ⟨yS.mpr ⟨yS.mpr ⟨hI,(Ag cm).mp ⟨hb.trans a.property.1.symm,hi.trans a.property.2.symm⟩⟩,hp'⟩,fun p h=>o p (by simpa[ds] using h)⟩
 have h:=yu x k w H F f c d e z G g j t l y ds D.primeFactors.nodup_toList (Q*m) a.val (zH E B) (fun p h=>(r _ (e p h).1 (e p h).2).mul_left (((e p h).1.coprime_iff_not_dvd.mpr (v p (e p h).1 (zQ.mpr (j p h)))).symm)) (by
   intro p h;obtain⟨pp,pd,_⟩:=zK.mp (by simpa[ds] using h);have s:=DS (fun h=>u p pp (zQ.mpr h) pd)
   exact⟨pp,s,(r _ pp (mod_cast g.trans_le s)).mul_left (A.coprime_dvd_right pd)⟩);apply((Nat.cast_le (α:=O)).mpr (zA q)).trans;simpa[ds,Finset.prod_toList,Fh K] using h
open Finset Erdos387 S9 Real
lemma aP (x k w Q b B L Y:W)(g:F9 k)(X:12<=k)(V:2*k<w)(d:(1000:O)*k<=log w)(c:L9)(a:c.Pairwise (·> ·))(q:∀p∈c,ze p∧w<p)(z G:O)(l:(w:O)<z)(r:∀p∈c,(p:O)<z)(M:1<=G)(y:z<=G)(T:400*(k:O)^2+2<=log G/log z)(U:0<Q)(H:∀p:W,ze p->w<p->zm Q p)(R:∀j,B<=g j)(Z:∏j,g j=k.factorial)(S:N9)(F:S⊆io x Q b k c)(K:∀n∈S,2*k<=n∧CD (n.choose k)∧bh ⌈z⌉₊ (n.choose k)∧∀j:Fin k,g j∣n-j)(v:2*x/(L+1)<=Y):let o:=(zs 2 Y).filter fun D=>CD D∧bh ⌈z⌉₊ D;let e:=fun (i:Fin k)(D:W)=>(zs 1 D).filter fun m=>bh ⌈z⌉₊ m∧D<=2*g i*m∧zm m D;let E:=S.filter fun n=>∃u:F9 k,(∀i:Fin k,u i∣(n-i)/g i)∧n<B*(∏j,u j)∧(∏j,u j)<=n∧∃i,L<u i
 (E.card:O)<=∑i,∑D∈o,∑m∈e i D,(k:O)^D.primeFactors.card*((x:O)/(Q*m*D:W)*(2*Ck k c)+(k:O)^(k^4)*G*G^(1/4:O)):=by
 intro o e E;let C:=fun (i:Fin k)(D m:W)=>(io x Q b k c).filter fun n=>n≡i.val [MOD m]∧∀p∈pf0 D,n % p<k;have J:=zQ.mpr l;have A:E⊆univ.biUnion (fun i=>o.biUnion (fun D=>(e i D).biUnion (C i D))):=by
  intro n h;obtain⟨hS',u,du,lo,hi,i,hiL⟩:=yS.mp h;obtain⟨kn,sq,hr,dg⟩:=K n hS';obtain⟨m,D,hm,hmd,hdm,hl,cmd,sqd,rm,rd,eq,res⟩:=yz i kn R Z dg du lo hi hiL sq hr (by omega);have N:=(zZ.mp (yS.mp (yS.mp (F hS')).1).1).2
  have f:=((Bi (by omega:0<L+1)).mpr (by rw[Ar D];exact hl.trans N)).trans v;exact Bs.mpr ⟨i,zC _,Bs.mpr ⟨D,yS.mpr ⟨zo.mpr ⟨by omega,f⟩,sqd,rd⟩,Bs.mpr ⟨m,yS.mpr ⟨zo.mpr ⟨hm,hmd.le⟩,rm,hdm,cmd⟩,yS.mpr ⟨F hS',eq,res⟩⟩⟩⟩
 calc _<=∑i,∑D∈o,∑m∈e i D,((C i D m).card:O):=mod_cast ((zA A).trans (card_biUnion_le.trans (zc fun i _=>card_biUnion_le.trans (zc fun D _=>jt (s:=e i D) (t:=C i D)))))
  _<=_:=by
   apply zc;intro i _;apply zc;intro D hD;apply zc;intro m hm;obtain⟨_,sq,rd⟩:=yS.mp hD;obtain⟨h,rm,_,cm⟩:=yS.mp hm;have P:zm Q m:=Gb fun p pp pQ pm=>by
    by_cases q:w<p
    ·exact pp.not_dvd_one (by simpa[(H p pp q).gcd_eq_one] using Nat.dvd_gcd pQ (dvd_refl p))
    ·exact rm p pp (by omega) pm
   exact yA _ _ _ _ _ _ _ _ X V d _ a q z G l r M y T U (zo.mp h).1 P cm sq H rm rd
open Erdos387 Finset Real
lemma aV:∃C:O,0<C∧∀(k z Y a:W)(g:F9 k)(A R:O),1<=k->3<=z->Y<=z^a->(∀i,0<g i∧8*g i<=z)->0<=A->0<=R->let b:=(zs 2 Y).filter fun D=>CD D∧bh z D;let c:=fun (i:Fin k)(D:W)=>(zs 1 D).filter fun m=>bh z m∧D<=2*g i*m∧zm m D
 (∑i,∑D∈b,∑m∈c i D,(k:O)^D.primeFactors.card*(A/D/m+R))<=(k:O)^a*((∑i,C*g i*(2+(a:O))/log z)*A*dR z Y+k*Y^2*R):=by
 obtain⟨C,hC,hh⟩:=RoughHarmonic.ys;refine⟨C,hC,?_⟩;intro k z Y a g A R hk hz hy hg hA hR b c;let H:=fun i=>C*g i*(2+(a:O))/log z;have t (i):0<=H i:=by dsimp[H];positivity
 have u (D)(hd:D∈b):D.primeFactors.card<=a:=by
  obtain⟨hI,sq,hr⟩:=yS.mp hd;have f:z^D.primeFactors.card<=D:=calc _=∏_p∈pf0 D,z:=by simp
   _<=∏p∈pf0 D,p:=AV (by intros;omega) (fun p h=>DS fun hl=>hr p (BN h) hl (BK h))
   _=D:=Fh sq;by_contra! hn;exact(AN (by omega:1<z) hn).not_ge (f.trans ((zo.mp hI).2.trans hy))
 have j (i)(D)(hd:D∈b):∑m∈c i D,(1:O)/m<=H i:=by
  obtain⟨hI,_,hr⟩:=yS.mp hd;obtain⟨d2,dy⟩:=zo.mp hI;have n:c i D⊆(zs 1 D).filter fun m=>bh z m∧D<=2*g i*m:=by intro m hm;obtain⟨h,r,l,_⟩:=yS.mp hm;exact yS.mpr ⟨h,r,l⟩
  exact(Fn n (by intros;positivity)).trans (hh z D (g i) a hz (hg i).1 ((hg i).2.trans ((DS fun h=>hr _ (BQ (by omega)) h (AD _)).trans (Nat.minFac_le (by omega)))) (dy.trans hy))
 have o (i D)(hd:D∈b):(∑m∈c i D,(k:O)^D.primeFactors.card*(A/D/m+R))<=(k:O)^a*((H i*A)*(1/D)+Y*R):=by
  have card:(c i D).card<=Y:=(((zA (il ..)).trans_eq (by simp)).trans (zo.mp (yS.mp hd).1).2)
  calc
   _=(k:O)^D.primeFactors.card*((A/D)*(∑m∈c i D,(1:O)/m)+(c i D).card*R):=by rw[<-zf,AS,An,CG,zf];simp only[Dq,CY]
   _<=(k:O)^a*((A/D)*H i+Y*R):=by
    gcongr
    ·exact_mod_cast hk
    ·exact u _ hd
    ·exact j i D hd
   _=_:=by ring
 have ds:b⊆Erdos387.ck z Y:=by intro D hd;obtain⟨hI,_,hr⟩:=yS.mp hd;exact Erdos387.dK.mpr ⟨by have:=(zo.mp hI).1;omega,(zo.mp hI).2,hr⟩
 have card:=by have:=zA (show b⊆zs 1 Y from fun D h=>zo.mpr ⟨by have:=(zo.mp (yS.mp h).1).1;omega,(zo.mp (yS.mp h).1).2⟩);simpa using this
 apply(zc (fun i _=>zc (fun D hd=>o i D hd))).trans;have d (i:Fin k):(∑D∈b,(k:O)^a*((H i*A)*(1/D)+Y*R))<=(k:O)^a*((H i*A)*dR z Y+(Y:O)*(Y*R)):=by rw[<-zf,AS,<-zf,An,CG];exact Cs (CP (Cs (Fn ds (by intros;positivity)) (CE (t i) hA)) (Cu (mod_cast card) (by positivity))) (by positivity)
 apply(zc (fun i _=>d i)).trans_eq;rw[<-zf,AS,<-Ah,<-Ah,An,CG];simp only[card_univ,FZ,H];ring
end Erdos387H2
namespace Erdos387
section
open Finset
lemma yI {α Z:Type*}(I:Iz α)(H:Iz Z)(f:Z->α->Ic)(S:Ic)(i:∀a∈H,∑x∈I,f a x=S):(H.card:O)^2*‖S‖^2<=I.card*∑a∈H,∑b∈H,‖∑x∈I,f a x*conj (f b x)‖:=by
 let c:=fun x=>∑a∈H,f a x;have e:∑x∈I,c x=(H.card:Ic)*S:=by dsimp only[c];rw[AK,yT rfl i,An,CG]
 have g:‖∑x∈I,c x‖^2<=I.card*∑x∈I,‖c x‖^2:=(Da (zzCH _) (CK _ _) 2).trans nZ;rw[e,CB,EB,De] at g;apply g.trans;apply Cs _ (zP _);have d:∑x∈I,c x*conj (c x)=∑a∈H,∑b∈H,∑x∈I,f a x*conj (f b x):=by
  simp only[c,Dy,Ah,zf];conv_rhs=>rw[AK]
  rw[AK];exact yT rfl fun _ _=>AK
 have h:∑x∈I,‖c x‖^2= ‖∑x∈I,c x*conj (c x)‖:=by simp only[Gi,<-Gj,<-Fi,DA,DD];exact(DL (sum_nonneg fun _ _=>Du _)).symm
 rw[h,d];exact(CK _ _).trans (zc fun _ _=>CK _ _)
lemma aW (f:Ii->Ic)(A:Ii)(N K s:W):let J:=zq A (A+N);let I:=zq (A-(K:Ii)*s) (A+N);let F:=fun (a:W)(x:Ii)=>if x+(a:Ii)*s∈J then f (x+(a:Ii)*s) else 0
 (K:O)^2* ‖∑n∈J,f n‖^2<=(N+K*s:W)*∑a∈range K,∑b∈range K,‖∑x∈I,F a x*conj (F b x)‖:=by
 intro J I F;have h (a)(ha:a∈range K):∑x∈I,F a x=∑n∈J,f n:=by
  let v:=(a:Ii)*s;have d:v<=(K:Ii)*s:=Cu (mod_cast (zN.mp ha).le) (by positivity);have i:0<=v:=by dsimp[v];positivity
  have g:(I.filter fun (x:Ii)=>x+v∈J)=J.image (fun n=>n-v):=by grind
  change(∑n∈I,if n+v∈J then f (n+v) else 0)=_;rw[<-Ai,g,jv (fun _ _ _ _ he=>by omega)];simp
 have c:I.card=N+K*s:=by simp[I,Int.card_Ico];omega
 simpa only[card_range,c] using (yI I (range K) F _ h)
lemma bl (p:W)(u:Cn p->Ic)(c:Iz (Cn p))(h:∀v∈c,u v=0)(e:∀v∉c,‖u v‖=1)(f:Ii->Ic)(k:∀n,‖f n‖<=1)(I:Iz Ii)(a b:Ii):let F:=fun (i x:Ii)=>u ((x+i*p:Ii):Cn p)*f (x+i*p)
 ‖∑x∈I,F a x*conj (F b x)‖<=‖∑x∈I,f (x+a*p)*conj (f (x+b*p))‖+(I.filter fun (x:Ii)=>(x:Cn p)∈c).card:=by
 intro F;let g:=fun (x:Ii)=>f (x+a*p)*conj (f (x+b*p));have l (x:Ii):F a x*conj (F b x)=g x-(if (x:Cn p)∈c then g x else 0):=by
  have j (i:Ii):((x+i*p:Ii):Cn p)=(x:Cn p):=by push_cast;simp
  dsimp only[F,g];rw[j,j,Db];by_cases hx:(x:Cn p)∈c
  ·simp[hx,h _ hx]
  ·rw[CA hx,DV];have d:u x*conj (u x)=1:=by rw[Gi,e _ hx];norm_num
   linear_combination (f (x+a*p)*conj (f (x+b*p)))*d
 simp_rw[l];rw[Bt,<-Ai];apply(EC ..).trans (CP CX ?_);apply(CK ..).trans;calc
  _<=∑_x∈I.filter (fun (x:Ii)=>(x:Cn p)∈c),(1:O):=by apply zc;intro x _;dsimp[g];rw[CB,EI];exact DT (k _) (zzCH _) (k _)
  _=_:=by simp
lemma bA (p N:W)[Co p](A:Ii)(a:Iz (Cn p)):(((zq A (A+N)).filter (fun x:Ii=>(x:Cn p)∈a)).card:O)<=(a.card:O)*((N:O)/p+1):=by
 let J:=zq A (A+N);let V:=fun (v:Cn p)=>J.filter (fun x:Ii=>x≡(v.val:Ii)[ZMOD (p:Ii)]);have c:J.filter (fun x:Ii=>(x:Cn p)∈a)⊆a.biUnion V:=by intro x hx;obtain⟨h,hm⟩:=yS.mp hx;refine Bs.mpr ⟨(x:Cn p),hm,yS.mpr ⟨h,?_⟩⟩;exact(GD x ((x:Cn p).val:Ii) p).mp (by simp)
 have b (v:Cn p):((V v).card:O)<=(N:O)/p+1:=by
  have e:(0:Ii)<p:=mod_cast AC (Dz p);let u:=((A:ℚ)-v.val)/p;let t:=((A:ℚ)+N-v.val)/p;have g:((V v).card:Ii)=max (⌈t⌉-⌈u⌉) 0:=by simpa[V,J,t,u] using Int.Ico_filter_modEq_card A (A+N) e (v.val:Ii)
  have f:t-u=(N:ℚ)/p:=by dsimp[t,u];ring
  have H:(max (⌈t⌉-⌈u⌉) 0:Ii)<=((N:ℚ)/p+1):=by
   push_cast;apply max_le
   ·linarith[Int.ceil_lt_add_one t,Int.le_ceil u]
   ·positivity
  rw[<-g] at H;have d:=(Rat.cast_le (K:=O)).mpr H;push_cast at d;exact d
 calc _<=∑v∈a,((V v).card:O):=mod_cast (zA c).trans jt
  _<=∑_v∈a,((N:O)/p+1):=zc fun v _=>b v
  _=_:=by simp[DG]
end
namespace InverseRational
open Finset
lemma yp {p:W}[Co p](f:Cn p->Ic)(h:∀x,‖f x‖<=1)(A:Cn p)(N:W):‖∑n∈range N,f (A+n)‖<=((N/p:W):O)*‖∑x,f x‖+(N%p:W):=by
 have b (a:Cn p):(∑n∈range p,f (a+n))=∑x,f x:=by
  rw[<-Fin.sum_univ_eq_sum_range];let e:=(ZMod.finEquiv p).toEquiv.trans (Equiv.addLeft a);apply BA e;intro i;congr 1;change a+(i.val:Cn p)=a+(ZMod.finEquiv p i);cases p with
  | zero=>exact(Dz 0 rfl).elim
  | succ p=>congr 1;exact Fin.cast_val_eq_self i
 have c (m:W):(∑n∈range (p*m),f (A+n))=(m:Ic)*∑x,f x:=by induction m with
  | zero=>simp
  | succ m ih=>
   rw[Nat.mul_succ,sum_range_add,ih];simp only[Br,<-mi];rw[b];push_cast;ring
 have d:N=p*(N/p)+N%p:=(Bq ..).symm;conv_lhs=>arg 1;rw[d,sum_range_add,c]
 apply(nw ..).trans;rw[CB,EB];apply CP CX;apply(CK ..).trans;simpa using zc (s:=range (N%p)) (g:=fun _=>(1:O)) (fun n _=>h (A+(p*(N/p)+n:W)))
lemma bF {p:W}[Co p][Cp (ze p)]{c pole:Cn p}(b:c≠0)(s:Cq (Cn p×Cn p))(d:∀t∈s,t.1≠t.2)(a:2^(ln0 s)<p)(A:Cn p)(N:W):let f:=fun (y:Cn p)=>if y=pole then 0 else yP (c*(y-pole)⁻¹)
 ‖∑n∈range N,dk f s (A+n)‖<=((N/p:W):O)*(((2*2^(ln0 s)-1:W):O)*yV p+(2:O)^(ln0 s))+(N%p:W):=by
 intro f;have h (l:Cq (Cn p×Cn p))(x):‖dk f l x‖<=1:=by induction l generalizing x with
  | nil=>dsimp[dk,f];split<;>simp
  | cons t l ih=>
   rw[dk,CB,EI];exact DT (ih _) (zzCH _) (ih _)
 exact(yp _ (h s) A N).trans (CP (Cs (yb b s d a) (by positivity)) CX)
end InverseRational
namespace Q0
theorem yv (q:W)[Co q](x y:Cn q):∑u:Cn q,yP (u*x)*conj (yP (u*y))=if x=y then (q:Ic) else 0:=by calc _=∑u:Cn q,yP (u*(x-y)):=by apply yT rfl;intro u _hu;rw[<-EH];rw[<-Di];congr 1;ring
 _=if x-y=0 then (q:Ic) else 0:=gF q (x-y)
 _=if x=y then (q:Ic) else 0:=by simp only[Ex]
section
variable {q:W}
variable {A:Type*}
section
variable [Co q]
theorem xY (s:Iz A)(phase:A->Cn q)(b:A->Ic)(g:Cn q->Ic):(∑u:Cn q,fh s phase b u*g u)=∑a∈s,b a*g (phase a):=by
 calc
  (∑u:Cn q,fh s phase b u*g u)=∑u:Cn q,∑a∈s with phase a=u,b a*g u:=by apply yT rfl;intro u hu;simp only[fh,xr,Ah]
  _=∑u:Cn q,∑a∈s with phase a=u,b a*g (phase a):=by apply yT rfl;intro u hu;apply yT rfl;intro a ha;rw[(yS.mp ha).2]
  _=∑a∈s,b a*g (phase a):=Finset.sum_fiberwise s phase (fun a=>b a*g (phase a))
theorem xR (F:Cn q->Ic):(∑u:Cn q,conj (eP F u)*eP F u)=(q:Ic)*∑v:Cn q,conj (F v)*F v:=by
 calc
  (∑u:Cn q,conj (eP F u)*eP F u)=∑u:Cn q,∑v:Cn q,∑w:Cn q,(conj (F v)*conj (yP (u*v)))*(F w*yP (u*w)):=by unfold eP;simp_rw[Dy,Db,Ah,zf]
  _=∑v:Cn q,∑w:Cn q,∑u:Cn q,(conj (F v)*conj (yP (u*v)))*(F w*yP (u*w)):=by rw[AK];apply yT rfl;intro v _hv;rw[AK]
  _=∑v:Cn q,∑w:Cn q,(conj (F v)*F w)*∑u:Cn q,yP (u*w)*conj (yP (u*v)):=by apply yT rfl;intro v _hv;apply yT rfl;intro w _hw;rw[zf];apply yT rfl;intro u _hu;ring
  _=∑v:Cn q,∑w:Cn q,(conj (F v)*F w)*(if w=v then (q:Ic) else 0):=by simp_rw[yv]
  _=∑v:Cn q,(q:Ic)*(conj (F v)*F v):=by apply yT rfl;intro v _hv;simp;ring
  _=(q:Ic)*∑v:Cn q,conj (F v)*F v:=by rw[zf]
theorem ye (F:Cn q->Ic):(∑u:Cn q,‖eP F u‖^2)=q*∑v:Cn q,‖F v‖^2:=by
 have b (z:Ic):((‖z‖^2:O):Ic)=conj z*z:=by rw[<-Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
 have a (z:Ic):(‖z‖:Ic)^2=conj z*z:=by rw[<-Gj];exact b z
 apply Complex.ofReal_injective;push_cast;simp_rw[a];exact xR F
def xx (s:Iz A)(phase:A->Cn q)(b:A->Ic)(u:Cn q):Ic:=∑a∈s,b a*yP (u*phase a)
theorem xA (s:Iz A)(phase:A->Cn q)(a:A->Ic)(u:Cn q):eP (fh s phase a) u=xx s phase a u:=by simpa[eP,xx] using xY s phase a (fun v=>yP (u*v))
theorem yi (s:Iz A)(phase:A->Cn q)(a:A->Ic):(∑u:Cn q,‖xx s phase a u‖^2)=q*∑v:Cn q,‖fh s phase a v‖^2:=by simpa only[xA] using ye (fh s phase a)
theorem yj (s:Iz A)(phase:A->Cn q)(b:A->Ic)(c:∀a∈s,‖b a‖<=1):(∑u:Cn q,‖xx s phase b u‖^2)<=(q*(el s phase).card:W):=by rw[yi];exact_mod_cast(Cs (xF s phase b c) (zP q))
end
end
end Q0
namespace W2
def phase (q h a r:W):Cn q:=(h:Cn q)*(a:Cn q)*(r:Cn q)⁻¹
theorem yq {q d h a c b:W}(o:0<d)(p:d∣q)(r:zm a d)(m:zm c q)(l:zm b q)(n:phase q h a c=phase q h a b):Bd (d/zi d h) c b:=by
 have i:((h*a*b:W):Cn q)=((h*a*c:W):Cn q):=by calc
   ((h*a*b:W):Cn q)=phase q h a c*(c:Cn q)*(b:Cn q):=by
    rw[phase];push_cast;have g:(c:Cn q)⁻¹*(c:Cn q)=1:=by simpa[CI] using Gg c m
    calc _=(h:Cn q)*a*1*b:=by ring
     _=(h:Cn q)*a*((c:Cn q)⁻¹*c)*b:=by rw[g]
     _=(h:Cn q)*a*(c:Cn q)⁻¹*c*b:=by ring
   _=phase q h a b*(c:Cn q)*(b:Cn q):=by rw[n]
   _=((h*a*c:W):Cn q):=by
    rw[phase];push_cast;have g:(b:Cn q)⁻¹*(b:Cn q)=1:=by simpa[CI] using Gg b l
    calc _=(h:Cn q)*a*c*((b:Cn q)⁻¹*b):=by ring
     _=(h:Cn q)*a*c:=by rw[g];ring
 have k:Bd q (h*(a*b)) (h*(a*c)):=by rw[<-Bk];simpa[CN] using i
 have j:=zm.of_dvd_left (BP (BJ d h)) r.symm;exact(((k.of_dvd p).cancel_left_div_gcd o).cancel_left_of_coprime j.gcd_eq_one).symm
theorem xB {q d h a f g R:W}(m:0<d)(n:d∣q)(o:zm a d)(j:zm f q)(i:zm g q)(b:f<=R)(e:g<=R)(k:R<d/zi d h)(l:phase q h a f=phase q h a g):f=g:=by exact(yq m n o j i l).eq_of_lt_of_lt (b.trans_lt k) (e.trans_lt k)
theorem yc {q d h a R:W}(g:0<d)(i:d∣q)(j:zm a d)(U:N9)(b:∀r∈U,zm r q)(c:∀r∈U,r<=R)(k:R<d/zi d h):(Q0.el U (phase q h a)).card<=U.card:=by
 apply Ga Prod.fst
 ·intro rs hrs;change rs∈Q0.el U (phase q h a) at hrs;rw[Q0.el,yS,BR] at hrs;exact hrs.1.1
 ·intro rs hrs tu htu heq;change rs∈Q0.el U (phase q h a) at hrs;change tu∈Q0.el U (phase q h a) at htu;rw[Q0.el,yS,BR] at hrs htu;have e:=xB g i j (b rs.1 hrs.1.1) (b rs.2 hrs.1.2) (c rs.1 hrs.1.1) (c rs.2 hrs.1.2) k hrs.2;have f:=xB g i j (b tu.1 htu.1.1) (b tu.2 htu.1.2) (c tu.1 htu.1.1) (c tu.2 htu.1.2) k htu.2;grind
theorem xU {q d h a R:W}[Co q](f:0<d)(g:d∣q)(k:zm a d)(U:N9)(b:W->Ic)(i:∀r∈U,‖b r‖<=1)(c:∀r∈U,zm r q)(e:∀r∈U,r<=R)(j:R<d/zi d h):(∑u:Cn q,‖Q0.xx U (phase q h a) b u‖^2)<=(q*U.card:W):=((Q0.yj U (phase q h a) b i).trans (by exact_mod_cast zv q (yc f g k U c e j)))
end W2
namespace W4
theorem yh {A M Z:Type*}[jf A][CommMonoid M](b:AddChar A M)(S:Iz Z)(f:Z->A):(∏i∈S,b (f i))=b (∑i∈S,f i):=by
 induction S using Bu with
 | empty=>simp
 | @insert a S ha ih=>simp[ha,ih,Di]
theorem yn {R:Type*}[CF R](ell:W)(U:N9)(f:W->R):(∑u∈U,f u)^ell=∑s∈Q6.xn ell U,∏j,f (s j):=by simpa[Q6.xn] using Finset.sum_pow' U f ell
theorem xT (ell:W)(z:Ic):∃eta:Ic,‖eta‖=1∧((‖z‖^ell:O):Ic)=eta*z^ell:=by
 obtain⟨c,hcNorm,hc⟩:=Complex.exists_norm_eq_mul_self z;refine⟨c^ell,?_,?_⟩
 ·rw[kN,hcNorm,one_pow]
 ·have a:=Ct (fun w:Ic=>w^ell) hc;rw[De] at a;simpa using a
theorem xO (q ell:W)[Co q](c r:Cn q)(s:F9 ell):(∏j,yP (c*r⁻¹*(s j:Cn q)⁻¹))=yP (c*r⁻¹*Q6.xo q s):=by rw[yh];congr 1;simp only[Q6.xo,ch];rw[zf]
theorem xV (q ell:W)[Co q](U:N9)(a:W->Ic)(c r:Cn q):(∑s∈U,a s*yP (c*r⁻¹*(s:Cn q)⁻¹))^ell=∑t∈Q6.xn ell U,(∏j,a (t j))*yP (c*r⁻¹*Q6.xo q t):=by rw[yn];apply yT rfl;intro t ht;rw[Finset.prod_mul_distrib,xO]
theorem xH (q ell:W)[Co q](U:N9)(a:W->Ic)(c r:Cn q):(∑s∈U,a s*yP (c*r⁻¹*(s:Cn q)⁻¹))^ell=∑u:Cn q,Q0.fh (Q6.xn ell U) (Q6.xo q) (fun t=>∏j,a (t j)) u*yP (c*r⁻¹*u):=by rw[xV];exact(Q0.xY (Q6.xn ell U) (Q6.xo q) (fun t=>∏j,a (t j)) (fun u=>yP (c*r⁻¹*u))).symm
theorem xl (q ell:W)[Co q](U:N9)(a:W->Ic)(c r:Cn q):∃eta:Ic,‖eta‖=1∧((‖∑s∈U,a s*yP (c*r⁻¹*(s:Cn q)⁻¹)‖^ell:O):Ic)=eta*∑u:Cn q,Q0.fh (Q6.xn ell U) (Q6.xo q) (fun t=>∏j,a (t j)) u*yP (c*r⁻¹*u):=by obtain⟨eta,heta,hpow⟩:=xT ell (∑s∈U,a s*yP (c*r⁻¹*(s:Cn q)⁻¹));refine⟨eta,heta,?_⟩;rw[hpow,xH]
def yl (q ell:W)[Co q](U:N9)(a:W->Ic)(c r:Cn q):Ic:=Classical.choose (xl q ell U a c r)
theorem yF (q ell:W)[Co q](U:N9)(a:W->Ic)(c r:Cn q):‖yl q ell U a c r‖=1:=(Classical.choose_spec (xl q ell U a c r)).1
theorem xK (q ell:W)[Co q](U:N9)(a:W->Ic)(c r:Cn q):((‖∑s∈U,a s*yP (c*r⁻¹*(s:Cn q)⁻¹)‖^ell:O):Ic)=yl q ell U a c r*∑u:Cn q,Q0.fh (Q6.xn ell U) (Q6.xo q) (fun t=>∏j,a (t j)) u*yP (c*r⁻¹*u):=(Classical.choose_spec (xl q ell U a c r)).2
end W4
namespace W3
section
variable {I:Type*}
def yK [Dc I](S:Iz I)(a:I->W)[∀i,Co (a i)]:Iz (Σ i:I,Cn (a i)):=by exact S.sigma fun _=>yQ
theorem ym (S:Iz I)(b:I->W)[∀i,Co (b i)](c a:(i:I)->Cn (b i)->Ic):(∑i∈S,∑u:Cn (b i),‖c i u‖* ‖a i u‖)^2<=(∑i∈S,∑u:Cn (b i),‖c i u‖^2)*(∑i∈S,∑u:Cn (b i),‖a i u‖^2):=by have h:=Finset.sum_mul_sq_le_sq_mul_sq (yK S b) (fun iu=>‖c iu.1 iu.2‖) (fun iu=>‖a iu.1 iu.2‖);rw[yK,Gk,Gk,Gk] at h;simpa using h
theorem yk (S:Iz I)(b:I->W)[∀i,Co (b i)](c a:(i:I)->Cn (b i)->Ic):‖∑i∈S,∑u:Cn (b i),c i u*a i u‖^2<=(∑i∈S,∑u:Cn (b i),‖c i u‖^2)*(∑i∈S,∑u:Cn (b i),‖a i u‖^2):=by calc _<=(∑i∈S,∑u:Cn (b i),‖c i u‖* ‖a i u‖)^2:=by apply Da (zzCH _) _ 2;calc _<=∑i∈S,‖∑u:Cn (b i),c i u*a i u‖:=CK _ _
  _<=∑i∈S,∑u:Cn (b i),‖c i u*a i u‖:=by apply zc;intro i hi;exact CK _ _
  _=∑i∈S,∑u:Cn (b i),‖c i u‖* ‖a i u‖:=by simp only[CB]
 _<=_:=ym S b c a
theorem xX (S:Iz I)(d:I->W)[∀i,Co (d i)](g c:(i:I)->Cn (d i)->Ic){A B:O}(f:(∑i∈S,∑u:Cn (d i),‖g i u‖^2)<=A)(e:(∑i∈S,∑u:Cn (d i),‖c i u‖^2)<=B):‖∑i∈S,∑u:Cn (d i),g i u*c i u‖^2<=A*B:=by
 have b:0<=(∑i∈S,∑u:Cn (d i),‖g i u‖^2):=by positivity
 exact(yk S d g c).trans (Dn f e (by positivity) (b.trans f))
end
end W3
namespace V9
def xv (q h a ell:W)[Co q](U:N9)(b:W->Ic)(r:W):Ic:=W4.yl q ell U b ((h:Cn q)*(a:Cn q)) (r:Cn q)
theorem yy (q h a ell:W)[Co q](U:N9)(b:W->Ic)(r:W):‖xv q h a ell U b r‖=1:=(W4.yF q ell U b ((h:Cn q)*(a:Cn q)) (r:Cn q))
theorem xG (q h a ell:W)[Co q](U R:N9)(b:W->Ic):(∑r∈R,((‖∑s∈U,b s*yP ((h:Cn q)*(a:Cn q)*(r:Cn q)⁻¹*(s:Cn q)⁻¹)‖^ell:O):Ic))=∑u:Cn q,Q0.fh (Q6.xn ell U) (Q6.xo q) (fun t=>∏j,b (t j)) u*Q0.xx R (W2.phase q h a) (xv q h a ell U b) u:=by
 let c:=Q0.fh (Q6.xn ell U) (Q6.xo q) (fun t=>∏j,b (t j));calc
  (∑r∈R,((‖∑s∈U,b s*yP ((h:Cn q)*(a:Cn q)*(r:Cn q)⁻¹*(s:Cn q)⁻¹)‖^ell:O):Ic))=∑r∈R,xv q h a ell U b r*∑u:Cn q,c u*yP ((h:Cn q)*(a:Cn q)*(r:Cn q)⁻¹*u):=by apply yT rfl;intro r _hr;exact W4.xK q ell U b ((h:Cn q)*(a:Cn q)) (r:Cn q)
  _=∑r∈R,∑u:Cn q,c u*(xv q h a ell U b r*yP (u*W2.phase q h a r)):=by
   apply yT rfl;intro r _hr;rw[zf];apply yT rfl;intro u _hu;simp only[W2.phase];have d:yP ((h:Cn q)*(a:Cn q)*(r:Cn q)⁻¹*u)=yP (u*((h:Cn q)*(a:Cn q)*(r:Cn q)⁻¹)):=by congr 1;ring
   rw[d];ring
  _=∑u:Cn q,c u*∑r∈R,xv q h a ell U b r*yP (u*W2.phase q h a r):=by rw[AK];apply yT rfl;intro u _hu;rw[zf]
  _=∑u:Cn q,c u*Q0.xx R (W2.phase q h a) (xv q h a ell U b) u:=by rfl
  _=_:=by rfl
theorem yf {I:Type*}(S:Iz I)(f:I->O)(ell:W)(a:1<=ell)(c:∀i∈S,0<=f i):(∑i∈S,f i)^ell<=(S.card:O)^(ell-1)*∑i∈S,f i^ell:=by
 have b:ell-1+1=ell:=by omega
 simpa only[b] using (pow_sum_le_card_mul_sum_pow c (ell-1))
theorem yg {I:Type*}(S:Iz I)(f:I->O)(ell:W)(d:1<=ell)(e:∀i∈S,0<=f i){B:O}(b:(∑i∈S,f i^ell)^2<=B):(∑i∈S,f i)^(2*ell)<=(S.card:O)^(2*(ell-1))*B:=by calc _=((∑i∈S,f i)^ell)^2:=by rw[CI,CT]
 _<=((S.card:O)^(ell-1)*∑i∈S,f i^ell)^2:=Da (EJ (Finset.sum_nonneg e) ell) (yf S f ell d e) 2
 _=(S.card:O)^(2*(ell-1))*(∑i∈S,f i^ell)^2:=by rw[De,<-CT];congr 2;omega
 _<=(S.card:O)^(2*(ell-1))*B:=Cs b (by positivity)
section
open Finset Q6 Q0
set_option maxHeartbeats 1200000 in
lemma bG (x k ell T Y:W)(p:2<=x)(m:0<ell)(e:4*ell<=x)(H:1<=T)(o:T<=2*x)(U Q:N9)(q h a:W->W)[∀d,Co (q d)](V R:W->N9)(f:∀d∈Q,d∣q d)(B:∀d∈Q,V d⊆U)(D:∀d∈Q,∀u∈V d,zm u (q d))(n:∀u∈U,0<u)(N:∀u∈U,u<=T)(M:∀u∈U,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ u)(z:∀d∈Q,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(g:∀d∈Q,0<d)(J:∀d∈Q,zm (a d) d)(i:∀d∈Q,∀r∈R d,zm r (q d))(hy:∀d∈Q,∀r∈R d,r<=Y)(b:∀d∈Q,Y<d/d.gcd (h d))(α β:W->W->Ic)(K:∀d∈Q,∀r∈R d,‖α d r‖<=1)(F:∀d∈Q,∀s∈V d,‖β d s‖<=1):let L:=3^k*(4*ell+1);let S:=fun (d r:W)=>∑s∈V d,β d s*yP ((h d:Cn (q d))*(a d:Cn (q d))*(r:Cn (q d))⁻¹*(s:Cn (q d))⁻¹)
 (∑d∈Q,‖∑r∈R d,α d r*S d r‖)^(2*ell)<=((∑d∈Q,(R d).card:W):O)^(2*(ell-1))*((Q.card*(T^ell*2^L*(2^L)^(2*ell))+U.card^(2*ell)*2^L:W):O)*(∑d∈Q,q d*(R d).card:W):=by
 intro L S;let w:=fun d (t:F9 ell)=>∏j,β d (t j);let E:=fun d=>xv (q d) (h d) (a d) ell (V d) (β d);let l:=fun d=>fh (xn ell (V d)) (xo (q d)) (w d);let c:=fun d=>xx (R d) (W2.phase (q d) (h d) (a d)) (E d);have P (d)(f:d∈Q)(t)(hm:t∈xn ell (V d)):‖w d t‖<=1:=by dsimp only[w];rw[norm_prod];exact prod_le_one (fun _ _=>zzCH _) (fun j _=>F d f _ (zR.mp hm j))
 have y:(∑d∈Q,∑v:Cn (q d),‖c d v‖^2)<=((∑d∈Q,q d*(R d).card:W):O):=by push_cast;apply zc;intro d hD;exact_mod_cast W2.xU (g d hD) (f d hD) (J d hD) (R d) (E d) (fun r _=>(yy ..).le) (i d hD) (hy d hD) (b d hD)
 have C:=W3.xX Q q l c (aO x k ell T p m e H o U Q q V f B D n N w P M z) y;let Z:O:=∑d∈Q,∑r∈R d,‖S d r‖^ell;have A:(Z:Ic)=∑d∈Q,∑u,l d u*c d u:=by dsimp only[Z];simp only[Fi];exact yT rfl fun d _=>xG (q d) (h d) (a d) ell (V d) (R d) (β d)
 rw[<-A,DA,DD,DL (sum_nonneg fun _ _=>sum_nonneg fun _ _=>EJ (zzCH _) _)] at C;have G:=yg (Q.sigma R) (fun v=>‖S v.1 v.2‖) ell m (fun _ _=>zzCH _) (by simpa only[Gk,Z] using C);rw[Gk,card_sigma] at G;apply(Da (sum_nonneg fun _ _=>zzCH _) (zc ?_) _).trans
 ·simpa only[CN] using G
 ·intro d hD;exact(CK ..).trans (zc fun r hm=>by rw[CB];exact Gl (zzCH _) (K d hD r hm))
open Finset
lemma bJ {Q:N9}{R:W->N9}{q:W->W}{E Y T M L ell:W}{U:N9}{Z:O}(k:1<=ell)(c:Q.card<=E)(e:∀d∈Q,(R d).card<=Y)(g:∀d∈Q,q d<=M*E)(hU:U.card<=T)(a:E<=T^ell)(h:Z^(2*ell)<=((∑d∈Q,(R d).card:W):O)^(2*(ell-1))*((Q.card*(T^ell*2^L*(2^L)^(2*ell))+U.card^(2*ell)*2^L:W):O)*(∑d∈Q,q d*(R d).card:W)):(Y:O)*Z^(2*ell)<=((M*(2^L*(2^L)^(2*ell)+2^L)*(E*Y*T)^(2*ell):W):O):=by
 have i:=calc _<=∑_d∈Q,Y:=zc e
  _<=_:=by simpa using zD Y c
 have mR:=calc _<=∑_d∈Q,M*E*Y:=zc fun d hd=>zV (g d hd) (e d hd)
  _<=_:=by simpa using zD _ c
 have b:Q.card*(T^ell*2^L*(2^L)^(2*ell))+U.card^(2*ell)*2^L<=T^(2*ell)*(2^L*(2^L)^(2*ell)+2^L):=by calc _<=T^ell*(T^ell*2^L*(2^L)^(2*ell))+T^(2*ell)*2^L:=AM (zD _ (c.trans a)) (zD _ (As hU _))
   _=_:=by rw[two_mul ell,zzCC];ring
 apply(Cs h (zP _)).trans;exact_mod_cast(calc _<=Y*((E*Y)^(2*(ell-1))*(T^(2*ell)*(2^L*(2^L)^(2*ell)+2^L))*(E*(M*E*Y))):=zv _ (zV (zV (As i _) b) mR)
  _=_:=by
   have j:2*ell=2*(ell-1)+2:=by omega
   rw[De (E*Y) T,j,zzCC (E*Y)];ring)
end
end V9
end Erdos387
namespace Erdos387H2
open Real Filter Erdos387
lemma yo (k:W)(a:20<=k):600*(400*k^2+2)<=3^k:=by induction k,a using Au with
 | base=>norm_num
 | succ m hm ih=>rw[CZ 3];nlinarith
lemma yt (k s:W)(q:0<s)(C c:O)(r:0<C)(l:0<c):∀ᶠ t:W in bg,let x:=(t:O)^(600*s);let G:=(t:O)^s;let Y:=2*(t:O)^(297*s)
 C*Y^2*G*G^(1/4:O)<c*x/(log x)^k:=by
 let F:=4*C*((600*s:W):O)^k;have m:0<F:=by dsimp[F];positivity
 have g:=(((Gc (k:O) (by norm_num:(0:O)<1)).tendsto_div_nhds_zero).comp EG).eventually_lt_const (Dm l m);filter_upwards [g,fd 2] with t h ht;intro x G Y;have b:1<(t:O):=mod_cast (show 1<t by omega)
 have j:=zy b;have o:1<x:=one_lt_pow₀ b (by positivity);have p:0<(log x)^k:=DB (zy o) _;have d:=by simpa using h
 have a:=(En (by positivity) m).mp d;have f:(t:O)*((t:O)^(297*s))^2*G*G<=x:=by dsimp[G,x];rw[<-CT,<-DY,<-zzCC,<-zzCC];apply DJ b.le;omega
 have i:=AF (DX b.le (n:=s)) (by norm_num:(1/4:O)<=1);rw[j20] at i;apply(lt_div_iff₀ p).mpr;have e:log x=((600*s:W):O)*log t:=zT ..;rw[e,De ((600*s:W):O) (log (t:O)) k];calc
  _<=(log (t:O))^k*F*(((t:O)^(297*s))^2*G*G):=by apply(Cu (Cs i (show 0<=C*Y^2*G by dsimp[Y,G];positivity)) (by positivity)).trans_eq;dsimp[F,Y,G];push_cast;ring
  _<c*(t:O)*(((t:O)^(297*s))^2*G*G):=Fw a (by dsimp[G];positivity)
  _<=c*x:=by nlinarith only[Cs f l.le]
end Erdos387H2
namespace Erdos387
open Real
lemma yH (z Y a:W)(f:3<=z)(g:Y<=z^a):dR z Y<=2+(a:O):=by
 have d:1<=log (z:O):=by
  apply(le_log_iff_exp_le (by positivity)).mpr;have e:(3:O)<=z:=mod_cast f
  exact exp_one_lt_d9.le.trans (by linarith)
 apply(uQ _ _ (by omega)).trans;apply(CR (by linarith)).mpr;by_cases h:(z-1)*Y=0
 ·rw[h];simp;nlinarith[CE (zP (α:=O) a) (by linarith:0<=log (z:O))]
 ·
  have b:=yX (mod_cast AC h:0<(((z-1)*Y:W):O)) (mod_cast (by rw[CZ,CI (z^a)];exact zV (Ev ..) g):(((z-1)*Y:W):O)<=(z:O)^(a+1));rw[zT] at b;push_cast at b ⊢;nlinarith
end Erdos387
namespace Erdos387H2
open Filter Real Finset S9
def refinedDensity (k Z Q w b:W):Prop:=∀ᶠ x:W in bg,let P:=(zq (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊).filter ze;let S:=(io x Q b k (P.sort (·≥·))).filter (fun n=>CD (n.choose k));let v:=∏p∈P,(1-(k:O)/p)
 S⊆xs k Z x∧aZ k/(log x)^k<=v∧((x:O)/Q)*(v/8)<(S.card:O)
set_option maxHeartbeats 1400000 in
lemma yC:∃K:W,∀k≥max 12 K,∀γ:W,∀Q w b:W,0< Q->2*k< w->(1000:O)*k<= log w->(∀p:W,ze p->w< p->zm Q p)->refinedDensity k γ Q w b->∀ᶠ N:W in bg,let t:W:=2^N;let x:W:=t^(600*k^100);let P:=(Ico (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊).filter ze;let S:=(io x Q b k (P.sort (·≥·))).filter (fun n=>CD (n.choose k));let E:=dp S k (t^(300*k^99)) (t^(600*k^96)) (t^(202*k^100))
 S⊆xs k γ x∧8*E.card< S.card:=by
 obtain⟨C,hC,hpair⟩:=lN;refine⟨max 20 (⌈256*C⌉₊+1),?_⟩;intro k hk γ Q w b hQ hw cf hcop hlo;have u:=(Do ..).trans hk;have j:256*C<=(k:O):=(zY _).trans (by exact_mod_cast(show ⌈256*C⌉₊<=k by omega));have y:20<=k:=by omega
 have Z:0< k:=by omega
 have hkr:0<(k:O):=by exact_mod_cast Z
 let d:=600*k^100;have hd:0< d:=by dsimp[d];positivity
 have jx:Tendsto (fun N:W=>2^N) bg bg:=GE (by decide);have jC:=(nj hd.ne':Tendsto (fun t:W=>t^d) bg bg).comp jx;let r:=((3:O)^k)⁻¹;have hr:0< r:=by positivity
 have si:=((Gd hr).comp EG).comp jC;let F:=(k:O)^2*(k:O)^(k^4)*(d:O)^k;have hF:0< F:=by dsimp[F];positivity
 have l:0< aZ k/(256*Q*F):=Dm (zX _) (by positivity);have c:=(((Gc (k:O) (by norm_num:(0:O)<1)).tendsto_div_nhds_zero).comp (tendsto_natCast_atTop_atTop.comp jx)).eventually_lt_const l;have h3:4000*k^2+20<=3^k:=by have:=yo k y;omega
 filter_upwards [jC.eventually hlo,si.eventually_gt_atTop (w:O),c,fd 1] with N hS hzlarge c hN;let t:W:=2^N;let x:=t^d;let a:=t^(300*k^99);let V:=t^(600*k^96);let U:=t^(202*k^100);let D:=(t:O)^(60*k^100);let z:=(x:O)^r;intro _ _ P S E;let i:=P.sort (·≥·);let v:=Ck k i;have L (p):p∈i↔p∈P:=Fv _;have B:=P.sort_nodup (·≥·);have am:=kd (Finset.pairwise_sort P (·≥·)) B;have bf:v=∏p∈P,(1-(k:O)/p):=by dsimp only[v];rw[dM _ _ B];congr 1;ext p;exact Ba.trans (L p)
 change S⊆_∧_<_ at ⊢;obtain⟨hsub,hdens,ah⟩:=hS;refine⟨hsub,?_⟩;change aZ k/(log x)^k<=∏p∈P,(1-(k:O)/p) at hdens;change((x:O)/Q)*((∏p∈P,(1-(k:O)/p))/8)<(S.card:O) at ah;rw[<-bf] at hdens ah;have ht:1< t:=Nat.one_lt_pow (by omega) (by decide);have ht':1<(t:O):=by exact_mod_cast ht
 have hx:1<(x:O):=by exact_mod_cast Nat.one_lt_pow hd.ne' ht
 have m:(1:O)<=D:=DX ht'.le;have dD:=log_pos ht';have iN:log (x:O)=(d:O)*log t:=by simp[x,log_pow]
 have et:log z=r*((d:O)*log t):=by dsimp only[z];rw[log_rpow (by positivity),iN]
 have pE:log D=((60*k^100:W):O)*log t:=log_pow _ _;have hs:400*(k:O)^2+2<=log D/log z:=by
  have G:(400*(k:O)^2+2)*10<=(3:O)^k:=by
   have:(4000:O)*(k:O)^2+20<=(3:O)^k:=by exact_mod_cast h3
   linarith
  have h:=Cu G (show 0<=(60:O)*(k:O)^100*log t by positivity);rw[pE,et,CS (by positivity)];dsimp[r,d];push_cast;field_simp;linarith
 have g:z<=(a:O):=by
  have cE:2*k<=3^k:=by nlinarith
  have o:(d:O)*r<=((300*k^99:W):O):=by
   dsimp only[r];rw[<-Dq,CR (by positivity)];dsimp[d];push_cast;have nL:2*(k:O)<=(3:O)^k:=by exact_mod_cast cE
   nlinarith[Cs nL (show 0<=300*(k:O)^99 by positivity)]
  dsimp[z,x,a];push_cast;rw[<-Ay (t:O) d,<-rpow_mul (by positivity),<-Ay];exact AF ht'.le o
 have hzD:z<=D:=by apply Dj g;dsimp[a,D];push_cast;apply DJ ht'.le;rw[show k^100=k^99*k by ring];nlinarith only[zv (k^99) (show 5<= k by omega)]
 have f (p)(e:p∈i):ze p∧w< p∧(p:O)< z:=by obtain⟨h,pr⟩:=yS.mp ((L p).mp e);obtain⟨hl,hu⟩:=mem_Ico.mp h;exact⟨pr,by omega,zQ.mp hu⟩
 have Y:=lM x Q b k w a V U u hw cf i am (fun p e=>⟨(f p e).1,(f p e).2.1,hcop _ (f p e).1 (f p e).2.1⟩) hQ (fun p pp e=>hcop p pp (DI (by exact_mod_cast(show (w:O)< a from CM hzlarge g)) e)) z D hzlarge (fun p e=>(f p e).2.2.le) g m hzD hs;have hE:E⊆dp (io x Q b k i) k a V U:=nY _ (il _ _);have e:=hpair k (by omega) N hN;have hv:=bs k i (fun p e=>by have:=(f p e).2.1;omega);let A:=((x:O)/Q)*v;have T:0< A:=jd (Dm (by positivity) (by positivity)) hv;have cG:(k:O)^2*(((x:O)/Q)*(2*v)*Erdos387.W7.bY a V U)<=A/128:=by
  have h:=Cs e (show 0<=2*A*(k:O)^2 by positivity);change _<=2*A*(k:O)^2*(C/(k:O)^3) at h;have h':2*A*(k:O)^2*(C/(k:O)^3)<=A/128:=by field_simp;nlinarith[CE (CE T.le (Du (k:O))) (sub_nonneg.mpr j)]
  dsimp[A] at h h' ⊢;linarith
 have ov:=by change(log (t:O))^(k:O)/(t:O)^(1:O)<_ at c;simpa using c
 have s:(t:O)*((t:O)^(202*k^100))^2*D*D<=x:=by dsimp[D,x];push_cast;rw[<-CT,<-DY,<-zzCC,<-zzCC];apply DJ ht'.le;omega
 have ce:(k:O)^2*((U:O)^2*((k:O)^(k^4)*D*D^(1/4:O)))<=A/256:=by
  have hD:=AF m (by norm_num:(1/4:O)<=1);rw[j20] at hD;have H:=(En (by positivity) (by positivity)).mp ov;have hh:(log (x:O))^k>0:=DB (log_pos hx) _;have J:256*(Q:O)*((k:O)^2*((U:O)^2*((k:O)^(k^4)*D*D^(1/4:O))))*(log (x:O))^k<=(x:O)*aZ k:=by
   rw[iN,De];dsimp[U];push_cast;dsimp[F] at H;have h1:=Cu H.le (show 0<=((t:O)^(202*k^100))^2*D*D by positivity);calc _<=256*Q*((k:O)^2*(((t:O)^(202*k^100))^2*((k:O)^(k^4)*D*D)))*((d:O)^k*(log (t:O))^k):=by gcongr
    _<=_:=by linarith only[h1,Cu s (show 0<=aZ k from (zX _).le)]
  have hq:0<(Q:O):=by exact_mod_cast hQ
  have oi:=(CR hh).mp hdens;have eF:=J.trans (Cs oi (show 0<=(x:O) by positivity));rw[<-CN (x:O) v] at eF;have xg:=oa eF hh;dsimp[A];rw[CS (by norm_num),div_mul_eq_mul_div,CS hq];linarith
 have M:=(show (E.card:O)<=_ by exact_mod_cast zA hE).trans Y;rw[DG] at M;change(E.card:O)<=(k:O)^2*(((x:O)/Q)*(2*v)*_)+_ at M;have q:8*(E.card:O)< S.card:=by dsimp only[A] at cG ce T;linarith only[cG,ce,M,ah,T]
 exact_mod_cast q
open Erdos387 S9 Finset Filter Real
set_option maxHeartbeats 1400000 in
lemma yE (B k γ:W)(hk:20<=k)(hB:3<=B)(g:F9 k)(hg:∀i,B<=g i)(pg:∏i,g i=k.factorial)(L:∀n> k,n≡γ [MOD xz k]->(∀i:Fin k,g i∣n-i)∧∀p:W,ze p->p<=k->¬p∣n.choose k):∀Q w b:W,0< Q->2*k< w->(1000:O)*k<= log w->(∀p:W,ze p->w< p->zm Q p)->refinedDensity k γ Q w b->∀ᶠ t:W in bg,let x:=t^(600*k^100);let P:=(zq (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊).filter ze;let S:=(io x Q b k (P.sort (·≥·))).filter (fun n=>CD (n.choose k));let E:=S.filter fun n=>∃u:F9 k,(∀i:Fin k,u i∣(n-i)/g i)∧n< B*(∏j,u j)∧(∏j,u j)<=n∧∃i,t^(303*k^100)< u i
 S⊆xs k γ x∧16*E.card< S.card:=by
 have hk0:0< k:=by omega
 intro Q w b hQ hw hwlog hcop low;obtain⟨C,hC,hmass⟩:=aV;let s:=k^100;let a:=3^k;let r:=((3:O)^k)⁻¹;have hs:0< s:=by dsimp[s];positivity
 have e:Tendsto (fun t:W=>t^(600*s)) bg bg:=nj (by positivity);have hr:0< r:=by positivity
 have l:=((Gd hr).comp EG).comp e;let F:=(k:O)^a*(k:O)*(k:O)^(k^4);let c:=aZ k/(256*Q);have Fc:0< F:=by dsimp[F];positivity
 have cc:0< c:=Dm (zX _) (by positivity);let A:=∑i,C*(g i)*(2+(a:O));let J:=(k:O)^a*A*2*(2+(a:O));have q:=(tendsto_log_atTop.comp l).eventually_gt_atTop (256*J);filter_upwards [e.eventually low,e.eventually_ge_atTop (2*k),l.eventually_gt_atTop (w:O),l.eventually_gt_atTop ((8*(univ.sup g):W):O),q,yt k s hs F c Fc cc,fd 2] with t hlow xlarge zw zg q rem ht;intro x P S E;let z:=(x:O)^r;let Z:=⌈z⌉₊;let G:=(t:O)^s;let Y:=2*t^(297*s);let y:=P.sort (·≥·);let v:=Ck k y;let D:=(x:O)/Q*v;change _∧_∧_ at hlow;obtain⟨hsub,hdens,hl⟩:=hlow;have N (p):p∈y↔p∈P:=Fv _;have U:=P.sort_nodup (·≥·);have eq:v=∏p∈P,(1-(k:O)/p):=by rw[show v=_ from dM k y U];congr 1;ext p;exact Ba.trans (N p)
 change aZ k/(log x)^k<=∏p∈P,(1-(k:O)/p) at hdens;change(x:O)/Q*((∏p∈P,(1-(k:O)/p))/8)<(S.card:O) at hl;rw[<-eq] at hl hdens;have pr (p)(h:p∈y):ze p∧w< p∧(p:O)< z:=by obtain⟨hI,pp⟩:=yS.mp ((N p).mp h);obtain⟨h1,h2⟩:=Aw.mp hI;exact⟨pp,by omega,zQ.mp h2⟩
 have hv:0< v:=bs k y (fun p h=>hw.trans (pr p h).2.1);have hD:0<=D:=by dsimp only[D];positivity
 have T:1<(t:O):=mod_cast (show 1< t by omega)
 have z1:1< z:=by
  have w1:(1:O)< w:=mod_cast (show 1< w by omega)
  exact w1.trans zw
 have z3:3<=Z:=by have h:w< Z:=zQ.mpr zw;omega
 have hG:1<=G:=DX T.le;have X:log G=(s:O)*log t:=zT ..;have H:log z=r*((600*s:W):O)*log t:=by dsimp only[z,x,s];push_cast;rw[zL (by positivity),zT];push_cast;ring
 have lz:=zy z1;have K:400*(k:O)^2+2<=log G/log z:=by
  rw[CS lz,X,H];have hkr:(600:O)*(400*k^2+2)<=(3:O)^k:=mod_cast yo k hk;have V:(600:O)*(400*k^2+2)*r<=1:=by dsimp[r];rw[<-Dq,div_le_one (by positivity)];exact hkr
  push_cast;nlinarith only[Cu (Cu V (zP s)) (zy T).le]
 have zG:z<= G:=(log_le_log_iff (by positivity) (by positivity)).mp (by
  have h:=(CS lz).mp K;nlinarith[CE (Du (k:O)) lz.le]);have hY:2*x/(t^(303*s)+1)<=Y:=by
  apply Nat.div_le_of_le_mul;calc _=Y*t^(303*s):=by ring
   _<=_:=by nlinarith
 have Yx:Y<=x:=calc _<=t^(297*s+1):=by rw[DY];exact zD _ ht
  _<=_:=Aq (by omega) (by change 297*s+1<=600*s;omega);have xZ:x<=Z^a:=by
  have he:((x:O)^r)^(3^k:W)=x:=by rw[<-Ay,<-Am (by positivity)];simp[r]
  have h:=Da (le_of_lt (Ae (by positivity:0<(x:O)) _)) (zY ((x:O)^r)) (3^k);rw[he] at h;exact_mod_cast h
 have hn (n)(h:n∈S):2*k<=n∧CD (n.choose k)∧bh Z (n.choose k)∧∀j:Fin k,g j∣n-j:=by obtain⟨hi,hγ,hp⟩:=yS.mp (hsub h);have kn:=xlarge.trans (zZ.mp hi).1.le;exact⟨kn,(yS.mp h).2,fun p pp hlt pd=>(zQ.mp hlt).not_ge (hp p pp pd),(L n (by omega) hγ).1⟩
 let R:=(k:O)^(k^4)*G*G^(1/4:O);have he:=aP x k w Q b B (t^(303*s)) Y g (by omega) hw hwlog y (kd (pairwise_sort P (·≥·)) U) (fun p h=>⟨(pr p h).1,(pr p h).2.1⟩) z G zw (fun p h=>(pr p h).2.2) hG zG K hQ hcop hg pg S (il ..) hn hY;have hgg (i:Fin k):0< g i∧8*g i<=Z:=by have o:=zv 8 (le_sup (f:=g) (zC i));exact⟨by have:=hg i;omega,o.trans (zQ.mpr zg).le⟩
 have M:=hmass k Z Y a g (2*D) R (by omega) z3 (Yx.trans xZ) hgg (by positivity) (by dsimp[R,G];positivity);have he':(E.card:O)<=(k:O)^a*((A/log Z)*(2*D)*dR Z Y+k*Y^2*R):=by
  rw[show A/log Z=∑i,C*(g i)*(2+(a:O))/log Z from sum_div ..];have hc (m d:W):(x:O)/(Q*m*d:W)*(2*Ck k y)=2*D/d/m:=by dsimp only[D,v];push_cast;simp only[Dq,nC];ring
  simp_rw[hc] at he;exact he.trans M
 have lZ:0< log (Z:O):=zy (mod_cast (show 1< Z by omega));have hJ:J/log (Z:O)<=1/256:=by rw[CR lZ];have hz':=yX (DI ER z1) (zY z);change 256*J< log z at q;linarith
 have main:(k:O)^a*((A/log Z)*(2*D)*dR Z Y)<=D/256:=by calc _<=(k:O)^a*((A/log Z)*(2*D)*(2+(a:O))):=by gcongr;exact yH _ _ _ z3 (Yx.trans xZ)
   _=(J/log Z)*D:=by dsimp[J];ring
   _<=_:=by linarith only[Cu hJ hD]
 have rem':(k:O)^a*(k*Y^2*R)<=D/256:=by change F*(2*(t:O)^(297*s))^2*G*G^(1/4:O)< c*((t:O)^(600*s))/(log ((t:O)^(600*s)))^k at rem;have h:=Cs hdens (show 0<=((x:O)/Q)/256 by positivity);calc _=F*(2*(t:O)^(297*s))^2*G*G^(1/4:O):=by dsimp[F,Y,R];push_cast;ring
   _<=c*(x:O)/(log (x:O))^k:=by simpa[x,s] using rem.le
   _=((x:O)/Q)/256*(aZ k/(log (x:O))^k):=by dsimp[c];ring
   _<=_:=h.trans_eq (by dsimp[D];ring)
 refine⟨hsub,?_⟩;rw[DG] at he';have:(16:O)*E.card< S.card:=by dsimp only[D] at*;linarith
 exact_mod_cast this
open Filter Finset
end Erdos387H2
end
namespace Erdos387H2
open Real Filter Finset
noncomputable def bP (I:N9)(h:Ii)(i:W)(u:O):Ic:=∑n∈I,DC (Dl*((2*π*(h:O)*((i:O)-n)*u:O):Ic))
private lemma cb (a b:O):‖DC (Dl*(a:Ic))-DC (Dl*(b:Ic))‖<=|a-b|:=by
 have c:DC (Dl*(a:Ic))-DC (Dl*(b:Ic))=DC (Dl*(b:Ic))*(DC (Dl*((a-b:O):Ic))-1):=by
  rw[mul_sub,<-Complex.exp_add,zzCU];push_cast
  ring_nf
 rw[c,CB,CI Dl (b:Ic),GF,CY];exact Real.norm_exp_I_mul_ofReal_sub_one_le
lemma cC (I:N9)(h:Ii)(i:W)(u v:O):‖bP I h i u-bP I h i v‖<= (∑n∈I,|2*π*(h:O)*((i:O)-n)|)* |u-v|:=by rw[bP,bP,<-Bt,Ah];refine(CK ..).trans (zc fun n _=>?_);simpa only[<-mul_sub,ni] using cb (2*π*(h:O)*((i:O)-n)*u) (2*π*(h:O)*((i:O)-n)*v)
lemma cD (I:N9)(q:W)[Co q](h:Ii)(i:W):yP ((h:Cn q)*(i:Cn q))*(∑n∈I,yP (-((h:Cn q)*(n:Cn q))))=bP I h i (q:O)⁻¹:=by
 rw[bP,zf];refine yT rfl fun n _=>?_;rw[<-Di];have a:(h:Cn q)*(i:Cn q)+ -((h:Cn q)*(n:Cn q))=((h*((i:Ii)-n):Ii):Cn q):=by push_cast;ring
 rw[a,BH];congr 1;push_cast;ring
lemma cH (I:N9)(h:Ii)(i:W)(u:O):‖bP I h i u‖<=I.card:=by unfold bP;apply(CK ..).trans_eq;simp only[CI Dl,GF,An,CG,zzCU]
lemma cI (I:N9)(h:Ii)(i N:W)(u:W->O)(v:W->Ic)(g:Antitone u)(b:∀n,0≤u n)(B:O)(q:0≤B)(a:∀j≤N+1,‖∑n∈range j,v n‖≤B):‖∑n∈range (N+1),(u n:Ic)*bP I h i (u n)*v n‖≤B*(u 0*I.card+(u 0)^2*∑n∈I,|2*π*(h:O)*((i:O)-n)|):=by
 let F:=bP I h i;let L:=∑n∈I,|2*π*(h:O)*((i:O)-n)|;let w:=fun j=>(u j:Ic)*F (u j);have m:0<=L:=sum_nonneg fun _ _=>abs_nonneg _;have f (n):‖w n‖<=u n*I.card:=by dsimp only[w];rw[CB,DA,DD,DL (b n)];exact Cs (cH ..) (b n)
 have d (n):‖w (n+1)-w n‖<=(u n-u (n+1))*(I.card+u 0*L):=by
  have k:=g (EO n);have l:=cC I h i (u n) (u (n+1));rw[DL (sub_nonneg.mpr k),norm_sub_rev] at l;have p:w (n+1)-w n=(u (n+1):Ic)*(F (u (n+1))-F (u n))+((u (n+1):Ic)-(u n:Ic))*F (u n):=by dsimp[w];ring
  rw[p];apply(nw ..).trans;rw[CB,CB,<-Complex.ofReal_sub,DA,DA,DD,DD,DL (b _),abs_of_nonpos (sub_nonpos.mpr k)];dsimp only[F,L] at*;linarith only[(Dn (g (zM (n+1))) l (zzCH _) (b 0)),(Cs (cH I h i (u n)) (sub_nonneg.mpr k))]
 let G:=fun j=>∑n∈range j,v n;have ab:=sum_range_by_parts w v (N+1);change ‖∑n∈range (N+1),w n*v n‖<=_;simp only[DQ,Nat.add_sub_cancel] at ab;rw[ab];apply(EC ..).trans;change ‖w N*G (N+1)‖+ ‖∑j∈range N,(w (j+1)-w j)*G (j+1)‖<=_;have e (j)(hj:j∈range N):‖(w (j+1)-w j)*G (j+1)‖<= (u j-u (j+1))*(I.card+u 0*L)*B:=by rw[CB];exact Dn (d j) (a _ (by have:=zN.mp hj;omega)) (zzCH _) ((CE (sub_nonneg.mpr (g (EO _))) (add_nonneg (zP _) (CE (b 0) m))))
 rw[CB];apply(CP (Dn (f N) (a _ CX) (zzCH _) (CE (b _) (zP _))) ((CK ..).trans (zc e))).trans;rw[<-Ah,<-Ah,sum_range_sub'];change u N*I.card*B+(u 0-u N)*(I.card+u 0*L)*B<= B*(u 0*I.card+(u 0)^2*L);nlinarith only[CE (CE (CE (b N) (b 0)) m) q]
end Erdos387H2
namespace Erdos387
section
open Finset
lemma cJ (p N K:W)[Co p](A:Ii)(u:Cn p->Ic)(c:Iz (Cn p))(g:∀v∈c,u v=0)(i:∀v∉c,‖u v‖=1)(f:Ii->Ic)(w:∀x,‖f x‖≤1)(H:O)(G:0≤H)(j:∀a<K,∀b<K,a≠b->∀L:Ii,∀m≤N,‖∑x∈zq L (L+m),f (x+(a:Ii)*p)*conj (f (x+(b:Ii)*p))‖≤H):(K:O)^2* ‖∑x∈zq A (A+N),u (x:Cn p)*f x‖^2≤(N+K*p:W)*(K*N+(K:O)^2*(H+c.card*((N:O)/p+1))):=by
 let J:=zq A (A+N);let I:=zq (A-(K:Ii)*p) (A+N);let z:=fun x:Ii=>u (x:Cn p)*f x;let F:=fun (a:W)(x:Ii)=>if x+(a:Ii)*p∈J then z (x+(a:Ii)*p) else 0;let C:=H+c.card*((N:O)/p+1);have B (x):‖z x‖<=1:=by
  dsimp[z];rw[CB];by_cases h:(x:Cn p)∈c
  ·simp[g _ h]
  ·rw[i _ h,CY];exact w x
 have n (a b:W)(ha:a<K)(hb:b<K):‖∑x∈I,F a x*conj (F b x)‖<=(if b=a then (N:O) else 0)+C:=by
  let l:=max (A-(a:Ii)*p) (A-(b:Ii)*p);let r:=min (A+N-(a:Ii)*p) (A+N-(b:Ii)*p);let m:=(r-l).toNat;let T:=zq l (l+m);have D (a:W) (ha:a<K):(a:Ii)*p<=(K:Ii)*p:=Cu (mod_cast ha.le) (by positivity);have y:m<=N:=by omega
  have d (x:Ii):x∈T↔x∈I∧x+(a:Ii)*p∈J∧x+(b:Ii)*p∈J:=by
   have M:=D a ha;have E:0<=(a:Ii)*p:=by positivity
   simp only[T,I,J,Aw,m,l,r];omega
  let o:=fun (x:Ii)=>z (x+(a:Ii)*p)*conj (z (x+(b:Ii)*p));have t:∑x∈I,F a x*conj (F b x)=∑x∈T,o x:=by
   have e:T=I.filter (fun x:Ii=>x+(a:Ii)*p∈J∧x+(b:Ii)*p∈J):=by ext x;simp only[yS,d]
   rw[e,Ai];apply yT rfl;intro x _;by_cases h:x+(a:Ii)*p∈J<;>by_cases k:x+(b:Ii)*p∈J<;>simp[F,o,h,k]
  rw[t];by_cases eq:b=a
  ·rw[Cz eq];apply(CK ..).trans;calc _<=∑_∈T,(1:O):=zc fun x _=>by dsimp only[o];rw[CB,EI];exact DT (B _) (zzCH _) (B _)
    _<=_:=by simpa[T,Int.card_Ico] using (show (m:O)<=N+C by exact le_add_of_le_of_nonneg (mod_cast y) (by dsimp[C];positivity))
  ·rw[CA eq,Dt];apply(bl p u c g i f w T a b).trans;apply CP (j a ha b hb (Ne.symm eq) l m y);exact(bA p m l c).trans (by gcongr)
 apply(aW z A N K p).trans (Cs _ (by positivity));calc _<=∑a∈range K,∑b∈range K,((if b=a then (N:O) else 0)+C):=zc fun a ha=>zc fun b hb=>n a b (zN.mp ha) (zN.mp hb)
  _=_:=by simp only[AS,sum_ite_eq',An,card_range,CG];rw[yT rfl (fun a ha=>by rw[Cz ha])];simp[C];ring
end
namespace V9
open Finset Real
lemma cK (x k ell E Y T M g h:W)(C:2<=x)(z:1<=ell)(n:4*ell<=x)(H:1<=T)(B:T<=2*x)(w:0<M)(y:0<g)(A:0<h)(a:E<=T^ell)(U Q:N9)(R V:W->N9)(i:W->W)(t:Q⊆zs 1 E)(hU:U⊆zs 1 T)(v:∀d∈Q,R d⊆zs 1 Y)(hV:∀d∈Q,V d⊆U)(c:∀s∈U,Erdos387.bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)(b:∀d∈Q,Erdos387.bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(e:∀d∈Q,zm (i d) d)(o:∀d∈Q,∀r∈R d,zm r (M*g*d))(m:∀d∈Q,∀s∈V d,zm s (M*g*d))(f:∀d∈Q,(Y+1)*h<=d)(α Z:W->W->Ic)(G:∀d∈Q,∀r∈R d,‖α d r‖<=1)(D:∀d∈Q,∀s∈V d,‖Z d s‖<=1):
 let L:=3^k*(4*ell+1);let q:=fun d=>M*g*max 1 d
 haveI:∀d,Co (q d):=fun d=>⟨(zH (zH w y) (Do 1 d)).ne'⟩;let S:=∑d∈Q,‖∑r∈R d,α d r*∑s∈V d,Z d s*yP ((h:Cn (q d))*(i d:Cn (q d))*(r:Cn (q d))⁻¹*(s:Cn (q d))⁻¹)‖
 (Y:O)*S^(2*ell)<=((M*g*(2^L*(2^L)^(2*ell)+2^L)*(E*Y*T)^(2*ell):W):O):=by
 intro L q S;let u (d:W):Co (q d):=⟨(zH (zH w y) (Do 1 d)).ne'⟩;have p (d)(hd:d∈Q):q d=M*g*d:=by dsimp only[q];rw[nM (zo.mp (t hd)).1]
 have card {F:N9}{j:W}(sub:F⊆zs 1 j):F.card<=j:=by simpa using zA sub
 apply bJ z (card t) (fun d hd=>card (v d hd)) (q:=q) (M:=M*g) (fun d hd=>(p d hd).le.trans (zv _ (zo.mp (t hd)).2)) (card hU) a (bG x k ell T Y C z n H B U Q q (fun _=>h) i V R (fun d hd=>p d hd▸Ei _ _) hV (fun d hd s hs=>p d hd▸m d hd s hs) (fun s hs=>(zo.mp (hU hs)).1) (fun s hs=>(zo.mp (hU hs)).2) c b (fun d hd=>(zo.mp (t hd)).1) e (fun d hd r hr=>p d hd▸o d hd r hr) (fun d hd r hr=>(zo.mp (v d hd hr)).2) (fun d hd=>(Bi (Nat.gcd_pos_of_pos_right _ A)).mpr ((zv _ (Az A (Fb d h))).trans (f d hd))) α Z G D)
end V9
namespace InverseRational
open Finset Real
structure W6 where
 p:W
 pos:0<p
 coeff:Cn p
 pole:Cn p
def cL (p:W)(s:Cq (Ii×Ii)):Cq (Cn p×Cn p):=s.map fun t=>((t.1:Cn p),(t.2:Cn p))
noncomputable def W6.valAt (v:W6)(s:Cq (Ii×Ii))(x:Cn v.p):Ic:=haveI:Co v.p:=⟨v.pos.ne'⟩
 dk (fun y=>if y=v.pole then 0 else yP (v.coeff*(y-v.pole)⁻¹)) (cL v.p s) x
noncomputable def cN (t:W6)(s:Cq (Ii×Ii))(x:Ii):Cq W6->Ic
 | []=>t.valAt s x
 | v::vs=>v.valAt s x*cN t s x vs
private lemma cO (t:W6)(s:Cq (Ii×Ii))(a b x:Ii)(vs:Cq W6):cN t ((a,b)::s) x vs=cN t s (x+a) vs*conj (cN t s (x+b) vs):=by induction vs with
 | nil=>simp[cN,W6.valAt,cL,dk]
 | cons v vs ih=>simp only[cN,ih,Db];change(_*_)*( _*_)=(_*_)*(_*_);simp only[W6.valAt,cL,Int.cast_add];ring
private lemma cP (t:W6)(s:Cq (Ii×Ii))(x:Ii)(vs:Cq W6):‖cN t s x vs‖<=1:=by
 have h (v:W6):‖v.valAt s x‖<=1:=by let:Co v.p:=⟨v.pos.ne'⟩;dsimp only[W6.valAt];rw[uX];split<;>simp
 induction vs with
 | nil=>exact h t
 | cons v vs ih=>exact(CB ..).le.trans (DT (h v) (zzCH _) ih)
noncomputable def J5 (N K q:W):L9->W->O
 | [],j=>((N/q:W):O)*(((2*2^j-1:W):O)*sqrt q+2^j)+q
 | p::ps,j=>sqrt (((N+K*p:W):O)*(K*N+(K:O)^2*(J5 N K q ps (j+1)+2^j*((N:O)/p+1))))/K
private lemma cW (N K q j:W)(a:L9):0<=J5 N K q a j:=by cases a<;>simp only[J5]<;>positivity
private lemma cX (f:Ii->Ic)(A:Ii)(m:W):∑x∈zq A (A+m),f x=∑j∈range m,f (A+j):=by symm;apply sum_bij' (fun (j:W) _=>A+(j:Ii)) (fun x _=>(x-A).toNat);all_goals grind
private lemma da (t:W6)(h:t.p.Prime)(j:t.coeff≠0)(N K:W)(o:0<K)(kq:K<=t.p)(vs:Cq W6)(i:∀v∈vs,(v.p:Cn t.p)≠0)(s:Cq (Ii×Ii))(g:∀v∈cL t.p s,v.1≠v.2)(k:2^(ln0 s+ln0 vs)<t.p)(A:Ii)(m:W)(r:m<=N):‖∑x∈zq A (A+m),cN t s x vs‖<= J5 N K t.p (vs.map W6.p) (ln0 s):=by
 let:Cp t.p.Prime:=⟨h⟩;let:Co t.p:=⟨t.pos.ne'⟩;induction vs generalizing s A m with
 | nil=>
  rw[cX];have f:=bF j (pole:=t.pole) (cL t.p s) g (by simpa[cL] using k) (A:Cn t.p) m;simp only[cN,W6.valAt,Int.cast_add,Gm];apply f.trans;simp only[cL,Fj,List.map_nil,J5];gcongr;exact(AH _ t.pos).le
 | cons v vs ih=>
  let:Co v.p:=⟨v.pos.ne'⟩;let y:=vs.map W6.p;let B:=J5 N K t.p y (ln0 s+1);have q:0<=B:=cW ..;let c:=bp v.pole (cL v.p s);have bc:=by simpa[c,cL] using mr v.pole (cL v.p s)
  have u:∀x∈c,v.valAt s x=0:=by intro x hx;simp[W6.valAt,uX,Cz hx,c] at*
  have z:∀x∉c,‖v.valAt s x‖=1:=by intro x hx;simp[W6.valAt,uX,CA hx,c] at*
  have l:=Erdos387.cJ v.p m K A (v.valAt s) c u z (fun x=>cN t s x vs) (fun x=>cP ..) B q (by
   intro a ha b hb ne L n hn;let w:=((a:Ii)*v.p,(b:Ii)*v.p);have d:(w.1:Cn t.p)≠(w.2:Cn t.p):=by dsimp[w];push_cast;intro e;have C:=mul_right_cancel₀ (i v zr) e;apply ne;simpa[EK,zO (ha.trans_le kq),zO (hb.trans_le kq)] using C
   have go:=ih (fun p hp=>i _ (zl _ hp)) (w::s) (by simpa[cL] using And.intro d g) (by convert k using 2;simp only[Eo];omega) L n (hn.trans r);simpa only[w,Eo,cO] using go);change ‖∑x∈zq A (A+m),v.valAt s x*cN t s x vs‖<=_;simp only[List.map_cons,J5];apply(CS (mod_cast o:(0:O)<K)).mpr;apply j19;rw[De,CI (_^2)];apply l.trans;gcongr;exact_mod_cast bc
lemma dc (t:W6)(a:t.p.Prime)(e:t.coeff≠0)(N K:W)(d:0<K)(kq:K<=t.p)(vs:Cq W6)(b:∀v∈vs,(v.p:Cn t.p)≠0)(c:2^(ln0 vs)<t.p)(A:Ii):‖∑x∈zq A (A+N),cN t [] x vs‖<= J5 N K t.p (vs.map W6.p) 0:=da t a e N K d kq vs b [] (by simp[cL]) (by simpa using c) A N CX
end InverseRational
end Erdos387
namespace Y9
open Finset Real
lemma dt (q H:W)[Co q](A B:Ii)(m n:W):∑h∈univ.filter (fun h:Cn q=>H<h.valMinAbs.natAbs),‖av A m h‖* ‖av B n h‖<=(q:O)^2/(H+1):=by
 let D:=fun h:Cn q=>h.valMinAbs.natAbs;let S:=univ.filter (fun h=>H<D h);let T:=Ioo H (q/2+1);have a:∀h∈S,D h∈T:=by intro h hm;exact mem_Ioo.mpr ⟨(yS.mp hm).2,ES (EZ h)⟩
 let c:=(q:O)^2/4;have b (h:Cn q)(hs:h∈S):‖av A m h‖* ‖av B n h‖<=c*((D h:O)^2)⁻¹:=by
  have f:=(yS.mp hs).2;have e:h≠0:=by rintro rfl;simp[D] at f
  apply(Dn (tA _ _ e) (tA _ _ e) (zzCH _) (by positivity)).trans_eq;dsimp[c,D];ring
 apply(zc b).trans;rw[<-Gz a (fun d=>c*((d:O)^2)⁻¹)];calc
  _<=∑d∈T,2*(c*((d:O)^2)⁻¹):=by apply zc;intro d hd;rw[An,CG];apply Cu _ (by dsimp[c];positivity);exact_mod_cast(zA (fun h hh=>yS.mpr ⟨zC _,(yS.mp hh).2⟩)).trans (gL (by grind))
  _=(2*c)*∑d∈T,((d:O)^2)⁻¹:=by simp only[<-CN,zf]
  _<=(2*c)*(2/(H+1)):=Cs (ET H _) (by dsimp[c];positivity)
  _=_:=by dsimp[c];ring
end Y9
namespace Erdos387
namespace V9
open Real
lemma dz (k ell:W)(X Y Z D C:O)(j:2<=k)(o:0<ell)(c:ell<=k^100)(h:1<=X)(l:X^(1/(k:O)^100)<=Y)(i:0<=D)(g:1<=C)(b:Y*Z^(2*ell)<=C*D^(2*ell))(m:0<=Z):X^(1/(k:O)^201)*Z<=C*D:=by
 have kp:(0:O)<k:=mod_cast (by omega:0<k)
 have f:(2:O)<=k:=mod_cast j;have e:(ell:O)<=(k:O)^100:=mod_cast c;have d:(k:O)^201=(k:O)^100*(k:O)^100*k:=by ring
 have a:(1/(k:O)^201)*((2*ell:W):O)<=1/(k:O)^100:=by rw[d];push_cast;field_simp;nlinarith only[e,Cs f (EJ kp.le 100)]
 have exp:=(AF h a).trans l;rw[nN (zero_le_one.trans h)] at exp;apply le_of_pow_le_pow_left₀ (n:=2*ell) (by omega) (CE (zero_le_one.trans g) i);rw[De,De];apply((Cu exp (EJ m _)).trans b).trans;exact Cu (by simpa using DJ g (show 1<=2*ell by omega)) (EJ i _)
end V9
namespace Kloosterman
open Finset Y9
lemma dA (q:W)[Co q](L m s:W)(d:s<q)(e:L+m<q):(∑h:Cn q,av (L:Ii) m h*yP (h*(s:Cn q)))=if s∈yZ L (L+m) then (q:Ic) else 0:=by
 have a (n:Ii) (hn:n∈yZ (L:Ii) (L+m)):(∑h:Cn q,yP (h*((s:Cn q)-(n:Cn q))))=if n=(s:Ii) then (q:Ic) else 0:=by
  rw[Q0.gF];have c:=zZ.mp hn;have b:(s:Cn q)-(n:Cn q)=0↔n=(s:Ii):=by rw[Ex,<-Gm s,GD,Int.ModEq];rw[Int.emod_eq_of_lt (by positivity) (mod_cast d),Int.emod_eq_of_lt (by omega) (by omega)];exact eq_comm
  simp only[b]
 simp only[av,Ah];rw[AK];simp_rw[<-Di,show∀(h:Cn q)(n:Ii),-(h*(n:Cn q))+h*s=h*((s:Cn q)-n) by intros;ring];rw[yT rfl a];simp[zZ,show ((s:Ii)<=(L:Ii)+(m:Ii))↔s<=L+m by omega]
lemma dB (q:W)[Co q](D:N9)(R V:W->N9)(f:W->W->W->Ic)(L m:W->W->W)(B:O)(g:W->W->W)(t:∀d∈D,∀s∈V d,g d s<q)(o:∀d∈D,∀r∈R d,L d r+m d r<q)(j:∀(α Z:W->W->Ic),(∀d∈D,∀r∈R d,‖α d r‖<=1)->(∀d∈D,∀s∈V d,‖Z d s‖<=1)->∑d∈D,‖∑r∈R d,α d r*∑s∈V d,Z d s*f d r s‖<=B):∑d∈D,‖∑r∈R d,∑s∈(V d).filter (fun s=>g d s∈yZ (L d r) (L d r+m d r)),f d r s‖<=(1+yO q)*B:=by
 let A:=fun (d r:W) (h:Cn q)=>av (L d r:Ii) (m d r) h;let c:=fun h=>if h=0 then (q:O) else aX q h;have v:=EA q;have i (h:Cn q):0<c h:=by
  dsimp[c,aX];split_ifs with e
  · positivity
  · have u:=Int.natAbs_pos.mpr (mt (j26 h).mp e);positivity
 have cap d (hd:d∈D) r (hr:r∈R d) h:‖A d r h‖<=c h:=by
  dsimp[c,A];split_ifs with e
  · exact(tB _ _ _).trans (by exact_mod_cast(show m d r<=q by have:=o d hd r hr;omega))
  · exact tA _ _ e
 let F:=fun h d=>∑r∈R d,A d r h*∑s∈V d,yP (h*(g d s:Cn q))*f d r s;have l (h):∑d∈D,‖F h d‖<=c h*B:=by
  apply(Dj _ (Cs (j (fun d r=>A d r h/(c h:Ic)) (fun d s=>yP (h*(g d s:Cn q))) (fun d hd r hr=>by rw[norm_div,DA,DD,ED (i h),div_le_one (i h)];exact cap d hd r hr h) (by simp)) (i h).le));rw[zf];apply zc;intro d _;conv_rhs=>lhs;rw[<-ED (i h),<-DD,<-DA]
  rw[<-CB,zf];apply je;congr 1;apply yT rfl;intro r _;field_simp[show (c h:Ic)≠0 by exact_mod_cast(i h).ne']
 have expand d (hd:d∈D):(q:Ic)*(∑r∈R d,∑s∈(V d).filter (fun s=>g d s∈yZ (L d r) (L d r+m d r)),f d r s)=∑h,F h d:=by dsimp[F,A];rw[AK,zf];apply yT rfl;intro r hr;simp only[Ai,zf];rw[AK];apply yT rfl;intro s hs;simp only[<-CN,<-Ah,dA q _ _ _ (t d hd s hs) (o d hd r hr)];split<;>simp_all
 have k:∑h,c h<=q*(1+yO q):=by
  have w:=vv q;simp only[c];calc
   _<=∑h:Cn q,((if h=0 then (q:O) else 0)+aX q h):=by apply zc;intro h _;split_ifs<;>simp_all[aX]
   _<=_:=by rw[AS,sum_ite_eq'];simp;linarith
 apply nQ (a:=(q:O)) _ (by positivity);rw[zf];calc
  _<=∑d∈D,∑h,‖F h d‖:=by apply zc;intro d hd;rw[<-EB (n:=q),<-CB,expand d hd];exact CK ..
  _<=_:=by rw[AK];apply(zc (fun h _=>l h)).trans;rw[<-Ah,<-CN];exact Cu k ((sum_nonneg (fun _ _=>zzCH _)).trans (j (fun _ _=>0) (fun _ _=>0) (by simp) (by simp)))
lemma dE (q:W)[Co q](D:N9)(R V:W->N9)(a:W->W->W->Ic)(L m:W->W->W)(B:O)(e:∀d∈D,∀s∈V d,s<q)(c:∀d∈D,∀r∈R d,L d r+m d r<q)(b:∀(α Z:W->W->Ic),(∀d∈D,∀r∈R d,‖α d r‖<=1)->(∀d∈D,∀s∈V d,‖Z d s‖<=1)->∑d∈D,‖∑r∈R d,α d r*∑s∈V d,Z d s*a d r s‖<=B):∑d∈D,‖∑r∈R d,∑s∈(V d).filter (fun s=>s∈yZ (L d r) (L d r+m d r)),a d r s‖<=(1+yO q)*B:=dB q D R V a L m B (fun _ s=>s) e c b
end Kloosterman
end Erdos387
namespace Erdos387H2
open Finset OMA.R_Erdos387_erdos_387_R1
def windowAllocation (B k n:W)(g u:F9 k):Prop:=(∀i:Fin k,u i∣(n-i)/g i)∧n<B*(∏i,u i)∧(∏i,u i)<=n
end Erdos387H2
namespace Erdos387
namespace InverseRational
open Real
lemma dF (N K q j:W)(b:L9)(r:0<K)(Z:O)(n:0<Z)(i:Z<=1)(shift:∀p∈b,K*p<=N)(f:1<=(K:O)*Z^(2^(ln0 b):W))(k:∀p∈b,(2:O)^(j+ln0 b)*((N:O)/p+1)<=N*Z^(2^(ln0 b):W))(a:J5 N K q [] (j+ln0 b)<=4*N*Z^(2^(ln0 b):W)):J5 N K q b j<=4*N*Z:=by induction b generalizing j Z with
 | nil=>simpa using a
 | cons p b ih=>
  have exp:2^(ln0 (p::b))=2*(2^(ln0 b)):=by simp[CZ,Ar]
  have l:j+ln0 (p::b)=(j+1)+ln0 b:=by simp;omega
  have e:Z^(2^(ln0 (p::b)):W)=(Z^2)^(2^(ln0 b):W):=by rw[exp,CT]
  have o:Z^2<=1:=pow_le_one₀ n.le i;have c:Z^(2^(ln0 (p::b)):W)<=Z^2:=by rw[e];simpa using Fp (Du Z) o (show 1<=2^(ln0 b) from zzEq _ _ (by decide))
  have h:=ih (j+1) (Z^2) (sq_pos_of_pos n) o (fun z hz=>shift _ (by simp[hz])) (e ▸ f) (fun z hz=>by simpa only[<-l,<-e] using k z (zl _ hz)) (by simpa only[<-l,<-e] using a);have s:((N+K*p:W):O)<=2*(N:O):=by exact_mod_cast(show N+K*p<=2*N by have:=shift p zr;omega)
  have di:=f.trans (Cs c (zP _));have bd:=(Cu (DJ (by norm_num:(1:O)<=2) (Fr j _)) (by positivity)).trans ((k p zr).trans (Cs c (zP _)));rw[J5];apply(CR (mod_cast r:(0:O)<K)).mpr;apply(sqrt_le_left (by positivity)).mpr;have g:=CP h bd;have d:=Cs di (show 0<=(K:O)*N by positivity);have m:=CP (show (K:O)*N<=(K:O)^2*N*Z^2 by linarith only[d]) (Cs g (Du (K:O)));apply(Dn s m ((add_nonneg (by positivity) (CE (Du _) (add_nonneg (cW ..) (by positivity))))) (by positivity)).trans;nlinarith only[CE (CE (Du (K:O)) (Du (N:O))) (Du Z)]
end InverseRational
section
open Finset
lemma dG (n z R:W)(g:0<n)(s:0<R):let P:=n.primeFactors.filter (·<z);let prod:=fun J:N9=>∏p∈J,p;let a:=fun J:N9=>(-1:Ii)^J.card
 (dQ R 1 n z).1+(dQ R 1 n z).2=(∑J∈ps0 P,if prod J<=R then a J else 0) -∑p∈P,bv (n/p) p*∑J∈(ps0 (P.filter (p< ·))),if prod J<=R∧R<p*prod J then a J else 0:=by
 intro P prod a;rw[aL R 1 n z g];have c (p:W):p∈P↔ze p∧p∣n∧p<z:=by simp[P,zK,g.ne',ny]
 by_cases empty:P= ∅
 ·have e:bh z n:=fun p hp hz hd=>by grind
  simp[bv,e,empty,prod,a,s.ne']
 ·have d:=nonempty_iff_ne_empty.mpr empty;let p:=mf0 n;obtain⟨v,hv⟩:=d;obtain⟨vp,vd,vz⟩:=(c _).mp hv;have t:n≠1:=by rintro rfl;exact vp.not_dvd_one vd
  have i:ze p:=BQ t;have k:p∣n:=AD n;have q:p<z:=(zzEF vp.two_le vd).trans_lt vz;have o:=(c _).mpr ⟨i,k,q⟩;have w:¬bh z n:=fun h=>h _ i q k;have j:bv (n/p) p=1:=by simp[bv,(uV g i k).mpr rfl]
  let Q:=P.erase p;have x:P.filter (p< ·)=Q:=by
   ext v;simp only[Q,yS,AJ];constructor
   ·grind
   ·rintro⟨ne,h⟩;obtain⟨vp,vd,_⟩:=(c _).mp h;exact⟨h,lt_of_le_of_ne (zzEF vp.two_le vd) ne.symm⟩
  rw[Bx p (fun b hb ne=>by obtain⟨bp,bd,_⟩:=(c _).mp hb;simp[bv,uV g bp bd,show b≠mf0 n from ne]) (fun h=>(h o).elim),j,CY,x];have f:insert p Q=P:=insert_erase o;have r:p∉Q:=notMem_erase _ _;conv_rhs=>lhs;rw[<-f,sum_powerset_insert r]
  rw[<-AS,<-Bt];simp only[bv,CA w];symm;apply FA;intro J hJ;have m:p∉J:=fun h=>r (mem_powerset.mp hJ h);have u:prod J<=p*prod J:=Gh _ i.pos;simp only[prod,a,AY m,card_insert_of_notMem m,CZ,mul_neg,zzCU] at*;split_ifs<;>omega
end
namespace InverseRational
open Real Finset
lemma dH (t:W6)(f:t.p.Prime)(C:t.coeff≠0)(N K H:W)(m:0 < H)(r:H <= K)(kq:K <= t.p)(vs:Cq W6)(k:∀v∈vs,(v.p:Cn t.p)≠0)(d:∀v∈vs,K*v.p <= N)(e:∀v∈vs,2*2^(ln0 vs)*H <= v.p)(a:4*(2:O)^(ln0 vs)*H <= sqrt t.p)(b:H*t.p <= N)(A:Ii):‖∑x∈zq A (A+N),cN t [] x vs‖<= 4*N*((H:O)^(-(1/(2:O)^(ln0 vs)))):=by
 let J:=ln0 vs;let ρ:=(H:O)^(-(1/(2:O)^J));have h:(0:O)<H:=mod_cast m;have u:(1:O)<=H:=mod_cast m;have B:(0:O)<t.p:=mod_cast t.pos;have o:=m.trans_le r;have F:0<ρ:=Ae h _;have n:ρ<=1:=rpow_le_one_of_one_le_of_nonpos u (neg_nonpos.mpr (by positivity));have l:ρ^(2^J:W)=(H:O)⁻¹:=by dsimp[ρ];rw[<-nN h.le];push_cast;rw[show -(1/(2:O)^J)*2^J=-1 by field_simp,rpow_neg_one]
 have q:(2:O)^J<t.p:=by
  have z:sqrt t.p<=t.p:=Real.sqrt_le_self_iff.mpr (Or.inr (mod_cast t.pos));have w:=Cs u (show 0<=4*(2:O)^J by positivity);have pos:(0:O)<2^J:=by positivity
  change 4*(2:O)^J*H <= sqrt t.p at a;linarith
 apply(dc t f C N K o kq vs k (mod_cast q) A).trans;apply dF _ _ _ _ _ o ρ F n
 ·simpa using d
 ·rw[Fj];change 1<=(K:O)*ρ^(2^J:W);rw[l,<-Dq,CS h,CY];exact_mod_cast r
 ·intro p hm;obtain⟨v,hv,rfl⟩:=List.mem_map.mp hm;have vp:(0:O)<v.p:=mod_cast v.pos
  have s:=(Gh _ o).trans (d v hv);have y:2*(2:O)^J*H<=v.p:=mod_cast e v hv;have D:1<=(N:O)/v.p:=(CS vp).mpr (by simp_all);simp only[Fj,Dt];change 2^J*((N:O)/v.p+1)<=N*ρ^(2^J:W);rw[l,<-Dq,CS h];calc
   _<=2*(2:O)^J*H*((N:O)/v.p):=by nlinarith only[Cs D (CE (show 0<=(2:O)^J by positivity) h.le)]
   _<=v.p*((N:O)/v.p):=by gcongr
   _=_:=by field_simp
 ·simp only[Fj,Dt];change J5 N K t.p [] J<=4*N*ρ^(2^J:W);rw[l,J5,<-Dq,CS h];have L:=Real.sq_sqrt B.le;have G:1 <= sqrt t.p:=(Real.one_le_sqrt).mpr (mod_cast t.pos);have j:(((2*2^J-1:W):O)*sqrt t.p+2^J)*H<=t.p:=by
   have c:((2*2^J-1:W):O)<=2*(2:O)^J:=mod_cast Ev (2*2^J) 1;have g:=Cu a (sqrt_nonneg t.p);change 4*(2:O)^J*H*sqrt t.p<=_ at g;calc _<=(2*(2:O)^J*sqrt t.p+2^J*sqrt t.p)*H:=by gcongr;simpa using Cs G (show (0:O)<=2^J by positivity)
    _ <= _:=by nlinarith
  have i:((N/t.p:W):O)*t.p<=N:=mod_cast j7 N t.p;have E:(H:O)*t.p<=N:=mod_cast b;nlinarith only[E,i,Cs j (show (0:O)<=(N/t.p:W) by positivity),zP (α:=O) N]
end InverseRational
namespace Kloosterman
open Finset Y9
lemma dI (q X:W)[Co q](A:Ii)(a:Cn q):let U:=yZ A (A+2*(X:Ii));let b:=yZ (0:Ii) X
 (q:Ic)*(∑s∈b,((U.filter fun n:Ii=>(n:Cn q)=a+s).card:Ic))=∑h:Cn q,yP (h*a)*av A (2*X) h*conj (av 0 X h):=by
 intro U b;have c (s n:Ii):(∑h:Cn q,yP (h*(a+(s:Cn q)-(n:Cn q))))=if (n:Cn q)=a+s then (q:Ic) else 0:=by rw[Q0.gF];simp only[Ex,show (a+(s:Cn q)=(n:Cn q))↔(n:Cn q)=a+s from eq_comm]
 have d (s:Ii):(q:Ic)*((U.filter fun n:Ii=>(n:Cn q)=a+s).card:Ic)=∑n∈U,∑h:Cn q,yP (h*(a+(s:Cn q)-(n:Cn q))):=by simp_rw[c];rw[<-Ai,An,CG,CI]
 rw[zf];simp_rw[d];conv_lhs=>arg 2;ext s;rw[AK]
 rw[AK];apply yT rfl;intro h _;simp only[av,Be,Nat.cast_ofNat,Dt,Dy];change _=_*(∑n∈U,_)*(∑s∈b,_);rw[zf];apply yT rfl;intro s _;simp only[zf,Ah];apply yT rfl;intro n _;simp only[<-EH,<-Di,neg_neg];congr 1;ring
lemma dW (q X H:W)[Co q](A:Ii)(a:Cn q):let b:=fun h:Cn q=>yP (h*a)*av A (2*X) h*conj (av 0 X h)
 ‖∑h∈univ.filter (fun h:Cn q=>H<h.valMinAbs.natAbs),b h‖<=(q:O)^2/(H+1):=by intro b;apply(CK ..).trans;simpa only[b,CB,ZMod.stdAddChar_apply,Circle.norm_coe,CY,EI] using dt q H A 0 (2*X) X
open Finset
lemma dX (q:W)[Co q](U:N9)(L:Ii)(m:W)(b:W->Cn q)(α:W->Ic)(Z:Ii->Ic)(k:∀u∈U,‖α u‖<=1)(l:∀x∈yZ L (L+m),‖Z x‖<=1):‖∑x∈yZ L (L+m),Z x*∑u∈U,α u*cx q (b u) (x:Cn q)‖^2 <= m*(U.card*m+∑u∈U,∑w∈U.erase u,‖eG q (b u-b w) L m‖):=by
 let V:=yZ L (L+m);let a:=fun x:Ii=>∑u∈U,α u*cx q (b u) (x:Cn q);have j:V.card=m:=by simp[V,Int.card_Ioc]
 have n:‖∑x∈V,Z x*a x‖^2 <= m*∑x∈V,‖a x‖^2:=by have i:=(CK V (fun x=>Z x*a x)).trans (zc fun x hx=>(CB ..).le.trans (Gl (zzCH _) (l x hx)));apply(Da (zzCH _) i 2).trans;simpa only[j] using (nZ (s:=V) (f:=fun x=>‖a x‖))
 apply n.trans (Cs _ (zP _));have e (x:Ii) u w:cx q (b u) (x:Cn q)*conj (cx q (b w) (x:Cn q))=cx q (b u-b w) x:=by dsimp only[cx];split_ifs<;>simp only[Ew,mul_zero,<-EH,<-Di];congr 1;ring
 let F:=fun u w=>α u*conj (α w)*eG q (b u-b w) L m;have c:∑x∈V,a x*conj (a x)=∑u∈U,∑w∈U,F u w:=by
  conv_rhs=>rw[AK]
  simp only[a,Dy,Db,Ah,zf];rw[AK];apply yT rfl;intro u _;rw[AK];apply yT rfl;intro w _;dsimp only[F,eG];rw[zf];apply yT rfl;intro x _;rw[<-e];ring
 have h:(∑x∈V,‖a x‖^2)=‖∑x∈V,a x*conj (a x)‖:=by simp only[Gi,<-Gj,<-Fi,DA,DD];exact(DL (sum_nonneg fun _ _=>Du _)).symm
 rw[h,c];have g (u) (hu:u∈U):∑w∈U,‖F u w‖ <= m+∑w∈U.erase u,‖eG q (b u-b w) L m‖:=by
  have d (w)(hw:w∈U):‖F u w‖<=‖eG q (b u-b w) L m‖:=by simp only[F,CB,EI];exact Gl (zzCH _) (DT (k u hu) (zzCH _) (k w hw))
  rw[<-FM _ _ hu,Ea];apply CP ((d u hu).trans _) (zc fun w hw=>d w (FI hw));rw[eG];apply(CK ..).trans;calc _<=∑_∈V,(1:O):=zc fun x _=>by simp[cx];split_ifs<;>simp
   _=_:=by simp[j]
 apply(CK ..).trans ((zc fun u hu=>(CK ..).trans (g u hu)).trans_eq _);simp[AS]
open Finset Real
lemma dZ (D h J:W)(d:0<D)(U:N9)(c:U⊆zs 1 J):(∑u∈U,∑w∈U.erase u,sqrt (D.gcd (h*(max u w-min u w))))<= U.card*(2*sqrt (D.gcd h)*(J*∑r∈dv0 D,1/sqrt r)):=by
 have one u (hu:u∈U):(∑w∈U.erase u,sqrt (D.gcd (h*(max u w-min u w))))<= 2*sqrt (D.gcd h)*(J*∑r∈dv0 D,1/sqrt r):=by
  let a:=fun w=>max u w-min u w;have b:∀w∈U.erase u,a w∈zs 1 J:=by grind
  rw[<-Gz b (fun v=>sqrt (D.gcd (h*v)))];have count v:((U.erase u).filter (fun w=>a w=v)).card<=2:=by apply(zA (t:={u-v,u+v}) _).trans card_le_two;intro w hw;have e:=(yS.mp hw).2;simp only[a] at e;simp only[mem_insert,mem_singleton];omega
  have per v:sqrt (D.gcd (h*v)) <= sqrt (D.gcd h)*sqrt (D.gcd v):=by rw[<-sqrt_mul (zP _),<-Be];apply sqrt_le_sqrt;exact_mod_cast Az (zH (Nat.gcd_pos_of_pos_left _ d) (Nat.gcd_pos_of_pos_left _ d)) (nV D h v)
  calc
   _<=∑v∈zs 1 J,(2*sqrt (D.gcd h))*sqrt (D.gcd v):=by apply zc;intro v _;rw[An,CG,CN];exact Dn (mod_cast count v) (per v) (sqrt_nonneg _) (by norm_num)
   _ <= _:=by rw[<-zf];exact Cs (yL D J d.ne') (by positivity)
 simpa using zc one
open Finset Erdos387H2 Y9
lemma ea (M d:W)[Co M][Co d](c:zm M d)(a b i:W)(g:a≡b [MOD M])(f:a≡i [MOD d])(h:Ii)(I J:N9):let q:=M*d
 yP ((h:Cn q)*(a:Cn q))*(∑n∈I,yP (-((h:Cn q)*(n:Cn q))))*conj (∑s∈J,yP (-((h:Cn q)*(s:Cn q))))=yP ((h:Cn M)*((b:Cn M)-(i:Cn M))*(d:Cn M)⁻¹)*∑s∈J,bP I h (i+s) (q:O)⁻¹:=by
 intro q;have e:=yM M d c a b i g f h;push_cast at e;rw[e,Dy];conv_lhs=>rw[zf]
 conv_rhs=>rw[zf]
 apply yT rfl;intro s _;rw[<-cD,<-EH,neg_neg,Br,DG,Di];ring
lemma ec (I J:N9)(h:Ii)(i N:W)(u:W->O)(v:W->Ic)(d:Antitone u)(b:∀n,0≤u n)(B:O)(c:0≤B)(a:∀j≤N+1,‖∑n∈range j,v n‖≤B):‖∑n∈range (N+1),(u n:Ic)*(∑s∈J,bP I h (i+s) (u n))*v n‖≤B*∑s∈J,(u 0*I.card+(u 0)^2*∑n∈I,|2*zU*(h:O)*(((i+s:W):O)-n)|):=by simp only[zf,Ah];rw[AK];apply(CK ..).trans (zc fun s _=>?_);simpa only[zf] using cI I h (i+s) N u v d b B c a
private lemma ee (D a b:W):∃z:Cn D,Cx z∧(a:Cn D)-b=(a.dist b:Cn D)*z:=by
 rcases jD b a with le|le
 ·exact⟨1,isUnit_one,by rw[Ff le,Ep le,zzCU]⟩
 ·exact⟨-1,isUnit_one.neg,by rw[Fe le,Ep le];ring⟩
lemma ef {k:W}(i:Fin k)(d:F9 k)(a M h u w:W)(g:∀j,a≡j.val [MOD d j])(c:∀j,∀p:W,ze p->p∣d j->k<=p):let D:=∏j∈univ.erase i,d j;let q:=M*D;let b:=fun v:W=>(h:Cn q)*((a:Cn q)-i.val)*(v:Cn q)⁻¹
 ∀(t:zm M D),zm u q->zm w q->∃z:Cn D,Cx z∧(zb t (b u-b w)).2=((h*(max u w-min u w):W):Cn D)*z:=by
 intro D q b t cu cw;have r:=(Fg u q).2 cu;have o:=(Fg w q).2 cw;let P:=(RingHom.snd (Cn M) (Cn D)).comp (zb t).toRingHom;have n:Cx ((a:Cn D)-i.val):=by obtain⟨z,hz,eq⟩:=ee D a i.val;rw[eq];exact((Fg _ _).2 (aM i g c)).mul hz
 obtain⟨s,hs,sg⟩:=ee D w u;have f:=Fa _ (j22 _ r);have m:=Fa _ (j22 _ o);have e:(u:Cn q)⁻¹-(w:Cn q)⁻¹=((w:Cn q)-u)*(u:Cn q)⁻¹*(w:Cn q)⁻¹:=by calc _=(u:Cn q)⁻¹*((w:Cn q)*(w:Cn q)⁻¹)-(w:Cn q)⁻¹*((u:Cn q)*(u:Cn q)⁻¹):=by rw[FU _ r,FU _ o];ring
  _=_:=by ring
 refine⟨((a:Cn D)-i.val)*s*P ((u:Cn q)⁻¹)*P ((w:Cn q)⁻¹),((n.mul hs).mul (f.map P)).mul (m.map P),?_⟩;change P (b u-b w)=_;dsimp only[b];rw[<-mul_sub,e];simp only[Db,DF,EW,Be];rw[sg,show w.dist u=max u w-min u w by rcases jD u w with l|l<;>simp[Fe l,Ff l,l]];ring
open Finset Real
lemma eg {k:W}(i:Fin k)(d:F9 k)(a M h J:W)[Co M](U:N9)(g:U⊆zs 1 J)(e:∀j,a≡j.val [MOD d j])(c:∀j,∀p:W,ze p->p∣d j->k<=p)(L:Ii)(m:W)(α:W->Ic)(Z:Ii->Ic)(o:∀u∈U,‖α u‖<=1)(n:∀x∈yZ L (L+m),‖Z x‖<=1):let D:=∏j∈univ.erase i,d j
 ∀[Co D],zm M D->CD D->(∀p∈pf0 D,2<p)->(∀u∈U,zm u (M*D))->
 let b:=fun u:W=>(h:Cn (M*D))*((a:Cn (M*D))-i.val)*(u:Cn (M*D))⁻¹;let C:=(log (M*D:W)+(m:O)/(M*D:W))*(4^D.primeFactors.card*sqrt D*M)
 ‖∑x∈yZ L (L+m),Z x*∑u∈U,α u*cx (M*D) (b u) (x:Cn (M*D))‖^2<= m*(U.card*m+C*(U.card*(2*sqrt (D.gcd h)*(J*∑r∈dv0 D,1/sqrt r)))):=by
 intro D inst cop sq odd units b C;have l:0<=C:=by have lg:=Av (M*D);dsimp only[C];positivity
 apply(dX (M*D) U L m b α Z o n).trans;apply Cs (FR _ _) (zP _);apply Dj _ (Cs (dZ D h J (EA D) U g) l);rw[zf];apply zc;intro u hu;rw[zf];apply zc;intro w hw;obtain⟨z,unit,eq⟩:=ef i d a M h u w e c cop (units _ hu) (units _ (FI hw));apply(xQ M D (h*(max u w-min u w)) cop sq odd (b u-b w) z unit eq L m).trans_eq;rw[Nat.gcd_comm (h*_)];dsimp only[C];ring
end Kloosterman
namespace RoughHarmonic
open Finset Real
lemma eh:∃C:O,0<C∧∀k z X B a:W,3<=z->0<B->2*X<=z^a->
 let b:=AO (fun _:Fin k=>ck z (2*X));let D:=fun v:F9 k=>∏j,v j;let c:=fun v=>(zs 1 (2*X/D v)).filter (fun e=>bh z e∧X<B*(D v*e)∧8*B<=e)
 (∑v∈b,∑e∈c v,(1:O)/(D v*e:W))<= (dR z (2*X))^k*(C*B*(2+(a:O))/log z):=by
 obtain⟨C,pos,loc⟩:=ys;refine⟨C,pos,?_⟩;intro k z X B a hz hB hX b D c;let H:=C*B*(2+(a:O))/log z;have one v (hv:v∈b):(∑e∈c v,(1:O)/e)<=H:=by
  by_cases em:(c v).Nonempty
  ·have dp:0<D v:=AA fun j _=>(dK.mp (zR.mp hv j)).1;have f:c v⊆(zs 1 (2*X/D v)).filter (fun e=>bh z e∧2*X/D v<=2*B*e):=by intro e he;obtain⟨bound,rough,lo,_⟩:=yS.mp he;refine yS.mpr ⟨bound,rough,?_⟩;apply Fd;apply(Ge dp).mpr;nlinarith only[lo]
   obtain⟨e,he⟩:=em;have d:=yS.mp he;exact(Fn f (by intros;positivity)).trans (loc z _ B a hz hB (d.2.2.2.trans (zo.mp d.1).2) ((j6 ..).trans hX))
  ·rw[not_nonempty_iff_eq_empty.mp em,sum_empty];dsimp only[H];positivity
 have g:∑v∈b,(1:O)/D v=(dR z (2*X))^k:=by calc _=∑v∈b,∏j,((v j:O)⁻¹):=by simp[D,DZ]
   _=_:=by simpa[b,dR,DZ] using sum_prod_piFinset (ck z (2*X)) (fun (_:Fin k) (e:W)=>(e:O)⁻¹)
 rw[<-g,Ah];apply zc;intro v hv;apply Dj _ (Cs (one v hv) (by positivity:0<=(1:O)/D v));simp[zf,DZ,nC,CI]
end RoughHarmonic
end Erdos387
namespace Erdos387H2
open Filter Real
lemma ei (A m:W)(b:O)(d:0<b)(a:b<3):∀ᶠ k:W in bg,∀X:O,1<X->let z:=X^((3:O)^k)⁻¹;let G:=z^(400*k^2+2:W)
  log G/log z=400*(k:O)^2+2∧G^A*X^(-(1/((k:O)^m*b^k)))<=X^(-(1/(2*(k:O)^m*b^k))):=by
 have r:1<3/b:=(one_lt_div d).mpr a;have e:=tendsto_pow_const_div_const_pow_of_one_lt (m+2) r;have c:=e.eventually_lt_const (show 0<1/(804*((A:O)+1)) by positivity);filter_upwards [c,fd 1] with k sk hk;intro X hx z G;have kp:0<(k:O):=mod_cast hk
 have i:1<=(k:O):=mod_cast hk;have g:0<(3:O)^k:=by positivity
 have h:0<b^k:=by positivity
 have f:0<(k:O)^m:=by positivity
 have j:0<z:=Ae (by linarith) _;have lz:0<log z:=zy (one_lt_rpow hx (inv_pos.mpr g));constructor
 ·dsimp only[G];rw[zT];push_cast;field_simp
 ·change(k:O)^(m+2)/(3/b)^k<_ at sk;rw[div_pow,div_div_eq_mul_div,zzCC] at sk;have s:=(En g (by positivity)).mp sk;dsimp only[G,z];rw[<-CT,<-nN (by linarith:0<=X),<-rpow_add (by linarith:0<X)];apply AF hx.le;push_cast;rw[inv_eq_one_div];field_simp;nlinarith only[s,CE (show 0<=(k:O)^2-1 by nlinarith) (CE (CE (zP A) f.le) h.le),CE (CE f.le (Du (k:O))) h.le]
end Erdos387H2
namespace Erdos387.Kloosterman
open Finset Y9
lemma ej {Z:Type*}(C:Iz Z)(q:Z->W)(a:∀c,Cn (q c))(w:Z->O)(X:W)(A:Ii)(S:Iz Ii)(g:S⊆yZ A (A+X))(e:∀n:Ii,(if n∈S then (1:O) else 0)<=∑c∈C,if (n:Cn (q c))=a c then w c else 0):let U:=yZ A (A+2*(X:Ii));let J:=yZ (0:Ii) X
 (X:O)*S.card<=∑c∈C,w c*∑s∈J,((U.filter (fun n:Ii=>(n:Cn (q c))=a c+s)).card:O):=by
 intro U J;have d (s:Ii)(hs:s∈J):(S.card:O)<=∑c∈C,w c*((U.filter (fun n:Ii=>(n:Cn (q c))=a c+s)).card:O):=by
  have f:S.image (·+s)⊆U:=by grind
  have h:U.filter (fun n=>n-s∈S)=S.image (·+s):=by grind
  have b:(∑n∈U,if n-s∈S then (1:O) else 0)=S.card:=by rw[<-Ai,h,An,zzFP _ (add_left_injective s)];simp
  rw[<-b];apply(zc (fun n _=>e (n-s))).trans_eq;rw[AK];apply yT rfl;intro c _;simp only[j0,sub_eq_iff_eq_add,<-Ai,An,CG,CI]
 calc _=∑_s∈J,(S.card:O):=by simp[J,Int.card_Ioc]
  _<=_:=(zc d).trans_eq (by rw[AK];simp only[zf])
lemma ek {Z:Type*}(C:Iz Z)(q:Z->W)[∀c,Co (q c)](a:∀c,Cn (q c))(w:Z->O)(X H:W)(A:Ii):
 let U:=yZ A (A+2*(X:Ii));let J:=yZ (0:Ii) X;let g:=fun c (h:Cn (q c))=>yP (h*a c)*av A (2*X) h*conj (av 0 X h);let d:=fun c=>univ.filter (fun h:Cn (q c)=>h≠0∧h.valMinAbs.natAbs<=H);let t:=fun c=>w c/(q c:O)
 (∑c∈C,w c*∑s∈J,((U.filter (fun n:Ii=>(n:Cn (q c))=a c+s)).card:O))<= (∑c∈C,t c*(2*(X:O)^2))+‖∑c∈C,(t c:Ic)*∑h∈d c,g c h‖ +∑c∈C,|t c| *((q c:O)^2/(H+1)):=by
 intro U J g d t;let b:=fun c=>univ.filter (fun h:Cn (q c)=>H<h.valMinAbs.natAbs);let e:=fun c=>∑s∈J,((U.filter (fun n:Ii=>(n:Cn (q c))=a c+s)).card:O);have per c:((w c*e c:O):Ic)=(t c*(2*(X:O)^2):O)+(t c:Ic)*(∑h∈d c,g c h)+(t c:Ic)*(∑h∈b c,g c h):=by
  have j:(q c:Ic)*(e c:Ic)=∑h,g c h:=by simpa[e,J,U,g] using (dI (q c) X A (a c))
  have p:univ=insert 0 (d c ∪ b c):=by grind
  have k:(0:Cn (q c))∉d c ∪ b c:=by simp[d,b]
  have o (L:Ii)(m:W):av L m (0:Cn (q c))=(m:Ic):=by simp[av,Int.card_Ioc]
  have z:g c 0=2*(X:Ic)^2:=by simp[g,o];ring
  rw[p,At k,sum_union (Fq.mpr fun h hl hh=>(not_lt_of_ge (yS.mp hl).2.2) (yS.mp hh).2),z] at j;push_cast;rw[<-DG,<-DG,mi,<-j];dsimp only[t];push_cast;field_simp[(Nat.cast_ne_zero.mpr (Dz _))]
 have i:=Ct Complex.re (yT (s₁:=C) rfl (fun c _=>per c));simp only[AS,<-Fi,Complex.add_re,Complex.ofReal_re] at i;change∑c∈C,w c*e c<=_;rw[i];apply CP (FR (Complex.re_le_norm _) _) ((Complex.re_le_norm _).trans _);apply(CK ..).trans (zc (fun c _=>?_));rw[CB,DA,DD];exact Cs (dW (q c) X H A (a c)) (abs_nonneg _)
end Erdos387.Kloosterman
namespace S9
open Finset
noncomputable def en (a:CQ)(Z G:O)(b:L9)(d:W):O:=ab a Z G b (fun e=>if e=d then 1 else 0)
lemma er (a:CQ)(Z G:O)(b:L9)(c:∀p∈b,ze p)(e:b.Nodup)(d:W):
 |en a Z G b d|<=1:=by apply(gH a Z G b _).trans;rw[dO _ _ _ _ _ c e];simp only[apply_ite abs,abs_one,abs_zero];simp[sum_ite_eq'];split<;>norm_num
lemma ey (a:CQ)(Z G:O)(g:L9)(i:∀p∈g,ze p)(j:g.Nodup)(f:W->O):ab a Z G g f=∑d∈al a Z G g,en a Z G g d*f d:=by
 let S:=al a Z G g;let F:=fun (d e:W)=>f d*(if e=d then (1:O) else 0);have b (e)(he:e∈S):∑d∈S,F d e=f e:=by simp[F,mul_ite,he]
 let c:=fun e=>f e-∑d∈S,F d e;have h:ab a Z G g c=0:=by apply abs_nonpos_iff.mp;apply(gH ..).trans;rw[dO _ _ _ _ _ i j];exact je (FA fun e he=>by simp[c,b e he])
 have k:f=fun e=>c e+∑d∈S,F d e:=by funext e;simp[c]
 conv_lhs=>rw[k,gB,h,Dt,ks]
 apply yT rfl;intro d _;dsimp only[F,en];rw[eN,CI]
lemma ez (Z G:O)(b:L9)(c:∀p∈b,ze p)(e:b.Nodup)(a:W->Prop):(if∀p∈b,¬a p then (1:O) else 0)<=∑d∈al true Z G b,if∀p∈pf0 d,a p then en true Z G b d else 0:=by have h:=(ku Z b a c e).1 G;rw[ey _ _ _ _ c e] at h;simpa only[mul_ite,zzCU,mul_zero] using h
def eA (M a k d:W):N9:=(range (M*d)).filter fun r=>(r:Cn M)=a∧∀p∈pf0 d,(r:Cn p).val<k
lemma eC (M a k d:W)(f:0<M)(c:0<d)(n:Ii)(w:O):(∑r∈eA M a k d,if (n:Cn (M*d))=(r:Cn (M*d)) then w else 0)=if (n:Cn M)=a∧∀p∈pf0 d,(n:Cn p).val<k then w else 0:=by
 have:Co (M*d):=⟨(zH f c).ne'⟩;let r:=(n:Cn (M*d)).val;have h:r<M*d:=ZMod.val_lt _;have i:(r:Cn (M*d))=(n:Cn (M*d)):=j25 _;have b (p)(hd:p∣M*d):(r:Cn p)=(n:Cn p):=by simpa using Ct (j21 hd (Cn p)) i
 have g:r∈eA M a k d↔(n:Cn M)=a∧∀p∈pf0 d,(n:Cn p).val<k:=by simp only[eA,yS,zN,h,Eg,b M (DN ..)];exact and_congr_right fun _=>forall_congr' fun p=>forall_congr' fun hp=>by grind
 have e (s)(hs:s∈eA M a k d):(n:Cn (M*d))=(s:Cn (M*d))↔s=r:=by rw[<-i,EK,zO h,zO (zN.mp (yS.mp hs).1),eq_comm]
 calc _=∑s∈eA M a k d,if s=r then w else 0:=yT rfl fun s hs=>by simp only[e s hs]
  _=_:=by simp only[sum_ite_eq',g]
lemma eD (Z G:O)(c:L9)(e:∀p∈c,ze p)(f:c.Nodup)(M a k:W)(b:0<M)(n:Ii):(if (n:Cn M)=a∧∀p∈c,¬ (n:Cn p).val<k then (1:O) else 0)<=∑d∈al true Z G c,∑r∈eA M a k d,if (n:Cn (M*d))=(r:Cn (M*d)) then en true Z G c d else 0:=by
 have h:=ez Z G c e f (fun p=>(n:Cn p).val<k);by_cases hit:(n:Cn M)=a
 ·simp only[hit,Eg];by_cases pass:∀p∈c,¬ (n:Cn p).val<k
  ·rw[Cz pass] at h ⊢;apply h.trans_eq;apply yT rfl;intro d hd;rw[eC _ _ _ _ b (gm _ _ _ _ e _ hd).1];simp[hit]
  ·rw[CA pass] at h ⊢;apply h.trans_eq;apply yT rfl;intro d hd;rw[eC _ _ _ _ b (gm _ _ _ _ e _ hd).1];simp[hit]
 ·simp only[hit,false_and,if_false];apply je;symm;apply FA;intro d hd;rw[eC _ _ _ _ b (gm _ _ _ _ e _ hd).1];simp[hit]
end S9
namespace Erdos387H2
open Finset Erdos387 OMA.R_Erdos387_erdos_387_R1
lemma eR {B k n z:W}{g u:F9 k}(l:k<=n)(m:∏j,g j=k.factorial)(f:∀j:Fin k,g j∣n-j)(b:windowAllocation B k n g u)(h:CD (n.choose k))(a:bh z (n.choose k))(i:Fin k):let D:=∏j∈univ.erase i,u j
 (∀j:Fin k,n≡j.val [MOD u j])∧(∀j,bh z (u j))∧zm (u i) D∧CD D∧bh z D∧u i*D∣n.choose k:=by
 intro D;have d:(∏j,u j)∣n.choose k:=by rw[cofactorization n k g m f];exact GB _ _ fun j _=>b.1 j
 have c:=(AI univ u (zC i))▸d;have e:=(Ei D (u i)).trans c;refine⟨?_,?_,GC (h.squarefree_of_dvd c),h.squarefree_of_dvd e,fun p hp hz hd=>a p hp hz (hd.trans e),c⟩
 ·intro j;exact((AP (j.isLt.le.trans l)).mpr ((b.1 j).trans (BP (f j)))).symm
 ·intro j p hp hz hd;exact a p hp hz ((hd.trans (Fx u (zC j))).trans d)
open Finset
lemma eZ {k D:W}(b:CD D)(V:Iz (F9 k))(a:∀v∈V,∏j,v j=D):V.card<=(2^D.primeFactors.card)^k:=by
 let F:=fun (v:F9 k)(j:Fin k)=>pf0 (v j);let T:=AO (fun _:Fin k=>D.primeFactors.powerset);have dvd v (hv:v∈V) j:v j∣D:=a v hv▸Fx v (zC j);have sub v (hv:v∈V):F v∈T:=by apply zR.mpr;intro j;apply mem_powerset.mpr;intro p hp;exact zK.mpr ⟨BN hp,(BK hp).trans (dvd v hv j),b.ne_zero⟩
 have c:Ef F (V:Set (F9 k)):=by intro v hv w hw eq;funext j;simpa only[F] using ((Fh (b.squarefree_of_dvd (dvd v hv j))).symm.trans ((Ct (fun S:N9=>∏p∈S,p) (congrFun eq j)).trans (Fh (b.squarefree_of_dvd (dvd w hw j)))))
 simpa[T,Fintype.card_piFinset_const] using Ga F sub c
end Erdos387H2
namespace Erdos387
namespace InverseRational
open Finset
def fb (p:W)(b:ze p)(a s r:Cn p):W6:=⟨p,b.pos,a*s⁻¹,-r*s⁻¹⟩
lemma fc (p:W)(c:ze p)(a s r:Cn p)(b:s≠0)(x:Ii):letI:Co p:=⟨c.ne_zero⟩
 (fb p c a s r).valAt [] x=if Cx (r+s*(x:Cn p)) then yP (a*(r+s*(x:Cn p))⁻¹) else 0:=by
 let:Cp (ze p):=⟨c⟩;change(if (x:Cn p)= -r*s⁻¹ then 0 else yP (a*s⁻¹*((x:Cn p)- -r*s⁻¹)⁻¹))=_;have d:r+s*(x:Cn p)=s*((x:Cn p)- -r*s⁻¹):=by field_simp;ring
 rw[d];simp only[isUnit_iff_ne_zero,mul_ne_zero_iff,EU];by_cases pole:(x:Cn p)= -r*s⁻¹
 ·simp[pole]
 ·simp[b,nC,CN,CI]
end InverseRational
namespace V9
open Finset Real
lemma fe (x k ell E Y T M g h A P:W)(hx:2<=x)(hk:2<=k)(hl:1<=ell)(H:4*ell<=x)(X:ell<=k^100)(hT:1<=T)(ht:T<=2*x)(N:(x:O)^(1/(k:O)^100)<=Y)(hM:0<M)(hg:0<g)(hh:0<h)(J:E<=T^ell)(U Q:N9)(c:W->Iz (F9 k))(f:∀d∈Q,(c d).Nonempty)(S:∀d∈Q,∀v∈c d,∏j,v j=d)(sq:∀d∈Q,CD d)(Z:∀d∈Q,d.primeFactors.card<=A)(R V:W->(F9 k)->N9)(D:W->(F9 k)->W)(hQ:Q⊆zs 1 E)(hU:U⊆zs 1 T)(hR:∀d∈Q,∀v∈c d,R d v⊆zs 1 Y)(hV:∀d∈Q,∀v∈c d,V d v⊆U)(p:∀s∈U,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)(o:∀d∈Q,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(t:∀d∈Q,∀v∈c d,zm (D d v) d)(K:∀d∈Q,∀v∈c d,∀r∈R d v,zm r (M*g*d))(F:∀d∈Q,∀v∈c d,∀s∈V d v,zm s (M*g*d))(z:∀d∈Q,(Y+1)*h<=d)(l y:W->(F9 k)->W->W)(n:T<P)(u:∀d∈Q,∀v∈c d,∀r∈R d v,l d v r+y d v r<P)(α β:W->(F9 k)->W->Ic)(wa:∀d∈Q,∀v∈c d,∀r∈R d v,‖α d v r‖<=1)(wb:∀d∈Q,∀v∈c d,∀s∈V d v,‖β d v s‖<=1):let L:=3^k*(4*ell+1);let q:=fun d=>M*g*max 1 d
 haveI:∀d,Co (q d):=fun d=>⟨(zH (zH hM hg) (Do 1 d)).ne'⟩;let e:=fun d v (r s:W)=>α d v r*β d v s*yP ((h:Cn (q d))*(D d v:Cn (q d))*(r:Cn (q d))⁻¹*(s:Cn (q d))⁻¹);let i:=fun d v=>‖∑r∈R d v,∑s∈(V d v).filter (fun s=>s∈yZ (l d v r) (l d v r+y d v r)),e d v r s‖
 (∑d∈Q,∑v∈c d,i d v)<=((2^A)^k:W)*(1+log P)*((M*g*(2^L*(2^L)^(2*ell)+2^L)*(E*Y*T):W)/(x:O)^(1/(k:O)^201)):=by
 intro L q e i;let v:=fun d=>if hd:d∈Q then ((c d).exists_max_image (i d) (f d hd)).choose else 0;have best d (hd:d∈Q):v d∈c d∧∀w∈c d,i d w<=i d (v d):=by simpa[v,hd] using ((c d).exists_max_image (i d) (f d hd)).choose_spec
 have mem d (hd:d∈Q):=(best d hd).1;let C:=M*g*(2^L*(2^L)^(2*ell)+2^L);let B:=(C*(E*Y*T):W)/(x:O)^(1/(k:O)^201);have:Co P:=⟨by omega⟩;have m:(∑d∈Q,i d (v d))<=(1+log P)*B:=by
  apply Kloosterman.dE P Q (fun d=>R d (v d)) (fun d=>V d (v d)) (fun d=>e d (v d)) (fun d=>l d (v d)) (fun d=>y d (v d)) B (fun d hd s hs=>((zo.mp (hU (hV d hd _ (mem d hd) hs))).2).trans_lt n) (fun d hd=>u d hd _ (mem d hd));intro a b ba bb;have est:=cK x k ell E Y T M g h hx hl H hT ht hM hg hh J U Q (fun d=>R d (v d)) (fun d=>V d (v d)) (fun d=>D d (v d)) hQ hU (fun d hd=>hR d hd _ (mem d hd)) (fun d hd=>hV d hd _ (mem d hd)) p o (fun d hd=>t d hd _ (mem d hd)) (fun d hd=>K d hd _ (mem d hd)) (fun d hd=>F d hd _ (mem d hd)) z (fun d r=>a d r*α d (v d) r) (fun d s=>b d s*β d (v d) s) (fun d hd r hr=>by rw[CB];exact DT (ba d hd r hr) (zzCH _) (wa d hd _ (mem d hd) r hr)) (fun d hd s hs=>by rw[CB];exact DT (bb d hd s hs) (zzCH _) (wb d hd _ (mem d hd) s hs))
  apply(CS (by positivity:0<(x:O)^(1/(k:O)^201))).mpr;have G:=dz k ell x Y _ (E*Y*T:W) C hk hl X (mod_cast (by omega:1<=x)) N (zP _) (by exact_mod_cast(show 0<C by dsimp[C];positivity)) (by simpa only[Be,j3,C,L] using est) (sum_nonneg (fun _ _=>zzCH _));rw[CI _ ((x:O)^_),Be C];apply Dj _ G;apply Cs _ (by positivity);apply je;apply yT rfl;intro d _;congr 1;simp only[zf,e];apply yT rfl;intro r _;apply yT rfl;intro s _;ring
 calc
  _<=∑d∈Q,(((2^A)^k:W):O)*i d (v d):=by apply zc;intro d hd;apply(zc ((best d hd).2)).trans;rw[An,CG];apply Cu _ (zzCH _);exact_mod_cast(Erdos387H2.eZ (sq d hd) _ (S d hd)).trans (As (Aq (by decide:0<2) (Z d hd)) k)
  _<=_:=by rw[<-zf,CN];exact Cs m (zP _)
end V9
namespace Kloosterman
open Finset S9 Y9
lemma ff {J:Type*}(I:Iz J)(M b:J->W)(o:∀i∈I,0<M i)(l:L9)(u:∀p∈l,ze p)(B:l.Nodup)(Z G:O)(k X H:W)(A:Ii)(S:Iz Ii)(x:S⊆yZ A (A+X))(r:∀n∈S,∀p∈l,¬ (n:Cn p).val<k)(s:∀n∈S,∃i∈I,(n:Cn (M i))=(b i:Cn (M i))):
 let d:=I×ˢ al true Z G l;let C:=d.sigma (fun e=>eA (M e.1) (b e.1) k e.2);let q:=fun c:C=>M c.val.1.1*c.val.1.2;let z:=fun c:C=>(c.val.2:Cn (q c))
 haveI:∀c:C,Co (q c):=fun c=>let m:=BR.mp (mem_sigma.mp c.property).1
  ⟨(zH (o _ m.1) (gm true Z G l u _ m.2).1).ne'⟩;let w:=fun c:C=>en true Z G l c.val.1.2;let t:=fun c:C=>w c/(q c:O);let L:=fun c:C=>univ.filter (fun h:Cn (q c)=>h≠0∧h.valMinAbs.natAbs<=H)
 (X:O)*S.card<=(∑c:C,t c*(2*(X:O)^2))+ ‖∑c:C,(t c:Ic)*∑h∈L c,yP (h*z c)*av A (2*X) h*conj (av 0 X h)‖ +∑c:C,|t c| *((q c:O)^2/(H+1)):=by
 intro d C q z w t L;let y (c:C):Co (q c):=let m:=BR.mp (mem_sigma.mp c.property).1
  ⟨(zH (o _ m.1) (gm true Z G l u _ m.2).1).ne'⟩;let g:=fun (n:Ii) i=>(n:Cn (M i))=(b i:Cn (M i))∧∀p∈l,¬ (n:Cn p).val<k;have maj n:(if n∈S then (1:O) else 0)<=∑c:C,if (n:Cn (q c))=z c then w c else 0:=by
  have a:(if n∈S then (1:O) else 0)<=∑i∈I,if g n i then (1:O) else 0:=by
   by_cases hn:n∈S
   ·obtain⟨i,hi,h⟩:=s n hn;have v:g n i:=⟨h,r n hn⟩;simpa only[Cz hn,Cz v] using (single_le_sum (f:=fun i=>if g n i then (1:O) else 0) (fun j _=>by split<;>norm_num) hi)
   ·rw[CA hn];positivity
  apply a.trans;dsimp only[q,z,w];rw[nO C (fun e=>if (n:Cn (M e.1.1*e.1.2))=(e.2:Cn (M e.1.1*e.1.2)) then en true Z G l e.1.2 else 0)];dsimp only[C];rw[Gk];dsimp only[d];rw[FW];exact zc fun i hi=>eD Z G l u B (M i) (b i) k (o i hi) n
 exact(ej univ q z w X A S x maj).trans (ek univ q z w X H A)
end Kloosterman
end Erdos387
namespace S9
open Finset
lemma fg (M a k d:W)(e:0<M)(f:0<d)(l:1<=k)(o:∀p∈pf0 d,ze p∧2*k<p∧zm M p):((eA M a k d).card:O)/(M*d:W)=aA k d/M:=by
 let A:=(M*d:W);let C:=eA M a k d;let δ:=(C.card:O)/A-aA k d/M;have g (N:W):(N:O)*|δ|<=C.card+(k:O)^d.primeFactors.card:=by
  let J:=yZ N (2*N);let b:=((J.filter (fun n=>n≡a [MOD M]∧∀p∈pf0 d,n%p<k)).card:O);let h:=fun r=>((J.filter (fun n=>n≡r [MOD M*d])).card:O);have q:(∑r∈C,h r)=b:=by dsimp only[h,b];simp only[<-Bv];rw[AK];apply yT rfl;intro n _;simpa only[Gm,Bk,zzFS] using (eC M a k d e f (n:Ii) 1)
  have c:=gR N M a k d e l o;change |b-(N:O)/M*aA k d|<=_ at c;have i:|(N:O)*(C.card/A)-b|<=C.card:=by
   rw[<-q,show (N:O)*(C.card/A)=∑_r∈C,(N:O)/A by simp;ring,<-Bt];apply(abs_sum_le_sum_abs ..).trans;calc _<=∑_r∈C,(1:O):=zc fun r _=>by rw[abs_sub_comm];exact lw N (M*d) r (zH e f)
    _=_:=by simp
  rw[<-DL (zP (α:=O) N),<-ni];dsimp only[δ];rw[show (N:O)*(C.card/A-aA k d/M)=(N*(C.card/A)-b)+(b-N/M*aA k d) by ring];exact(abs_add_le ..).trans (CP i c)
 apply Ex.mp;by_contra ne;obtain⟨N,hN⟩:=exists_nat_gt ((C.card+(k:O)^d.primeFactors.card)/|δ|);exact(not_lt_of_ge (g N)) ((EP (abs_pos.mpr ne)).mp hN)
lemma fi (M a k:W)(Z G:O)(b:L9)(e:0<M)(h:1<=k)(f:∀p∈b,ze p∧2*k<p∧zm M p)(i:b.Nodup):(∑d∈al true Z G b,∑_r∈eA M a k d,en true Z G b d/(M*d:W))=ab true Z G b (aA k)/M:=by have g:=fun p hp=>(f p hp).1;rw[ey _ _ _ _ g i,sum_div];apply yT rfl;intro d hd;obtain⟨dp,factors⟩:=gm true Z G b g d hd;rw[An,CG];calc _=en true Z G b d*(((eA M a k d).card:O)/(M*d:W)):=by ring
 _=_:=by rw[(fg M a k d e dp h (fun p hp=>f p (factors p hp)))];ring
lemma fj (M a k d:W)(c:0<M):(eA M a k d).card<=d:=by
 apply(Ga (t:=range d) (fun r:W=>r/M) ?_ ?_).trans_eq (card_range d)
 ·intro r hr;apply zN.mpr;apply(Ge c).mpr;simpa[Ar] using zN.mp (yS.mp hr).1
 ·intro r hr s hs eq;change r/M=s/M at eq;calc r=r%M+M*(r/M):=(Gf ..).symm
  _=s:=by rw[(((EK ..).mp ((yS.mp hr).2.1.trans (yS.mp hs).2.1.symm))),eq,Gf]
lemma fk (M a k H G:W)(Z:O)(f:L9)(j:0<M)(m:1<=G)(h:0<=Z)(l:∀p∈f,ze p)(c:f.Pairwise (·>·)):(∑d∈al true Z G f,∑_r∈eA M a k d,
  |en true Z G f d/(M*d:W)| *((M*d:W)^2/(H+1):O)) <= M*(G:O)^3/(H+1):=by
 let S:=al true Z G f;have e:S⊆zs 1 G:=by intro d hd;have b:=jQ true Z G f h l c (mod_cast m) (by simp) d hd;exact zo.mpr ⟨b.1,mod_cast b.2⟩
 have point d (hd:d∈S):|en true Z G f d/(M*d:W)| *((M*d:W)^2/(H+1):O) <=M*(G:O)/(H+1):=by
  have o:(0:O)<(M*d:W):=mod_cast zH j ((zo.mp (e hd)).1);rw[abs_div,ED o];calc _= |en true Z G f d| *(M*d:W)/(H+1):=by field_simp
   _<=_:=by apply Ek _ (by positivity);simpa only[Be,CY] using Dn (er true Z G f l (dh c) d) (show ((M*d:W):O)<=(M*G:W) by exact_mod_cast zv M (zo.mp (e hd)).2) (zP _) zero_le_one
 let B:=M*(G:O)/(H+1);have g:0<=B:=by dsimp[B];positivity
 calc
  _<=∑_d∈S,(G:O)*B:=by apply zc;intro d hd;apply(zc (fun _ _=>point d hd)).trans;rw[An,CG];exact Cu (mod_cast (fj M a k d j).trans (zo.mp (e hd)).2) g
  _<=_:=by rw[An,CG];apply(Cu (mod_cast ((zA e).trans_eq (by simp)):(S.card:O)<=G) (CE (zP _) g)).trans_eq;dsimp only[B];ring
end S9
noncomputable section
namespace Erdos387
namespace Kloosterman
open Finset Erdos387H2
lemma fl {α:Type*}(C:Iz α)(b:α->W)(K:α->Ic)(I J:N9)(h:Ii)(i N:W)(u:W->O)(f:Antitone u)(e:∀n,0≤u n):∃j≤N+1,‖∑a∈C.filter (fun a=>b a<N+1),(u (b a):Ic)*(∑s∈J,bP I h (i+s) (u (b a)))*K a‖≤‖∑a∈C.filter (fun a=>b a<j),K a‖ *∑s∈J,(u 0*I.card+(u 0)^2*∑n∈I,|2*zU*(h:O)*(((i+s:W):O)-n)|):=by
 let F:=fun j=>‖∑a∈C.filter (fun a=>b a<j),K a‖;obtain⟨j,hj,maximal⟩:=(zs 0 (N+1)).exists_max_image F ⟨0,by simp⟩;refine⟨j,(zo.mp hj).2,?_⟩;let v:=fun n=>∑a∈C.filter (fun a=>b a=n),K a;have partials t:(∑n∈range t,v n)=∑a∈C.filter (fun a=>b a<t),K a:=by simpa only[v,zN] using ob C (range t) b K
 let c:=fun n=>(u n:Ic)*(∑s∈J,bP I h (i+s) (u n));have d:(∑n∈range (N+1),c n*v n)=∑a∈C.filter (fun a=>b a<N+1),c (b a)*K a:=by refine Eq.trans ?_ (show (∑n∈range (N+1),∑a∈C.filter (fun a=>b a=n),c (b a)*K a)=∑a∈C.filter (fun a=>b a<N+1),c (b a)*K a by simpa only[zN] using ob C (range (N+1)) b (fun a=>c (b a)*K a));apply yT rfl;intro n _;rw[show c n*v n=∑a∈C.filter (fun a=>b a=n),c n*K a by simp[v,zf]];exact yT rfl fun a ha=>by rw[(yS.mp ha).2]
 change ‖∑a∈C.filter _,c (b a)*K a‖<=_;rw[<-d];exact ec I J h i N u v f e (F j) (zzCH _) fun t ht=>by rw[partials];exact maximal t (zo.mpr ⟨zM _,ht⟩)
lemma fp (R V I J:N9)(A N M i:W)(h:Ii)(m:0<M)(l:∀r∈R,0<r)(K:W->W->Ic):
  let u:=fun n:W=>((M:O)*(A+1+n))⁻¹;let c:=fun n=>(u n:Ic)*(∑s∈J,bP I h (i+s) (u n))
  ∃j≤N+1,‖∑r∈R,∑s∈V.filter (fun s=>s∈yZ (A/r) ((A+(N+1))/r)),c (r*s-(A+1))*K r s‖≤‖∑r∈R,∑s∈V.filter (fun s=>s∈yZ (A/r) ((A+j)/r)),K r s‖ *∑t∈J,(u 0*I.card+(u 0)^2*∑n∈I,|2*zU*(h:O)*(((i+t:W):O)-n)|):=by
 intro u c;let C:=(R×ˢ V).filter fun p=>A<p.1*p.2;let g:=fun p:W×W=>p.1*p.2-(A+1);have d (j:W)(f:W×W->Ic):(∑p∈C.filter (fun p=>g p<j),f p)=∑r∈R,∑s∈V.filter (fun s=>s∈yZ (A/r) ((A+j)/r)),f (r,s):=by simp only[C,g,Ai,FW];apply yT rfl;intro r hr;apply yT rfl;intro s _;have e:=l r hr;simp only[zZ,Ge e,Bi e,Ar s r];grind
 have k:Antitone u:=by intro a b hab;dsimp only[u];apply inv_anti₀ (by positivity);exact Cs (mod_cast BG hab (A+1)) (zP _)
 obtain⟨j,hj,est⟩:=fl C g (fun p=>K p.1 p.2) I J h i N u k (fun n=>by dsimp[u];positivity);refine⟨j,hj,?_⟩;change ‖∑p∈C.filter _,c (g p)*K p.1 p.2‖<=_ at est;rw[d,d] at est;exact est
end Kloosterman
namespace V9
open Finset Real Erdos387H2
lemma fq (x k ell E Y T M g h A P:W)(hx:2<=x)(hk:2<=k)(hl:1<=ell)(Z:4*ell<=x)(ord:ell<=k^100)(hT:1<=T)(ht:T<=2*x)(cut:(x:O)^(1/(k:O)^100)<=Y)(hM:0<M)(hg:0<g)(hh:0<h)(bal:E<=T^ell)(U Q:N9)(a:W->Iz (F9 k))(m:∀d∈Q,(a d).Nonempty)(fac:∀d∈Q,∀v∈a d,∏j,v j=d)(sq:∀d∈Q,CD d)(cnt:∀d∈Q,d.primeFactors.card<=A)(R V:W->(F9 k)->N9)(N:W->(F9 k)->W)(hQ:Q⊆zs 1 E)(hU:U⊆zs 1 T)(hR:∀d∈Q,∀v∈a d,R d v⊆zs 1 Y)(hV:∀d∈Q,∀v∈a d,V d v⊆U)(D:∀s∈U,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)(C:∀d∈Q,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(G:∀d∈Q,∀v∈a d,zm (N d v) d)(copR:∀d∈Q,∀v∈a d,∀r∈R d v,zm r (M*g*d))(X:∀d∈Q,∀v∈a d,∀s∈V d v,zm s (M*g*d))(K:∀d∈Q,(Y+1)*h<=d)(e f:W->(F9 k)->W)(I J:N9)(i:W)(F:O)(hF:0<=F)(B:T<P)(H:∀d∈Q,∀v∈a d,e d v+(f d v+1)<P)(o:∀d∈Q,∀v∈a d,let u:=((M*g*max 1 d:W):O)*(e d v+1)
   (∑t∈J,(u⁻¹*I.card+(u⁻¹)^2*∑n∈I,|2*zU*(h:O)*(((i+t:W):O)-n)|))<=F)(α β:W->(F9 k)->W->Ic)(wa:∀d∈Q,∀v∈a d,∀r∈R d v,‖α d v r‖<=1)(wb:∀d∈Q,∀v∈a d,∀s∈V d v,‖β d v s‖<=1):
  let L:=3^k*(4*ell+1);let q:=fun d=>M*g*max 1 d
  haveI:∀d,Co (q d):=fun d=>⟨(zH (zH hM hg) (Do 1 d)).ne'⟩;let c:=fun d v (r s:W)=>α d v r*β d v s*yP ((h:Cn (q d))*(N d v:Cn (q d))*(r:Cn (q d))⁻¹*(s:Cn (q d))⁻¹);let u:=fun d v (n:W)=>((q d:O)*(e d v+1+n))⁻¹;let w:=fun d v n=>(u d v n:Ic)*(∑t∈J,bP I h (i+t) (u d v n));let z:=fun d v=>‖∑r∈R d v,∑s∈(V d v).filter (fun s=>s∈yZ (e d v/r) ((e d v+(f d v+1))/r)),w d v (r*s-(e d v+1))*c d v r s‖
  (∑d∈Q,∑v∈a d,z d v)<=F*(((2^A)^k:W)*(1+log P)*((M*g*(2^L*(2^L)^(2*ell)+2^L)*(E*Y*T):W)/(x:O)^(1/(k:O)^201))):=by
 intro L q c u w z;let b:=fun d v j=>‖∑r∈R d v,∑s∈(V d v).filter (fun s=>s∈yZ (e d v/r) ((e d v+j)/r)),c d v r s‖;have one d (hd:d∈Q) v (hv:v∈a d):∃j≤f d v+1,z d v≤F*b d v j:=by obtain⟨j,hj,est⟩:=Kloosterman.fp (R d v) (V d v) I J (e d v) (f d v) (q d) i (h:Ii) (zH (zH hM hg) (Do 1 d)) (fun r hr=>(zo.mp (hR d hd v hv hr)).1) (c d v);refine⟨j,hj,?_⟩;rw[CI F];apply Dj _ (Cs (o d hd v hv) (zzCH _));simpa only[Gm,BB,DP] using est
 let l:=fun d v=>if hx:d∈Q∧v∈a d then (one d hx.1 v hx.2).choose else 0;have spec d (hd:d∈Q) v (hv:v∈a d):l d v<=f d v+1∧z d v<=F*b d v (l d v):=by simpa only[l,jn (And.intro hd hv)] using (one d hd v hv).choose_spec
 let p:=fun d v r=>e d v/r;let y:=fun d v r=>(e d v+l d v)/r;let S:=fun d v r=>y d v r-p d v r;have ends d v r:p d v r+S d v r=y d v r:=BE (j5 (Fr ..));apply Dj _ (Cs (fe x k ell E Y T M g h A P hx hk hl Z ord hT ht cut hM hg hh bal U Q a m fac sq cnt R V N hQ hU hR hV D C G copR X K p S B (fun d hd v hv r _=>by rw[ends];apply(j6 ..).trans_lt;exact(BG (spec d hd v hv).1 _).trans_lt (H d hd v hv)) α β wa wb) hF);simp only[ends,zf];exact zc fun d hd=>zc fun v hv=>(spec d hd v hv).2
end V9
namespace Kloosterman
open Finset Real
lemma fu (X q A B i h:W)(f:0<X)(j:0<q)(d:i<=X)(a:X<=B*(q*(A+1))):
  let u:=((q:O)*(A+1))⁻¹
  (∑t∈yZ 0 X,(u*(yZ X (3*X)).card+u^2*∑n∈yZ X (3*X),|2*zU*(h:O)*(((i+t:W):O)-(n:O))|))<= (X:O)*(2*(B:O)+12*zU*(h:O)*(B:O)^2):=by
 intro u;have xp:0<(X:O):=mod_cast f;have c:0<(q:O)*(A+1):=by positivity
 have up:=(inv_pos.mpr c).le;have ux:u*X<=B:=by dsimp only[u];rw[inv_mul_eq_div];apply(CR c).mpr;exact_mod_cast a
 have b:((yZ X (3*X)).card:O)=2*X:=by rw[Nat.card_Ioc,show 3*X-X=2*X by omega];push_cast;rfl
 have amp t (ht:t∈yZ 0 X):(∑n∈yZ X (3*X),|2*zU*(h:O)*(((i+t:W):O)-(n:O))|)<= 2*(X:O)*(2*zU*(h:O)*(3*(X:O))):=by
  apply(zc (g:=fun _=>2*zU*(h:O)*(3*(X:O))) (fun n hn=>?_)).trans_eq
  · rw[An,CG,b]
  · rw[ni,DL (by positivity:0<=2*zU*(h:O))];apply Cs _ (by positivity);rw[jw];push_cast;constructor<;>linarith[show (n:O)<=3*X by exact_mod_cast((zZ.mp hn).2),show (t:O)<=X by exact_mod_cast((zZ.mp ht).2),show (i:O)<=X by exact_mod_cast d,zP (α:=O) n,zP (α:=O) t,zP (α:=O) i]
 apply(zc (g:=fun _=>2*(B:O)+12*zU*(h:O)*(B:O)^2) (fun t ht=>?_)).trans_eq
 · simp only[An,CG,Nat.card_Ioc,Nat.sub_zero]
 · rw[b];calc _<=u*(2*X)+u^2*(2*(X:O)*(2*zU*(h:O)*(3*(X:O)))):=by gcongr;exact amp t ht
   _=2*(u*X)+12*zU*(h:O)*(u*X)^2:=by ring
   _<=_:=by gcongr
end Kloosterman
section
open Finset
private lemma fv {J:N9}{n:W}(a:0<n)(b:∀p∈J,ze p):(∏p∈J,p)∣n↔J⊆(pf0 n):=by
 constructor
 · intro hd p hp;exact zK.mpr ⟨b p hp,(Fx id hp).trans hd,a.ne'⟩
 · intro sub;exact(prod_dvd_prod_of_subset J (pf0 n) id sub).trans n.prod_primeFactors_dvd
private lemma fw (p r n:W)(d:p*r∣n)(c:ze p)(b:0<r)(a:bh p r):bv (n/p) p=bv (n/(p*r)) p:=by
 obtain⟨m,rfl⟩:=d;rw[j12,FE _ c.pos,<-j12,FE _ (zH c.pos b)];have e:bh p (r*m)↔bh p m:=by
  constructor
  · intro h q prime small divides;exact h q prime small (divides.trans (Ei m r))
  · intro h q prime small divides;exact(prime.dvd_mul.mp divides).elim (a q prime small) (h q prime small)
 simp only[bv,e]
lemma fx (n z R:W)(i:0<n)(u:0<R):let P:=(range z).filter ze;let r:=fun J:N9=>∏q∈J,q;let a:=fun J:N9=>(-1:Ii)^J.card
   bv n z=(∑J∈P.powerset,if r J<=R∧r J∣n then a J else 0) -∑p∈P,∑J∈(P.filter (p<·)).powerset,if r J<=R∧R<p*r J∧p*r J∣n then bv (n/(p*r J)) p*a J else 0:=by
 intro P r a;let Q:=n.primeFactors.filter (·<z);have qm p:p∈Q↔p∈P∧p∣n:=by grind
 have f:Q⊆P:=fun p hp=>((qm p).mp hp).1;have sets J (hj:J⊆P):J⊆Q↔r J∣n:=by rw[fv i (fun p hp=>(yS.mp (hj hp)).2)];grind
 have j:Q.powerset=P.powerset.filter (fun J=>r J∣n):=by grind
 rw[<-aL R 1 n z i,dG n z R i u];change(∑J∈Q.powerset,if r J<=R then a J else 0) - (∑p∈Q,bv (n/p) p*∑J∈(Q.filter (p<·)).powerset,if r J<=R∧R<p*r J then a J else 0)=_;congr 1
 · rw[j,Ai];apply yT rfl;omega
 · have w:Q=P.filter (·∣n):=by ext p;simp only[yS,qm]
   conv_lhs=>arg 1;rw[w]
   rw[Ai];apply yT rfl;intro p hp;let S:=P.filter (p<·);have ss J (hj:J∈S.powerset):=(mem_powerset.mp hj).trans (filter_subset _ _);have l:=(yS.mp hp).2;have calcRow J (hj:J∈S.powerset):p*r J∣n↔p∣n∧r J∣n:=by
     have m:p∉J:=fun hpj=>(Nat.lt_irrefl p) (yS.mp (mem_powerset.mp hj hpj)).2;have g:∀q∈insert p J,q.Prime:=by
       intro q c;rcases mem_insert.mp c with e|inside
       · simpa[e] using l
       · exact(yS.mp (ss J hj inside)).2
     rw[<-show (∏q∈insert p J,q)=p*r J by rw[AY m]];rw[fv i g,insert_subset_iff,fv i (fun q c=>(yS.mp (ss J hj c)).2)];simp[zK,i.ne',l]
   have o:(Q.filter (p<·)).powerset=S.powerset.filter (fun J=>r J∣n):=by
     ext J;simp only[yS,mem_powerset];constructor
     · intro h;have c:J⊆Q:=h.trans (filter_subset _ _);exact⟨fun q hq'=>yS.mpr ⟨f (c hq'),(yS.mp (h hq')).2⟩,(sets J (c.trans f)).mp c⟩
     · rintro⟨s,d⟩ q c;exact yS.mpr ⟨((sets J (s.trans (filter_subset _ _))).mpr d) c,(yS.mp (s c)).2⟩
   rw[o,Ai,zf];split_ifs with pd
   · apply yT rfl;intro J hj;by_cases ok:r J<=R∧R<p*r J∧p*r J∣n
     · have d:=((calcRow J hj).mp ok.2.2).2;simp only[Cz ok,Cz d,Cz (And.intro ok.1 ok.2.1)];refine Ct (·*a J) (fw p (r J) n ok.2.2 l (AA fun q c=>(yS.mp (ss J hj c)).2.pos) ?_);intro v vp lt hd;obtain⟨q,c,dq⟩:=(vp.prime.dvd_finsetProd_iff id).mp hd;have t:=(yS.mp (ss J hj c)).2;have x:=(AX vp t).mp dq;have gt:=(yS.mp (mem_powerset.mp hj c)).2;omega
     · rw[CA ok];by_cases d:r J∣n
       · have k:¬(r J<=R∧R<p*r J):=fun h=>ok ⟨h.1,h.2,(calcRow J hj).mpr ⟨pd,d⟩⟩;simp[d,k]
       · simp[d]
   · symm;apply FA;intro J hj;exact CA fun q=>pd (((calcRow J hj).mp q.2.2).1)
private lemma fy {α:Type*}[jf α](u X:W)(a:0<u)(F:W->α):(∑n∈zs 1 X,if u∣n then F (n/u) else 0)=∑m∈zs 1 (X/u),F m:=by
 have b:((zs 1 (X/u)).image (u*·))=(zs 1 X).filter (u∣·):=by
  ext n;simp only[Af,zo,yS];constructor
  · rintro⟨m,⟨hm,hx⟩,rfl⟩;exact⟨⟨zH a hm,by simpa[Ar] using (Bi a).mp hx⟩,DN ..⟩
  · rintro⟨⟨hn,hx⟩,⟨m,rfl⟩⟩;exact⟨m,⟨by grind,(Bi a).mpr (by simpa[Ar] using hx)⟩,rfl⟩
 rw[<-Ai,<-b,jv (by intro x _ y _ h;exact j8 a h)];simp[FE _ a]
private lemma fA (u X:W)(a:0<u)(c:Ii)(b:W->Ii)(f:W->Ic):(∑n∈zs 1 X,((if u∣n then b (n/u)*c else 0:Ii):Ic)*f n)=(c:Ic)*∑m∈zs 1 (X/u),(b m:Ic)*f (u*m):=by
 rw[zf,<-fy u X a];apply yT rfl;intro n _;by_cases d:u∣n
 · simp only[Cz d,j13 d,Int.cast_mul];ring
 · simp[d]
lemma stopped_bilinear_sum (X z R:W)(c:0<R)(f:W->Ic):let P:=(range z).filter ze;let r:=fun J:N9=>∏q∈J,q;let a:=fun J:N9=>(-1:Ii)^J.card
   (∑n∈zs 1 X,(bv n z:Ic)*f n)=(∑J∈P.powerset.filter (fun J=>r J<=R),(a J:Ic)*∑m∈zs 1 (X/r J),f (r J*m)) -∑p∈P,∑J∈(P.filter (p<·)).powerset.filter (fun J=>r J<=R∧R<p*r J),(a J:Ic)*∑m∈zs 1 (X/(p*r J)),(bv m p:Ic)*f (p*r J*m):=by
 intro P r a;have pos J (sub:J⊆P):0<r J:=AA fun p hp=>(yS.mp (sub hp)).2.pos;simp_rw[Ai];calc _=∑n∈zs 1 X,(((∑J∈P.powerset,if r J<=R∧r J∣n then a J else 0) -∑p∈P,∑J∈(P.filter (p<·)).powerset,if r J<=R∧R<p*r J∧p*r J∣n then bv (n/(p*r J)) p*a J else 0:Ii):Ic)*f n:=by apply yT rfl;intro n hn;rw[fx n z R (zo.mp hn).1 c]
   _=_:=by
     simp only[j0,Int.cast_sum,sub_mul,Bt,Ah];congr 1
     · rw[AK];apply yT rfl;intro J hj;by_cases cut:r J<=R
       · simpa[cut] using fA (r J) X (pos J (mem_powerset.mp hj)) (a J) (fun _=>1) f
       · simp[cut]
     · rw[AK];apply yT rfl;intro p hp;rw[AK];apply yT rfl;intro J hj;by_cases cut:r J<=R∧R<p*r J
       · have b:=zH (yS.mp hp).2.pos (pos J ((mem_powerset.mp hj).trans (filter_subset _ _)));simpa only[<-and_assoc,cut,Eg,if_true] using fA (p*r J) X b (a J) (fun m=>bv m p) f
       · have bad n:¬(r J<=R∧R<p*r J∧p*r J∣n):=fun h=>cut ⟨h.1,h.2.1⟩;simp[cut,bad]
lemma fB {p q:W}{I J:N9}(m:ze p)(l:ze q)(d:∀v∈I,ze v∧p<v)(c:∀v∈J,ze v∧q<v)(n:p*(∏v∈I,v)=q*(∏v∈J,v)):p=q∧I=J:=by
 have f:p∉I:=fun h=>(Nat.lt_irrefl p) (d p h).2;have i:q∉J:=fun h=>(Nat.lt_irrefl q) (c q h).2;have pf {a:W}{S:N9}(ha:ze a)(hs:∀v∈S,ze v∧a<v)(na:a∉S):pf0 (a*(∏v∈S,v))=insert a S:=by have b:(∏v∈insert a S,v)=a*∏v∈S,v:=AY na;rw[<-b];apply j16;grind
 have e:=Ct pf0 n;rw[pf m d f,pf l c i] at e;have g:p=q:=by by_contra diff;have k:=mem_insert.mp (e▸mem_insert_self p I:p∈insert q J);have j:=mem_insert.mp (e.symm▸mem_insert_self q J:q∈insert p I);grind
 subst q;exact⟨rfl,by simpa[f,i] using Ct (fun S=>S.erase p) e⟩
lemma fC {m p a:W}(b:p<=a):bh p m↔p<=(if m=1 then a else (mf0 m)):=by
 by_cases unit:m=1
 · simp[unit,bh,b];exact fun q prime _=>prime.ne_one
 · rw[CA unit];exact⟨fun rough=>DS fun lt=>rough _ (BQ unit) lt (AD _),fun h q qp small d=>(Nat.not_lt_of_ge (h.trans (zzEF qp.two_le d))) small⟩
end
namespace Kloosterman
open Finset
lemma fD (q:W)[Co q](D:N9)(U V:W->N9)(a:W->W->W)(c:W->W->W->Ic)(f:W)(B:O)(g:f < q)(h:∀d∈D,∀m∈V d,0 < m∧m <= f)(j:∀d∈D,∀u∈U d,1<=a d u∧a d u<=f)(k:∀(α Z:W->W->Ic),(∀d∈D,∀u∈U d,‖α d u‖<=1)->(∀d∈D,∀m∈V d,‖Z d m‖<=1)->∑d∈D,‖∑u∈U d,α d u*∑m∈V d,Z d m*c d u m‖<=B):∑d∈D,‖∑u∈U d,∑m∈(V d).filter (fun m=>bh (a d u) m),c d u m‖<=(1+yO q)*B:=by
 let b:=fun m:W=>if m=1 then f else (mf0 m);have bound d (hd:d∈D) m (hm:m∈V d):b m<=f:=by
  dsimp only[b];split_ifs with unit
  · exact CX
  · exact(Nat.minFac_le (h d hd m hm).1).trans (h d hd m hm).2
 let L:=fun d u=>a d u-1;let i:=fun d u=>f-L d u;have ends d (hd:d∈D) u (hu:u∈U d):L d u+i d u=f:=BE ((Ev ..).trans (j d hd u hu).2);apply Dj _ (dB q D U V c L i B (fun _ m=>b m) (fun d hd m hm=>(bound d hd m hm).trans_lt g) (fun d hd u hu=>(ends d hd u hu)▸g) k);apply je;apply yT rfl;intro d hd;congr 1;apply yT rfl;intro u hu;apply yT _ (fun _ _=>rfl);ext m;simp only[yS,zZ,ends d hd u hu];apply and_congr_right;intro hm;rw[fC (j d hd u hu).2];change a d u<=b m↔a d u-1<b m∧b m<=f;have:=(j d hd u hu).1;have:=bound d hd m hm;omega
end Kloosterman
namespace InverseRational
open Finset Real
lemma fE (t k c Q Y:W)(G:4<=t)(K:2^k<=t)(B:c+1<=600*k^96)(i:Q<=Y*t^c)(v:W6)(vp:v.p.Prime)(L:v.coeff≠0)(l:Cq W6)(m:ln0 l<=k)(D:∀w∈l,(w.p:Cn v.p)≠0)(d:t^600<=v.p∧t^(600*k^96)*v.p<=Q)(o:∀w∈l,t^600<=w.p∧t^(600*k^96)*w.p<=Q)(A:Ii)(N:W)(H:N<=Y):‖∑x∈zq A (A+N),cN v [] x l‖<= 12*Y*((t:O)^(-(1/(2:O)^k))):=by
 have g:0<t:=by omega
 have compress p (hp:t^(600*k^96)*p<=Q):t*p<=Y:=by apply(Nat.mul_le_mul_right_iff (DB g c)).mp;calc t*p*t^c=t^(c+1)*p:=by rw[CZ];ring
   _<=t^(600*k^96)*p:=zD _ (Aq g B)
   _<=Y*t^c:=hp.trans i
 have j:=(Aq (by decide) m).trans K;have y (e:W)(lo:3<=e):2*2^(ln0 l)*t<=t^e:=by have s:=zD t (zV (Nat.le_trans (by decide:2<=4) G) j);exact s.trans ((show t*t*t=t^3 by ring).le.trans (Aq (n:=t) g lo))
 have E:=y 600 (by decide);have ts:=(show t<=t^600 by simpa using Aq (n:=t) g (by decide:1<=600)).trans d.1;have u (e P:W)(h:6<=e)(hP:t^e<=P):t^6<=P:=(Aq g h).trans hP;have F:=u 600 v.p (by decide) d.1;have z:4*(2:O)^(ln0 l)*t <= sqrt v.p:=by
  apply(Real.le_sqrt (by positivity) (by positivity)).mpr;exact_mod_cast(calc (4*2^(ln0 l)*t)^2<=(t*t*t)^2:=As (zD _ (zV G j)) _
   _=t^6:=by ring
   _<=v.p:=F)
 let ρ:=(t:O)^(-(1/(2:O)^k));have C:(t:O)^(-(1/(2:O)^(ln0 l)))<=ρ:=by apply AF (mod_cast (show 1<=t by omega));apply neg_le_neg;exact Ej (by positivity) (mod_cast Aq (n:=2) (by decide) m)
 let f:=fun x:Ii=>cN v [] x l;have r (a:Ii)(n:W)(yn:Y<=n):‖∑x∈zq a (a+n),f x‖<=4*n*ρ:=by apply(dH v vp L n t t g CX ts l D (fun w hw=>(compress _ (o w hw).2).trans yn) (fun w hw=>E.trans (o w hw).1) z ((compress _ d.2).trans yn) a).trans;exact Cs C (by positivity)
 have q:(∑x∈zq A (A+N),f x)+(∑x∈zq (A+N) (A+N+Y),f x)=∑x∈zq A (A+N+Y),f x:=by rw[<-sum_union (Ico_disjoint_Ico_consecutive ..),Ico_union_Ico_eq_Ico (by omega) (by omega)]
 have a:=r A (N+Y) (by omega);have b:=r (A+N) Y CX;rw[Br,<-mi] at a;change ‖∑x∈zq A (A+N),f x‖<=_;rw[eq_sub_of_add_eq q];apply(EC ..).trans ((CP a b).trans _);have J:0<=ρ:=Real.rpow_nonneg (zP _) _;change 4*((N+Y:W):O)*ρ+4*(Y:O)*ρ<=12*(Y:O)*ρ;rw[Br];nlinarith only[Cu (show (N:O)<=Y by exact_mod_cast H) J]
open Finset Kloosterman
private lemma fF (m n:W)[Co m][Co n](a:zm m n)(b y:Ii):cx (m*n) b y=cx m (b*zh m n:Ii) y*cx n (b*zk m n:Ii) y:=by
 conv_rhs=>rw[CI]
 simpa[cx,map_intCast] using mh m n a 0 (b:Cn (m*n)) (y:Cn (m*n))
def fG (q:W):L9->W
 | []=>q
 | p::ps=>p*fG q ps
lemma fH (q:W)(a:L9):fG q a=a.prod*q:=by induction a with
 | nil=>simp[fG]
 | cons p a ih=>simp[fG,ih,j12]
lemma fI (q:W)(k:ze q)(f:L9)(o:∀p∈f,ze p)(c:f.Nodup)(j:q∉f)(s:W)(u:(s:Cn q)≠0)(i:∀p∈f,(s:Cn p)≠0)(b r:Ii)(bn:(b:Cn q)≠0):∀[Co (fG q f)],∃t:W6,∃vs:Cq W6,t.p=q∧t.coeff≠0∧vs.map W6.p=f∧∀x:Ii,cx (fG q f) b ((r+s*x:Ii):Cn (fG q f))=cN t [] x vs:=by
 let:Cp (ze q):=⟨k⟩;induction f generalizing b with
 | nil=>
  intro inst;exact⟨fb q k b s r,[],rfl,(show (b:Cn q)*(s:Cn q)⁻¹≠0 from CO bn (EV u)),rfl,fun x=>by change cx q b ((r+s*x:Ii):Cn q)=(fb q k b s r).valAt [] x;simpa[cx] using (fc q k b s r u x).symm⟩
 | cons p f ih=>
  intro inst;let d:=fG q f;have n:=o p zr;have g:=fun l hl=>o l (zl p hl);have pos:0<d:=by rw[show d=f.prod*q from fH ..];exact zH (AC (List.prod_ne_zero (fun h=>(g 0 h).ne_zero rfl))) k.pos
  let:Co d:=⟨pos.ne'⟩;let:Co p:=⟨n.ne_zero⟩;have y:p≠q:=fun e=>j (e ▸ zr (a:=p) (l:=f));have m:zm p d:=by rw[show d=f.prod*q from fH ..];apply zm.mul_right _ ((Ap n k).mpr y);exact Nat.coprime_list_prod_right_iff.mpr fun l hl=>(Ap n (g l hl)).mpr (fun eq=>(Ad.mp c).1 (eq▸hl))
  have z:q∣d:=by rw[show d=f.prod*q from fH ..];exact Ei ..
  have gu:=(jM p d m).map (j21 z (Cn q));have w:(zk p d:Cn q)≠0:=by simp_all
  obtain⟨t,vs,tq,nz,map,ev⟩:=ih g (Ad.mp c).2 (fun h=>j (zl _ h)) (fun l hl=>i l (zl _ hl)) (b*zk p d) (by grind);let v:=fb p n ((b*zh p d:Ii):Cn p) s r;refine⟨t,v::vs,tq,nz,by simp[v,fb,map],?_⟩;intro x;change cx (p*d) b ((r+s*x:Ii):Cn (p*d))=v.valAt [] x*cN t [] x vs;rw[fF p d m,<-ev x];congr 1;simpa[cx,v] using (fc p n ((b*zh p d:Ii):Cn p) s r (i p zr) x).symm
open Finset Kloosterman
lemma separated_progression_prefix (t k c Q Y q s:W)(E:4<=t)(G:2^k<=t)(n:c+1<=600*k^96)(l:Q<=Y*t^c)(m:ze q)(f:L9)(y:∀p∈f,ze p)(a:f.Nodup)(g:q∉f)(i:ln0 f<=k)(e:t^600<=q∧t^(600*k^96)*q<=Q)(j:∀p∈f,t^600<=p∧t^(600*k^96)*p<=Q)[Co s](b r A:Ii)(bn:(b:Cn q)≠0)(N:W)(D:N<=Y):
  let d:=fG q f
  ∀[Co d],zm s d->‖∑x∈zq A (A+N),cx (s*d) b ((r+s*x:Ii):Cn (s*d))‖<= 12*Y*((t:O)^(-(1/(2:O)^k))):=by
 intro d nz cop;let:Cp (ze q):=⟨m⟩;have B:q∣d:=by rw[show d=f.prod*q from fH ..];exact Ei ..
 have pd p (hp:p∈f):p∣d:=by rw[show d=f.prod*q from fH ..];exact(List.dvd_prod hp).trans (DN ..)
 have unit {p:W}(pp:ze p)(dvd:p∣d):(s:Cn p)≠0:=by rw[Ne,j24];exact(pp.coprime_iff_not_dvd.mp (cop.coprime_dvd_right dvd).symm)
 have o:=(jM s d cop).map (j21 B (Cn q));have gu:(zk s d:Cn q)≠0:=by simp_all
 obtain⟨v,vs,vq,nonzero,pm,ev⟩:=fI q m f y a g s (unit m B) (fun p hp=>unit (y p hp) (pd p hp)) (b*zk s d) r (by grind);have member w (hw:w∈vs):w.p∈f:=pm▸List.mem_map_of_mem hw;have cw w (hw:w∈vs):(w.p:Cn v.p)≠0:=by rw[vq,Ne,j24];intro dvd;have F:=(AX m (y _ (member w hw))).mp dvd;exact g (F▸member w hw)
 have u:=by simpa[<-pm] using i
 have z:=fE t k c Q Y E G n l v (vq▸m) nonzero vs u cw (vq ▸ e) (fun w hw=>j _ (member w hw)) A N D;let C:=cx s ((b*zh s d:Ii):Cn s) (r:Cn s);have char x:cx (s*d) (b:Cn (s*d)) ((r+s*x:Ii):Cn (s*d))=C*cN v [] x vs:=by rw[fF s d cop,<-ev x];simp[C,d]
 have h:‖C‖<=1:=by dsimp[C,cx];split<;>simp
 simp only[char,<-zf,CB];exact(Gl (zzCH _) h).trans z
end InverseRational
namespace Kloosterman
open Finset S9 Y9
lemma fJ {ι:Type*}(I:Iz ι)(M b:ι->W)(u:∀i∈I,0<M i)(g:L9)(F:∀p∈g,ze p)(Y:g.Nodup)(B G k X H:W)(K r:O)(hk:12<=k)(V:2*k<B)(P:1000*(k:O)<=yO B)(T:1<=G)(s:g.Pairwise (·>·))(wz:(B:O)<K)(j:∀p∈g,B<p∧(p:O)<=K)(J:∀i∈I,∀p∈g,zm (M i) p)(Q:400*(k:O)^2+2<=yO G/yO K)(v:∀i∈I,(M i:O)<=r)(A:Ii)(S:Iz Ii)(U:S⊆yZ A (A+X))(x:∀n∈S,∀p∈g,¬ (n:Cn p).val<k)(y:∀n∈S,∃i∈I,(n:Cn (M i))=(b i:Cn (M i))):
  let β:=400*(k:O)^2;let l:=I×ˢ al true β G g;let C:=l.sigma (fun e=>eA (M e.1) (b e.1) k e.2);let q:=fun c:C=>M c.val.1.1*c.val.1.2;let z:=fun c:C=>(c.val.2:Cn (q c))
  haveI:∀c:C,Co (q c):=fun c=>let m:=BR.mp (mem_sigma.mp c.property).1
   ⟨(zH (u _ m.1) (gm true β G g F _ m.2).1).ne'⟩;let w:=fun c:C=>en true β G g c.val.1.2;let t:=fun c:C=>w c/(q c:O);let L:=fun c:C=>univ.filter (fun h:Cn (q c)=>h≠0∧h.valMinAbs.natAbs<=H);let a:=∑i∈I,(M i:O)⁻¹
  (X:O)*S.card <= a*(4*(X:O)^2*Ck k g+r^2*(G:O)^3/(H+1))+‖∑c:C,(t c:Ic)*∑h∈L c,yP (h*z c)*av A (2*X) h*conj (av 0 X h)‖:=by
 intro β l C q z w t L a;have o (f:ι->W->O):(∑c:C,f c.val.1.1 c.val.1.2)=∑i∈I,∑d∈al true β G g,∑_r∈eA (M i) (b i) k d,f i d:=by rw[nO C (fun e=>f e.1.1 e.1.2)];dsimp only[C];rw[Gk];dsimp only[l];rw[FW]
 have E:ab true β G g (aA k)<=2*Ck k g:=by
  have rel:=(kx k B hk V P (ln0 g) g CX s (fun p hp=>⟨F p hp,(j p hp).1⟩) K G (by positivity) wz (fun p hp=>(j p hp).2)).1 (by dsimp[β] at*;linarith);have R:Z β (yO G/yO K)<=1:=by apply Real.exp_le_one_iff.mpr;dsimp[β];linarith
  linarith[Cs R (bs k g (fun p hp=>by have:=(j p hp).1;omega)).le]
 have N:(∑c:C,t c*(2*(X:O)^2)) <= a*(4*(X:O)^2*Ck k g):=by
  rw[<-Ah];have eq:(∑c:C,t c)=a*ab true β G g (aA k):=by dsimp only[t,w,q,a];rw[o (fun i d=>en true β G g d/(M i*d:W)),Ah];apply yT rfl;intro i hi;rw[fi (M i) (b i) k β G g (u i hi) (by omega) (fun p hp=>⟨F p hp,V.trans (j p hp).1,J i hi p hp⟩) Y];ring
  rw[eq];have nz:0 <= a:=sum_nonneg fun _ _=>by positivity
  calc _<=(a*(2*Ck k g))*(2*X^2):=by gcongr
   _=_:=by ring
 have D:(∑c:C,|t c| *((q c:O)^2/(H+1))) <= a*(r^2*(G:O)^3/(H+1)):=by
  dsimp only[t,w,q,a];rw[o (fun i d=>|en true β G g d/(M i*d:W)| *((M i*d:W)^2/(H+1):O)),Ah];apply zc;intro i hi;apply(fk (M i) (b i) k H G β g (u i hi) T (by dsimp[β];positivity) F s).trans;have mp:0<(M i:O):=mod_cast u i hi
  have sq:(M i:O)^2<=r^2:=by gcongr;exact v i hi
  calc _=(M i:O)⁻¹*((M i:O)^2*(G:O)^3/(H+1)):=by field_simp
   _<=_:=by gcongr
 exact(ff I M b u g F Y β G k X H A S U x y).trans (by linarith only[N,D])
end Kloosterman
namespace RoughHarmonic
open Finset Real Filter
lemma fK (k l B Q b:W)(E:0<B)(A:0<Q)(u:O)(s:0<u):∀ᶠ X:W in bg,let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊;let g:=AO (fun _:Fin l=>ck Z (2*X));let D:=fun v:F9 l=>∏j,v j;let d:=fun v=>(zs 1 (2*X/D v)).filter (fun e=>bh Z e∧X<B*(D v*e)∧8*B<=e);let f:=∑v∈g,∑e∈d v,(((Q*(D v*e):W):O))⁻¹
   ∀(G:W)(v S:O),z<=G->u/(log X)^k<=v->((X:O)/Q)*(v/8)<S->f*(4*(X:O)^2*v+(2*(Q:O)*X)^2*(G:O)^3/((G^4:W)+1))<X*S/(64*(b+1)):=by
 obtain⟨C,cp,est⟩:=eh;let a:=3^k+1;let K:=(2+(a:O))^l*(C*B*(2+(a:O)));let r:=((3:O)^k)⁻¹;have M:0<r:=by dsimp[r];positivity
 have t:=(Gd M).comp EG;have q:=(tendsto_log_atTop.comp t).eventually_gt_atTop (4096*((b:O)+1)*K);have x:=((Gc (k:O) M).tendsto_div_nhds_zero.comp EG).eventually_lt_const (Dm s (show 0<(Q:O)^2 by positivity));filter_upwards [q,x,t.eventually_gt_atTop 3,fd 2] with X big sm large hx;intro z Z g D d f G v S zg dens sample;have L:=by apply Nat.le_of_lt_succ;exact_mod_cast(show (3:O)<Z+1 by have l:=zY z;change(3:O)<z at large;linarith)
 have xp:0<(X:O):=by positivity
 have lx:0<log (X:O):=zy (mod_cast (show 1<X by omega));have lz:0<log (Z:O):=zy (mod_cast (show 1<Z by omega));have c:0<z:=Ae xp _;have N:z^(3^k:W)=(X:O):=by dsimp[z];rw[<-Ay,<-Am xp.le];simp
 have P:=by have p:=Da c.le (zY z) (3^k);rw[N] at p;exact_mod_cast p
 have n:2*X<=Z^a:=by dsimp[a];rw[CZ,Ar];exact zV P (by omega)
 have h:=est l Z X B a L E n;have i:f<=((K/log Z)/(Q:O)):=by
  change(∑v∈g,∑e∈d v,((((Q*(D v*e):W):O))⁻¹))<=_;calc
   _=(∑v∈g,∑e∈d v,(1:O)/(D v*e:W))/(Q:O):=by simp[Dq,Be,nC,CI,zf]
   _<=_:=by apply Ek _ (zP _);apply h.trans;rw[show K/log Z=(2+(a:O))^l*(C*B*(2+(a:O))/log Z) by dsimp[K];ring];apply Cu _ (by positivity);exact Da (by unfold dR;positivity) (yH Z (2*X) a L n) l
 have o:f<=(1/(4096*((b:O)+1)))/Q:=by apply i.trans;apply Ek _ (zP _);apply(CR lz).mpr;have l:=yX c (zY z);change 4096*((b:O)+1)*K<log z at big;rw[one_div_mul_eq_div,CS (by positivity)];linarith
 have F:=by simpa[z,r] using sm
 have m:=(Dm s (DB lx k)).trans_le dens;have T:(Q:O)^2<=v*G:=by
  have p:=(En c (by positivity)).mp F;have U:=(CR (DB lx k)).mp dens;have R:(Q:O)^2<=v*z:=by apply(oa (a:=(log (X:O))^k) _ (DB lx k));nlinarith only[p,Cu U c.le]
  exact R.trans (Cs zg m.le)
 have gp:=c.trans_le zg;have y:(2*(Q:O)*X)^2*(G:O)^3/((G^4:W)+1)<=4*(X:O)^2*v:=by push_cast;apply(CR (by positivity)).mpr;nlinarith only[Cu T (show 0<=4*(X:O)^2*(G:O)^3 by positivity),CE (Du (X:O)) m.le]
 have w:=Dn o (CP (le_refl (4*(X:O)^2*v)) y) (by positivity) (by positivity);apply w.trans_lt;have sp:=nP sample xp;have H:0<(Q:O):=mod_cast A
 field_simp at sp ⊢;nlinarith only[sp,jd (sq_pos_of_pos xp) m]
end RoughHarmonic
namespace Kloosterman
open Finset Y9
lemma fL {α:Type*}[AddCommMonoid α](q H:W)[Co q](m:2*H<q)(f:Cn q->α):(∑a∈univ.filter (fun a:Cn q=>a≠0∧a.valMinAbs.natAbs<=H),f a)=∑j∈zs 1 H,(f (j:Cn q)+f (-(j:Cn q))):=by
 let S:=zs 1 H;have val j (c:j∈S):(j:Cn q).valMinAbs=j:=Gy (by have:=(zo.mp c).2;omega);have negval j (c:j∈S):(-(j:Cn q)).valMinAbs=-(j:Ii):=by have ub:=(zo.mp c).2;rw[ZMod.valMinAbs_neg_of_ne_half,val j c];rw[zzFS,zO (by omega)];omega
 let d:=S.image (fun j:W=>(j:Cn q));let k:=S.image (fun j:W=>-(j:Cn q));have n:Disjoint d k:=by refine Fq.mpr ?_;intro x ha hb;obtain⟨j,c,rfl⟩:=Af.mp ha;obtain⟨i,hi,e⟩:=Af.mp hb;have l:=Ct ZMod.valMinAbs e;rw[negval i hi,val j c] at l;have:=(zo.mp hi).1;omega
 have l:univ.filter (fun a:Cn q=>a≠0∧a.valMinAbs.natAbs<=H)=d ∪ k:=by
   ext x;simp only[yS,zC,Eg,zS];constructor
   · rintro⟨nz,lt⟩;let j:=x.valMinAbs.natAbs;have c:=zo.mpr ⟨Int.natAbs_pos.mpr (mt (j26 x).mp nz),lt⟩;rcases (j23 (a:=x) (b:=(j:Cn q))).mp (by grind) with e|e
     · exact Or.inl (Af.mpr ⟨j,c,e.symm⟩)
     · exact Or.inr (Af.mpr ⟨j,c,e.symm⟩)
   · rintro(h|h)<;>obtain⟨j,c,rfl⟩:=Af.mp h
     · rw[Ne,<-(j26 _),val j c,Int.natAbs_natCast];have:=zo.mp c;omega
     · rw[Ne,<-(j26 _),negval j c,Int.natAbs_neg,Int.natAbs_natCast];have:=zo.mp c;omega
 have g:Ef (fun j:W=>(j:Cn q)) S:=by intro a ha b hb e;have h:=Ct ZMod.valMinAbs e;rw[val a ha,val b hb] at h;exact_mod_cast h
 rw[l,sum_union n,AS];change(∑a∈S.image _,f a)+(∑a∈S.image _,f a)=_;rw[sum_image g,sum_image (fun a ha b hb e=>g ha hb (neg_inj.mp e))]
lemma fP {Z:Type*}(C:Iz Z)(q:Z->W)[∀c,Co (q c)](z:∀c,Cn (q c))(t:Z->O)(X H:W)(A:Ii)(b:∀c∈C,2*H<q c):
  let f:=fun c (h:Cn (q c))=>(t c:Ic)*(yP (h*z c)*av A (2*X) h*conj (av 0 X h))
  ‖∑c∈C,∑h∈univ.filter (fun h:Cn (q c)=>h≠0∧h.valMinAbs.natAbs<=H),f c h‖<= 2*∑j∈zs 1 H,‖∑c∈C,f c (j:Cn (q c))‖:=by
 intro f;have neg q [Co q](h:Cn q) a n:av a n (-h)=conj (av a n h):=by simp[av,Dy,<-EH]
 have sym c h:f c (-h)=conj (f c h):=by simp[f,neg,<-EH]
 rw[yT rfl (fun c hc=>fL (q c) H (b c hc) (f c)),AK];apply(CK ..).trans;rw[zf];apply zc;intro j _;simp_rw[sym,AS,<-Dy];exact(nw ..).trans_eq (by rw[EI,two_mul])
end Kloosterman
end Erdos387
namespace S9
open Finset
lemma fR {α:Type*}[AddCommMonoid α](M a k d:W)(mp:0<M)(dp:0<d)(b:M.Coprime d)(f:W->α):(∑r∈eA M a k d,f r)=∑v∈eA 1 0 k d,f (zu b a v).val:=by
 let R:=fun v:W=>(zu b a v).val;have lt v:R v<M*d:=Nat.chineseRemainder_lt_mul b a v mp.ne' dp.ne';have cd v:R v≡v [MOD d]:=(zu b a v).property.2;have cm v:R v≡a [MOD M]:=(zu b a v).property.1;have small v (hv:v∈eA 1 0 k d):v<d:=by simpa using zN.mp (yS.mp hv).1
 have transfer {x y:W}(eq:x≡y [MOD d])(p:W)(hp:p∈d.primeFactors):(x:Cn p)=(y:Cn p):=(Bk ..).mpr (eq.of_dvd (BK hp));have image:(eA 1 0 k d).image R=eA M a k d:=by
   ext n;constructor
   · intro hn;obtain⟨v,hv,rfl⟩:=Af.mp hn;exact yS.mpr ⟨zN.mpr (lt v),(Bk ..).mpr (cm v),fun p hp=>(transfer (cd v) p hp)▸(yS.mp hv).2.2 p hp⟩
   · intro hn;obtain⟨bound,cong,rough⟩:=yS.mp hn;have e:n≡n%d [MOD d]:=by simp[Bd]
     refine Af.mpr ⟨n%d,yS.mpr ⟨zN.mpr (by simpa using AH n dp),Subsingleton.elim ..,fun p hp=>(transfer e p hp)▸rough p hp⟩,?_⟩;exact(Bd.eq_of_lt_of_lt (j4 b ((Bk ..).mp cong) e) (zN.mp bound) (lt _)).symm
 rw[<-image,sum_image];intro v hv w hw eq;exact Bd.eq_of_lt_of_lt ((cd v).symm.trans (eq ▸ cd w)) (small v hv) (small w hw)
end S9
namespace Erdos387.Kloosterman
open Finset Erdos387H2 S9
lemma fU (M g u a b i v:W)[Co M][Co g][Co u](mu:zm M u)(ug:zm u g)(mg:zm M g)(ab:a≡b [MOD M])(ai:a≡i [MOD u])(h:Ii)(I J:N9):
 let r:=(zu (mg.mul_left ug) a v).val;let c:=(zu mg b v).val;let q:=(M*g)*u
 yP ((h:Cn q)*(r:Cn q))*(∑n∈I,yP (-((h:Cn q)*(n:Cn q))))*conj (∑s∈J,yP (-((h:Cn q)*(s:Cn q))))=yP ((h:Cn (M*g))*((c:Cn (M*g))-(i:Cn (M*g)))*(u:Cn (M*g))⁻¹)*∑s∈J,bP I h (i+s) (q:O)⁻¹:=by intro r c q;have d:=(zu (mg.mul_left ug) a v).property.1;exact ea (M*g) u (mu.mul_left ug.symm) r c i (j4 mg ((d.of_mul_right u).trans ab) ((zu (mg.mul_left ug) a v).property.2)) ((d.of_mul_left M).trans ai) h I J
end Erdos387.Kloosterman
namespace Erdos387H2
open Finset Erdos387
def fV {l:W}(Q b:W)(shift v:F9 l):W:=if h:∃a,a≡b [MOD Q]∧∀j,a≡shift j [MOD v j] then h.choose else 0
private lemma fW {l Q b n:W}{shift v:F9 l}(i:n≡b [MOD Q])(d:∀j,n≡shift j [MOD v j])(h:CD (∏j,v j))(g:zm Q (∏j,v j)):n≡fV Q b shift v [MOD Q*(∏j,v j)]:=by
 let D:=∏j,v j;have c:∃a,a≡b [MOD Q]∧∀j,a≡shift j [MOD v j]:=⟨n,i,d⟩;let a:=fV Q b shift v;have k:a≡b [MOD Q]∧∀j,a≡shift j [MOD v j]:=by simpa only[a,fV,jn c] using c.choose_spec
 apply(Ag g).mp;refine⟨i.trans k.1.symm,?_⟩;have m:=((Nat.squarefree_iff_nodup_primeFactorsList h.ne_zero).mp h).pairwise_of_forall_ne fun p f q hq ne=>(Ap (j17 f) (j17 hq)).mpr ne;change n≡a [MOD D];rw[<-Nat.prod_primeFactorsList (n:=D) h.ne_zero];apply(Nat.modEq_list_prod_iff m).mpr;intro idx;have f:=List.get_mem (pl0 D) idx;obtain⟨j,_,dv⟩:=((j17 f).prime.dvd_finsetProd_iff v).mp (Nat.dvd_of_mem_primeFactorsList f);exact((d j).trans (k.2 j).symm).of_dvd dv
def labelledWindow {l:W}(Q b B X z f d:W)(shift:F9 l):Iz ((_v:F9 l)×W):=let c:=AO (fun _:Fin l=>ck z (2*X));let D:=fun v:F9 l=>∏j,v j
 (c.filter fun v=>CD (D v)∧zm Q (D v)∧∃a,a≡b [MOD Q]∧∀j,a≡shift j [MOD v j]).sigma fun v=>(zs 1 (2*X/D v)).filter fun e=>bh z e∧X<B*(D v*e)∧8*B<=e∧f<e∧e<=d∧zm (Q*D v) e
def labelledResidue {l:W}(Q b i:W)(shift:F9 l)(c:(_v:F9 l)×W):W:=if h:zm (Q*∏j,c.1 j) c.2 then (zu h (fV Q b shift c.1) i).val else 0
/-- Splitting one actual allocation factor produces a certified complementary row. -/
lemma factor_window_cover {B k n z X Q b lo hi:W} {g u:F9 k}
   (Y:k≤n) (J:∏j,g j=k.factorial) (F:∀j:Fin k,g j∣n-j)
   (o:windowAllocation B k n g u) (T:CD (n.choose k))
   (r:bh z (n.choose k)) (P:n≡b [MOD Q]) (S:X<n∧n≤2*X)
   (i:Fin k) (f e:W) (a:u i=f*e) (G:lo<e∧e≤hi)
   (A:8*B≤e) (x:∀p:W,p.Prime->z≤p->Q.Coprime p) :
   let v:=Function.update u i f
   let c:(_:F9 k)×W:=⟨v,e⟩
   c ∈ labelledWindow Q b B X z lo hi Fin.val ∧
     n≡labelledResidue Q b i.val Fin.val c [MOD (Q*∏j,v j)*e]:=by
 intro v c
 let D:=∏j∈univ.erase i,u j
 let d:=∏j,v j
 have s:d=f*D:=by simp [d,v,D,prod_update_of_mem,sdiff_singleton_eq_erase]
 have w:d*e=∏j,u j:=by
   rw [s,mul_right_comm f D e,←a]
   exact AI _ _ (zC i)
 obtain ⟨lab,_,_,_,_,dv⟩:=eR Y J F o T r i
 have t:d*e∣n.choose k:=by
   change u i*D∣n.choose k at dv
   simpa only [s,a,mul_right_comm f D e] using dv
 have L:=T.squarefree_of_dvd t
 have sd':=L.squarefree_of_dvd (DN d e)
 have U:d.Coprime e:=GC L
 have allR {m:W} (dm:m∣d*e):bh z m:=fun p hp hz hm => r p hp hz ((hm.trans dm).trans t)
 have qcop {m:W} (dm:m∣d*e):Q.Coprime m:=by
   apply Gb;intro p hp pq pm
   have Z:z≤p:=DS fun h => (allR dm p hp h) pm
   exact (hp.coprime_iff_not_dvd.mp (x p hp Z).symm) pq
 have H:d∣d*e:=DN d e
 have N:e∣d*e:=Ei e d
 have K:(Q*d).Coprime e:=(qcop N).mul_left U
 have E:d*e≤2*X:=w ▸ o.2.2.trans S.2
 have pos:0<d*e:=L.ne_zero.bot_lt
 have M (j:Fin k):v j ∣ u j:=by
   by_cases eq:j=i
   · subst j;simp [v,a]
   · simp [v,Function.update_of_ne eq]
 have q (j:Fin k):n ≡ j.val [MOD v j]:=(lab j).of_dvd (M j)
 have bounds (j:Fin k):v j ∈ ck z (2*X):=by
   have y:v j∣d*e:=(Fx v (zC j)).trans H
   exact dK.mpr ⟨Nat.pos_of_dvd_of_pos y pos,(Az pos y).trans E,allR y⟩
 constructor
 · apply mem_sigma.mpr
   refine ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr bounds,sd',qcop H,n,P,q⟩,?_⟩
   apply mem_filter.mpr
   refine ⟨mem_Icc.mpr ⟨(show 1≤e by omega),?_⟩,allR N,?_,A,G.1,G.2,K⟩
   · apply (Bi sd'.ne_zero.bot_lt).mpr;change e*d≤2*X;simpa only [CI e d] using E
   · change X<B*(d*e);rw [w];exact S.1.trans o.2.1
 · change n≡labelledResidue Q b i.val Fin.val c [MOD Q*d*e]
   have cv:=fW (shift:=Fin.val) P q sd' (qcop H)
   have V:=(lab i).of_dvd (show e∣u i by simp [a])
   simp only [labelledResidue,c]
   rw [jn (show (Q*∏l,v l).Coprime e from K)]
   exact j4 K cv V
lemma fX {B k n z X Q b y C:W}{g u:F9 k}(N:k<=n)(R:∏j,g j=k.factorial)(M:∀j:Fin k,g j∣n-j)(a:windowAllocation B k n g u)(S:CD (n.choose k))(t:bh z (n.choose k))(r:n≡b [MOD Q])(E:X<n∧n<=2*X)(i:Fin k)(x:y<u i∧u i<=C)(L:8*B<=y+1)(A:∀p:W,p.Prime->z<=p->Q.Coprime p):∃c∈labelledWindow (l:=k) Q b B X z y C Fin.val,c.2=u i∧c.1 i=1∧n≡labelledResidue Q b i.val Fin.val c [MOD (Q*∏j,c.1 j)*c.2]:=by
 have h:=factor_window_cover N R M a S t r E i 1 (u i) (by simp) x (by omega) A
 exact ⟨⟨Function.update u i 1,u i⟩,h.1,rfl,by simp,h.2⟩
lemma ga {B k n z X Q b m q:W}{g u:F9 k}(w:k<=n)(s:∏j,g j=k.factorial)(r:∀j:Fin k,g j∣n-j)(d:windowAllocation B k n g u)(v:CD (n.choose k))(a:bh z (n.choose k))(e:n≡b [MOD Q])(t:X<n∧n<=2*X)(i:Fin k)(h:m<u i∧u i<=q)(o:8*B<=m+1)(f:∀p:W,ze p->z<=p->zm Q p):∃c∈labelledWindow (l:=k) Q b B X z m q Fin.val,c.1 i=1∧n≡labelledResidue Q b i.val Fin.val c [MOD (Q*∏j,c.1 j)*c.2]:=by obtain ⟨c,hc,_,one,eq⟩:=fX w s r d v a e t i h o f;exact ⟨c,hc,one,eq⟩
end Erdos387H2
namespace Erdos387.Kloosterman
open Finset Y9 S9 Erdos387H2
private lemma gf {q:W}[Co q](A m:W)(h:Cn q):av (A:Ii) m h=∑n∈yZ A (A+m),yP (-(h*(n:Cn q))):=by
 symm;unfold av;apply sum_bij (fun (n:W) _=>(n:Ii))
 · grind
 · omega
 · intro n hn;obtain⟨lo,hi⟩:=zZ.mp hn;refine⟨n.toNat,zZ.mpr ⟨by omega,by omega⟩,by omega⟩
 · intro n _;simp
def gz (q X r h:W)[Co q]:Ic:=yP ((h:Cn q)*(r:Cn q))*av (X:Ii) (2*X) (h:Cn q)*conj (av 0 X (h:Cn q))
lemma ho (M e d k X h a b i:W)[Co M][Co e][Co d](me:zm M e)(g:zm e d)(md:zm M d)(ab:a≡b [MOD M])(ai:a≡i [MOD e]):(∑r∈eA (M*e) a k d,gz ((M*e)*d) X r h)=∑v∈eA 1 0 k d,let l:=(zu md b v).val;let P:=M*d
  yP ((h:Cn P)*((l:Cn P)-(i:Cn P))*(e:Cn P)⁻¹)*∑s∈yZ 0 X,bP (yZ X (3*X)) (h:Ii) (i+s) ((P*e:W):O)⁻¹:=by
 rw[fR _ _ _ _ (EA _) (EA _) (md.mul_left g)];apply yT rfl;intro v _;let r:=(zu (md.mul_left g) a v).val;have j:=fU M d e a b i v me g md ab ai h (yZ X (3*X)) (yZ 0 X);change gz ((M*e)*d) X r h=_;have f:(M*e)*d=(M*d)*e:=by ring
 have c (q q':W)[Co q][Co q'](eq:q=q'):gz q X r h=gz q' X r h:=by subst q';rfl
 rw[c _ _ f,gz,gf,show (0:Ii)=((0:W):Ii) by rfl,gf,show X+2*X=3*X by omega,Nat.zero_add];simpa only[Gm] using j
end Erdos387.Kloosterman
namespace Erdos387H2
open Real Filter
lemma hL (A m:W)(b:O)(bp:0<b)(l:b<3):∀ᶠ k:W in bg,∀ᶠ X:W in bg,let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊;let G:=Z^(400*k^2+2);let H:=G^4
  z<=G∧400*(k:O)^2+2<=log G/log z∧(H:O)^A*(X:O)^(-(1/((k:O)^m*b^k)))<=(X:O)^(-(1/(2*(k:O)^m*b^k))):=by
 filter_upwards [ei (8*A) m b bp l] with k absorb;let r:=((3:O)^k)⁻¹;have i:0<r:=by dsimp[r];positivity
 have h:=(Gd i).comp EG;filter_upwards [h.eventually_gt_atTop 2,fd 2] with X large hx;intro z Z G H;let L:=400*k^2+2;let D:=z^L;have n:2<z:=large;have hZ:=zY z;have c:0<z:=by linarith
 have e:(Z:O)<=z^2:=(Nat.ceil_lt_add_one c.le).le.trans (by nlinarith);have g:0<D:=DB c _;have a:D<=(G:O):=by change z^L<=((Z^L:W):O);rw[j3];exact Da c.le hZ L
 have d:(G:O)<=D^2:=by change((Z^L:W):O)<=(z^L)^2;rw[j3,<-CT];simpa only[<-CT,Ar 2 L] using Da (zP Z) e L
 have j:z<=G:=(show z<=D by simpa[D] using DJ (by linarith:1<=z) (show 1<=L by dsimp[L];omega)).trans a;have f:=absorb X (mod_cast (show 1<X by omega));refine⟨j,?_,?_⟩
 · apply f.1.ge.trans;exact Ek (yX g a) (log_nonneg (by linarith))
 · apply Dj _ f.2;apply Cu _ (rpow_nonneg (zP _) _);change((G^4:W):O)^A<=D^(8*A);rw[j3,<-CT];simpa only[<-CT,show 2*(4*A)=8*A by omega] using Da (zP G) d (4*A)
end Erdos387H2
namespace Erdos387.Kloosterman
open Finset Y9 S9 Erdos387H2
noncomputable def hO (q X r h:W):Ic:=if nz:q=0 then 0 else haveI:Co q:=⟨nz⟩;gz q X r h
def allocationLowModes {Z:Type*}(I:Iz Z)(M b:Z->W)(k X H G:W)(a:L9):O:=let β:=400*(k:O)^2
 ∑h∈zs 1 H,‖∑d∈al true β G a,∑i∈I,∑r∈eA (M i) (b i) k d,((en true β G a d/(M i*d:W):O):Ic)*hO (M i*d) X r h‖
lemma ie {ι:Type*}(I:Iz ι)(M b:ι->W)(K:∀i∈I,0<M i)(g:L9)(P:∀p∈g,ze p)(R:g.Nodup)(D G k X H:W)(N s:O)(J:12<=k)(V:2*k<D)(L:1000*(k:O)<=yO D)(T:1<=G)(w:g.Pairwise (·>·))(wz:(D:O)<N)(u:∀p∈g,D<p∧(p:O)<=N)(U:∀i∈I,∀p∈g,zm (M i) p)(v:400*(k:O)^2+2<=yO G/yO N)(m:∀i∈I,(M i:O)<=s)(y:∀i∈I,2*H<M i)(S:N9)(Y:S⊆yZ X (2*X))(A:∀n∈S,∀p∈g,¬n%p<k)(B:∀n∈S,∃i∈I,n≡b i [MOD M i]):(X:O)*S.card<=(∑i∈I,(M i:O)⁻¹)*(4*(X:O)^2*Ck k g+s^2*(G:O)^3/(H+1))+2*allocationLowModes I M b k X H G g:=by
 let β:=400*(k:O)^2;let Z:=S.image (fun n:W=>(n:Ii));have card:Z.card=S.card:=zzFP _ Nat.cast_injective;have Q:=fJ I M b K g P R D G k X H N s J V L T w wz u U v m X Z (by grind)
  (by intro a ha p hp;obtain⟨n,hn,rfl⟩:=Af.mp ha;simpa only[Gm,zzFS] using A n hn p hp) (by intro a ha;obtain⟨n,hn,rfl⟩:=Af.mp ha;obtain⟨i,hi,eq⟩:=B n hn;exact⟨i,hi,by simpa only[Gm,Bk] using eq⟩);let l:=I×ˢ al true β G g;let C:=l.sigma (fun e=>eA (M e.1) (b e.1) k e.2);let q:=fun c:C=>M c.val.1.1*c.val.1.2;have f (c:C):=BR.mp (mem_sigma.mp c.property).1;let E (c:C):Co (q c):=⟨(zH (K _ (f c).1) (gm true β G g P _ (f c).2).1).ne'⟩;let z:=fun c:C=>(c.val.2:Cn (q c));let t:=fun c:C=>en true β G g c.val.1.2/(q c:O);let F:=fun c (h:Cn (q c))=>(t c:Ic)*(yP (h*z c)*av (X:Ii) (2*X) h*conj (av 0 X h));have x:=fP univ q z t X H X (by intro c _;exact(y _ (f c).1).trans_le (j9 _ (gm true β G g P _ (f c).2).1));change ‖∑c:C,∑h∈univ.filter _,F c h‖<=2*∑j∈zs 1 H,‖∑c:C,F c (j:Cn (q c))‖ at x;have eq j:(∑c:C,F c (j:Cn (q c)))=∑d∈al true β G g,∑i∈I,∑r∈eA (M i) (b i) k d,((en true β G g d/(M i*d:W):O):Ic)*hO (M i*d) X r j:=by
  let o:=fun (e:(_p:ι×W)×W)=>((en true β G g e.1.2/(M e.1.1*e.1.2:W):O):Ic)*hO (M e.1.1*e.1.2) X e.2 j;have point c:F c (j:Cn (q c))=o c.val:=by simp only[o,F,z,t,q,hO,dif_neg (E c).out,gz]
  rw[yT rfl (fun c _=>point c),nO C o];dsimp only[C];rw[Gk];dsimp only[l];rw[FW,AK]
 simp_rw[eq] at x;rw[<-card];apply Q.trans;apply CP CX;simpa only[F,allocationLowModes,zf] using x
end Erdos387.Kloosterman
namespace Erdos387H2
open Finset Filter Real Erdos387 S9 Erdos387.Kloosterman
lemma ig (k l Q b B w a F:W)(T:0<F)(o:0<Q)(bp:0<B)
  (V:12<=k)(U:2*k<w)(H:1000*(k:O)<=log w)(y:O)(lp:0<y):
  ∀ᶠ X:W in bg,
  let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
  ∀(shift:F9 l) (i K hi G:W) (N:L9) (S E:N9)
   (I:Iz ((_v:F9 l)×W)) (J:((_v:F9 l)×W)->N9),
  let M:=fun c:(_v:F9 l)×W=>(Q*∏j,c.1 j)*c.2
  let t:=labelledResidue Q b i shift
  I⊆labelledWindow Q b B X Z K hi shift->(∀c∈I,(J c).card<=F)->
  0<G->(w:O)<z->z<=G->400*(k:O)^2+2 <= log G/log z->
  2*(G^4)*B <= X->N.Pairwise (· > ·)->
  (∀p∈N,ze p∧w<p∧(p:O)<z∧zm Q p)->
  y/(log X)^k <= Ck k N->((X:O)/Q)*(Ck k N/8) < S.card->
  E⊆yZ X (2*X)->(∀n∈E,∀p∈N,¬n%p<k)->
  (∀n∈E,∃c∈I,(J c).Nonempty∧n≡t c [MOD M c])->
  (X:O)*E.card < X*S.card/(64*(a+1))+2*allocationLowModes (I.sigma J) (fun c=>M c.1) (fun c=>t c.1) k X (G^4) G N:=by
 filter_upwards [RoughHarmonic.fK k l B Q (F*(a+1)-1) bp o y lp] with X overhead
 intro z Z shift i K hi G N S E I J M t sub bound gp wz zg level short order pr density sample es rough cover;let q:=AO (fun _:Fin l=>ck Z (2*X))
 let D:=fun v:F9 l=>∏j,v j
 let u:=fun v=>(zs 1 (2*X/D v)).filter (fun e=>bh Z e∧X<B*(D v*e)∧8*B<=e)
 let m:=∑v∈q,∑e∈u v,(((Q*(D v*e):W):O))⁻¹;let d:=fun c:(_v:F9 l)×W=>(D c.1)*c.2
 have data c (hc:c∈I):=mem_sigma.mp (sub hc);have row c (hc:c∈I):c.1∈q:=(yS.mp (data c hc).1).1;have dp c (hc:c∈I):0<D c.1:=
  prod_pos fun j _=>(dK.mp (zR.mp (row c hc) j)).1
 have bounds c (hc:c∈I):0<c.2∧d c<=2*X∧X<B*d c:=by have p:=yS.mp (data c hc).2;obtain ⟨ep,em⟩:=zo.mp p.1;exact ⟨ep,by simpa only[d,Ar c.2] using (Bi (dp c hc)).mp em,p.2.2.1⟩
 have eq c:M c=Q*d c:=j12 ..;have pos c (hc:c∈I):0<M c:=zH (zH o (dp c hc)) (bounds c hc).1;have small c (hc:c∈I):2*G^4<M c:=by have K:=short.trans_lt (bounds c hc).2.2;rw[Ar B] at K;exact(Nat.lt_of_mul_lt_mul_right K).trans_le ((eq c) ▸ Gh _ o)
 have cp c (hc:c∈I) p (hp:p∈N):zm (M c) p:=by
  obtain ⟨prime,_,pz,qp⟩:=pr p hp;have R:=zQ.mpr pz;have Y:zm (D c.1) p:=zm.prod_left fun j _=>
   (prime.coprime_iff_not_dvd.mpr ((fun j=>(dK.mp (zR.mp (row c hc) j)).2.2) j p prime R)).symm
  exact(qp.mul_left Y).mul_left ((prime.coprime_iff_not_dvd.mpr
   ((yS.mp (data c hc).2).2.1 p prime R)).symm)
 have modBound c (hc:c∈I):(M c:O)<=2*(Q:O)*X:=by
  rw[eq];exact_mod_cast(show Q*d c <= 2*Q*X by simpa only[j14 Q 2,j12] using zv Q (bounds c hc).2.1)
 have L:=ie (I.sigma J) (fun c=>M c.1) (fun c=>t c.1)
  (fun c hc=>pos _ (mem_sigma.mp hc).1) N (fun p hp=>(pr p hp).1) (dh order)
  w G k X (G^4) z (2*(Q:O)*X) V U H gp order wz
  (fun p hp=>⟨(pr p hp).2.1,(pr p hp).2.2.1.le⟩)
  (fun c hc=>cp _ (mem_sigma.mp hc).1) level (fun c hc=>modBound _ (mem_sigma.mp hc).1)
  (fun c hc=>small _ (mem_sigma.mp hc).1) E es rough (by intro n hn;obtain ⟨c,hc,⟨r,hr⟩,eq⟩:=cover n hn;exact ⟨⟨c,r⟩,mem_sigma.mpr ⟨hc,hr⟩,eq⟩)
 have f:I⊆q.sigma u:=by intro c hc;obtain ⟨h,hrough,hwin,hbig,_⟩:=yS.mp (data c hc).2;exact mem_sigma.mpr ⟨row c hc,yS.mpr ⟨h,hrough,hwin,hbig⟩⟩
 have s:(∑c∈I,(M c:O)⁻¹) <= m:=by
  apply(Fn f (fun _ _ _=>inv_nonneg.mpr (zP _))).trans_eq
  rw[Gk];simp only[eq,d,m]
 have P:=bs k N (fun p hp=>U.trans (pr p hp).2.1)
 have x:0<(F:O):=mod_cast T;have A:((F*(a+1)-1:W):O)+1=F*((a:O)+1):=mod_cast Nat.sub_add_cancel (zH T (Nat.succ_pos a));have C:(∑c∈I.sigma J,((M c.1:W):O)⁻¹) <= F*m:=by rw[Gk];apply Dj _ (Cs s x.le);rw[zf];apply zc;intro c hc;simp only[An,CG];exact Cu (mod_cast bound _ hc) (by positivity)
 apply L.trans_lt;apply add_lt_add_left;apply(Cu C (by positivity)).trans_lt
 rw[CN];have g:=nP (overhead G (Ck k N) S.card zg density sample) x;rw[A] at g;convert g using 1;field_simp
lemma medium_sixteenth_of_modes (k Q b B w:W)(o:0<Q)(bp:0<B)(D:12<=k)(y:2*k<w)(t:1000*(k:O)<=log w)(q:O)(lp:0<q):∀ᶠ X:W in bg,let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
  ∀(lo hi G:W)(H:L9)(S:N9)(g:F9 k),let d:=fun i:Fin k=>(labelledWindow (l:=k) Q b B X Z lo hi Fin.val).filter (fun c=>c.1 i=1);let M:=fun c:(_v:F9 k)×W=>(Q*∏j,c.1 j)*c.2;let a:=fun i:Fin k=>allocationLowModes (d i) M (labelledResidue Q b i.val Fin.val) k X (G^4) G H;let E:=S.filter fun n=>∃u,windowAllocation B k n g u∧(∀j,u j<=hi)∧∃i,lo<u i
  0<G->(w:O)<z->z<=G->400*(k:O)^2+2<=log G/log z->2*G^4*B<=X->8*B<=lo+1->H.Pairwise (·>·)->(∀p∈H,ze p∧w<p∧(p:O)<z∧zm Q p)->(∀p:W,ze p->Z<=p->zm Q p)->q/(log X)^k<=Ck k H->((X:O)/Q)*(Ck k H/8)<S.card->(∏j,g j)=k.factorial->S⊆yZ X (2*X)->(∀n∈S,∀p∈H,¬n%p<k)->(∀n∈S,k<=n∧n≡b [MOD Q]∧CD (n.choose k)∧bh Z (n.choose k)∧∀j:Fin k,g j∣n-j)->64*(∑i,a i)<=(X:O)*S.card->16*E.card<S.card:=by
 filter_upwards [ig k k Q b B w k 1 (by decide) o bp D y t q lp,fd 1] with X est xp;intro z Z lo hi G H S g d M a E gp wz zg level sh cut order pr cop den sample pg wind rough spec budget;let A:=fun i=>S.filter fun n=>∃u,windowAllocation B k n g u∧(∀j,u j<=hi)∧lo<u i;have one i:(X:O)*(A i).card<X*S.card/(64*((k:O)+1))+2*a i:=by
  let f:=fun _:(_v:F9 k)×W=>({0}:N9)
  have J:=est Fin.val i.val lo hi G H S (A i) (d i) f (il ..) (by simp[f]) gp wz zg level sh order pr den sample ((il ..).trans wind) (fun n hn=>rough n (il _ _ hn)) (by intro n hn;obtain⟨ns,u,alloc,top,sel⟩:=yS.mp hn;obtain⟨kn,cn,sq,r,dg⟩:=spec n ns;obtain⟨c,hc,eq,e⟩:=ga kn pg dg alloc sq r cn (zZ.mp (wind ns)) i ⟨sel,top i⟩ cut cop;exact⟨c,yS.mpr ⟨hc,eq⟩,singleton_nonempty _,e⟩)
  simpa only[a,allocationLowModes,f,Gk,sum_singleton] using J
 have s:E⊆univ.biUnion A:=by intro n hn;obtain⟨ns,u,h,top,i,sel⟩:=yS.mp hn;exact Bs.mpr ⟨i,zC _,yS.mpr ⟨ns,u,h,top,sel⟩⟩
 have card:(E.card:O)<=∑i:Fin k,((A i).card:O):=mod_cast (zA s).trans jt;have m:(X:O)*E.card<=∑i:Fin k,((X:O)*S.card/(64*((k:O)+1))+2*a i):=by apply(Cs card (zP (α:=O) X)).trans;rw[zf];exact zc fun i _=>(one i).le
 rw[AS,An,CG,card_univ,FZ,<-zf] at m;have v:0<(X:O):=mod_cast xp;have F:=bs k H (fun p hp=>y.trans (pr p hp).2.1);have C:=(jd (Dm v (mod_cast o)) (Dm F (by norm_num))).trans sample;have f:(k:O)*((X:O)*S.card/(64*(k+1)))<=X*S.card/64:=by rw[<-mul_div_assoc,DU (by positivity) (by norm_num)];nlinarith only[CE v.le C.le]
 have x:(X:O)*(16*E.card)<(X:O)*S.card:=by nlinarith only[m,f,budget,jd v C]
 exact_mod_cast(oc x v.le)
open Finset
lemma separated_length_budget (k t Q M g u:W)(f:F9 k)(i:3<=k)(l:M<=t)(h:g<=t)(m:u<=t^1200)(e:∀j,f j<=(t^600)^3):
   let s:=M*g*∏j,f j;let c:=1800*k+1202
   0<s*u->Q<=(Q/(s*u)+1)*t^c∧c+1<=600*k^96:=by
 intro s c pos;have prod:(∏j,f j)<=t^(1800*k):=by simpa only[<-CT,prod_const,card_univ,FZ] using (prod_le_prod' (s:=univ) (fun j _=>e j))
 have a:s*u<=t^c:=by calc _<=(t*t*t^(1800*k))*t^1200:=zV (zV (zV l h) prod) m
     _=_:=by dsimp[c];rw[show t*t=t^2 by ring,<-zzCC,<-zzCC];congr 1;omega
 have n:=Gf Q (s*u);have o:=AH Q pos;constructor
 · apply Dj _ (zv _ a);rw[Nat.add_mul,Nat.one_mul,Ar (Q/(s*u))];omega
 · have d:=Aq (n:=k) (by omega) (by decide:3<=96);have p:9<=k^2:=by exact As i 2
   have b:=zD k p;change 9*k<=k^3 at b;dsimp[c];omega
end Erdos387H2
namespace Erdos387.Kloosterman
open Finset Real
lemma medium_stopped_typeI {k:W}(i:Fin k)(v:F9 k)(a M h R N:W)
  [Co M](o:∀j,a≡j.val [MOD v j])
  (e:∀j,∀p:W,ze p->p∣v j->k<=p):
  let D:=∏j∈univ.erase i,v j
  ∀[Co D],zm M D->CD D->(∀p∈pf0 D,2<p)->
  ∀(P:N9) (_:∀p∈P,ze p),
  let r:=fun J:N9=>∏p∈J,p
  let c:=P.powerset.filter fun J=>r J<=R∧zm (r J) (M*D)
  let b:=fun J=>(h:Cn (M*D))*((a:Cn (M*D))-i.val)*(r J:Cn (M*D))⁻¹
  ∀(L:N9->Ii) (m:N9->W) (α:N9->Ic),
   (∀J∈c,‖α J‖<=1)->(∀J∈c,m J<=N)->
   ‖∑J∈c,α J*eG (M*D) (b J) (L J) (m J)‖ <=
   R*((log (M*D:W)+(N:O)/(M*D:W))*
    (4^D.primeFactors.card*sqrt D*sqrt (h.gcd D)*M)):=by
 intro D nz cop sq odd P prime r c b L m α wa lengths;have members {J} (hj:J∈c):=yS.mp hj;have pr {J} (hj:J∈c):∀p∈J,ze p:=fun p hp=>
  prime p (mem_powerset.mp (members hj).1 hp)
 have card:=by
  have f:c.image r⊆zs 1 R:=by intro u hu;obtain ⟨J,hj,rfl⟩:=Af.mp hu;exact zo.mpr ⟨prod_pos (fun p hp=>(pr hj p hp).pos),(members hj).2.1⟩
  have s:Ef r c:=by intro J hJ K hK t;simpa only[r,j16 (pr hJ),j16 (pr hK)] using (Ct pf0 t)
  simpa [card_image_of_injOn s] using zA f
 let F:=(RingHom.snd (Cn M) (Cn D)).comp (zb cop).toRingHom;have l:Cx ((a:Cn D)-i.val):=by
  have d:=(Fg ..).mpr (aM i o e);rcases jD i.val a with le|le
  · simpa [Ff le,Ep le] using d
  · simpa [Fe le,Ep le] using d.neg
 let C:=4^D.primeFactors.card*sqrt D*sqrt (h.gcd D)*M;let K:=(log (M*D:W)+(N:O)/(M*D:W))*C;have w:0<=K:=by have lg:=Av (M*D);dsimp[K,C];positivity
 apply(CK ..).trans
 calc
  _ <=∑_J∈c,K:=by
   apply zc;intro J hj;have q:=(Fg ..).mpr (members hj).2.2;have x:=l.mul ((Fa _ (j22 _ q)).map F);have t:(zb cop (b J)).2=
     (h:Cn D)*(((a:Cn D)-i.val)*F ((r J:Cn (M*D))⁻¹)):=by change F (b J)=_;simp only[b,Db,EW,DF,CN]
   rw[CB];apply(Gl (zzCH _) (wa _ hj)).trans;apply(xQ M D h cop sq odd (b J) _ x t (L J) (m J)).trans;dsimp only[K,C];gcongr;exact_mod_cast lengths _ hj
  _ <= R*K:=by simpa using Cu (Nat.cast_le.mpr card:(c.card:O)<=R) w
end Erdos387.Kloosterman
namespace Erdos387H2
open Finset Erdos387
end Erdos387H2
namespace Erdos387.InverseRational
open Finset Kloosterman
private lemma it {C:Type*}[AddCommMonoid C]
   (s N:W)(sp:0 < s)(F:W->C):
   let len r:=if r < N then (N-1-r)/s+1 else 0
   (∑n∈range N,F n)=∑r∈range s,∑j∈range (len r),F (r+s*j):=by
 intro len
 have ltlen r j:j < len r↔r+s*j < N:=by
   dsimp[len]
   split_ifs with h
   · rw[Nat.lt_succ_iff,Bi sp,Ar j s]
     omega
   omega
 symm
 rw[Finset.sum_sigma']
 apply sum_bij (fun c _=>c.1+s*c.2)
 · simp_all
 · intro a ha b hb eq
   have small {c:(_r:W)×W} (hc:c∈(range s).sigma (fun r=>range (len r))):c.1<s:=
     zN.mp (mem_sigma.mp hc).1
   have e:=Ct (· % s) eq
   simp only[Nat.add_mul_mod_self_left,zO (small ha),zO (small hb)] at e
   have d:=Ct (· /s) eq
   simp only[Nat.add_mul_div_left _ _ sp,AG (small ha),AG (small hb),Nat.zero_add] at d
   grind
 · intro n hn
   refine ⟨⟨n%s,n/s⟩,mem_sigma.mpr ⟨zN.mpr (AH _ sp),zN.mpr ((ltlen ..).mpr ?_)⟩,Gf ..⟩
   simpa only[Gf] using zN.mp hn
 · intro _ _;rfl
private lemma iw {n u p:W}(un:zm u n)(b:p∣n):
  (zk u n:Cn p)=(u:Cn p)⁻¹:=by
 symm
 apply FV;have a:=BI u n;rw[un.gcd_eq_one] at a;have h:=Ct (fun x:Ii=>(x:Cn p)) a
 push_cast at h;simpa only[(j24 ..).mpr b,zero_mul,DP] using h.symm
private lemma iy {k q n h a:W}(m:q.Prime)(f:q∣n)
   (kp:k<=q)(i j:Fin k)(l:i≠j)(e:a≡j.val [MOD q])
   (o:0<h)(g:h<q):
   let b:=fun u:W=>(h:Ii)*((a:Ii)-i.val)*zk u n
   (∀u:W,u.Coprime n->(b u:Cn q)≠0)∧
   ∀u w:W,u.Coprime n->w.Coprime n->u<q->w<q->u≠w->
     ((b u-b w:Ii):Cn q)≠0:=by
 intro b
 let:Cp q.Prime:=⟨m⟩
 have c:(h:Cn q)*((a:Cn q)-i.val)≠0:=by
   apply CO
   · rw[Ne,j24]
     exact fun d=>g.not_ge (Az o d)
   · apply EU.mpr
     rw[(Bk ..).mpr e,ne_eq,EK,
         zO (j.isLt.trans_le kp),zO (i.isLt.trans_le kp)]
     omega
 have proj u (hu:u.Coprime n):(b u:Cn q)=
     ((h:Cn q)*((a:Cn q)-i.val))*(u:Cn q)⁻¹:=by simp only[b,Int.cast_mul,Gm,j0,iw hu f]
 constructor
 · intro u hu
   rw[proj _ hu]
   exact CO c (EV ((Fg ..).mpr (hu.coprime_dvd_right f)).ne_zero)
 · intro u w hu hw uq wq uw
   rw[j0,proj _ hu,proj _ hw,<-mul_sub]
   apply CO c
   apply EU.mpr
   rw[ne_eq,inv_inj,EK,zO uq,zO wq]
   exact uw
private lemma iz (s N Y:W)(sp:0<s)
  (a:N/s+1 <= Y)(F:Ii->Ic)(K:O)(A:Ii)
  (b:∀r:Ii,∀m≤Y,‖∑j∈range m,F (r+s*(j:Ii))‖ <= K):
  ‖∑n∈range N,F (A+n)‖ <= s*K:=by
 rw[it s N sp];apply(CK ..).trans
 calc
  _ <=∑_r∈range s,K:=by
   apply zc;intro r _;have c:(if r<N then (N-1-r)/s+1 else 0) <= Y:=by
    split_ifs
    · exact(BF (j5 (Ev .. |>.trans (Ev ..))) _).trans a
    · omega
   simpa only[Br,Be,<-mi] using b (A+r) _ c
  _=_:=by simp
private lemma iA {Q s u t c e:W}(tu:1<t)(up:0<u)
  (g:c+1<=e)(f:t^e<=Q)(a:Q<=(Q/(s*u)+1)*t^c):
  s*(Q/(s*u)+1) <= 2*(Q/u):=by
 have su:s*u<=Q:=by
  by_contra! h
  rw[AG h,Nat.zero_add,Nat.one_mul] at a;exact(AN tu (show c<e by omega)).not_ge (f.trans a)
 have d:Q/(s*u)=(Q/u)/s:=by rw[Nat.div_div_eq_div_mul,Ar s u]
 rw[d,Ao,Nat.mul_one,Ar s];exact(AM (j7 ..) ((Bi up).mpr su)).trans_eq (Nat.two_mul _).symm
lemma separated_stopped_estimates (t k Q M g J q:W)(f:F9 k)
   (kt:3<=k)(ht:4<=t)(hk:2^k<=t)(hm:M<=t)(hg:g<=t)
   (Z:0<J)(ju:J<=t^1200)(hf:∀j,f j<=(t^600)^3)
   (S:q.Prime)(y:L9)(pr:∀p∈y,p.Prime)
   (nd:y.Nodup)(C:q∉y)(R:y.length<=k)
   (e:t^600<=q∧t^(600*k^96)*q<=Q)
   (D:∀p∈y,t^600<=p∧t^(600*k^96)*p<=Q)
   (i j:Fin k)(ij:i≠j)(a h:W)(V:a≡j.val [MOD q])
   (kp:k<=q)(hp:0<h)(hq:h<q)(L:Ii)(m:W)(P:m<=Q/J):
   let s:=M*g*∏i,f i
   let d:=fG q y
   ∀[Co s] [Co d],s.Coprime d->
     let b:=fun u:W=>(h:Cn (s*d))*((a:Cn (s*d))-i.val)*(u:Cn (s*d))⁻¹
     let K:=24*((Q/J:W):O)*(t:O)^(-(1/(2:O)^k))
     (∀u:W,u.Coprime (s*d)->‖eG (s*d) (b u) L m‖<=K)∧
     ∀(U:N9) (α:W->Ic) (β:Ii->Ic),
       (∀u∈U,u<q∧u.Coprime (s*d))->
       (∀u∈U,‖α u‖<=1)->(∀x∈yZ L (L+m),‖β x‖<=1)->
       ‖∑x∈yZ L (L+m),β x*∑u∈U,α u*cx (s*d) (b u) x‖^2 <=
         m*(U.card*m+U.card^2*K):=by
 intro s d ns nz cop b K
 let Y:=Q/(s*J)+1
 let ρ:=(t:O)^(-(1/(2:O)^k))
 let c:=1800*k+1202
 have ⟨allow,room⟩:=Erdos387H2.separated_length_budget k t Q M g J f kt hm hg ju hf
   (zH (EA s) Z)
 have N:=
   (j9 _ S.pos).trans e.2
 have T:=iA (by omega:1<t) Z room N allow
 have o:m/s+1<=Y:=by
   dsimp[Y];rw[Ar s J,<-Nat.div_div_eq_div_mul Q J s]
   exact BF (j5 P) 1
 have G (v:Ii) (nv:(v:Cn q)≠0):‖eG (s*d) v L m‖<=K:=by
   let F:=fun x:Ii=>cx (s*d) (v:Cn (s*d)) (x:Cn (s*d))
   have H (r:Ii) (n:W) (hn:n<=Y):
       ‖∑j∈range n,F (r+s*(j:Ii))‖ <= 12*Y*ρ:=by
     have X:=separated_progression_prefix t k c Q Y q s ht hk room allow S y pr nd C R
       e D v r 0 nv n hn cop
     rw[cX (fun x:Ii=>F (r+s*x)) 0 n] at X
     simpa only[Dt] using X
   have z:=iz s m Y (EA _) o F (12*Y*ρ) (L+1) H
   have io:yZ L (L+m)=zq (L+1) (L+1+m):=by ext x;simp only[zZ,Aw];omega
   change ‖∑x∈yZ L (L+m),F x‖ <= _
   rw[io,cX];apply z.trans
   have E:(s:O)*Y <= 2*(Q/J:W):=mod_cast T
   dsimp only[K,ρ]
   nlinarith only[Cu E (show 0<=ρ by dsimp[ρ];positivity)]
 let B:=fun u:W=>(h:Ii)*((a:Ii)-i.val)*zk u (s*d)
 have eq u (co:u.Coprime (s*d)):(B u:Cn (s*d))=b u:=by simp only[B,b,Int.cast_mul,j0,Gm,iw co (dvd_refl _)]
 have qd:q∣d:=by rw[show d=y.prod*q from fH ..];exact Ei ..
 have l:=iy S (qd.trans (Ei d s)) kp i j ij V hp hq
 constructor
 · intro u co;rw[<-eq _ co];exact G (B u) (l.1 u co)
 · intro U α β qu ha hb
   apply(dX (s*d) U L m b α β ha hb).trans
   gcongr
   calc
     _ <=∑u∈U,∑_w∈U.erase u,K:=by
       apply zc;intro u hu;apply zc;intro w hw
       have A:=qu w (FI hw)
       rw[<-eq _ (qu u hu).2,<-eq _ A.2,<-j0]
       exact G (B u-B w) (l.2 u w (qu u hu).2 A.2 (qu u hu).1 A.1 (Bw hw).symm)
     _ <=∑_u∈U,∑_w∈U,K:=by
       apply zc;intro u _
       apply Fn (erase_subset ..);intros;dsimp[K];positivity
     _=_:=by simp[Eh,CN]
end Erdos387.InverseRational
namespace Erdos387H2
open Finset S9 Real Filter
lemma iB {J:Type*}(a:Iz J)(k H G:W)
  (gp:1<=G)(e:L9)(g:∀p∈e,ze p)(c:e.Pairwise (· > ·))
  (F:Fin k->W->W->W->J->Ic)(K:O)(m:0<=K):
  let Z:=400*(k:O)^2;let D:=al true Z G e;let V:=fun d=>eA 1 0 k d
  (∀i,∀h∈zs 1 H,∀d∈D,∀v∈V d,∀j∈a,‖F i h d v j‖<=K)->
   (∑i,∑h∈zs 1 H,‖∑d∈D,(en true Z G e d:Ic)*
    ∑v∈V d,∑j∈a,F i h d v j‖) <= (k:O)*H*G^2*a.card*K:=by
 intro Z D V box;have f:D⊆zs 1 G:=by
  intro d hd;have b:=jQ true Z G e (by dsimp[Z];positivity) g c
   (mod_cast gp) (by simp) d hd
  exact zo.mpr ⟨b.1,mod_cast b.2⟩
 have l:D.card<=G:=(zA f).trans_eq (by simp)
 have one i h (hh:h∈zs 1 H):‖∑d∈D,(en true Z G e d:Ic)*
   ∑v∈V d,∑j∈a,F i h d v j‖ <= (G:O)^2*a.card*K:=by
  apply(CK ..).trans
  calc
   _ <=∑_d∈D,(G:O)*(a.card*K):=by
    apply zc;intro d hd;rw[CB];apply(Gl (zzCH _) (by simpa only[DA,DD] using er true Z G e g (dh c) d)).trans
    apply(CK ..).trans
    calc
     _ <=∑_v∈V d,∑_j∈a,K:=by apply zc;intro v hv;exact(CK ..).trans (zc (box i h hh d hd v hv))
     _ <= _:=by
      simp only[An,CG];gcongr
      exact_mod_cast(fj 1 0 k d (by decide)).trans (zo.mp (f hd)).2
   _ <= _:=by simp only[An,CG,Eh,CN];gcongr
 calc
  _ <=∑_i:Fin k,∑_h∈zs 1 H,(G:O)^2*a.card*K:=
   zc fun i _=>zc fun h hh=>one i h hh
  _=_:=by simp[CN]
lemma eventual_mode_allowance (k Q p:W)(i:0<Q)(L b Z:O)
  (lp:0<L)(a:0<b)(c:0<Z):
  ∀ᶠ X:W in bg,∀v S:O,
   b/(log X)^k<=v->((X:O)/Q)*(v/8)<S->
   64*(L*(log X)^p*(X:O)^2*(X:O)^(-Z)) < X*S:=by
 have e:0<512*(Q:O)*L:=by positivity
 have d:=((Gc ((p+k:W):O) c).tendsto_div_nhds_zero.comp
  EG).eventually_lt_const (Dm a e)
 filter_upwards [d,fd 2] with X sm hx
 intro v S low sample;have xp:0<(X:O):=by positivity
 have h:=by simpa only[EX,Ay] using sm
 have f:512*(Q:O)*L*(log X)^p*(X:O)^(-Z) <= v:=by
  apply Dj _ low;apply(CS (DB (zy (mod_cast (show 1<X by omega))) _)).mpr
  calc
   _=((log (X:O))^(p+k)/(X:O)^Z)*(512*(Q:O)*L):=by rw[Real.rpow_neg xp.le,zzCC,Dq];ring
   _ <= b:=(CS e).mp h.le
 apply DW _ (nP sample xp);convert (Cs f (show 0<=(X:O)^2/(8*Q) by positivity)) using 1
 all_goals field_simp
 all_goals ring
lemma eventually_absorb_box_modes (A m p:W)(b:O)(bp:0<b)(c:b<3):
  ∀ᶠ k:W in bg,∀(Q:W) (C lam:O),0<Q->0<C->0<lam->
   ∀ᶠ X:W in bg,
   let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊;let G:=Z^(400*k^2+2);let H:=G^4
   ∀v S error:O,lam/(log X)^k<=v->((X:O)/Q)*(v/8)<S->
    error <= C*(log X)^p*(X:O)^2*((H:O)^A*(X:O)^(-(1/((k:O)^m*b^k))))->
    64*error<X*S:=by
 filter_upwards [hL A m b bp c,fd 1] with k scale hk
 intro Q C lam qp cp lp;have kp:0<(k:O):=mod_cast hk;let δ:=1/(2*(k:O)^m*b^k);filter_upwards [scale,eventual_mode_allowance k Q p qp C lam δ cp lp (by dsimp[δ];positivity),fd 2] with X size fit hx
 intro Z G H v S error density sample bound;have lg:=Av X;apply DW _ (fit v S density sample);apply Cs (bound.trans ?_) (by norm_num)
 apply Cs _ (by positivity)
 simpa only[δ,CN] using (size.2.2)
lemma split_outer_budget:
   ∀ᶠ k:W in atTop,∀(Q B:W) (C lam:O),0<Q->0<B->0<C->0<lam->
     ∀ᶠ X:W in atTop,
     let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊
     let G:=Z^(400*k^2+2)
     let H:=G^4
     let β:=400*(k:O)^2
     let I:=range (zt 2 (2*X)+1)
     let b:=I×ˢ (I×ˢ I)
     ∀(y:L9) (v S:O) (F:Fin k->W->W->W->W×W×W->Ic),
     (∀p∈y,p.Prime)->y.Pairwise (· > ·)->
     lam/(log X)^k<=v->((X:O)/Q)*(v/8)<S->
     (∀i,∀h∈zs 1 H,∀d∈al true β G y,∀a∈eA 1 0 k d,∀j∈b,
       ‖F i h d a j‖<= C*((X:O)*(2*(B:O)+12*zU*(h:O)*(B:O)^2))*(1+log (4*X:O))*d*
         (16*X)*(X:O)^(-(1/(k:O)^201)))->
     64*(∑i,∑h∈zs 1 H,‖∑d∈al true β G y,(en true β G y d:Ic)*
         ∑a∈eA 1 0 k d,∑j∈b,F i h d a j‖) < X*S:=by
 filter_upwards [eventually_absorb_box_modes 5 201 4 1 (by norm_num) (by norm_num),eventually_ge_atTop 1] with k absorb kp
 intro Q B C lam qp bp cp lp
 let z:=C*(2*(B:O)+12*zU*(B:O)^2)*5*16
 let A:=(k:O)*6^3*z
 have E:0<z:=by dsimp[z];positivity
 have D:0<A:=by dsimp[A];positivity
 filter_upwards [absorb Q A lam qp D lp,eventually_ge_atTop 2] with X endgame hx
 intro Z G H β I b y v S F pr order density sample localBound
 have xp:0<(X:O):=by positivity
 have r:0<Z:=Nat.ceil_pos.mpr (Ae xp _)
 have gp:0<G:=zF r
 have o:1<=H:=zzEq _ _ gp
 have gh:=by simpa [H] using Aq (n:=G) gp (by decide:1<=4)
 have lg:log 2<=log (X:O):=yX (by norm_num) (mod_cast hx)
 have q:=Real.log_two_gt_d9
 have lx:0<log (X:O):=by linarith
 let n:=zt 2 (2*X)
 have ub:(2:O)^n <= 2*X:=mod_cast j15 2 (by omega:2*X≠0)
 have ml:=yX (by positivity:(0:O)<2^n) ub
 rw[zT,Al (by norm_num) xp.ne'] at ml
 have f:(n:O)+1 <= 6*log (X:O):=by nlinarith only[ml,lg,q,CE (zP n) (show 0<=log 2-1/2 by linarith)]
 have g:(b.card:O) <= (6*log X)^3:=by
   simpa only[b,I,card_product,card_range,Be,Br,Nat.cast_one,n,CZ,DH,CY,CN] using
     Da (by positivity:0<=(n:O)+1) f 3
 have e:log (4*X:O)=2*log 2+log X:=by rw[Al (by norm_num) xp.ne',show (4:O)=2^(2:W) by norm_num,zT];norm_num
 have m:0<=1+log (4*X:O):=by rw[e];linarith
 have l:1+log (4*X:O)<=5*log X:=by rw[e];linarith
 let c:=(X:O)^(-(1/(k:O)^201))
 let K:=z*log X*(X:O)^2*(H:O)^2*c
 have w:0<=K:=by dsimp[K,c];positivity
 apply endgame v S _ density sample
 apply(iB b k H G gp y pr order F K w ?_).trans
 · simp only[one_pow,zzCU]
   calc
     _ <= (k:O)*H*(H:O)^2*(6*log X)^3*K:=by gcongr
     _=_:=by dsimp only[A,K,c];ring
 · intro i h hh d hd a ha j hj
   have dh:=jQ true β G y (by dsimp[β];positivity) pr order (mod_cast gp) (by simp) d hd
   have x:(d:O)<=H:=dh.2.trans (mod_cast gh)
   have s:(h:O)<=H:=mod_cast (zo.mp hh).2
   have t:(1:O)<=H:=mod_cast o
   have u:2*(B:O)+12*zU*(h:O)*(B:O)^2 <= (2*(B:O)+12*zU*(B:O)^2)*H:=by
     rw[add_mul];apply CP
     · exact le_mul_of_one_le_right (by positivity) t
     · nlinarith only[CE (show 0<=12*zU*(B:O)^2 by positivity) (sub_nonneg.mpr s)]
   apply(localBound i h hh d hd a ha j hj).trans
   calc
     _ <= C*((X:O)*((2*(B:O)+12*zU*(B:O)^2)*H))*(5*log X)*H*(16*X)*c:=by dsimp only[c];gcongr
     _=_:=by dsimp only[K,z];ring
open Finset Erdos387 S9 Erdos387.Kloosterman Filter Real
lemma iC (k Q b B w:W)(y:0<Q)(bp:0<B)
  (hk:12<=k)(Y:2*k<w)(N:1000*(k:O)<=log w)(C:O)(lp:0<C):
  ∀ᶠ X:W in bg,
  let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
  ∀(lo hi G:W) (J:L9) (S:N9) (g:F9 k),
  let d:=fun i:Fin k=>(labelledWindow (l:=k) Q b B X Z lo hi Fin.val).filter (fun c=>c.1 i=1)
  let a:=fun c:(_v:F9 k)×W=>c.2.divisors.filter (fun r=>lo<r∧lo<c.2/r)
  let M:=fun c:(_v:F9 k)×W=>(Q*∏j,c.1 j)*c.2
  let f:=fun i:Fin k=>allocationLowModes ((d i).sigma a) (fun c=>M c.1) (fun c=>labelledResidue Q b i.val Fin.val c.1) k X (G^4) G J
  let E:=S.filter fun n=>∃u,windowAllocation B k n g u∧(∀j,u j<=hi)∧∃i r s,u i=r*s∧lo<r∧lo<s
  0<G->(w:O)<z->z<=G->400*(k:O)^2+2 <= log G/log z->
  2*G^4*B<=X->8*B<=lo+1->J.Pairwise (· > ·)->
  (∀p∈J,ze p∧w<p∧(p:O)<z∧zm Q p)->
  (∀p:W,ze p->Z<=p->zm Q p)->
  C/(log X)^k <= Ck k J->((X:O)/Q)*(Ck k J/8) < S.card->
  (∏j,g j)=k.factorial->S⊆yZ X (2*X)->
  (∀n∈S,∀p∈J,¬n%p<k)->
  (∀n∈S,k<=n∧n≡b [MOD Q]∧CD (n.choose k)∧bh Z (n.choose k)∧∀j:Fin k,g j∣n-j)->
  16*(∑i,f i) <= (X:O)*S.card->4*E.card < S.card:=by
 filter_upwards [ig k k Q b B w k (2^(3^k+1)) (by positivity) y bp hk Y N C lp,
  fd 2] with X est xp
 intro z Z lo hi G J S g d a M f E gp wz zg level sh cut order pr cop den sample pg wind rough spec budget;let A:=fun i=>S.filter fun n=>∃u,windowAllocation B k n g u∧(∀j,u j<=hi)∧∃r s,u i=r*s∧lo<r∧lo<s
 have L:0<z:=Ae (mod_cast (show 0<X by omega)) _
 have R:0<(X:O):=mod_cast (show 0<X by omega)
 have x:=by have H:=wz.trans_le (zY z);exact(show 1<w by omega).trans (mod_cast H)
 have F:=by
  have v:=Da L.le (zY z) (3^k);have T:z^(3^k:W)=(X:O):=by dsimp[z];rw[<-Ay,<-Am R.le];simp
  rw[T] at v;exact_mod_cast v
 have D:2*X <= Z^(3^k+1):=by rw[CZ,Ar];exact zV F (by omega)
 have bound i (c:(_v:F9 k)×W) (hc:c∈d i):
   (a c).card <= 2^(3^k+1):=by
  have h:=yS.mp (mem_sigma.mp (yS.mp hc).1).2;obtain ⟨pos,size⟩:=zo.mp h.1;apply(zA (il ..)).trans;exact Erdos387.gK x (by omega) h.2.1 ((size.trans (j6 ..)).trans_lt
   (D.trans_lt (AN x (Nat.lt_succ_self _))))
 have one i:(X:O)*(A i).card < X*S.card/(64*((k:O)+1))+2*f i:=by
  apply est Fin.val i.val lo hi G J S (A i) (d i) a (il ..) (bound i) gp wz zg level sh order pr den sample
   ((il ..).trans wind) (fun n hn=>rough n (il _ _ hn))
  intro n hn;obtain ⟨ns,u,alloc,top,r,s,rs,ri,si⟩:=yS.mp hn;obtain ⟨kn,cn,sq,roughn,dg⟩:=spec n ns;have V:=rs ▸ ri.trans_le (j9 r (by omega))
  obtain ⟨c,hc,ce,T,e⟩:=fX kn pg dg alloc sq roughn cn (zZ.mp (wind ns)) i ⟨V,top i⟩ cut cop;have q:=ce.trans rs;have m:(a c).Nonempty:=by
   refine ⟨r,yS.mpr ⟨BM.mpr ⟨q ▸ DN ..,?_⟩,ri,?_⟩⟩
   · omega
   · simpa only[q,FE _ (show 0<r by omega)] using si
  exact ⟨c,yS.mpr ⟨hc,T⟩,m,e⟩
 have K:E⊆univ.biUnion A:=by intro n hn;obtain ⟨ns,u,h,top,i,r,s,rs,ri,si⟩:=yS.mp hn;exact Bs.mpr ⟨i,zC _,yS.mpr ⟨ns,u,h,top,r,s,rs,ri,si⟩⟩
 have card:(E.card:O) <=∑i:Fin k,((A i).card:O):=mod_cast (zA K).trans jt;have t:(X:O)*E.card <=∑i:Fin k,((X:O)*S.card/(64*((k:O)+1))+2*f i):=by apply(Cs card (zP (α:=O) X)).trans;rw[zf];exact zc fun i _=>(one i).le
 rw[AS,An,CG,card_univ,FZ,<-zf] at t;have P:0<(X:O):=mod_cast (show 0<X by omega)
 have v0:=bs k J (fun p hp=>Y.trans (pr p hp).2.1)
 have s0:=(jd (Dm P (mod_cast y)) (Dm v0 (by norm_num))).trans sample
 have o:(k:O)*((X:O)*S.card/(64*(k+1))) <= X*S.card/64:=by rw[<-mul_div_assoc,DU (by positivity) (by norm_num)];nlinarith only[CE P.le s0.le]
 have U:(X:O)*(4*E.card) < (X:O)*S.card:=by nlinarith only[t,o,budget,jd P s0]
 exact_mod_cast(oc U P.le)
open Finset Erdos387
lemma iD {A:Type*}[AddCommMonoid A]
   (z T M B D X k:W)(bp:0<B)(dp:0<D)(l:8*B<=T+1)(F:W->W->A):
   let d:=(zs 1 (2*X/D)).filter fun e=>
     bh z e∧X<B*(D*e)∧8*B<=e∧T<e∧e<=k∧M.Coprime e
   let b:=fun e:W=>e.divisors.filter fun r=>T<r∧T<e/r
   let V:=(ck z k).filter fun r=>T<r∧M.Coprime r
   let i:=X/(B*D)
   let f:=min (2*X/D) k
   (∑e∈d,∑r∈b e,F e r)=
     ∑r∈V,∑s∈V.filter (fun s=>r*s∈yZ i f),F (r*s) r:=by
 intro d b V i f
 have win e:X < B*(D*e)↔i<e:=by dsimp[i];rw[Ge (zH bp dp)];grind
 have factor e r (h:r∈b e):r∣e∧e≠0∧T<r∧T<e/r:=by grind
 have prod e r (h:r∈b e):r*(e/r)=e:=
   j13 (factor _ _ h).1
 have forward e (he:e∈d) r (hr:r∈b e):
     r∈V∧e/r∈V.filter (fun s=>r*s∈yZ i f):=by
   obtain ⟨sz,rough,w,_,_,bound,cp⟩:=yS.mp he
   obtain ⟨dvd,nz,ri,si⟩:=factor _ _ hr
   have memv a (dv:a∣e) (pos:T<a):a∈V:=yS.mpr ⟨dK.mpr ⟨by omega,
     (Az (AC nz) dv).trans bound,fun p pp small div=>rough p pp small (div.trans dv)⟩,pos,cp.coprime_dvd_right dv⟩
   exact ⟨memv r dvd ri,yS.mpr ⟨memv _ (BP dvd) si,by rw[prod e r hr];exact zZ.mpr ⟨(win _).mp w,le_min (zo.mp sz).2 bound⟩⟩⟩
 have backward r (hr:r∈V) s (hs:s∈V.filter (fun s=>r*s∈yZ i f)):
     r*s∈d∧r∈b (r*s):=by
   obtain ⟨fr,ri,rc⟩:=yS.mp hr
   obtain ⟨vs,hwin⟩:=yS.mp hs
   obtain ⟨fs,si,sc⟩:=yS.mp vs
   obtain ⟨lower,upper⟩:=zZ.mp hwin
   obtain ⟨j,_,rr⟩:=dK.mp fr
   obtain ⟨sp,_,sr⟩:=dK.mp fs
   have m:=j9 r sp
   refine ⟨yS.mpr ⟨zo.mpr ⟨zH j sp,upper.trans (min_le_left ..)⟩,
     fun p prime small dvd=>(prime.dvd_mul.mp dvd).elim (rr p prime small) (sr p prime small),
     (win _).mpr lower,by omega,by omega,upper.trans (min_le_right ..),rc.mul_right sc⟩,?_⟩
   exact yS.mpr ⟨BM.mpr ⟨DN ..,(zH j sp).ne'⟩,
     ri,by simpa only[FE _ j] using si⟩
 rw[sum_sigma',sum_sigma']
 apply sum_bij' (fun c _=>(⟨c.2,c.1/c.2⟩:(_:W)×W))
   (fun x _=>(⟨x.1*x.2,x.1⟩:(_:W)×W))
 · intro c hc
   exact mem_sigma.mpr (forward _ (mem_sigma.mp hc).1 _ (mem_sigma.mp hc).2)
 · intro x hx
   exact mem_sigma.mpr (backward _ (mem_sigma.mp hx).1 _ (mem_sigma.mp hx).2)
 · rintro ⟨e,r⟩ hc;simp only[prod e r (mem_sigma.mp hc).2]
 · rintro ⟨r,s⟩ hx
   simp only[FE _ ((dK.mp (yS.mp (mem_sigma.mp hx).1).1).1)]
 · rintro ⟨e,r⟩ hc;simp only[prod e r (mem_sigma.mp hc).2]
open S9 Erdos387.Kloosterman Y9
lemma iE (z T M B D X n k d i h c:W)
  [Co M][Co d](bp:0<B)(dp:0<D)(u:8*B<=T+1)
  (md:zm M d)(w:∀p∈pf0 d,p<z):
  let l:=(zs 1 (2*X/D)).filter fun e=>
   bh z e∧X<B*(D*e)∧8*B<=e∧T<e∧e<=n∧zm M e
  let f:=fun e:W=>e.divisors.filter fun r=>T<r∧T<e/r
  let V:=(ck z n).filter fun r=>T<r∧zm M r
  let m:=fun e:W=>if co:zm M e then (zu co c i).val else 0
  let q:=M*d;let o:=fun v=>(zu md c v).val
  let b:=fun e:W=>
   let x:=((q*e:W):O)⁻¹
   (x:Ic)*(∑j∈yZ 0 X,bP (yZ X (3*X)) (h:Ii) (i+j) x)
  (∑e∈l,∑_r∈f e,∑a∈eA (M*e) (m e) k d,
   (((((M*e)*d:W):O)⁻¹):Ic)*hO ((M*e)*d) X a h)=
   ∑v∈eA 1 0 k d,∑r∈V,
    ∑s∈V.filter (fun s=>r*s∈yZ (X/(B*D)) (min (2*X/D) n)),
    b (r*s)*yP ((h:Cn q)*((o v:Cn q)-(i:Cn q))*(r:Cn q)⁻¹*(s:Cn q)⁻¹):=by
 intro l f V m q o b;let g:=fun (v e:W)=>yP ((h:Cn q)*((o v:Cn q)-(i:Cn q))*(e:Cn q)⁻¹)
 have ed {e:W} (hr:bh z e):zm e d:=by apply Gb;intro p pp pe pd;exact hr p pp (w p (zK.mpr ⟨pp,pd,Dz d⟩)) pe
 have transform e (he:e∈l):
   (∑a∈eA (M*e) (m e) k d,
     (((((M*e)*d:W):O)⁻¹):Ic)*hO ((M*e)*d) X a h)=
    ∑v∈eA 1 0 k d,b e*g v e:=by
  obtain ⟨sz,hr,_,_,_,_,me⟩:=yS.mp he;let:Co e:=⟨by have:=(zo.mp sz).1;omega⟩
  have ae:m e=(zu me c i).val:=jn me;have phase:=ho M e d k X h (m e) c i me (ed hr) md
   (ae ▸ (zu me c i).property.1) (ae ▸ (zu me c i).property.2)
  rw[<-zf];simp only[hO,dif_neg (Dz ((M*e)*d))];rw[phase,zf];apply yT rfl;intro v _;have y:(M*e)*d=q*e:=by dsimp[q];ring
  simp only[g,b,o,q,y,Complex.ofReal_inv,Complex.ofReal_natCast];ac_rfl
 calc
  _=∑e∈l,∑_r∈f e,∑v∈eA 1 0 k d,b e*g v e:=
   yT rfl fun e he=>yT rfl fun _ _=>transform e he
  _=∑v∈eA 1 0 k d,∑e∈l,∑_r∈f e,b e*g v e:=by
   conv_lhs=>enter [2,e];rw[AK]
   rw[AK]
  _=_:=by
   apply yT rfl;intro v _;rw[iD z T M B D X n bp dp u (fun e _=>b e*g v e)]
   apply yT rfl;intro r hr;apply yT rfl;intro s hs;have unit x (hx:x∈V):Cx (x:Cn q):=by obtain ⟨a,_,co⟩:=yS.mp hx;exact(Fg ..).mpr (co.symm.mul_right (ed (dK.mp a).2.2))
   have t:((r*s:W):Cn q)⁻¹=(r:Cn q)⁻¹*(s:Cn q)⁻¹:=by
    apply FV;rw[Be]
    calc
     _=((r:Cn q)*(r:Cn q)⁻¹)*((s:Cn q)*(s:Cn q)⁻¹):=by ring
     _=_:=by rw[FU _ (unit r hr),FU _ (unit s (yS.mp hs).1),CY]
   simp only[g,t,CN]
open Finset Filter Real
lemma iF (k t B D r s Y T E H:W)
   (kp:0<k)(tp:2≤t)(b:3*B≤t)
   (a:t^600<r∧t^600<s)(yr:r≤Y∧Y≤2*r)(ts:s≤T)
   (i:r*s≤t^(202*k^100))(j:t^(600*k^100)<B*(D*(r*s)))
   (p:E≤t^(600*k^100))(d:H^4≤t^(600*k^100)):
   E≤T^(k^100)∧(Y+1)*H≤D∧
   ((t^(600*k^100):W):O)^(1/(k:O)^100)≤Y:=by
 let n:=k^100
 let U:=t^(202*n)
 have v:0<n:=zF kp
 have o:0<t:=by omega
 have u:=(zM _).trans_lt a.1
 have sp:=(zM _).trans_lt a.2
 have l:r≤U:=(j9 r sp).trans i
 have up:0<U:=zF o
 have f:H≤t^(150*n):=by
   by_contra! gt
   have m:=Nat.pow_lt_pow_left gt (by decide:4≠0)
   have e:150*n*4=600*n:=by omega
   rw[<-pow_mul,e] at m
   exact m.not_ge d
 have yb:Y+1≤3*U:=by omega
 have q:B*((Y+1)*H)*(r*s)≤t^(600*n):=by
   calc
     _≤B*((3*U)*t^(150*n))*U:=
       zV (zv B (zV yb f)) i
     _=(3*B)*(U*t^(150*n)*U):=by ring
     _≤t*(U*t^(150*n)*U):=zD _ b
     _=t^(1+202*n+150*n+202*n):=by simp only[U,pow_add,pow_one];ring
     _≤_:=Aq o (by omega)
 have c:(Y+1)*H≤D:=by
   by_contra! sm
   have bp:0<B:=by by_contra! h;simp[Nat.eq_zero_of_le_zero h] at j
   have lt:=Nat.mul_lt_mul_of_pos_right (Gw sm bp) (zH u sp)
   rw[j12 B D] at lt
   exact(lt.trans_le q).not_ge j.le
 refine ⟨p.trans ?_,c,?_⟩
 · rw[pow_mul];exact As (a.2.le.trans ts) _
 · have g:(((t^600)^n:W):O)^(1/(k:O)^100)=(t^600:W):=by
     have eq:((n:O)*(1/(k:O)^100))=1:=by dsimp[n];push_cast;field_simp
     rw[j3,<-Real.rpow_natCast_mul (zP _)];rw[eq,j20]
   change((t^(600*n):W):O)^_≤_
   rw[pow_mul,g];exact_mod_cast a.1.le.trans yr.1
lemma iH:
  ∀ᶠ k:W in bg,∀ᶠ t:W in bg,
  let X:=t^(600*k^100);let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊;let G:=Z^(400*k^2+2)
  G^4≤t:=by
 filter_upwards [hL 600 100 1 (by norm_num) (by norm_num),
  fd 1] with k scale hk
 have kp:=by omega
 have h:Tendsto (fun t:W=>t^(600*k^100)) bg bg:=nj (by positivity)
 filter_upwards [h.eventually scale,fd 2] with t cut ht
 intro X Z G;let H:=G^4;have xp:1≤(X:O):=by exact_mod_cast(show 1≤X by exact zzEq _ _ (show 0<t by omega))
 have c:=by simpa only[one_pow,mul_one] using cut.2.2
 have g:(X:O)^(-(1/(2*(k:O)^100)))≤1:=Real.rpow_le_one_of_one_le_of_nonpos xp (neg_nonpos.mpr (by positivity))
 rw[Real.rpow_neg (by positivity),<-Dq] at c
 have up:=(div_le_iff₀ (Ae (by positivity:0<(X:O)) _)).mp (c.trans g)
 have d:((k^100:W):O)*(1/(k:O)^100)=1:=by push_cast;field_simp
 have f:(X:O)^(1/(k:O)^100)=(t:O)^600:=by dsimp only[X];rw[CT,j3,<-Real.rpow_natCast_mul (zP _),d,j20,j3]
 rw[f,CY] at up;have lift {a b e:W} (ne:e≠0) (c:(a:O)^e≤(b:O)^e):a≤b:=by
  apply(Nat.pow_le_pow_iff_left ne).mp
  exact_mod_cast c
 exact lift (a:=H) (b:=t) (e:=600) (by decide) up
open Finset Erdos387.Kloosterman
lemma iI {k Q b g a:W}(i:Fin k)(v:F9 k)(s:v i=1)
  (o:∃n,n≡b [MOD Q]∧∀j:Fin k,n≡j.val [MOD v j])
  (l:∀j,∀p:W,ze p->p∣v j->k<=p):
  let D:=∏j,v j
  ∀(m:zm (Q*D) g),
  let c:=fV Q b Fin.val v;let h:=(zu m c a).val;let P:=Q*g*D
  ∀[Co P],
   let d:=((h:Cn P)-(i.val:Cn P)).val
   (zm d) D∧(d:Cn P)=(h:Cn P)-i.val:=by
 intro D m c h P nz d;have e:c≡b [MOD Q]∧∀j:Fin k,c≡j.val [MOD v j]:=by simpa only[c,fV,jn o] using o.choose_spec
 have labels j:h≡j.val [MOD v j]:=by exact((zu m c a).property.1.of_dvd ((Fx v (zC j)).trans (Ei D Q))).trans (e.2 j)
 have t:=by simpa only[s,CY] using AI univ v (zC i)
 have f:=aM i labels l;rw[t] at f;have q:Cx ((h:Cn D)-i.val):=by
  have u:=(Fg ..).mpr f;rcases jD i.val h with le|le
  · simpa [Ff le,Ep le] using u
  · simpa [Fe le,Ep le] using u.neg
 have r:(d:Cn P)=(h:Cn P)-i.val:=j25 _;have w:=by simpa only[EW,DF] using (Ct (j21 (show D∣P from Ei ..) (Cn D)) r)
 exact ⟨(Fg ..).mp (w.symm ▸ q),r⟩
end Erdos387H2
namespace Erdos387
namespace Kloosterman
open Finset Real
lemma iK (P:ℕ)[Co P](rows cols:Iz ℕ)
  (c:ℕ->ℕ)(lo hi cap:ℕ)(F:ℕ->ℕ->Ic)(B:O)
  (e:cap<P)(g:∀m∈cols,0 < m∧m≤cap)
  (i:∀u∈rows,0 < u∧0 < c u∧c u≤cap)
  (f:∀(a b:ℕ->Ic),(∀u∈rows,‖a u‖≤1)->(∀m∈cols,‖b m‖≤1)->
   ‖∑u∈rows,a u*∑m∈cols,b m*F u m‖≤B):
  ‖∑u∈rows,∑m∈cols.filter (fun m=>bh (c u) m∧u*m∈Ioc lo hi),F u m‖≤
   (1+log P)*((1+log P)*B):=by
 let K:=fun u m=>if u*m∈Ioc lo hi then F u m else 0
 have j (a b:ℕ->Ic) (ha:∀u∈rows,‖a u‖≤1) (hb:∀m∈cols,‖b m‖≤1):
   ‖∑u∈rows,a u*∑m∈cols,b m*K u m‖≤(1+log P)*B:=by
  let L:=fun u=>min (lo/u) cap
  let R:=fun u=>min (hi/u) cap
  let N:=fun u=>R u-L u
  let W:=fun u m=>a u*(b m*F u m)
  have equiv u (hu:u∈rows) m (hm:m∈cols):
    m∈Ioc (L u) (L u+N u)↔u*m∈Ioc lo hi:=by have h:=i u hu;have up:=g m hm;simp only[L,N,R,zZ];rw[Ar u m,<-Ge h.1,<-Bi h.1];omega
  have d:=dB P ({0}:Iz ℕ) (fun _=>rows) (fun _=>cols)
   (fun _=>W) (fun _=>L) (fun _=>N) B (fun _ m=>m)
   (fun _ _ m hm=>(g m hm).2.trans_lt e)
   (fun _ _ u _=>by dsimp[L,N,R];omega) (by
    intro α β hα hβ;simp only[sum_singleton];have v:=f (fun u=>α 0 u*a u) (fun m=>β 0 m*b m)
     (fun u hu=>by rw[CB];exact mul_le_one₀ (hα 0 (by simp) u hu) (zzCH _) (ha u hu))
     (fun m hm=>by rw[CB];exact mul_le_one₀ (hβ 0 (by simp) m hm) (zzCH _) (hb m hm))
    simpa only[W,mul_sum,CN,mul_left_comm,CI] using v)
  simp only[sum_singleton] at d;apply Dj (je ?_) d;congr 1;apply yT rfl;intro u hu;rw[Ai,mul_sum];apply yT rfl;intro m hm;by_cases yes:u*m∈Ioc lo hi
  · rw[Cz ((equiv u hu m hm).mpr yes)];simp only[K,Cz yes,W]
  · rw[CA (mt (equiv u hu m hm).mp yes)];simp only[K,CA yes,mul_zero]
 have d:=fD P ({0}:Iz ℕ) (fun _=>rows) (fun _=>cols)
  (fun _=>c) (fun _=>K) cap ((1+log P)*B) e
  (fun _ _=>g) (fun _ _ u hu=>(i u hu).2) (by intro a b ha hb;simpa only[sum_singleton] using j (a 0) (b 0) (ha 0 (by simp)) (hb 0 (by simp)))
 simp only[sum_singleton] at d;apply Dj (je ?_) d;congr 1;apply yT rfl;intro u _;simp only[Ai];apply yT rfl;intro m _;by_cases rough:bh (c u) m<;>simp[rough,K]
lemma iM (P N:W)[Co P](U:Iz W)
  (c:W->W)(lo hi:W)(K:W->Ii->Ic)(E:O)(g:N<P)
  (h:∀u∈U,0 < u∧0 < c u∧c u≤N)
  (d:∀(a:W->Ic) (b:Ii->Ic),(∀u∈U,‖a u‖≤1)->
   (∀x∈Ioc (0:Ii) (0+N),‖b x‖≤1)->
   ‖∑x∈Ioc (0:Ii) (0+N),b x*∑u∈U,a u*K u x‖^2≤E)
  (α:W->Ic)(f:∀u∈U,‖α u‖≤1):
  ‖∑u∈U,∑m∈(Icc 1 N).filter (fun m=>bh (c u) m∧u*m∈Ioc lo hi),
   α u*K u (m:Ii)‖≤(1+log P)*((1+log P)*sqrt E):=by
 apply iK P U (Icc 1 N) c lo hi N _ _ g (fun m hm=>mem_Icc.mp hm)
  h
 intro A B wA wB;let γ:=fun x:Ii=>B x.toNat
 have e:∀x∈Ioc (0:Ii) (0+N),‖γ x‖≤1:=by intro x hx;apply wB;apply mem_Icc.mpr;have:=mem_Ioc.mp hx;omega
 have bd:=d (fun u=>A u*α u) γ (fun u hu=>by rw[CB];exact mul_le_one₀ (wA u hu) (zzCH _) (f u hu)) e
 apply j19;apply Dj (je ?_) bd;congr 2
 calc
  _=∑m∈Icc 1 N,B m*∑u∈U,(A u*α u)*K u (m:Ii):=by simp only[mul_sum];rw[AK (s:=Icc 1 N)];apply yT rfl;intro u _;apply yT rfl;intro m _;ring
  _=_:=by
   apply sum_bij' (fun (m:W) _=>(m:Ii)) (fun (x:Ii) _=>x.toNat)
   · intro m hm;have:=mem_Icc.mp hm;apply mem_Ioc.mpr;omega
   · intro x hx;have:=mem_Ioc.mp hx;apply mem_Icc.mpr;omega
   · intros;simp
   · intro x hx;have:=mem_Ioc.mp hx;omega
   · intro m _;simp[γ]
end Kloosterman
namespace InverseRational
open Finset Real Kloosterman
lemma separated_typeII_product_rough (t k Q M g J q:W)(f:F9 k)
  (kt:3≤k)(V:4≤t)(H:2^k≤t)(L:M≤t)(G:g≤t)
  (Z:0<J)(ju:J≤t^1200)(F:∀j,f j≤(t^600)^3)
  (qp:ze q)(o:List W)(pr:∀p∈o,ze p)
  (nd:o.Nodup)(n:q∉o)(v:ln0 o≤k)
  (e:t^600≤q∧t^(600*k^96)*q≤Q)
  (r:∀p∈o,t^600≤p∧t^(600*k^96)*p≤Q)
  (i j:Fin k)(Y:i≠j)(a h:W)(w:a≡j.val [MOD q])
  (kp:k≤q)(S:0<h)(T:h<q)(N P:W)[Co P]
  (y:N≤Q/J)(np:N<P)(U:Iz W)(c:W->W)(lo hi:W)
  (D:∀u∈U,0 < u∧0 < c u∧c u≤N):
  let s:=M*g*∏l,f l;let d:=fG q o
  ∀[Co s] [Co d],zm s d->
   (∀u∈U,u<q∧zm u (s*d))->∀(α:W->Ic),(∀u∈U,‖α u‖≤1)->
   let b:=fun u:W=>(h:ZMod (s*d))*((a:ZMod (s*d))-i.val)*(u:ZMod (s*d))⁻¹
   let K:=24*((Q/J:W):O)*(t:O)^(-(1/(2:O)^k))
   ‖∑u∈U,∑m∈(Icc 1 N).filter (fun m=>bh (c u) m∧u*m∈Ioc lo hi),
    α u*cx (s*d) (b u) (m:ZMod (s*d))‖≤
    (1+log P)*((1+log P)*sqrt (N*(U.card*N+U.card^2*K))):=by
 intro s d _ _ cop good α ha b K;have z:=separated_stopped_estimates t k Q M g J q f kt V H L G Z ju F qp o pr nd n v
  e r i j Y a h w kp S T 0 N y cop
 have E:=iM P N U c lo hi
  (fun u x=>cx (s*d) (b u) (x:ZMod (s*d))) _ np D
  (fun A B ha hb=>z.2 U A B good ha hb) α ha
 simpa only[Gm] using E
end InverseRational
section
open Finset
lemma iP (z R:W)(l:W->Prop):
   let P:=(range z).filter ze
   let r:=fun J:Finset W=>∏p∈J,p
   let e:=fun p=>(P.filter (p<·)).powerset.filter fun J=>
     r J≤R∧R<p*r J∧l (p*r J)
   let C:=P.sigma e
   let u:=fun c:(_:W)×Finset W=>c.1*r c.2
   let U:=C.image u
   ∃(b:W->W) (d:W->Ic),
     (∀n∈U,R<n∧l n∧0 < b n∧b n<z∧‖d n‖≤1)∧
     ∀(X N lo:W) (K:W->W->Ic),(∀n∈U,X/n≤N)->
     (∑p∈P,∑J∈e p,((-1:Ic)^J.card)*∑m∈(Icc 1 (X/(p*r J))).filter (fun m=>lo<p*r J*m),
       (bv m p:Ic)*K (p*r J) m)=
       ∑n∈U,∑m∈(Icc 1 N).filter (fun m=>bh (b n) m∧n*m∈Ioc lo X),d n*K n m:=by
 intro P r e C u U
 have i:Ef u C:=by
   rintro ⟨p,I⟩ hi ⟨q,J⟩ hj eq
   obtain ⟨pp,pi⟩:=mem_sigma.mp hi
   obtain ⟨qp,qj⟩:=mem_sigma.mp hj
   have prop a S (mem:S∈e a) v (hv:v∈S):v.Prime∧a<v:=by
     have h:=mem_filter.mp (mem_powerset.mp (mem_filter.mp mem).1 hv)
     grind
   obtain ⟨rfl,rfl⟩:=fB (mem_filter.mp pp).2 (mem_filter.mp qp).2
     (prop p I pi) (prop q J qj) eq
   rfl
 let g:=fun n=>if h:n∈U then (mem_image.mp h).choose else ⟨0,∅⟩
 have atRow c (hc:c∈C):g (u c)=c:=by
   have h:u c∈U:=mem_image_of_mem _ hc
   simp only[g,dif_pos h]
   exact i (mem_image.mp h).choose_spec.1 hc (mem_image.mp h).choose_spec.2
 let b:=fun n=>(g n).1
 let d:=fun n=>(-1:Ic)^(g n).2.card
 refine ⟨b,d,?_,?_⟩
 · rintro n hn
   obtain ⟨c,hc,rfl⟩:=mem_image.mp hn
   have m:=mem_sigma.mp hc
   have p:=mem_filter.mp m.1
   have k:=(mem_filter.mp m.2).2
   simpa only[b,d,atRow c hc,norm_pow,norm_neg,norm_one,one_pow,le_refl,and_true] using
     And.intro k.2.1 (And.intro k.2.2 (And.intro p.2.pos (mem_range.mp p.1)))
 · intro X N lo K size
   rw[sum_sigma',show U=C.image u by rfl,sum_image i]
   apply sum_congr rfl;intro c hc
   have m:=mem_sigma.mp hc
   have gt:=(mem_filter.mp m.2).2.2.1
   have pos:0 < u c:=j18 gt
   have sz:=size _ (mem_image_of_mem u hc)
   simp only[b,d,atRow c hc,mul_sum]
   let f:=(Icc 1 (X/u c)).filter fun m=>lo<u c*m
   have j:f.filter (fun m=>bh c.1 m)=(Icc 1 N).filter (fun m=>bh c.1 m∧u c*m∈Ioc lo X):=by
     ext m;simp only[f,mem_filter,mem_Icc,mem_Ioc,Bi pos]
     constructor
     · rintro ⟨⟨⟨hm,sm⟩,lo'⟩,rough⟩
       have sm':=(Bi pos).mpr sm
       exact ⟨⟨hm,sm'.trans sz⟩,rough,lo',Ar m (u c) ▸ sm⟩
     · rintro ⟨⟨hm,_⟩,rough,lo',sm⟩
       exact ⟨⟨⟨hm,Ar (u c) m ▸ sm⟩,lo'⟩,rough⟩
   rw[<-j]
   change(∑m∈f,_)=_
   rw[sum_filter (s:=f)]
   apply sum_congr rfl;intro m _
   by_cases h:bh c.1 m
   · simp only[bv,if_pos h,Int.cast_one,one_mul]
     rfl
   · simp only[bv,if_neg h,Int.cast_zero,zero_mul,mul_zero]
end
namespace V9
open Finset Real Kloosterman Erdos387H2
lemma iQ (x k E Y T M g h A B i hi:W)(hx:2≤x)(hk:2≤k)
   (ht:1≤T)(htx:T≤2*x)(hl:4*k^100≤x)(P:(x:O)^(1/(k:O)^100)≤Y)
   (mp:0<M)(gp:0<g)(hp:0<h)(bp:0<B)(ix:i≤x)(K:E≤T^(k^100))
   (vol:E*Y*T≤16*x)(U Q:Finset W)(a:W->Finset (F9 k))
   (pop:∀d∈Q,(a d).Nonempty)(Z:∀d∈Q,∀v∈a d,∏j,v j=d)
   (sq:∀d∈Q,Squarefree d)(N:∀d∈Q,d.primeFactors.card≤A)
   (R V:W->(F9 k)->Finset W)(y:W->(F9 k)->W)
   (hQ:Q⊆Icc 1 E)(hU:U⊆Icc 1 T)
   (hR:∀d∈Q,∀v∈a d,R d v⊆Icc 1 Y)(hV:∀d∈Q,∀v∈a d,V d v⊆U)
   (p:∀s∈U,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)
   (o:∀d∈Q,bh ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)
   (J:∀d∈Q,∀v∈a d,(y d v).Coprime d)
   (D:∀d∈Q,∀v∈a d,∀r∈R d v,r.Coprime (M*g*d))
   (G:∀d∈Q,∀v∈a d,∀s∈V d v,s.Coprime (M*g*d))
   (z:∀d∈Q,(Y+1)*h≤d)
   (f:∀d∈Q,x/(B*d) < min (2*x/d) hi):
   let q:=fun d=>M*g*max 1 d
   haveI:∀d,NeZero (q d):=fun d=>⟨(zH (zH mp gp) (le_max_left 1 d)).ne'⟩
   let w:=fun d e:W=>
     let u:=((q d*e:W):O)⁻¹
     (u:Ic)*∑j∈Ioc 0 x,bP (Ioc x (3*x)) (h:Ii) (i+j) u
   let F:=fun d v (r s:W)=>w d (r*s)*yP
     ((h:ZMod (q d))*(y d v:ZMod (q d))*(r:ZMod (q d))⁻¹*(s:ZMod (q d))⁻¹)
   let L:=3^k*(4*k^100+1)
   let C:=(((2^A)^k*M*(2^L*(2^L)^(2*k^100)+2^L):W):O)
   ‖∑d∈Q,∑v∈a d,∑r∈R d v,∑s∈(V d v).filter
       (fun s=>r*s∈Ioc (x/(B*d)) (min (2*x/d) hi)),F d v r s‖≤
     C*((x:O)*(2*(B:O)+12*zU*(h:O)*(B:O)^2))*(1+log (4*x:O))*(g:O)*
       (16*(x:O))*(x:O)^(-(1/(k:O)^201)):=by
 intro q w F L C
 let b:=fun d:W=>x/(B*d)
 let t:=fun d:W=>min (2*x/d) hi
 let n:=fun d=>t d-(b d+1)
 have ends d (hd:d∈Q):b d+(n d+1)=t d:=by
   have:b d<t d:=f d hd
   dsimp only[n];omega
 let m:=(x:O)*(2*(B:O)+12*zU*(h:O)*(B:O)^2)
 have var d (hd:d∈Q):=by
   have dp:=(mem_Icc.mp (hQ hd)).1
   have dq:d≤q d:=(le_max_right ..).trans (Gh _ (zH mp gp))
   have l:x<(b d+1)*(B*d):=(Ge (zH bp dp)).mp (Nat.lt_succ_self _)
   have sz:x≤B*(q d*(b d+1)):=by
     calc x≤(b d+1)*(B*d):=l.le
          _=B*(d*(b d+1)):=by ring
          _≤_:=by gcongr
   exact fu x (q d) (b d) B i h (by omega) (dp.trans dq) ix sz
 have S:=fq x k (k^100) E Y T M g h A (4*x) hx hk
   (zzEq _ _ (by omega)) hl le_rfl ht htx P mp gp hp K U Q a pop Z sq N R V y
   hQ hU hR hV p o J D G z (fun d _=>b d) (fun d _=>n d)
   (Ioc x (3*x)) (Ioc 0 x) i m (by dsimp[m];positivity) (by omega)
   (fun d hd _ _=>by rw[ends d hd];exact(min_le_left ..).trans_lt ((j6 ..).trans_lt (by omega)))
   (fun d hd _ _=>var d hd) (fun _ _ _=>1) (fun _ _ _=>1) (by simp) (by simp)
 apply(norm_sum_le ..).trans
 apply le_trans (sum_le_sum fun d _=>norm_sum_le (a d) _)
 apply le_trans _ (le_trans S ?_)
 · apply le_of_eq;apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro v hv
   congr 1;apply sum_congr rfl;intro r hr
   have rp:=(mem_Icc.mp (hR d hd v hv hr)).1
   have sel s:r*s∈Ioc (b d) (t d)↔s∈Ioc (b d/r) ((b d+(n d+1))/r):=by rw[ends d hd];simp only[mem_Ioc,Ge rp,Bi rp,Ar s r]
   apply sum_congr (by ext s;simp only[mem_filter,<-sel];rfl)
   intro s hs
   have low:=((mem_Ioc.mp ((sel s).mpr (mem_filter.mp hs).2))).1
   have eq:b d+1+(r*s-(b d+1))=r*s:=by omega
   simp only[F,w,Be,one_mul]
   norm_cast
   rw[eq]
 · have vx:((E*Y*T:W):O)≤16*x:=by exact_mod_cast vol
   let c:=C*m*(1+log (4*x:O))*(g:O)*((x:O)^(1/(k:O)^201))⁻¹
   have lg:0≤log (4*x:O):=Fm (by exact_mod_cast(show 1≤4*x by omega))
   have cp:0≤c:=by dsimp[c,C,m];positivity
   have H:=mul_le_mul_of_nonneg_left vx cp
   rw[Real.rpow_neg (by positivity:0≤(x:O))]
   convert H using 1<;>dsimp[c,C,m,L]<;>push_cast<;>ring
end V9
end Erdos387
namespace Erdos387H2
open Finset Erdos387 S9 Erdos387.Kloosterman
noncomputable def iR (Q b X z k:W)(i:Fin k):=
 (AO fun _:Fin k=>ck z (2*X)).filter fun v=>
  CD (∏j,v j)∧zm Q (∏j,v j)∧(∃a,a≡b [MOD Q]∧∀j:Fin k,a≡j.val [MOD v j])∧v i=1
noncomputable def iS (q X i h a r s:W):Ic:=
 if nz:q=0 then 0 else
  haveI:Co q:=⟨nz⟩
  let x:=((q*(r*s):W):O)⁻¹
  (x:Ic)*(∑j∈Ioc 0 X,bP (Ioc X (3*X)) (h:Ii) (i+j) x)*
   yP ((h:ZMod q)*((a:ZMod q)-(i:ZMod q))*(r:ZMod q)⁻¹*(s:ZMod q)⁻¹)
lemma split_signed_fourier_rows (Q b B X z T U k g h:ℕ)(i:Fin k)
  [Co Q][Co g](bp:0<B)(t:8*B≤T+1)(w:zm Q g)
  (l:∀p∈pf0 g,p<z):
  let W:=(labelledWindow Q b B X z T U Fin.val).filter fun c=>c.1 i=1
  let splits:=fun c:(_:F9 k)×ℕ=>c.2.divisors.filter fun r=>T<r∧T<c.2/r
  let D:=fun v:F9 k=>∏j,v j
  let M:=fun v=>Q*D v
  let q:=fun c:(_:F9 k)×ℕ=>M c.1*c.2
  let d:=fun v=>fV Q b Fin.val v
  let V:=fun v=>(ck z U).filter fun r=>T<r∧zm (M v) r
  let o:=fun v a=>if co:zm (M v) g then (zu co (d v) a).val else 0
  (∑c∈W.sigma splits,∑a∈eA (q c.1) (labelledResidue Q b i.val Fin.val c.1) k g,
   (((((q c.1)*g:ℕ):O)⁻¹):Ic)*hO ((q c.1)*g) X a h)=
   ∑a∈eA 1 0 k g,∑v∈iR Q b X z k i,∑r∈V v,
    ∑s∈(V v).filter (fun s=>r*s∈Ioc (X/(B*D v)) (min (2*X/D v) U)),
     iS (M v*g) X i.val h (o v a) r s:=by
 intro W splits D M q d V o;let f:=fun v=>(Icc 1 (2*X/D v)).filter fun e=>
  bh z e∧X<B*(D v*e)∧8*B≤e∧T<e∧e≤U∧zm (M v) e
 have n:W=(iR Q b X z k i).sigma f:=by ext c;simp only[W,labelledWindow,mem_filter,mem_sigma,iR,f,D,M];tauto
 rw[Gk,n,Gk,AK (s:=eA 1 0 k g)];apply yT rfl;intro v hv;have mem:=mem_filter.mp hv;have dp:=mem.2.1.ne_zero.bot_lt;have mp:=zH (EA Q) dp;let _:Co (M v):=⟨mp.ne'⟩;have m:zm (M v) g:=by
  apply w.mul_left;apply Gb;intro p pp pd pg;obtain ⟨j,_,dv⟩:=(pp.prime.dvd_finsetProd_iff v).mp pd;exact(dK.mp (zR.mp mem.1 j)).2.2 p pp
   (l _ (zK.mpr ⟨pp,pg,Dz g⟩)) dv
 have u:=iE z T (M v) B (D v) X U k g i.val h (d v) bp dp t m l;simpa only[splits,q,f,V,o,jn m,labelledResidue,d,M,D,iS,
  dif_neg (zH mp (EA g)).ne'] using u
open Finset
lemma split_fourier_partition {Z A:Type*}[AddCommMonoid A](l:Finset Z)
   (D:Z->W)(V:W->Finset W)(lo hi:W->W)(x:W)
   (q:∀d∈l.image D,∀r∈V d,∀s∈V d,r*s∈Ioc (lo d) (hi d)->d≤2*x∧r≤2*x∧s≤2*x)
   (F:Z->W->W->A):
   let I:=range (zt 2 (2*x)+1)
   let S:=l.image D
   let b:=fun d=>l.filter (fun v=>D v=d)
   let a:=fun d j=>(V d).filter (fun n=>zt 2 n=j)
   let c:=fun (j:W×W×W)=>S.filter fun d=>
     zt 2 d=j.1∧∃r∈a d j.2.1,∃s∈a d j.2.2,r*s∈Ioc (lo d) (hi d)
   (∑v∈l,∑r∈V (D v),∑s∈(V (D v)).filter (fun s=>r*s∈Ioc (lo (D v)) (hi (D v))),F v r s)=
     ∑j∈I×ˢ (I×ˢ I),∑d∈c j,∑v∈b d,∑r∈a d j.2.1,
       ∑s∈(a d j.2.2).filter (fun s=>r*s∈Ioc (lo d) (hi d)),F v r s:=by
 intro I S b a c
 let f:=fun d=>((V d)×ˢ (V d)).filter (fun p=>p.1*p.2∈Ioc (lo d) (hi d))
 let k:=I×ˢ (I×ˢ I)
 let m:=fun (d:W) (p:W×W)=>(zt 2 d,zt 2 p.1,zt 2 p.2)
 let i:=fun d j=>(f d).filter fun p=>m d p=j
 have grouped d (hd:d∈S) v:(∑p∈f d,F v p.1 p.2)=∑j∈k,∑p∈i d j,F v p.1 p.2:=by
   apply(sum_fiberwise_of_maps_to (g:=m d) _ (fun p=>F v p.1 p.2)).symm
   intro p hp
   obtain ⟨pv,win⟩:=mem_filter.mp hp
   have h:=q d hd _ (mem_product.mp pv).1 _ (mem_product.mp pv).2 win
   have mem n (h:n≤2*x):zt 2 n∈I:=mem_range.mpr (ES (j10 h))
   exact mem_product.mpr ⟨mem _ h.1,mem_product.mpr ⟨mem _ h.2.1,mem _ h.2.2⟩⟩
 have expand d v:(∑p∈f d,F v p.1 p.2)=
     ∑r∈V d,∑s∈(V d).filter (fun s=>r*s∈Ioc (lo d) (hi d)),F v r s:=by simp only[f,sum_filter,FW]
 simp_rw[<-expand]
 rw[<-sum_fiberwise_of_maps_to (t:=S) (g:=D) (fun v hv=>mem_image_of_mem D hv)
   (fun v=>∑p∈f (D v),F v p.1 p.2)]
 calc
   _=∑d∈S,∑v∈b d,∑j∈k,∑p∈i d j,F v p.1 p.2:=by
     apply sum_congr rfl;intro d hd;apply sum_congr rfl;intro v hv
     rw[(mem_filter.mp hv).2];exact grouped d hd v
   _=∑j∈k,∑d∈S,∑v∈b d,∑p∈i d j,F v p.1 p.2:=by
     calc
       _=∑d∈S,∑j∈k,∑v∈b d,∑p∈i d j,F v p.1 p.2:=
         sum_congr rfl fun _ _=>sum_comm
       _=_:=sum_comm
   _=_:=by
     apply sum_congr rfl;intro j _
     rw[show c j=S.filter _ from rfl,sum_filter]
     apply sum_congr rfl;intro d _
     by_cases active:zt 2 d=j.1∧∃r∈a d j.2.1,∃s∈a d j.2.2,r*s∈Ioc (lo d) (hi d)
     · rw[if_pos active];apply sum_congr rfl;intro v _
       have eq:i d j=((a d j.2.1)×ˢ (a d j.2.2)).filter
           (fun p=>p.1*p.2∈Ioc (lo d) (hi d)):=by
         ext p;simp only[i,f,m,a,mem_filter,mem_product,active.1]
         grind
       rw[eq,sum_filter,FW];simp only[sum_filter]
     · rw[if_neg active]
       have o:i d j=∅:=by
         apply eq_empty_iff_forall_notMem.mpr
         intro p hp;obtain ⟨pw,e⟩:=mem_filter.mp hp
         obtain ⟨mem,win⟩:=mem_filter.mp pw
         have e':=by simpa only[m,Prod.mk.injEq] using (show m d p=(j.1,j.2.1,j.2.2) from e)
         exact active ⟨e'.1,_,mem_filter.mpr ⟨(mem_product.mp mem).1,e'.2.1⟩,
           _,mem_filter.mpr ⟨(mem_product.mp mem).2,e'.2.2⟩,win⟩
       simp[o]
open Finset Erdos387
lemma iT {Q b X z k:W}{i:Fin k}{v:F9 k}
 (c:v∈iR Q b X z k i):
 let D:=∏j,v j
 CD D∧bh z D∧v i=1∧(∃a,a≡b [MOD Q]∧∀j:Fin k,a≡j.val [MOD v j])∧
  ∀j,bh z (v j):=by intro D;have m:=mem_filter.mp c;have rv j:=(dK.mp (zR.mp m.1 j)).2.2;refine ⟨m.2.1,?_,m.2.2.2.2,m.2.2.2.1,rv⟩;intro p pp small dv;obtain ⟨j,_,dj⟩:=(pp.prime.dvd_finsetProd_iff v).mp dv;exact rv j p pp small dj
lemma iU (k t B H d r s:W)(kp:0<k)(tp:2≤t)(f:3*B≤t)
  (a:t^600<r∧t^600<s)(p:r*s≤t^(202*k^100))
  (l:t^(600*k^100)<B*(d*(r*s)))(g:d*(r*s)≤2*t^(600*k^100))
  (j:H^4≤t^(600*k^100)):
  let X:=t^(600*k^100);let up:=fun n=>2^(zt 2 n+1)
  up d≤(up s)^(k^100)∧(up r+1)*H≤d∧(X:O)^(1/(k:O)^100)≤up r∧
   up d*up r*up s≤16*X∧up s≤2*X:=by
 intro X up;have b (e:W):1≤t^e:=zzEq e t (Nat.le_trans (by decide:1≤2) tp)
 have m:=b 600;have v:2≤r:=Nat.succ_le_of_lt (m.trans_lt a.1);have sp:2≤ s:=Nat.succ_le_of_lt (m.trans_lt a.2);have dp:0<d:=by by_contra! h;simp[show d=0 by omega] at l
 have hi n (hn:0<n):up n≤2*n:=by simpa only[up,CZ,Ar] using zv 2 (j15 2 hn.ne')
 have mem n:n≤up n:=(j11 (by decide:1<2) n).le
 have o:=zV v sp;have u:=(zv d o).trans g;have i:2*d≤X:=by dsimp only[X];omega
 have ds:2≤d*r:=by simpa using zV dp v
 have q:=zD s ds;rw[j12] at q;have sx:s≤X:=by dsimp only[X];omega
 have c:=iF k t B d r s (up r) (up s) (up d) H kp tp f a
  ⟨mem _,hi _ (by omega)⟩ (mem _) p l ((hi _ dp).trans i) j
 refine ⟨c.1,c.2.1,c.2.2,?_,(hi _ (by omega)).trans (zv 2 sx)⟩
 apply(zV (zV (hi _ dp) (hi _ (by omega))) (hi _ (by omega))).trans
 dsimp only[X];nlinarith only[zv 8 g]
open Erdos387 Finset Real Erdos387.Kloosterman Erdos387.V9
def iW (k Q:W):O:=
 let ell:=k^100;let L:=3^k*(4*ell+1)
 (((2^(3^k+1))^k*Q*(2^L*(2^L)^(2*ell)+2^L):W):O)
noncomputable def iX (z T U Q d j:W):=
 ((ck z U).filter (fun r=>T<r∧zm (Q*d) r)).filter (fun r=>zt 2 r=j)
set_option maxHeartbeats 1200000 in
lemma split_populated_box (k t Q b B g h a H:W)(i:Fin k)(j:W×W×W)
   (kp:2≤k)(tp:2≤t)(F:3*B≤t)(qp:0<Q)(bp:0<B)
   (gp:0<g)(qg:Q.Coprime g)(V:0<h)(hh:h≤H):
   let X:=t^(600*k^100)
   let T:=t^600
   let U:=t^(202*k^100)
   let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊
   let A:=iR Q b X Z k i
   let D:=fun v:F9 k=>∏l,v l
   let y:=iX Z T U Q
   let lo:=fun d=>X/(B*d)
   let hi:=fun d=>min (2*X/d) U
   let c:=(A.image D).filter fun d=>zt 2 d=j.1∧
     ∃r∈y d j.2.1,∃s∈y d j.2.2,r*s∈Ioc (lo d) (hi d)
   let q:=fun d=>A.filter (fun v=>D v=d)
   let L:=fun v=>if co:(Q*D v).Coprime g then
     (zu co (fV Q b Fin.val v) a).val else 0
   H^4≤X->4*k^100≤X->k≤Z->2*X≤Z^(3^k+1)->k≤X->
   (∀p∈g.primeFactors,p<Z)->
     ‖∑d∈c,∑v∈q d,∑r∈y d j.2.1,∑s∈(y d j.2.2).filter
       (fun s=>r*s∈Ioc (lo d) (hi d)),iS ((Q*D v)*g) X i h (L v) r s‖≤
       iW k Q*((X:O)*(2*(B:O)+12*zU*(h:O)*(B:O)^2))*
         (1+log (4*X:O))*(g:O)*(16*(X:O))*(X:O)^(-(1/(k:O)^201)):=by
 intro X T U Z A D y lo hi c q L freq level kz powX kx small
 let E:=2^(j.1+1)
 let Y:=2^(j.2.1+1)
 let S:=2^(j.2.2+1)
 have xp:=kp.trans kx
 have lg:0≤log (4*X:O):=Fm (by exact_mod_cast(show 1≤4*X by omega))
 by_cases live:c.Nonempty
 · have pop d (hd:d∈c):(q d).Nonempty:=by
     obtain ⟨v,hv,e⟩:=mem_image.mp (mem_filter.mp hd).1
     exact ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
   have facts d (hd:d∈c):Squarefree d∧bh Z d:=by
     obtain ⟨v,hv⟩:=pop d hd
     obtain ⟨row,e⟩:=mem_filter.mp hv
     have hv':=iT row
     exact e ▸ And.intro hv'.1 hv'.2.1
   have xpos d (hd:d∈c):0<d:=(facts d hd).1.ne_zero.bot_lt
   have colspec d n r (hr:r∈y d n):T<r∧bh Z r∧(Q*d).Coprime r∧zt 2 r=n:=
     let m:=mem_filter.mp hr
     let m':=mem_filter.mp m.1
     ⟨m'.2.1,(dK.mp m'.1).2.2,m'.2.2,m.2⟩
   have shape d (hd:d∈c):
       E≤S^(k^100)∧(Y+1)*H≤d∧(X:O)^(1/(k:O)^100)≤Y∧E*Y*S≤16*X∧S≤2*X:=by
     obtain ⟨_,de,r,hr,s,hs,win⟩:=mem_filter.mp hd
     obtain ⟨rl,_,_,re⟩:=colspec _ _ _ hr
     obtain ⟨sl,_,_,se⟩:=colspec _ _ _ hs
     obtain ⟨low,high⟩:=mem_Ioc.mp win
     have dp:=xpos d hd
     have l:=(Ge (zH bp dp)).mp low
     have top:=(Bi dp).mp (high.trans (min_le_left ..))
     have nat:=iU k t B H d r s (by omega) tp F ⟨rl,sl⟩
       (high.trans (min_le_right ..)) (by simpa only[X,Ar,j14,j12] using l)
       (by simpa only[X,Ar] using top) freq
     simpa only[E,Y,S,de,re,se] using nat
   obtain ⟨d₀,hd₀⟩:=live
   have w:=shape d₀ hd₀
   have smallC {d r} (hr:bh Z r) (hd:d=g):r.Coprime d:=by
     subst d;apply Gb;intro p pp pr pg
     exact hr p pp (small p (zK.mpr ⟨pp,pg,gp.ne'⟩)) pr
   have cop d (hd:d∈c):(Q*d).Coprime g:=qg.mul_left (smallC (facts d hd).2 rfl)
   let o:=fun d=>Q*g*max 1 d
   let K:=fun d v=>((L v:ZMod (o d))-(i.val:ZMod (o d))).val
   have nz d:NeZero (o d):=⟨(zH (zH qp gp) (le_max_left 1 d)).ne'⟩
   let G:=ck Z S
   have inBound d n r (hr:r∈y d n):r≤2^(n+1):=by
     have h:=(j11 (by decide:1<2) r).le
     simpa only[(colspec _ _ _ hr).2.2.2] using h
   have cr d n r (hr:r∈y d n):r.Coprime (Q*g*d):=by
     have u:=colspec _ _ _ hr
     have co:=u.2.2.1.symm
     rw[Nat.mul_right_comm];exact co.mul_right (smallC u.2.1 rfl)
   have unit d (hd:d∈c) v (hv:v∈q d):(K d v).Coprime d:=by
     obtain ⟨row,e⟩:=mem_filter.mp hv
     subst d
     have f:=iT row
     have rough l p (pp:p.Prime) (dv:p∣v l):k≤p:=
       kz.trans (le_of_not_gt (fun lt=>f.2.2.2.2 l p pp lt dv))
     let _:NeZero (Q*g*∏j,v j):=⟨(zH (zH qp gp) (xpos _ hd)).ne'⟩
     have cut:=iI (Q:=Q) (b:=b) (a:=a) i v f.2.2.1 f.2.2.2.1 rough (cop _ hd)
     have z (m n x l:W) (e:m=n):
         ((x:ZMod m)-(l:ZMod m)).val=((x:ZMod n)-(l:ZMod n)).val:=by subst n;rfl
     change(((L v:ZMod (o (D v)))-(i.val:ZMod (o (D v)))).val).Coprime (D v)
     rw[z _ (Q*g*D v) (L v) i.val (by dsimp[o];rw[max_eq_right (xpos _ hd)])]
     have M:L v=(zu (cop _ hd) (fV Q b Fin.val v) a).val:=dif_pos _
     rw[M]
     exact cut.1
   have count d (hd:d∈c):d.primeFactors.card≤3^k+1:=by
     have f:=facts d hd
     have P:Z^d.primeFactors.card≤d:=calc
       _=∏_p∈d.primeFactors,Z:=by simp
       _≤∏p∈d.primeFactors,p:=AV (by intros;omega) (fun p V=>
         le_of_not_gt fun h=>f.2 p (BN V) h (BK V))
       _=d:=Fh f.1
     obtain ⟨_,_,r,hr,s,hs,win⟩:=mem_filter.mp hd
     have pos:=zH (j18 (colspec _ _ _ hr).1) (j18 (colspec _ _ _ hs).1)
     have N:=(Bi (xpos _ hd)).mp ((mem_Ioc.mp win).2.trans (min_le_left ..))
     exact(Nat.pow_le_pow_iff_right (kp.trans kz)).mp (P.trans ((Gh d pos).trans (N.trans powX)))
   have J:=iQ X k E Y S Q g h (3^k+1) B i U xp kp (zzEq _ 2 (by decide))
     w.2.2.2.2 level w.2.2.1 qp gp V bp (i.isLt.le.trans kx) w.1 w.2.2.2.1
     G c q pop (fun d _ v hv=>(mem_filter.mp hv).2) (fun d hd=>(facts d hd).1) count
     (fun d _=>y d j.2.1) (fun d _=>y d j.2.2) K
     (fun d hd=>mem_Icc.mpr ⟨xpos d hd,by
       have eq:=(mem_filter.mp hd).2.1
       simpa only[E,eq] using (j11 (by decide:1<2) d).le⟩)
     (fun s hs=>mem_Icc.mpr ⟨(dK.mp hs).1,(dK.mp hs).2.1⟩)
     (fun d _ _ _ r hr=>mem_Icc.mpr ⟨j18 (colspec _ _ _ hr).1,inBound _ _ _ hr⟩)
     (fun d _ _ _ s hs=>dK.mpr ⟨j18 (colspec _ _ _ hs).1,inBound _ _ _ hs,(colspec _ _ _ hs).2.1⟩)
     (fun _ hs=>(dK.mp hs).2.2) (fun d hd=>(facts d hd).2) unit
     (fun _ _ _ _ _ hr=>cr _ _ _ hr) (fun _ _ _ _ _ hs=>cr _ _ _ hs)
     (fun d hd=>(zv _ hh).trans (shape d hd).2.1)
     (fun d hd=>by obtain ⟨_,_,r,_,s,_,win⟩:=mem_filter.mp hd;exact(mem_Ioc.mp win).1.trans_le (mem_Ioc.mp win).2)
   apply le_trans (le_of_eq ?_) J
   congr 1
   apply sum_congr rfl;intro d hd
   apply sum_congr rfl;intro v hv
   have e:=(mem_filter.mp hv).2
   apply sum_congr rfl;intro r _
   apply sum_congr rfl;intro s _
   have eq:Q*D v*g=o d:=by rw[e];dsimp[o];rw[max_eq_right (xpos _ hd),Nat.mul_right_comm]
   let _:=nz d
   rw[eq]
   simp only[iS,dif_neg (Dz (o d)),K,j25]
   try rfl
 · rw[not_nonempty_iff_eq_empty.mp live,sum_empty,norm_zero]
   dsimp only[iW];positivity
open Finset Erdos387 S9 Erdos387.Kloosterman Filter Real
noncomputable def iY {k:W}(i:Fin k)(Q b B X Z T U g h a:W)(j:W×W×W):Ic:=
 let m:=iR Q b X Z k i;let D:=fun v:F9 k=>∏l,v l
 let e:=iX Z T U Q;let o:=fun d=>X/(B*d)
 let n:=fun d=>min (2*X/d) U
 let c:=(m.image D).filter fun d=>zt 2 d=j.1∧
  ∃r∈e d j.2.1,∃s∈e d j.2.2,r*s∈Ioc (o d) (n d)
 let f:=fun d=>m.filter (fun v=>D v=d)
 let p:=fun v=>if co:zm (Q*D v) g then
  (zu co (fV Q b Fin.val v) a).val else 0
 ∑d∈c,∑v∈f d,∑r∈e d j.2.1,∑s∈(e d j.2.2).filter
  (fun s=>r*s∈Ioc (o d) (n d)),iS ((Q*D v)*g) X i h (p v) r s
noncomputable def iZ {k:W}(i:Fin k)(Q b B X Z T U H G:W)(d:List W):O:=
 let a:=(labelledWindow Q b B X Z T U Fin.val).filter (fun c=>c.1 i=1)
 let splits:=fun c:(_v:F9 k)×W=>c.2.divisors.filter (fun r=>T<r∧T<c.2/r)
 let M:=fun c:(_v:F9 k)×W=>(Q*∏j,c.1 j)*c.2
 allocationLowModes (a.sigma splits) (fun c=>M c.1) (fun c=>labelledResidue Q b i.val Fin.val c.1) k X H G d
set_option maxHeartbeats 1200000 in
lemma split_mode_partition {k:W}(i:Fin k)(Q b B X Z T U H G:W)(m:List W)
  [Co Q](bp:0<B)(n:8*B≤T+1)
  (u:∀p∈m,ze p∧p<Z∧zm Q p):
  let J:=400*(k:O)^2;let I:=range (zt 2 (2*X)+1)
  iZ i Q b B X Z T U H G m=
   ∑h∈Icc 1 H,‖∑g∈al true J G m,(en true J G m g:Ic)*
    ∑a∈eA 1 0 k g,∑j∈I×ˢ (I×ˢ I),iY i Q b B X Z T U g h a j‖:=by
 intro J I;unfold iZ allocationLowModes;apply yT rfl;intro h _;congr 1;apply yT rfl;intro g hg;have gs:=S9.gm true J G m (fun p f=>(u p f).1) g hg
 let _:Co g:=⟨gs.1.ne'⟩;have sm p (f:p∈pf0 g):=(u p (gs.2 p f)).2;have A:=by apply Gb;intro p pp pq pg;have f:=zK.mpr ⟨pp,pg,gs.1.ne'⟩;exact(pp.coprime_iff_not_dvd.mp (sm p f).2.symm) pq
 have o:=split_signed_fourier_rows Q b B X Z T U k g h i bp n A (fun p f=>(sm p f).1)
 let e:=iR Q b X Z k i;let D:=fun v:F9 k=>∏l,v l
 let V:=fun d=>(ck Z U).filter fun r=>T<r∧zm (Q*d) r
 let t:=fun d=>X/(B*d)
 let q:=fun d=>min (2*X/d) U
 let y:=fun v a=>if co:zm (Q*D v) g then
  (zu co (fV Q b Fin.val v) a).val else 0
 have bound d (hd:d∈e.image D) r (hr:r∈V d) s (hs:s∈V d) (win:r*s∈Ioc (t d) (q d)):
   d≤2*X∧r≤2*X∧s≤2*X:=by
  obtain ⟨v,hv,rfl⟩:=mem_image.mp hd;have dp:=(iT hv).1.ne_zero.bot_lt;have up:=((mem_Ioc.mp win).2.trans (nk ..));have sz:=(Bi dp).mp up;have w:=(dK.mp (mem_filter.mp hr).1).1;have sp:=(dK.mp (mem_filter.mp hs).1).1;have x:=up.trans (j6 ..);exact ⟨(Gh _ (zH w sp)).trans sz,
   (j9 _ sp).trans x,(Gh _ w).trans x⟩
 have one a:=split_fourier_partition e D V t q X bound
  (fun v r s=>iS ((Q*D v)*g) X i h (y v a) r s)
 have c:=o.trans (yT rfl (fun a _=>one a))
 apply Eq.trans _ (congrArg (fun z:Ic=>(en true J G m g:Ic)*z) c)
 simp only[mul_sum,Dq,Complex.ofReal_mul,Complex.ofReal_inv,CN]
 rfl
set_option maxHeartbeats 1500000 in
lemma split_quarter_on_sample:
  ∀ᶠ k:W in bg,∀Q b B w:W,0<Q->0<B->2*k<w->1000*(k:O)≤log w->
  ∀lam:O,0<lam->∀ᶠ t:W in bg,
  let X:=t^(600*k^100);let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊;let T:=t^600;let U:=t^(202*k^100)
  ∀(f:List W) (S:Iz W) (g:F9 k),
  (w:O)<z->f.Pairwise (· > ·)->
  (∀p∈f,ze p∧w<p∧(p:O)<z∧zm Q p)->
  (∀p:W,ze p->Z≤p->zm Q p)->
  lam/(log X)^k≤Ck k f->((X:O)/Q)*(Ck k f/8)<S.card->
  (∏j,g j)=k.factorial->S⊆Ioc X (2*X)->
  (∀n∈S,∀p∈f,¬n%p<k)->
  (∀n∈S,k≤n∧n≡b [MOD Q]∧CD (n.choose k)∧bh Z (n.choose k)∧∀j:Fin k,g j∣n-j)->
  4*(S.filter fun n=>∃u,windowAllocation B k n g u∧(∀j,u j≤U)∧∃i r s,u i=r*s∧T<r∧T<s).card<S.card:=by
 filter_upwards [split_outer_budget,iH,
  hL 1 1 1 (by norm_num) (by norm_num),fd 12] with k outer hz sieve hk
 intro Q b B w qp bp hw lw lam lp;have kp:0<k:=by omega
 have y:0< iW k Q:=by unfold iW;positivity
 let n:=600*k^100;have K:0<n:=zH (by decide) (zF kp)
 have l:Tendsto (fun t:W=>t^n) bg bg:=nj K.ne'
 filter_upwards [l.eventually (outer Q B (iW k Q) lam qp bp y lp),
  hz,l.eventually sieve,l.eventually (iC k Q b B w qp bp hk hw lw lam lp),
  l.eventually_ge_atTop (4*k^100),l.eventually_ge_atTop k,fd (8*B+2)] with t est freq level quarter ord kx tb
 intro X z Z T U f S g wz order pr cop den sample pg wind rough spec;let G:=Z^(400*k^2+2);let H:=G^4;have tp:2≤t:=by omega
 have kZ:=by have c:=wz.trans_le (zY z);exact Dj (by omega:k≤w) (by exact_mod_cast c.le)
 have M:1<Z:=by omega
 have D:2*X≤Z^(3^k+1):=by
  have xp:0<(X:O):=by positivity
  have v:=pow_le_pow_left₀ (Real.rpow_nonneg xp.le _) (zY z) (3^k);have eq:z^(3^k:W)=(X:O):=by dsimp only[z];rw[<-Ay,<-Am xp.le];simp
  rw[eq] at v;rw[CZ,Ar];exact zV (by exact_mod_cast v) M
 have m (e:W) (he:e≤n):t^e≤X:=Aq (by omega) he
 have J:4≤n:=by omega
 have E:=(As freq 4).trans (m 4 J);have q:=by
  calc 2*G^4*B=G^4*(2*B):=by ring
    _≤t*t:=zV freq (by omega)
    _=t^2:=(pow_two _).symm
    _≤_:=m 2 (by omega)
 have A:8*B≤T+1:=by
  have pow:=by simpa only[pow_one] using Aq (n:=t) (by omega) (by decide:1≤600)
  omega
 have primes p (mem:p∈f):ze p∧p<Z∧zm Q p:=
  ⟨(pr p mem).1,(zQ.mpr (pr p mem).2.2.1),(pr p mem).2.2.2⟩
 let _:Co Q:=⟨qp.ne'⟩;let F:=fun (i:Fin k) h g a j=>iY i Q b B X Z T U g h a j
 have x:=est f (Ck k f) S.card F (fun p o=>(pr p o).1) order den sample (by
  intro i h hH d hd a _ j _;have gs:=gm true (400*(k:O)^2) G f (fun p o=>(pr p o).1) d hd
  have sm p (o:p∈pf0 d):=(primes p (gs.2 p o)).2;have L:=by apply Gb;intro p pp pq pd;have o:=zK.mpr ⟨pp,pd,gs.1.ne'⟩;exact(pp.coprime_iff_not_dvd.mp (sm p o).2.symm) pq
  exact split_populated_box k t Q b B d h a H i j (by omega) tp (by omega) qp bp gs.1 L
   (mem_Icc.mp hH).1 (mem_Icc.mp hH).2 E ord kZ D kx (fun p o=>(sm p o).1))
 apply quarter T U G f S g (zF (by omega)) wz level.1 level.2.1 q A order pr cop den sample pg wind rough spec
 change 16*(∑i,iZ i Q b B X Z T U H G f)≤(X:O)*S.card;simp_rw[split_mode_partition _ Q b B X Z T U H G f bp A primes];apply Dj _ x.le;gcongr;first | positivity | norm_num
open Finset Erdos387 S9 Filter Real
lemma split_quarter_refined:
   ∀ᶠ k:W in atTop,∀B γ Q w b:W,0<B->0<Q->2*k<w->
     1000*(k:O)≤log w->(∀p:W,p.Prime->w<p->Q.Coprime p)->
     refinedDensity k γ Q w b->∀g:F9 k,(∏j,g j)=k.factorial->
     (∀n>k,n≡γ [MOD xz k]->∀j:Fin k,g j∣n-j)->∀ᶠ t:W in atTop,
     let X:=t^(600*k^100)
     let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊
     let T:=t^600
     let U:=t^(202*k^100)
     let P:=(Ico (w+1) Z).filter ze
     let S:=(io X Q b k (P.sort (·≥·))).filter (fun n=>Squarefree (n.choose k))
     4*(S.filter fun n=>∃u,windowAllocation B k n g u∧(∀j,u j≤U)∧∃i r s,u i=r*s∧T<r∧T<s).card<S.card:=by
 filter_upwards [split_quarter_on_sample,eventually_ge_atTop 1] with k quarter kp
 intro B γ Q w b bp qp hw lw qc low g pg prog
 have a:Tendsto (fun t:W=>t^(600*k^100)) atTop atTop:=tendsto_pow_atTop (by positivity)
 have d:0<((3:O)^k)⁻¹:=by positivity
 have e:=((tendsto_rpow_atTop d).comp tendsto_natCast_atTop_atTop).comp a
 have lp:0<aZ k:=zX _
 filter_upwards [quarter Q b B w qp bp hw lw (aZ k) lp,a.eventually low,e.eventually_gt_atTop (w:O),
   a.eventually_ge_atTop k] with t bound density wz kx
 intro X Z T U P S
 let f:=P.sort (·≥·)
 have mem p:p∈f↔p∈P:=Fv _
 have pr p (hp:p∈f):p.Prime∧w<p∧(p:O)<(X:O)^((3:O)^k)⁻¹∧Q.Coprime p:=by
   obtain ⟨inside,pp⟩:=mem_filter.mp ((mem p).mp hp)
   obtain ⟨l,u⟩:=mem_Ico.mp inside
   exact ⟨pp,l,zQ.mp u,qc p pp l⟩
 have o:=P.sort_nodup (·≥·)
 have eq:Ck k f=∏p∈P,(1-(k:O)/p):=by rw[dM _ _ o];congr 1;ext p;exact Ba.trans (mem p)
 have low':=density.2
 change aZ k/(log X)^k≤∏p∈P,(1-(k:O)/p)∧_ at low'
 rw[<-eq] at low'
 have spec n (hn:n∈S):=mem_filter.mp hn
 apply bound f S g wz (kd (pairwise_sort P (·≥·)) o) pr _ low'.1 low'.2 pg _ _ _
 · intro p pp zp
   apply qc p pp
   have h:=(show (w:O)<(X:O)^((3:O)^k)⁻¹ from wz).trans_le (zY _)
   exact(Nat.cast_lt.mp (show (w:O)<(Z:O) from h)).trans_le zp
 · intro n hn;exact(mem_filter.mp (mem_filter.mp (spec n hn).1).1).1
 · intro n hn;exact(mem_filter.mp (spec n hn).1).2
 · intro n hn
   have c:=mem_filter.mp (density.1 hn)
   have m:=kx.trans_lt (mem_Ioc.mp c.1).1
   exact ⟨m.le,(mem_filter.mp (mem_filter.mp (spec n hn).1).1).2,(spec n hn).2,
     fun p pp small dv=>(zQ.mp small).not_ge (c.2.2 p pp dv),prog n m c.2.1⟩
def mediumSeparatedCounts (B k t:ℕ)(g:F9 k)(S:Iz ℕ):Prop:=
 let T:=t^600;let U:=t^(202*k^100);let L:=t^(303*k^100);let W:=t^(300*k^99);let V:=t^(600*k^96)
 16*(S.filter fun n=>∃u,windowAllocation B k n g u∧(∀i,u i≤L)∧∃i,U<u i).card<S.card∧
 4*(S.filter fun n=>∃u,windowAllocation B k n g u∧(∀i,u i≤U)∧
  ∃f q:F9 k,(∀i,u i=f i*q i∧f i≤T^3∧(q i=1∨ze (q i)∧T<q i))∧
  ∃i j,i≠j∧W<q j∧q j<q i∧q i≤U∧(∀l,q l≤q i)∧(∀l,l≠i->q l≤q j)∧
  (∀l,l≠i->V*q l≤q i)).card<S.card
lemma h2_of_medium_separated
   (d:∀ B:W,3≤B->∀ᶠ k:W in atTop,∀ γ Q w b:W,
     0<Q->2*k<w->1000*(k:O)≤log w->(∀p:W,p.Prime->w<p->Q.Coprime p)->
     refinedDensity k γ Q w b->∀g:F9 k,(∀i,B≤g i)->(∏i,g i)=k.factorial->
     (∀n>k,n≡γ [MOD xz k]->(∀i:Fin k,g i∣n-i)∧∀p:W,p.Prime->p≤k->¬p∣n.choose k)->
     ∀ᶠ N:W in atTop,let t:W:=2^N;let X:W:=t^(600*k^100)
     let P:=(Ico (w+1) ⌈(X:O)^((3:O)^k)⁻¹⌉₊).filter ze
     mediumSeparatedCounts B k t g ((io X Q b k (P.sort (·≥·))).filter fun n=>CD (n.choose k))):
   OMA.R_Erdos387_erdos_387_R1.H2:=by
 intro B bp
 obtain ⟨K,near⟩:=yC
 obtain ⟨J,hJ⟩:=eventually_atTop.mp (split_quarter_refined.and (d B bp))
 refine ⟨max 20 (max K J),?_⟩
 intro k hk γ g M gb pg prog
 have x:20≤k:=by omega
 have pr n (hn:k<n) (h:n≡γ [MOD xz k]):=prog n hn h
 obtain ⟨Q,w,b,qp,hw,_,_,lw,cp,low⟩:=xI k γ (by omega) (fun n hn cn=>(pr n hn cn).2)
 have s:=(hJ k (by omega)).1 B γ Q w b (by omega) qp hw lw cp low g pg (fun n hn cn=>(pr n hn cn).1)
 have z:=(hJ k (by omega)).2 γ Q w b qp hw lw cp low g gb pg pr
 have F:=near k (by omega) γ Q w b qp hw lw cp low
 have l:=yE B k γ x bp g gb pg pr Q w b qp hw lw cp low
 have o:Tendsto (fun N:W=>2^N) atTop atTop:=GE (by decide)
 obtain ⟨N,large,close,splitOK,both,ht⟩:=
   ((o.eventually l).and (F.and ((o.eventually s).and (z.and (o.eventually_ge_atTop (max (2*B) k)))))).exists
 let t:W:=2^N
 let X:=t^(600*k^100)
 let P:=(Ico (w+1) ⌈(X:O)^((3:O)^k)⁻¹⌉₊).filter ze
 let S:=(io X Q b k (P.sort (·≥·))).filter fun n=>CD (n.choose k)
 have ms:mediumSeparatedCounts B k t g S:=by simpa only [S,P,X,t] using both
 let pick {A:N9} {u v:W} (_:u*A.card<v):=A
 let a:=pick large.2
 let e:=pick ms.1
 let m:=S.filter fun n=>∃u,windowAllocation B k n g u∧(∀i,u i≤t^(202*k^100))∧∃i r s,u i=r*s∧t^600<r∧t^600<s
 have D:4*m.card<S.card:=by simpa only [m,S,P,X,t] using splitOK
 let c:=pick close.2
 let p:=pick ms.2
 have G:16*a.card<S.card:=large.2
 have L:16*e.card<S.card:=ms.1
 have H:8*c.card<S.card:=close.2
 refine ⟨t,ht,S,![a∪e,m,c,p],?_,?_⟩
 · intro j;fin_cases j
   · change 4*(a∪e).card<S.card;have h:=FQ (s:=a) (t:=e);omega
   · exact D
   · change 4*c.card<S.card;omega
   · exact ms.2
 · intro n hn
   obtain ⟨win,cn,_⟩:=Finset.mem_filter.mp (large.1 hn)
   obtain ⟨lo,hi⟩:=Finset.mem_Ioc.mp win
   have E:k≤t:=(Dp (2*B) k).trans ht
   have tp:1≤t:=by omega
   have tx:t≤X:=by simpa [X] using Aq (n:=t) tp (show 1≤600*k^100 from zH (by decide) (pow_pos (by omega) _))
   have y:k<n:=DW (E.trans tx) lo
   refine ⟨y,Dj lo.le (Nat.le_mul_of_pos_left _ (by decide:0<2)),hi,cn,?_⟩
   intro u ud low top
   have w:windowAllocation B k n g u:=⟨ud,low,top⟩
   refine ⟨?_,fun small split=>Finset.mem_filter.mpr ⟨hn,u,w,small,split⟩,?_⟩
   · intro l
     by_cases all:∀j,u j≤t^(303*k^100)
     · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn,u,w,all,l⟩))
     · push Not at all
       exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn,u,ud,low,top,all⟩))
   · intro small f q h i j ij qj lt ub mx nx
     exact ⟨fun near=>az hn y.le (zzEq _ _ tp) ud (pr n y cn).1 h i j qj lt ub near,
       fun sep=>Finset.mem_filter.mpr ⟨hn,u,w,small,f,q,h,i,j,ij,qj,lt,ub,mx,nx,sep⟩⟩
end Erdos387H2
namespace Erdos387.Kloosterman
open Finset Real
lemma jc (z R X N J P lo:W)[Co P](k:N<P)(zn:z≤N)
  (h:W->Prop)(e:∀u,h u->X/u≤N)(g:∀u,h u->u≤J)
  (K:W->Ii->Ic)(E:O)
  (j:∀U:Iz W,U⊆Icc 1 J->(∀u∈U,h u)->
   ∀(a:W->Ic) (b:Ii->Ic),(∀u∈U,‖a u‖≤1)->(∀x∈Ioc (0:Ii) (0+N),‖b x‖≤1)->
   ‖∑x∈Ioc (0:Ii) (0+N),b x*∑u∈U,a u*K u x‖^2≤E):
  let d:=(range z).filter ze;let r:=fun I:Iz W=>∏p∈I,p
  let f:=fun p=>(d.filter (p<·)).powerset.filter fun I=>r I≤R∧R<p*r I∧h (p*r I)
  ‖∑p∈d,∑I∈f p,((-1:Ic)^I.card)*∑m∈(Icc 1 (X/(p*r I))).filter (fun m=>lo<p*r I*m),
    (bv m p:Ic)*K (p*r I) (m:Ii)‖≤(1+log P)*((1+log P)*sqrt E):=by
 intro d r f;let C:=d.sigma f;let U:=C.image (fun c=>c.1*r c.2)
 obtain ⟨last,sign,spec,rearrange⟩:=iP z R h;have pos u (hu:u∈U):=j18 (spec u hu).1;have good u (hu:u∈U):=(spec u hu).2.1;have i:U⊆Icc 1 J:=fun u hu=>mem_Icc.mpr ⟨pos _ hu,g _ (good _ hu)⟩
 rw[rearrange X N lo (fun u m=>K u (m:Ii)) (fun u hu=>e _ (good u hu))]
 exact iM P N U last lo X K E k
  (fun u hu=>⟨pos _ hu,(spec _ hu).2.2.1,((spec _ hu).2.2.2.1.le.trans zn)⟩)
  (j U i good) sign (fun u hu=>(spec _ hu).2.2.2.2)
lemma medium_crossing_sum {k:W}(i:Fin k)(v:F9 k)(a M h J N P z R X lo:W)
  [Co M][Co P](zn:z≤N)(n:N<P)(g:∀j,a≡j.val [MOD v j])
  (f:∀j,∀p:W,ze p->p∣v j->k≤p):
  let D:=∏j∈univ.erase i,v j
  ∀[Co D],zm M D->CD D->(∀p∈pf0 D,2<p)->
  let C:=(log (M*D:W)+(N:O)/(M*D:W))*(4^D.primeFactors.card*sqrt D*M);let E:=N*((J:O)*N+C*(J*(2*sqrt (D.gcd h)*(J*∑r∈dv0 D,1/sqrt r))));let b:=fun u:W=>(h:ZMod (M*D))*((a:ZMod (M*D))-i.val)*(u:ZMod (M*D))⁻¹
  let l:=fun u:W=>u≤J∧zm u (M*D)∧X/u≤N
  let c:=(range z).filter ze;let r:=fun I:Iz W=>∏p∈I,p
  let d:=fun p=>(c.filter (p<·)).powerset.filter fun I=>r I≤R∧R<p*r I∧l (p*r I)
  ‖∑p∈c,∑I∈d p,((-1:Ic)^I.card)*∑m∈(Icc 1 (X/(p*r I))).filter (fun m=>lo<p*r I*m),
    (bv m p:Ic)*cx (M*D) (b (p*r I)) (m:ZMod (M*D))‖≤(1+log P)*((1+log P)*sqrt E):=by
 intro D _ cop sq odd C E b l c r d;have lg:0≤log ((M*D:W):O):=Av _;have o:0≤C:=by dsimp only[C];positivity
 have e:=jc z R X N J P lo n zn l (fun u hu=>hu.2.2) (fun u hu=>hu.1)
  (fun u x=>cx (M*D) (b u) (x:ZMod (M*D))) E (by
   intro U box good A B wa wb;have card:(U.card:O)≤J:=by exact_mod_cast(card_le_card box).trans_eq (by simp)
   apply(eg i v a M h J U box g f 0 N A B wa wb cop sq odd
    (fun u hu=>(good u hu).2.1)).trans
   change(N:O)*(U.card*N+C*(U.card*(2*sqrt (D.gcd h)*(J*∑r∈dv0 D,1/sqrt r))))≤E;dsimp only[E];gcongr)
 simpa only[Gm] using e
end Erdos387.Kloosterman

namespace Erdos387H2
open Finset Erdos387 S9 Erdos387.Kloosterman

/-- A positive Fourier mode for one distinguished medium factor. -/
noncomputable def mediumRowTerm (q X i h a e:W):Ic:=
 if z:q=0 then 0 else
   haveI:Co q:=⟨z⟩
   let x:=((q*e:W):O)⁻¹
   (x:Ic)*(∑j∈Ioc 0 X,bP (Ioc X (3*X)) (h:Ii) (i+j) x)*
     yP ((h:Cn q)*((a:Cn q)-(i:Cn q))*(e:Cn q)⁻¹)

def fourierRows (Q b X z k:W) (c:(F9 k)->Prop):=
 (AO fun _:Fin k=>ck z (2*X)).filter fun v =>
   CD (∏j,v j)∧Q.Coprime (∏j,v j) ∧
   (∃a,a≡b [MOD Q]∧∀j:Fin k,a≡j.val [MOD v j])∧c v

lemma labelled_signed_fourier_rows (Q b B X z lo hi k g h:ℕ) (i:Fin k)
   (n:(F9 k)->Prop) (o:(F9 k)->ℕ->Prop)
   [Co Q] [Co g] (x:Q.Coprime g) (l:∀p∈g.primeFactors,p<z) :
   let W:=(labelledWindow Q b B X z lo hi Fin.val).filter fun c => n c.1∧o c.1 c.2
   let D:=fun v:F9 k => ∏j,v j
   let M:=fun v => Q*D v
   let q:=fun c:(_:F9 k)×ℕ => M c.1*c.2
   let d:=fun v => fV Q b Fin.val v
   let f:=fun v => (Icc 1 (2*X/D v)).filter fun e =>
     bh z e∧X<B*(D v*e)∧8*B≤e∧lo<e∧e≤hi∧(M v).Coprime e∧o v e
   let bg:=fun v a => if co:(M v).Coprime g then (zu co (d v) a).val else 0
   (∑c∈W,∑a∈eA (q c) (labelledResidue Q b i.val Fin.val c) k g,
     (((((q c)*g:ℕ):O)⁻¹):Ic)*hO ((q c)*g) X a h) =
     ∑a∈eA 1 0 k g,∑v∈fourierRows Q b X z k n,∑e∈f v,
       mediumRowTerm (M v*g) X i.val h (bg v a) e:=by
 intro W D M q d f bg
 have t:W=(fourierRows Q b X z k n).sigma f:=by
   ext c;simp only [W,labelledWindow,yS,mem_sigma,fourierRows,f,D,M];tauto
 rw [t,Gk,AK (s:=eA 1 0 k g)]
 apply yT rfl;intro v hv
 have mem:=mem_filter.mp hv
 have dp:0<D v:=mem.2.1.ne_zero.bot_lt
 have mp:=zH (NeZero.pos Q) dp
 let _:Co (M v):=⟨mp.ne'⟩
 have r:(M v).Coprime g:=by
   apply x.mul_left
   apply Gb;intro p pp pd pg
   obtain ⟨j,_,dv⟩:=(pp.prime.dvd_finsetProd_iff v).mp pd
   exact (dK.mp (Fintype.mem_piFinset.mp mem.1 j)).2.2 p pp
     (l _ (Nat.mem_primeFactors.mpr ⟨pp,pg,NeZero.ne g⟩)) dv
 rw [AK (s:=eA 1 0 k g)]
 apply yT rfl;intro e he
 obtain ⟨sz,rough,_,_,_,_,me,_⟩:=mem_filter.mp he
 have u:0<e:=(mem_Icc.mp sz).1
 let _:Co e:=⟨u.ne'⟩
 have eg:e.Coprime g:=by
   apply Gb;intro p pp pe pg
   exact rough p pp (l p (Nat.mem_primeFactors.mpr ⟨pp,pg,NeZero.ne g⟩)) pe
 let m:=labelledResidue Q b i.val Fin.val ⟨v,e⟩
 have ae:m=(zu me (d v) i.val).val:=jn me
 have phase:=ho (M v) e g k X h m (d v) i.val me eg r
   (ae ▸ (zu me (d v) i.val).property.1) (ae ▸ (zu me (d v) i.val).property.2)
 change (∑a∈eA (M v*e) m k g, (((((M v*e)*g:ℕ):O)⁻¹):Ic)*hO ((M v*e)*g) X a h)=_
 rw [←mul_sum]
 simp only [hO,dif_neg (NeZero.ne ((M v*e)*g))]
 rw [phase,mul_sum]
 apply yT rfl;intro a _
 have eq:M v*e*g=M v*g*e:=by ring
 have w:M v*g ≠ 0:=(zH mp (NeZero.pos g)).ne'
 simp only [mediumRowTerm,bg,jn r,dif_neg w,
   eq,Complex.ofReal_inv,Complex.ofReal_natCast]
 ac_rfl
lemma medium_signed_fourier_rows (Q b B X z lo hi k g h:ℕ) (i:Fin k)
   [Co Q] [Co g] (m:Q.Coprime g) (f:∀p∈g.primeFactors,p<z) :
   let W:=(labelledWindow Q b B X z lo hi Fin.val).filter fun c => c.1 i=1
   let D:=fun v:F9 k => ∏j,v j
   let M:=fun v => Q*D v
   let q:=fun c:(_:F9 k)×ℕ => M c.1*c.2
   let d:=fun v => fV Q b Fin.val v
   let l:=fun v => (Icc 1 (2*X/D v)).filter fun e =>
     bh z e∧X<B*(D v*e)∧8*B≤e∧lo<e∧e≤hi∧(M v).Coprime e
   let bg:=fun v a => if co:(M v).Coprime g then (zu co (d v) a).val else 0
   (∑c∈W,∑a∈eA (q c) (labelledResidue Q b i.val Fin.val c) k g,
     (((((q c)*g:ℕ):O)⁻¹):Ic)*hO ((q c)*g) X a h) =
     ∑a∈eA 1 0 k g,∑v∈iR Q b X z k i,∑e∈l v,
       mediumRowTerm (M v*g) X i.val h (bg v a) e:=by
 simpa only [and_true,iR,fourierRows] using labelled_signed_fourier_rows Q b B X z lo hi k g h i
   (fun v=>v i=1) (fun _ _=>True) m f
end Erdos387H2


namespace Erdos387H2
open Finset Filter Real Erdos387 S9 Erdos387.Kloosterman

/-- Actual separated allocations with a fixed index for the largest prime. -/
def separatedAt {k:ℕ} (B n T U W V:ℕ) (g:F9 k) (i:Fin k):Prop:=
 ∃u, windowAllocation B k n g u∧(∀l,u l≤U) ∧
   ∃f q:F9 k, (∀l,u l=f l*q l∧f l≤T^3∧(q l=1∨(q l).Prime∧T<q l)) ∧
   ∃j, i≠j∧W<q j∧q j<q i∧q i≤U∧(∀l,q l≤q i) ∧
     (∀l,l≠i->q l≤q j)∧(∀l,l≠i->V*q l≤q i)

def separatedShape {k:ℕ} (T W V:ℕ) (i:Fin k) (v:F9 k) (e:ℕ):Prop:=
 ∃ f q:F9 k, v i=f i∧(∀l,f l≤T^3) ∧
     (∀l,l≠i->v l=f l*q l∧(q l=1∨(q l).Prime∧T<q l)) ∧
     ∃j, i≠j∧W<q j∧q j<e∧(∀l,l≠i->q l≤q j)∧(∀l,l≠i->V*q l≤e)

lemma separatedShape_mono {k T W V:ℕ} (i:Fin k) (v:F9 k) :
   Monotone (separatedShape T W V i v):=by
 intro e E le s
 obtain ⟨f,q,fi,size,dec,j,ij,wj,je,top,gap⟩:=s
 exact ⟨f,q,fi,size,dec,j,ij,wj,je.trans_le le,top,fun l li=>(gap l li).trans le⟩

/-- One choice of all complementary prime labels works for the entire occupied interval. -/
lemma separated_row_threshold {k T W V:ℕ} (i:Fin k) (v:F9 k)
   (b:∃e,separatedShape T W V i v e) :
   ∃A,separatedShape T W V i v A∧∀e,separatedShape T W V i v e↔A≤e:=by
 refine ⟨Nat.find b,Nat.find_spec b,fun e=>⟨fun h=>Nat.find_min' b h,?_⟩⟩
 exact fun h=>separatedShape_mono i v h (Nat.find_spec b)

/-- The largest prime is relaxed to a rough integer before any Fourier sum. -/
def separatedRows {k:ℕ} (Q b B X z T U W V:ℕ) (i:Fin k):=
 (labelledWindow (l:=k) Q b B X z W U Fin.val).filter fun c =>
   bh T c.2∧separatedShape T W V i c.1 c.2

lemma separated_allocation_cover {B k n z X Q b T U W V:ℕ} {g:F9 k}
   (s:k≤n) (m:∏j,g j=k.factorial) (h:∀j:Fin k,g j∣n-j)
   (w:CD (n.choose k)) (e:bh z (n.choose k)) (t:n≡b [MOD Q])
   (v:X<n∧n≤2*X) (tw:1≤W) (r:8*B≤W+1)
   (a:∀p:ℕ,p.Prime->z≤p->Q.Coprime p) (i:Fin k)
   (o:separatedAt B n T U W V g i) :
   ∃c ∈ separatedRows Q b B X z T U W V i,
     n≡labelledResidue Q b i.val Fin.val c [MOD (Q*∏l,c.1 l)*c.2]:=by
 obtain ⟨u,alloc,_,f,q,dec,j,ij,wj,ji,iu,_,others,gap⟩:=o
 obtain ⟨qi,ti⟩:(q i).Prime∧T<q i:=(dec i).2.2.resolve_left (by omega)
 have L:=factor_window_cover s m h alloc w e t v i (f i) (q i)
   (dec i).1 ⟨wj.trans ji,iu⟩ (by omega) a
 refine ⟨⟨Function.update u i (f i),q i⟩,mem_filter.mpr ⟨L.1,?_,f,q,by simp,fun l=>(dec l).2.1,?_,
   j,ij,wj,ji,others,gap⟩,L.2⟩
 · intro p pp pt d;have eq:=(AX pp qi).mp d;omega
 · intro l li;simpa only [Function.update_of_ne li] using And.intro (dec l).1 (dec l).2.2

lemma separated_quarter_of_modes (k Q b B w:ℕ) (e:0<Q) (bp:0<B) (o:12≤k)
   (kw:2*k<w) (lw:1000*(k:O)≤log w) (y:O) (yp:0<y) :
   ∀ᶠ X:ℕ in atTop, let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
   ∀(T U W V G:ℕ) (H:L9) (S:N9) (g:F9 k),
   let M:=fun c:(_:F9 k)×ℕ => (Q*∏j,c.1 j)*c.2
   let a:=fun i => allocationLowModes (separatedRows Q b B X Z T U W V i) M
     (labelledResidue Q b i.val Fin.val) k X (G^4) G H
   0<G->(w:O)<z->z≤G->400*(k:O)^2+2≤log G/log z->2*G^4*B≤X →
   1≤W->8*B≤W+1->H.Pairwise (·>·)->(∀p∈H,p.Prime∧w<p∧(p:O)<z∧Q.Coprime p) →
   (∀p:ℕ,p.Prime->Z≤p->Q.Coprime p) →
   y/(log X)^k≤Ck k H->((X:O)/Q)*(Ck k H/8)<S.card →
   (∏j,g j)=k.factorial->S⊆Ioc X (2*X)->(∀n∈S,∀p∈H,¬n%p<k) →
   (∀n∈S,k≤n∧n≡b [MOD Q]∧CD (n.choose k)∧bh Z (n.choose k)∧∀j:Fin k,g j∣n-j) →
   16*(∑i,a i)≤(X:O)*S.card →
   4*(S.filter fun n=>∃i,separatedAt B n T U W V g i).card<S.card:=by
 filter_upwards [ig k k Q b B w k 1 (by decide) e bp o kw lw y yp,fd 1] with X est xp
 intro z Z T U W V G H S g M a gp wz zg level short tw large order pr avoid den sample fac wind rough spec budget
 let A:=fun i => S.filter fun n=>separatedAt B n T U W V g i
 have one i:(X:O)*(A i).card<X*S.card/(64*((k:O)+1))+2*a i:=by
   let F:=fun _:(_:F9 k)×ℕ => ({0}:N9)
   have l:=est Fin.val i.val W U G H S (A i) (separatedRows Q b B X Z T U W V i) F
     (il ..) (by simp [F]) gp wz zg level short order pr den sample
     ((il ..).trans wind) (fun n hn=>rough n (il _ _ hn)) (by
       intro n hn
       obtain ⟨ns,hit⟩:=mem_filter.mp hn
       obtain ⟨kn,nb,sq,r,divs⟩:=spec n ns
       obtain ⟨c,hc,cn⟩:=separated_allocation_cover kn fac divs sq r nb (mem_Ioc.mp (wind ns)) tw large avoid i hit
       exact ⟨c,hc,singleton_nonempty _,cn⟩)
   simpa only [a,M,allocationLowModes,F,Gk,sum_singleton] using l
 let E:=S.filter fun n=>∃i,separatedAt B n T U W V g i
 have sub:E⊆univ.biUnion A:=by
   intro n hn;obtain ⟨ns,i,hit⟩:=mem_filter.mp hn
   exact mem_biUnion.mpr ⟨i,zC _,mem_filter.mpr ⟨ns,hit⟩⟩
 have card:(E.card:O)≤∑i:Fin k,((A i).card:O):=mod_cast (zA sub).trans jt
 have m:(X:O)*E.card≤∑i:Fin k,((X:O)*S.card/(64*((k:O)+1))+2*a i):=by
   apply (Cs card (zP X)).trans
   rw [mul_sum];exact zc fun i _=>(one i).le
 rw [AS,An,CG,card_univ,FZ,←mul_sum] at m
 have x:0<(X:O):=mod_cast xp
 have c:=bs k H (fun p hp=>kw.trans (pr p hp).2.1)
 have h:=(jd (Dm x (by exact_mod_cast e:(0:O)<Q)) (Dm c (by norm_num:(0:O)<8))).trans sample
 have f:(k:O)*((X:O)*S.card/(64*(k+1)))≤X*S.card/64:=by
   rw [←mul_div_assoc,DU (by positivity) (by norm_num)]
   nlinarith only [CE x.le h.le]
 have d:(X:O)*(4*E.card)<(X:O)*S.card:=by nlinarith only [m,f,budget,jd x h]
 exact_mod_cast (oc d x.le)
end Erdos387H2

namespace Erdos387.Kloosterman
open Finset

private lemma reciprocal_mul_nat (q:W) [Co q] (a:Cn q) (u m:W) :
   cx q a ((u*m:W):Cn q) =
     if u.Coprime q then cx q (a*(u:Cn q)⁻¹) (m:Cn q) else 0:=by
 by_cases hu:u.Coprime q
 · have un:=(Fg u q).mpr hu
   rw [Cz hu,Be]
   by_cases mn:Cx (m:Cn q)
   · have inv:((u:Cn q)*m)⁻¹=(u:Cn q)⁻¹*(m:Cn q)⁻¹:=by
       apply FV
       calc
         _=((u:Cn q)*(u:Cn q)⁻¹)*((m:Cn q)*(m:Cn q)⁻¹):=by ring
         _=_:=by rw [FU _ un,FU _ mn,CY]
     simp only [cx,Cz (un.mul mn),Cz mn,inv,CN]
   · simp [cx,IsUnit.mul_iff,mn]
 · have un:=mt (Fg u q).mp hu
   simp [cx,Be,IsUnit.mul_iff,un,hu]

private lemma quotient_interval (q:W) [Co q] (a:Cn q) (lo X u:W)
   (up:0<u) (le:lo≤X) :
   (∑m∈(Icc 1 (X/u)).filter (fun m=>lo<u*m),cx q a (m:Cn q)) =
     eG q a (lo/u:W) (X/u-lo/u):=by
 have cut m:lo<u*m↔lo/u < m:=by rw [Ge up,CI m u]
 have le':lo/u≤X/u:=j5 le
 unfold eG
 generalize lo/u=L at cut le' ⊢
 generalize X/u=H at le' ⊢
 apply sum_bij' (fun (n:W) _=>(n:Ii)) (fun (x:Ii) _=>x.toNat)
 · intro n hn;obtain ⟨size,low⟩:=mem_filter.mp hn;have:=mem_Icc.mp size
   have:=(cut n).mp low;apply mem_Ioc.mpr;omega
 · intro x hx;have:=mem_Ioc.mp hx;apply mem_filter.mpr
   exact ⟨mem_Icc.mpr (by omega),(cut _).mpr (by omega)⟩
 · intros;simp
 · intro x hx;have:=mem_Ioc.mp hx;omega
 · intro n _;simp

/-- The rough interval is exactly its incomplete Type I sums minus its crossing sums. -/
lemma stopped_reciprocal_interval (q:W) [Co q] (a:Cn q) (X lo z R:W)
   (g:0<R) (le:lo≤X) :
   let P:=(range z).filter ze
   let r:=fun I:N9 => ∏p∈I,p
   let b:=fun u:W => a*(u:Cn q)⁻¹
   let C:=P.powerset.filter fun I => r I≤R∧(r I).Coprime q
   let c:=fun p => (P.filter (p<·)).powerset.filter fun I =>
     r I≤R∧R<p*r I∧(p*r I).Coprime q
   (∑n∈(Ioc lo X).filter (bh z),cx q a (n:Cn q)) =
     (∑I∈C,(-1:Ic)^I.card * eG q (b (r I)) (lo/r I:W) (X/r I-lo/r I)) -
     ∑p∈P,∑I∈c p,(-1:Ic)^I.card * ∑m∈(Icc 1 (X/(p*r I))).filter (fun m=>lo<p*r I*m),
       (bv m p:Ic)*cx q (b (p*r I)) (m:Cn q):=by
 intro P r b C c
 let F:=fun n:W => if lo<n then cx q a (n:Cn q) else 0
 have e:=stopped_bilinear_sum X z R g F
 have f:(∑n∈Icc 1 X,(bv n z:Ic)*F n)=∑n∈(Ioc lo X).filter (bh z),cx q a (n:Cn q):=by
   have d:(Ioc lo X).filter (bh z)=(Icc 1 X).filter fun n=>bh z n∧lo<n:=by
     ext n;simp only [yS,mem_Icc,mem_Ioc];by_cases h:bh z n <;> simp [h];omega
   rw [d,Ai];apply yT rfl;intro n _
   by_cases h:bh z n <;> by_cases l:lo<n <;> simp [F,bv,h,l]
 rw [←f,e];congr 1
 · simp only [C,Ai,Int.cast_pow,Int.cast_neg,Int.cast_one]
   apply yT rfl;intro I hI
   change (if r I≤R then _ else _)=_
   by_cases cut:r I≤R
   · by_cases cop:(r I).Coprime q
     · rw [Cz cut,Cz ⟨cut,cop⟩,←quotient_interval q _ lo X (r I)
         (prod_pos (fun p hp=>(mem_filter.mp ((mem_powerset.mp hI) hp)).2.pos)) le,Ai]
       congr 1;apply yT rfl;intro m _
       dsimp only [r] at cop ⊢
       simp only [F,reciprocal_mul_nat,Cz cop,b]
     · rw [Cz cut,CA (by tauto:¬(r I≤R∧(r I).Coprime q))]
       dsimp only [r] at cop ⊢
       simp only [F,reciprocal_mul_nat,CA cop,ite_self,sum_const_zero,mul_zero]
   · simp [cut]
 · apply yT rfl;intro p hp
   simp only [c,Ai,Int.cast_pow,Int.cast_neg,Int.cast_one]
   apply yT rfl;intro I _
   change (if r I≤R∧R<p*r I then _ else _)=_
   by_cases cut:r I≤R∧R<p*r I
   · by_cases cop:(p*r I).Coprime q
     · rw [Cz cut,Cz ⟨cut.1,cut.2,cop⟩]
       congr 1;apply yT rfl;intro m _
       dsimp only [r] at cop ⊢
       by_cases lm:lo<p*(∏p∈I,p)*m <;> simp only [F,lm,if_true,if_false,b,reciprocal_mul_nat,Cz cop,mul_zero]
     · rw [Cz cut,CA (by tauto:¬(r I≤R∧R<p*r I∧(p*r I).Coprime q))]
       dsimp only [r] at cop ⊢
       simp only [F,reciprocal_mul_nat,CA cop,ite_self,mul_zero,sum_const_zero]
   · have no:¬(r I≤R∧R<p*r I∧(p*r I).Coprime q):=fun h=>cut ⟨h.1,h.2.1⟩
     rw [CA cut,CA no]
end Erdos387.Kloosterman

namespace Erdos387.Kloosterman
open Finset Real

/-- A bound for the complete rough prefix in one medium complementary row. -/
lemma medium_rough_interval {k:W} (i:Fin k) (v:F9 k)
   (a M h J N P z R X lo:W) [Co M] [Co P]
   (zn:z≤N) (s:N<P) (q:0<R) (m:lo≤X)
   (l:z*R≤J) (g:X/R≤N)
   (f:∀j,a≡j.val [MOD v j]) (o:∀j,∀p:W,p.Prime->p∣v j->k≤p) :
   let D:=∏j∈univ.erase i,v j
   ∀[Co D], M.Coprime D->CD D->(∀p∈D.primeFactors,2<p) →
   let b:=(h:Cn (M*D))*((a:Cn (M*D))-i.val)
   let C:=(log (M*D:W)+(N:O)/(M*D:W))*(4^D.primeFactors.card*sqrt D*M)
   let E:=N*((J:O)*N+C*(J*(2*sqrt (D.gcd h)*(J*∑r∈D.divisors,1/sqrt r))))
   ‖∑e∈(Ioc lo X).filter (bh z),cx (M*D) b (e:Cn (M*D))‖≤
     R*((log (M*D:W)+(X:O)/(M*D:W))*(4^D.primeFactors.card*sqrt D*sqrt (h.gcd D)*M)) +
     (1+log P)*((1+log P)*sqrt E):=by
 intro D _ cop sq odd b C E
 let c:=(range z).filter ze
 let r:=fun I:N9 => ∏p∈I,p
 let L:=fun I:N9 => ((lo/r I:W):Ii)
 let n:=fun I:N9 => X/r I-lo/r I
 have first:=medium_stopped_typeI i v a M h R X f o cop sq odd c
   (fun _ hp=>(mem_filter.mp hp).2) L n (fun I=>(-1:Ic)^I.card)
   (by simp) (fun I _=>(Ev ..).trans (j6 ..))
 have d:=medium_crossing_sum i v a M h J N P z R X lo zn s f o cop sq odd
 have boxes p (hp:p∈c) :
     ((c.filter (p<·)).powerset.filter fun I => r I≤R∧R<p*r I∧(p*r I).Coprime (M*D)) =
     ((c.filter (p<·)).powerset.filter fun I => r I≤R∧R<p*r I ∧
       p*r I≤J∧(p*r I).Coprime (M*D)∧X/(p*r I)≤N):=by
   ext I;simp only [yS];constructor
   · rintro ⟨mem,small,large,unit⟩
     have t:=(mem_range.mp (mem_filter.mp hp).1).le
     exact ⟨mem,small,large,(zV t small).trans l,unit,
       (Nat.div_le_div_left large.le q).trans g⟩
   · rintro ⟨mem,small,large,_,unit,_⟩;exact ⟨mem,small,large,unit⟩
 rw [stopped_reciprocal_interval _ b X lo z R q m]
 apply (EC ..).trans (CP first ?_)
 apply Dj (je ?_) d
 congr 1
 apply yT rfl;intro p hp
 apply yT (boxes p hp);intros;rfl
end Erdos387.Kloosterman

namespace Erdos387H2
open Finset Erdos387 S9 Erdos387.Kloosterman

/-- All sieve weights and frequencies of a filtered labelled window in complementary rows. -/
lemma labelled_low_modes_rows (Q b B X z lo hi k H G:ℕ) (i:Fin k)
   (l:(F9 k)->Prop) (f:(F9 k)->ℕ->Prop)
   [Co Q] (m:L9) (n:∀p∈m,p.Prime∧p<z∧Q.Coprime p) :
   let W:=(labelledWindow Q b B X z lo hi Fin.val).filter fun c => l c.1∧f c.1 c.2
   let D:=fun v:F9 k => ∏j,v j
   let M:=fun v => Q*D v
   let q:=fun c:(_:F9 k)×ℕ => M c.1*c.2
   let d:=fun v => (Icc 1 (2*X/D v)).filter fun e =>
     bh z e∧X<B*(D v*e)∧8*B≤e∧lo<e∧e≤hi∧(M v).Coprime e∧f v e
   let bg:=fun v g a => if co:(M v).Coprime g then (zu co (fV Q b Fin.val v) a).val else 0
   let β:=400*(k:O)^2
   allocationLowModes W q (labelledResidue Q b i.val Fin.val) k X H G m =
     ∑h∈Icc 1 H,‖∑g∈al true β G m,(en true β G m g:Ic)*
       ∑a∈eA 1 0 k g,∑v∈fourierRows Q b X z k l,∑e∈d v,
         mediumRowTerm (M v*g) X i.val h (bg v g a) e‖:=by
 intro W D M q d bg β
 unfold allocationLowModes
 apply yT rfl;intro h _;congr 1;apply yT rfl;intro g hg
 have gs:=S9.gm true β G m (fun p h=>(n p h).1) g hg
 let _:Co g:=⟨gs.1.ne'⟩
 have mg:Q.Coprime g:=by
   apply Gb;intro p pp pq pg
   have ps':=gs.2 p (Nat.mem_primeFactors.mpr ⟨pp,pg,gs.1.ne'⟩)
   exact (pp.coprime_iff_not_dvd.mp (n p ps').2.2.symm) pq
 have eq:=labelled_signed_fourier_rows Q b B X z lo hi k g h i l f mg
   (fun p hp=>(n p (gs.2 p hp)).2.1)
 apply Eq.trans _ (Ct (fun x:Ic=>(en true β G m g:Ic)*x) eq)
 simp only [W,q,M,D,β,mul_sum,Dq,Complex.ofReal_mul,Complex.ofReal_inv,CN]
end Erdos387H2

namespace Erdos387H2
open Finset Erdos387 Erdos387.Kloosterman

/-- Partial summation turns the actual Fourier weight into one unweighted rough prefix. -/
lemma weighted_rough_row (q X B i h a z lo hi:W) [Co q]
   (xp:0<X) (m:i≤X) (k:lo<hi) (c:X≤B*(q*(lo+1))) :
   ∃y, lo≤y∧y≤hi ∧
     ‖∑e∈(Ioc lo hi).filter (fun e=>bh z e∧e.Coprime q),mediumRowTerm q X i h a e‖≤
     ‖∑e∈(Ioc lo y).filter (bh z),cx q ((h:Cn q)*((a:Cn q)-i)) (e:Cn q)‖ *
       ((X:O)*(2*(B:O)+12*zU*(h:O)*(B:O)^2)):=by
 let C:=(Ioc lo hi).filter (bh z)
 let n:=fun e:W => e-(lo+1)
 let F:=fun e:W => cx q ((h:Cn q)*((a:Cn q)-i)) (e:Cn q)
 let u:=fun j:W => ((q:O)*((lo:O)+1+j))⁻¹
 have l:0<(q:O):=by exact_mod_cast NeZero.pos q
 have d:Antitone u:=by
   intro x y xy;dsimp [u];apply inv_anti₀ (by positivity);gcongr
 have nonneg j:0≤u j:=by dsimp [u];positivity
 obtain ⟨j,hj,est⟩:=fl C n F (Ioc X (3*X)) (Ioc 0 X) h i (hi-(lo+1)) u d nonneg
 have f:C.filter (fun e=>n e<hi-(lo+1)+1)=C:=by
   apply filter_eq_self.mpr;intro e he
   have:=mem_Ioc.mp (mem_filter.mp he).1;dsimp [n];omega
 have g:C.filter (fun e=>n e<j)=(Ioc lo (lo+j)).filter (bh z):=by
   ext e;simp only [C,yS,mem_Ioc,n];by_cases r:bh z e <;> simp [r];omega
 rw [f,g] at est
 refine ⟨lo+j,by omega,by omega,Dj (je ?_) (est.trans (Cs ?_ (zzCH _)))⟩
 · congr 1
   rw [show (Ioc lo hi).filter (fun e=>bh z e∧e.Coprime q)=C.filter (fun e=>e.Coprime q) by
     ext;simp [C,ny],Ai]
   apply yT rfl;intro e he
   obtain ⟨win,_⟩:=mem_filter.mp he
   have eq:lo+1+n e=e:=by dsimp [n];have:=mem_Ioc.mp win;omega
   have ur:u (n e)=(((q*e:W):O))⁻¹:=by
     dsimp only [u];rw [Be];congr 2;exact_mod_cast eq
   rw [ur]
   by_cases co:e.Coprime q
   · have b:=(Fg e q).mpr co
     simp only [Cz co,mediumRowTerm,dif_neg (NeZero.ne q),F,cx,Cz b]
   · have b:=mt (Fg e q).mp co
     simp only [CA co,F,cx,CA b,mul_zero]
 · simpa only [u,BB,DP,Gm] using fu X q lo B i h xp (NeZero.pos q) m c
end Erdos387H2

namespace Erdos387H2
open Finset Erdos387 Erdos387.Kloosterman

/-- The window in an actual medium row is an interval with the reciprocal phase's unit condition. -/
lemma medium_columns (B D M g X z lo hi:W) (bp:0<B) (dp:0<D) [Co g]
   (a:∀p∈g.primeFactors,p<z) :
   let A:=max lo (max (8*B-1) (X/(B*D)))
   let E:=min (2*X/D) hi
   ((Icc 1 (2*X/D)).filter fun e=>bh z e∧X<B*(D*e)∧8*B≤e∧lo<e∧e≤hi∧M.Coprime e) =
     (Ioc A E).filter fun e=>bh z e∧e.Coprime (M*g):=by
 intro A E
 ext e
 have b:X<B*(D*e)↔X/(B*D)<e:=by rw [Ge (zH bp dp),CI e (B*D),CN]
 simp only [yS,mem_Icc,mem_Ioc,A,E,max_lt_iff,le_min_iff,b]
 constructor
 · rintro ⟨⟨ep,ed⟩,rough,x,large,l,h,co⟩
   have eg:e.Coprime g:=by
     apply Gb;intro p pp pe pg
     exact rough p pp (a _ (Nat.mem_primeFactors.mpr ⟨pp,pg,NeZero.ne g⟩)) pe
   exact ⟨⟨⟨l,by omega,x⟩,ed,h⟩,rough,co.symm.mul_right eg⟩
 · rintro ⟨⟨⟨l,large,x⟩,ed,h⟩,rough,co⟩
   exact ⟨⟨by omega,ed⟩,rough,x,by omega,l,h,(Nat.Coprime.coprime_dvd_right (DN M g) co).symm⟩
end Erdos387H2

namespace Erdos387.InverseRational
open Finset Real Erdos387.Kloosterman

/-- Fixed prime labels and scale conditions shared by the separated row estimates. -/
structure SeparatedRowSpec (t k Q M g q:ℕ) (f:F9 k) (ps:L9)
   (i j:Fin k) (a h:ℕ):Prop where
 rank:3≤k
 base:4≤t
 powRank:2^k≤t
 smallMod:M≤t
 sieve:g≤t
 smallFactors:∀j,f j≤(t^600)^3
 prime:q.Prime
 primes:∀p∈ps,p.Prime
 nodup:ps.Nodup
 distinct:q∉ps
 count:ps.length≤k
 terminal:t^600≤q∧t^(600*k^96)*q≤Q
 sizes:∀p∈ps,t^600≤p∧t^(600*k^96)*p≤Q
 indices:i≠j
 label:a≡j.val [MOD q]
 primeLarge:k≤q
 frequencyPos:0<h
 frequencySmall:h<q

variable {t k Q M g q:ℕ} {f:F9 k} {ps:L9}
 {i j:Fin k} {a h:ℕ} (cfg:SeparatedRowSpec t k Q M g q f ps i j a h)
include cfg

/-- The separated estimate summed over the actual crossing prime subsets. -/
lemma separated_crossing_sum (J:W) (jp:0<J) (y:J≤t^1200) (N P z R X lo:W) [Co P]
   (o:N≤Q/J) (zn:z≤N) (E:N<P) (n:W->Prop) :
   let s:=M*g*∏l,f l
   let d:=fG q ps
   ∀ [Co s] [Co d], s.Coprime d →
   let b:=fun u:W => (h:Cn (s*d))*((a:Cn (s*d))-i.val)*(u:Cn (s*d))⁻¹
   let K:=24*((Q/J:W):O)*(t:O)^(-(1/(2:O)^k))
   let v:=fun u:W => u≤J∧u<q∧u.Coprime (s*d)∧X/u≤N∧n u
   let c:=(range z).filter ze
   let r:=fun I:N9 => ∏p∈I,p
   let e:=fun p => (c.filter (p<·)).powerset.filter fun I =>
     r I≤R∧R<p*r I∧v (p*r I)
   ‖∑p∈c,∑I∈e p,((-1:Ic)^I.card)*∑m∈(Icc 1 (X/(p*r I))).filter (fun m=>lo<p*r I*m),
     (bv m p:Ic)*cx (s*d) (b (p*r I)) (m:Cn (s*d))‖≤
     (1+log P)*((1+log P)*sqrt (N*((J:O)*N+(J:O)^2*K))):=by
 obtain ⟨kt,ht,hk,hm,hg,hf,qp,pr,nd,apart,cnt,terminal,sizes,ij,lab,kp,hp,hq⟩:=cfg
 intro s d _ _ cop b K v c r e
 have w:=separated_stopped_estimates t k Q M g J q f kt ht hk hm hg jp y hf qp ps pr nd apart cnt
   terminal sizes i j ij a h lab kp hp hq 0 N o cop
 have B:=jc z R X N J P lo E zn v (fun u hu=>hu.2.2.2.1) (fun u hu=>hu.1)
   (fun u x => cx (s*d) (b u) (x:Cn (s*d))) (N*((J:O)*N+(J:O)^2*K)) (by
     intro U box good A D wa wd
     have card:(U.card:O)≤J:=by exact_mod_cast (zA box).trans_eq (by simp)
     apply (w.2 U A D (fun u hu=>⟨(good u hu).2.1,(good u hu).2.2.1⟩) wa wd).trans
     change (N:O)*(U.card*N+U.card^2*K)≤ _
     have F:0≤K:=by dsimp [K];positivity
     gcongr)
 simpa only [Gm] using B

/-- The separated Type I terms have only a harmonic loss when summed over their true lengths. -/
lemma separated_typeI_sum (R:W) (w:R≤t^1200) (P:N9) (prime:∀p∈P,p.Prime) (X lo:W) (xq:X≤Q) :
   let s:=M*g*∏l,f l
   let d:=fG q ps
   ∀[Co s] [Co d], s.Coprime d →
   let b:=fun u:W => (h:Cn (s*d))*((a:Cn (s*d))-i.val)*(u:Cn (s*d))⁻¹
   let r:=fun I:N9 => ∏p∈I,p
   let S:=P.powerset.filter fun I => r I≤R∧(r I).Coprime (s*d)
   ‖∑I∈S,(-1:Ic)^I.card * eG (s*d) (b (r I)) (lo/r I:W) (X/r I-lo/r I)‖≤
     (24*(Q:O)*(t:O)^(-(1/(2:O)^k)))*(1+log R):=by
 obtain ⟨kt,ht,hk,hm,hg,hf,qp,pr,nd,apart,cnt,terminal,sizes,ij,lab,kp,hp,hq⟩:=cfg
 intro s d _ _ cop b r S
 let ρ:=(t:O)^(-(1/(2:O)^k))
 let K:=24*(Q:O)*ρ
 have members {I} (m:I∈S):=mem_filter.mp m
 have primes {I} (m:I∈S) p (pm:p∈I):=prime p (mem_powerset.mp (members m).1 pm)
 have pos {I} (m:I∈S):0<r I:=prod_pos (fun p pm=>(primes m p pm).pos)
 have c:Set.InjOn r (S:Set (N9)):=by
   intro I hI J hJ eq
   simpa only [r,j16 (primes hI),j16 (primes hJ)] using Ct pf0 eq
 have sub:S.image r⊆Icc 1 R:=by
   intro u hu;obtain ⟨I,hI,rfl⟩:=mem_image.mp hu
   exact mem_Icc.mpr ⟨pos hI,(members hI).2.1⟩
 have one I (hI:I∈S) :
     ‖(-1:Ic)^I.card*eG (s*d) (b (r I)) (lo/r I:W) (X/r I-lo/r I)‖≤ K*(r I:O)⁻¹:=by
   have v:=(Ev (X/r I) (lo/r I)).trans (j5 xq)
   have o:=(separated_stopped_estimates t k Q M g (r I) q f kt ht hk hm hg (pos hI)
     ((members hI).2.1.trans w) hf qp ps pr nd apart cnt terminal sizes i j ij a h lab kp hp hq
     (lo/r I:W) _ v cop).1 (r I) (members hI).2.2
   simp only [CB,kN,no,norm_one,one_pow,CY]
   apply o.trans
   have e:((Q/r I:W):O)≤(Q:O)/(r I:O):=by
     apply (CS (show (0:O)<r I by exact_mod_cast pos hI)).mpr
     exact_mod_cast j7 Q (r I)
   calc
     _≤ 24*((Q:O)/(r I:O))*ρ:=by
       apply Cu (Cs e (by norm_num)) (by positivity)
     _=K*(r I:O)⁻¹:=by dsimp [K];ring
 apply (CK ..).trans (Dj (zc one) ?_)
 rw [←mul_sum,←jv (f:=fun n:W=>(n:O)⁻¹) c]
 change K*(∑u∈S.image r,(u:O)⁻¹)≤K*(1+log R)
 apply Cs _ (by dsimp [K,ρ];positivity)
 apply (Fn sub (by intros;positivity)).trans
 simpa only [FT,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log R

/-- Partition the crossing sum by the size of the stopped product before taking norms. -/
lemma separated_crossing_dyadic (R:W) (P z X lo:W) [Co P] (G:0<z*R) (o:z*R≤t^1200) (j:z*R<q)
   (xq:2*X≤Q) (y:z*(z*R)≤Q) (qp':Q<P) :
   let s:=M*g*∏l,f l
   let d:=fG q ps
   ∀[Co s] [Co d], s.Coprime d →
   let b:=fun u:W => (h:Cn (s*d))*((a:Cn (s*d))-i.val)*(u:Cn (s*d))⁻¹
   let c:=(range z).filter ze
   let r:=fun I:N9 => ∏p∈I,p
   let e:=fun p => (c.filter (p<·)).powerset.filter fun I =>
     r I≤R∧R<p*r I∧(p*r I).Coprime (s*d)
   let J:=fun m => min (2^(m+1)) (z*R)
   let N:=fun m => Q/J m
   let K:=fun m => 24*((N m:W):O)*(t:O)^(-(1/(2:O)^k))
   ‖∑p∈c,∑I∈e p,(-1:Ic)^I.card * ∑v∈(Icc 1 (X/(p*r I))).filter (fun v=>lo<p*r I*v),
     (bv v p:Ic)*cx (s*d) (b (p*r I)) (v:Cn (s*d))‖≤
     ∑m∈(range (zt 2 (z*R)+1)).filter (fun m=>R<J m),
       (1+log P)*((1+log P)*sqrt ((N m:O)*((J m:O)*N m+(J m:O)^2*K m))):=by
 intro s d _ _ cop b c r e J N K
 let A:=(range (zt 2 (z*R)+1)).filter fun m=>R<J m
 let n:=fun p I => zt 2 (p*r I)
 let F:=fun p I => (-1:Ic)^I.card * ∑v∈(Icc 1 (X/(p*r I))).filter (fun v=>lo<p*r I*v),
   (bv v p:Ic)*cx (s*d) (b (p*r I)) (v:Cn (s*d))
 have size p (hp':p∈c) I (hi:I∈e p):p*r I≤z*R:=
   zV (mem_range.mp (mem_filter.mp hp').1).le (mem_filter.mp hi).2.1
 have facts p (hp':p∈c) I (hi:I∈e p) :
     let u:=p*r I
     let m:=n p I
     u≤J m∧J m≤2*u∧X/u≤N m:=by
   intro u m
   have up:0<u:=(zM R).trans_lt (mem_filter.mp hi).2.2.1
   have E:2^m≤u:=j15 2 up.ne'
   have w:u<2^(m+1):=j11 (by decide) _
   have jp:0<J m:=lt_min (by positivity) G
   have j2:J m≤2*u:=(nk ..).trans (by rw [CZ,CI];exact zv _ E)
   refine ⟨le_min w.le (size p hp' I hi),j2,(Bi jp).mpr ?_⟩
   calc (X/u)*(J m)≤(X/u)*(2*u):=zv _ j2
        _=2*((X/u)*u):=by ring
        _≤Q:=(zv 2 (j7 X u)).trans xq
 have part p (hp':p∈c) :
     (∑I∈e p,F p I)=∑m∈A,∑I∈(e p).filter (fun I=>n p I=m),F p I:=by
   symm;apply od
   intro I hi
   exact mem_filter.mpr ⟨mem_range.mpr (ES (j10 (size p hp' I hi))),
     (mem_filter.mp hi).2.2.1.trans_le (facts p hp' I hi).1⟩
 change ‖∑p∈c,∑I∈e p,F p I‖≤ _
 rw [yT rfl part,AK]
 apply (CK ..).trans
 apply zc;intro m hm'
 have jp:0<J m:=lt_min (by positivity) G
 have x:J m≤z*R:=min_le_right ..
 have zn:z≤N m:=(Bi jp).mpr ((zv _ x).trans y)
 have D:=separated_crossing_sum cfg (J m) jp (x.trans o) (N m) P z R X lo
   CX zn ((j6 ..).trans_lt qp') (fun u=>zt 2 u=m) cop
 apply Dj (je ?_) D;congr 1;apply yT rfl;intro p hp'
 apply yT _ (fun _ _=>rfl);ext I
 simp only [yS,e,n]
 constructor
 · rintro ⟨⟨mem,sz,cr,unit⟩,eq⟩
   have mem':I∈e p:=mem_filter.mpr ⟨mem,sz,cr,unit⟩
   have B:=facts p hp' I mem'
   change p*r I≤J (zt 2 (p*r I))∧_∧X/(p*r I)≤N (zt 2 (p*r I)) at B
   rw [eq] at B
   exact ⟨mem,sz,cr,B.1,(size p hp' I mem').trans_lt j,unit,B.2.2,eq⟩
 · rintro ⟨mem,sz,cr,_,_,unit,_,eq⟩;exact ⟨⟨mem,sz,cr,unit⟩,eq⟩

omit cfg in
private lemma separated_box_sqrt (R J Q:W) (d:0<R) (g:R≤J) (ρ:O) (nonneg:0≤ρ) :
   let N:=((Q/J:W):O)
   sqrt (N*((J:O)*N+(J:O)^2*(24*N*ρ)))≤ Q*sqrt (1/R+24*ρ):=by
 intro N
 have nj:N*J≤Q:=by dsimp only [N];exact_mod_cast j7 Q J
 have f:0≤N:=zP _
 have c:(N*J)^2≤(Q:O)^2:=by gcongr
 have e:(0:O)<R:=by exact_mod_cast d
 have a:N*(J*N)≤(Q:O)^2/R:=by
   apply (CS e).mpr
   calc
     _≤ N*(J*N)*J:=by gcongr
     _=(N*J)^2:=by ring
     _≤ _:=c
 have b:=Cu c (CE (by norm_num:(0:O)≤24) nonneg)
 rw [←Real.sqrt_sq (zP Q),←Real.sqrt_mul (Du _)]
 apply Real.sqrt_le_sqrt
 calc _=N*(J*N)+(N*J)^2*(24*ρ):=by ring
      _≤ (Q:O)^2/R+(Q:O)^2*(24*ρ):=CP a b
      _=_:=by ring

/-- A complete separated rough prefix, including the sum over all stopped product ranges. -/
lemma separated_rough_interval (R:W) (P z X lo:W) [Co P] (r:0<z) (o:0<R) (c:z*R≤t^1200) (j:z*R<q)
   (lx:lo≤X) (xq:2*X≤Q) (n:z*(z*R)≤Q) (qp':Q<P) :
   let s:=M*g*∏l,f l
   let d:=fG q ps
   ∀[Co s] [Co d], s.Coprime d →
   let b:=(h:Cn (s*d))*((a:Cn (s*d))-i.val)
   let ρ:=(t:O)^(-(1/(2:O)^k))
   ‖∑e∈(Ioc lo X).filter (bh z),cx (s*d) b (e:Cn (s*d))‖≤
     (24*(Q:O)*ρ)*(1+log R)+(zt 2 (z*R)+1:W)*
       ((1+log P)*((1+log P)*(Q*sqrt (1/R+24*ρ)))):=by
 intro s d _ _ cop b ρ
 have u:=(Gh R r).trans c
 have one:=separated_typeI_sum cfg R u ((range z).filter ze) (fun _ h=>(mem_filter.mp h).2)
   X lo (by omega) cop
 have p:=separated_crossing_dyadic cfg R P z X lo (zH r o) c j xq n qp' cop
 rw [stopped_reciprocal_interval _ b X lo z R o lx]
 apply (EC ..).trans (CP one (p.trans ?_))
 let U:=(1+log P)*((1+log P)*(Q*sqrt (1/R+24*ρ)))
 have lg:0≤1+log P:=by linarith [Av P]
 have v:0≤U:=by dsimp [U];positivity
 apply (zc (g:=fun _=>U) ?_).trans
 · rw [An,CG]
   apply Cu _ v
   exact_mod_cast (zA (il _ _)).trans_eq (card_range _)
 · intro m hA
   have bd:=separated_box_sqrt R (min (2^(m+1)) (z*R)) Q o (mem_filter.mp hA).2.le ρ (by dsimp [ρ];positivity)
   exact Cs (Cs bd lg) lg

end Erdos387.InverseRational

namespace Erdos387H2
open Finset Erdos387 Erdos387.InverseRational

/-- Decompose a populated separated row into the small conductor and its labelled prime factors. -/
lemma separated_conductor {k T W V A M:ℕ} (i:Fin k) (v:F9 k)
   (c:separatedShape T W V i v A) (d:CD (∏j,v j))
   (mc:M.Coprime (∏j,v j)) (e:1≤W) :
   ∃(f:F9 k) (j:Fin k) (q:ℕ) (a:L9),
     i≠j∧(∀l,f l≤T^3)∧q.Prime∧W<q∧q∣v j∧T<q∧V*q≤A ∧
     (∀p∈a,p.Prime∧T<p∧V*p≤A)∧a.Nodup∧q∉a∧a.length≤k ∧
     (∏l,v l)=(∏l,f l)*fG q a∧(M*(∏l,f l)).Coprime (fG q a):=by
 obtain ⟨f,r,fi,small,dec,j,ij,wj,_,_,gap⟩:=c
 let u:=Function.update r i 1
 let D:=∏l,u l
 have eq:(∏l,v l)=(∏l,f l)*D:=by
   rw [←prod_mul_distrib];apply Bf rfl;intro l _
   by_cases li:l=i
   · subst l;simp [u,fi]
   · simpa [u,Function.update_of_ne li] using (dec l li).1
 have all l:u l=1∨(u l).Prime∧T<u l∧V*u l≤A:=by
   by_cases li:l=i
   · subst l;simp [u]
   · simp only [u,Function.update_of_ne li]
     exact ((dec l li).2).imp_right fun h=>⟨h.1,h.2,gap l li⟩
 have root:=((dec j ij.symm).2).resolve_left (by omega)
 have g:r j∈D.primeFactors:=by
   apply Nat.mem_primeFactors.mpr
   have uj:u j=r j:=Function.update_of_ne ij.symm ..
   exact ⟨root.1,uj ▸ Fx u (zC j),(d.squarefree_of_dvd (eq ▸ Ei D _)).ne_zero⟩
 have m:CD D:=d.squarefree_of_dvd (eq ▸ Ei D _)
 have primes p (hp:p∈D.primeFactors):∃l,u l=p∧p.Prime∧T<p∧V*p≤A:=by
   have prime:=BN hp
   obtain ⟨l,_,div⟩:=(prime.prime.dvd_finsetProd_iff u).mp (BK hp)
   rcases all l with unit | h
   · exact False.elim (prime.not_dvd_one (unit ▸ div))
   · have same:=(AX prime h.1).mp div
     exact ⟨l,same.symm,prime,same ▸ h.2⟩
 let S:=D.primeFactors.erase (r j)
 let a:=S.toList
 have b:fG (r j) a=D:=by
   rw [fH];change S.toList.prod*r j=D
   rw [prod_toList,CI];exact (AI D.primeFactors (fun p=>p) g).trans (Fh m)
 refine ⟨f,j,r j,a,ij,small,root.1,wj,?_,root.2,gap j ij.symm,?_,S.nodup_toList,?_,?_,b ▸ eq,?_⟩
 · rw [(dec j ij.symm).1];exact Ei .. 
 · intro p hp
   exact (primes p (FI (mem_toList.mp hp))).choose_spec.2
 · intro h;exact notMem_erase _ _ (mem_toList.mp h)
 · have sub:D.primeFactors⊆univ.image u:=by
     intro p hp;obtain ⟨l,eq,_,_,_⟩:=primes p hp;exact mem_image.mpr ⟨l,zC _,eq⟩
   rw [show a.length=S.card from length_toList S]
   exact (zA (erase_subset ..)).trans ((zA sub).trans (card_image_le.trans_eq (by simp)))
 · rw [b];rw [eq] at mc d
   exact (mc.coprime_dvd_right (Ei D _)).mul_left (GC d)
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387

/-- Summing the reciprocal complementary product over all labelled rows costs one logarithm. -/
lemma complementary_row_sum {k:W} (V:Finset (F9 k)) (X A:W) (K:O)
   (h:0≤K) (F:(F9 k)->O)
   (b:∀v∈V,CD (∏j,v j)∧(∏j,v j)≤X∧(∏j,v j).primeFactors.card≤A)
   (f:∀v∈V,F v≤K/(∏j,v j:W)) :
   ∑v∈V,F v≤ (K*((2^A)^k:W))*(1+log X):=by
 let D:=fun v:F9 k => ∏j,v j
 let a:=fun d => V.filter fun v=>D v=d
 have image v (hv:v∈V):D v∈Icc 1 X:=mem_Icc.mpr ⟨(b v hv).1.ne_zero.bot_lt,(b v hv).2.1⟩
 rw [←od (g:=D) (t:=Icc 1 X) (s:=V) image F]
 have bound d (hd:d∈Icc 1 X):(∑v∈a d,F v)≤(K*((2^A)^k:W))*(d:O)⁻¹:=by
   by_cases occ:(a d).Nonempty
   · obtain ⟨u,hu⟩:=occ
     obtain ⟨mem,id⟩:=mem_filter.mp hu
     have c:CD d∧d≤X∧d.primeFactors.card≤A:=id ▸ b u mem
     have card:=eZ c.1 (a d) (fun v hv=>(mem_filter.mp hv).2)
     have C:(a d).card≤(2^A)^k:=card.trans (As (Aq (by decide) c.2.2) k)
     calc
       _≤ ∑_v∈a d,K/d:=zc fun v hv=>by
         have e:D v=d:=(mem_filter.mp hv).2
         simpa only [←e] using f v (mem_filter.mp hv).1
       _=(a d).card*(K/d):=by simp
       _≤ ((2^A)^k:W)*(K/d):=by gcongr
       _=_:=by ring
   · rw [not_nonempty_iff_eq_empty.mp occ,sum_empty];positivity
 apply (zc bound).trans
 rw [←mul_sum];apply Cs _ (by positivity)
 simpa only [FT,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log X
end Erdos387H2

namespace Erdos387H2
open Finset Filter Real Erdos387 S9 Erdos387.Kloosterman

/-- Summing frequencies, sieve residues and labels preserves a power saving of the stated size. -/
lemma labelled_outer_budget (A m p:W) (b:O) (bp:0<b) (bt:b<3) :
   ∀ᶠ k:W in atTop,∀(Q:W) (C y:O),0<Q->0<C->0<y →
   ∀ᶠ X:W in atTop,let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊;let G:=Z^(400*k^2+2);let H:=G^4
   let β:=400*(k:O)^2
   ∀(d:L9) (v S:O) (F:(Fin k)->W->W->W->Ic),
   (∀p∈d,p.Prime)->d.Pairwise (·>·)->y/(log X)^k≤v->((X:O)/Q)*(v/8)<S →
   (∀i,∀h∈Icc 1 H,∀g∈al true β G d,∀a∈eA 1 0 k g,
     ‖F i h g a‖≤ C*(log X)^p*(X:O)^2*((H:O)^A*(X:O)^(-(1/((k:O)^m*b^k))))) →
   64*(∑i,∑h∈Icc 1 H,‖∑g∈al true β G d,(en true β G d g:Ic)*∑a∈eA 1 0 k g,F i h g a‖)<X*S:=by
 filter_upwards [eventually_absorb_box_modes (A+3) m p b bp bt,fd 1] with k absorb kp
 intro Q C y qp cp yp
 have ck:0<(k:O)*C:=jd (by exact_mod_cast kp) cp
 filter_upwards [absorb Q _ y qp ck yp,fd 2] with X final xp
 intro Z G H β d v S F pr order density sample box
 have xr:0<(X:O):=by exact_mod_cast xp.trans_lt' (by decide:0<2)
 have f:0<Z:=Nat.ceil_pos.mpr (Ae xr _)
 have gp:1≤G:=zF f
 have gh:G≤H:=by simpa only [H,Dh] using Aq gp (by decide:1≤4)
 let K:=C*(log X)^p*(X:O)^2*((H:O)^A*(X:O)^(-(1/((k:O)^m*b^k))))
 have lg:=Av X
 have e:0≤K:=by dsimp [K];positivity
 have c:=iB ({0}:N9) k H G gp d pr order (fun i h g a _=>F i h g a) K e
   (fun i h hh g hg a ha _ _=>box i h hh g hg a ha)
 simp only [sum_singleton,card_singleton,Nat.cast_one,zzCU] at c
 apply final v S _ density sample (c.trans ?_)
 calc _≤ (k:O)*H*(H:O)^2*K:=by gcongr
      _=_:=by dsimp only [K];rw [zzCC];ring
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 Erdos387.Kloosterman Erdos387.InverseRational

/-- The residue in the expanded Fourier row retains every complementary label. -/
lemma fourier_row_crt {Q b X z k g:ℕ} {l:F9 k→Prop} {v:F9 k}
    (hv:v∈fourierRows Q b X z k l) (qg:Q.Coprime g) [NeZero g]
    (small:∀p∈g.primeFactors,p<z) (a:ℕ) :
    let D:=∏j,v j
    let M:=Q*D
    M.Coprime g ∧ ∀j:Fin k,
      (if c:M.Coprime g then (Nat.chineseRemainder c (fV Q b Fin.val v) a).val else 0)
        ≡j.val [MOD v j]:=by
 intro D M
 obtain ⟨box,_,_,lab,_⟩:=mem_filter.mp hv
 have cop:M.Coprime g:=by
   apply qg.mul_left
   apply Nat.coprime_of_dvd
   intro p pp pd pg
   obtain ⟨j,_,pv⟩:=(pp.prime.dvd_finsetProd_iff v).mp pd
   exact (dK.mp (Fintype.mem_piFinset.mp box j)).2.2 p pp
     (small _ (Nat.mem_primeFactors.mpr ⟨pp,pg,NeZero.ne g⟩)) pv
 refine ⟨cop,fun j=>?_⟩
 rw [dif_pos cop]
 apply ((Nat.chineseRemainder cop (fV Q b Fin.val v) a).property.1.of_dvd
   ((dvd_prod_of_mem v (mem_univ j)).trans (dvd_mul_left D Q))).trans
 simpa only [fV,dif_pos lab] using lab.choose_spec.2 j

/-- Complete the separated column interval with one threshold for every smoothed prefix. -/
lemma separated_columns {k:ℕ} (i:Fin k) (v:F9 k) (B D M g X z T U W V A:ℕ)
    (bp:0<B) (dp:0<D) [NeZero g] (small:∀p∈g.primeFactors,p<z) (zt:z≤T)
    (cut:∀e,separatedShape T W V i v e↔A≤e) :
   let L:=max (max W (max (8*B-1) (X/(B*D)))) (A-1)
   let E:=min (2*X/D) U
   ((Icc 1 (2*X/D)).filter fun e=>bh z e∧X<B*(D*e)∧8*B≤e∧W<e∧e≤U∧
      M.Coprime e∧(bh T e∧separatedShape T W V i v e)) =
     (Ioc L E).filter fun e=>bh T e∧e.Coprime (M*g):=by
 intro L E
 have eq:=medium_columns B D M g X z W U bp dp small
 ext e
 have both:=Finset.ext_iff.mp eq e
 simp only [mem_filter,mem_Ioc,mem_Icc] at both ⊢
 rw [cut]
 dsimp [L,E]
 rw [max_lt_iff]
 constructor
 · rintro ⟨win,r,x,b,w,u,c,t,h⟩
   obtain ⟨⟨l,top⟩,_,cp⟩:=both.mp ⟨win,r,x,b,w,u,c⟩
   exact ⟨⟨⟨l,by omega⟩,top⟩,t,cp⟩
 · rintro ⟨⟨⟨l,h⟩,top⟩,t,cp⟩
   obtain ⟨win,r,x,b,w,u,c⟩:=both.mpr ⟨⟨l,top⟩,fun p pp ps=>t p pp (ps.trans_le zt),cp⟩
   exact ⟨win,r,x,b,w,u,c,t,by omega⟩

/-- Evaluate the complete separated prefix bound at the stopping point R=t. -/
lemma separated_prefix_saving (t k:ℕ) (ht:1≤t) :
    let ρ:ℝ:=(t:ℝ)^(-(1/(2:ℝ)^k))
    let σ:ℝ:=(t:ℝ)^(-(1/(2*(2:ℝ)^k)))
    ρ≤σ ∧ Real.sqrt (1/(t:ℝ)+24*ρ)≤5*σ:=by
 intro ρ σ
 have one:(1:ℝ)≤t:=by exact_mod_cast ht
 have pos:(0:ℝ)<t:=by linarith
 have p:(1:ℝ)≤2^k:=one_le_pow₀ (by norm_num)
 have ex:1/(2:ℝ)^k≤1:=(div_le_one (by positivity)).mpr p
 have a:1/(t:ℝ)≤ρ:=by
   rw [one_div,←Real.rpow_neg_one]
   apply Real.rpow_le_rpow_of_exponent_le one
   linarith
 have id:σ^2=ρ:=by
   dsimp only [σ,ρ]
   rw [←Real.rpow_mul_natCast pos.le]
   congr 1
   push_cast
   ring
 have nonneg:0≤σ:=Real.rpow_nonneg pos.le _
 constructor
 · apply Real.rpow_le_rpow_of_exponent_le one
   have d:(0:ℝ)<2^k:=by positivity
   apply neg_le_neg
   apply one_div_le_one_div_of_le d
   linarith
 · apply (Real.sqrt_le_iff).mpr
   exact ⟨by positivity,by nlinarith only [a,id]⟩
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 Erdos387.Kloosterman Erdos387.InverseRational

/-- A bound proportional to 1/D for the separated Fourier row, including its weight. -/
lemma separated_weighted_saving {k t Q b B X z U g h:ℕ} (i:Fin k) (v:F9 k) (a:ℕ)
    {l:F9 k→Prop} (hv:v∈fourierRows Q b X z k l)
    (hk:3≤k) (ht:4≤t) (kt:2^k≤t) (qt:Q≤t) (gt:g≤t) (hpos:0<h) (ht':h≤t)
    (qp:0<Q) (bp:0<B) (gp:0<g) (xp:0<X) (ix:i.val≤X)
    (zt:z≤t^600) (qg:Q.Coprime g) (small:∀p∈g.primeFactors,p<z) :
    let D:=∏j,v j
    let M:=Q*D
    let T:=t^600
    let W:=t^(300*k^99)
    let V:=t^(600*k^96)
    let P:=4*X+1
    let σ:ℝ:=(t:ℝ)^(-(1/(2*(2:ℝ)^k)))
    let u:=if c:M.Coprime g then (Nat.chineseRemainder c (fV Q b Fin.val v) a).val else 0
    let cols:=(Icc 1 (2*X/D)).filter fun e=>bh z e∧X<B*(D*e)∧8*B≤e∧W<e∧e≤U∧
      M.Coprime e∧(bh T e∧separatedShape T W V i v e)
    ‖∑e∈cols,mediumRowTerm (M*g) X i.val h u e‖ ≤
      ((24*(1+log t)+5*(Nat.log 2 (T*t)+1:ℕ)*(1+log P)^2)*
       σ*(4*X)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by
 intro D M T W V P σ u cols
 have dp:0<D:=(mem_filter.mp hv).2.1.ne_zero.bot_lt
 have dr:(0:ℝ)<D:=by exact_mod_cast dp
 have lg:0≤log (P:ℝ):=log_natCast_nonneg P
 have lt':0≤log (t:ℝ):=log_natCast_nonneg t
 have sp:0≤σ:=Real.rpow_nonneg (by positivity) _
 have nn:0≤((24*(1+log t)+5*(Nat.log 2 (T*t)+1:ℕ)*(1+log P)^2)*
       σ*(4*X)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by positivity
 by_cases pop:cols.Nonempty
 swap
 · simpa only [not_nonempty_iff_eq_empty.mp pop,sum_empty,norm_zero] using nn
 obtain ⟨e,he⟩:=pop
 obtain ⟨bounds,_,_,_,_,_,_,_,shape⟩:=mem_filter.mp he
 obtain ⟨A,shapeA,cut⟩:=separated_row_threshold i v ⟨e,shape⟩
 have ep:=mem_Icc.mp bounds
 let E:=min (2*X/D) U
 let L:=max (max W (max (8*B-1) (X/(B*D)))) (A-1)
 let Y:=2*(2*X/D)
 let _:NeZero g:=⟨gp.ne'⟩
 let _:NeZero (M*g):=⟨(Nat.mul_pos (Nat.mul_pos qp dp) gp).ne'⟩
 let _:NeZero P:=⟨Nat.succ_ne_zero _⟩
 have colsEq:=separated_columns i v B D M g X z T U W V A bp dp small zt cut
 change cols=(Ioc L E).filter _ at colsEq
 have win:=he
 rw [colsEq] at win
 have w:=mem_Ioc.mp (mem_filter.mp win).1
 have denom:B*D≤B*(M*g):=by
   apply Nat.mul_le_mul_left
   exact (Nat.le_mul_of_pos_left D qp).trans (Nat.le_mul_of_pos_right M gp)
 have dl:X/(B*D)≤L:=(le_max_right ..).trans ((le_max_right ..).trans (le_max_left ..))
 have start:X≤B*((M*g)*(L+1)):=by
   rw [←Nat.mul_assoc]
   exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos bp dp)).mp (Nat.lt_succ_of_le dl) |>.le.trans
     (by simpa only [Nat.mul_comm (L+1)] using Nat.mul_le_mul_right (L+1) denom)
 obtain ⟨y,ly,ye,weighted⟩:=weighted_rough_row (M*g) X B i.val h u T L E xp ix (w.1.trans_le w.2) start
 rw [←colsEq] at weighted
 have wone:1≤W:=Nat.one_le_pow _ _ (by omega)
 obtain ⟨f,j,q,ps,ij,fs,pq,wq,qv,tq,gap,psp,nd,nmem,cnt,prod,co⟩:=
   separated_conductor i v shapeA (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2.1 wone
 obtain ⟨r,labels⟩:=fourier_row_crt hv qg small a
 have ay:A≤Y:=((cut e).mp shape).trans (ep.2.trans (by dsimp [Y];omega))
 have big:600+(600+1)≤600*k^96:=by have p:=Nat.pow_le_pow_right (n:=k) (by omega) (by decide:1≤96);simpa using (show 1201≤600*k^96 by simp only [pow_one] at p;omega)
 have limit:T*(T*t)≤Y:=by
   have double (x a:ℕ):x^a*(x^a*x)=x^(a+(a+1)):=by rw [pow_add x a (a+1),pow_succ]
   have step (a b:ℕ) (h:a+(a+1)≤b):t^a*(t^a*t)≤t^b:=(double t a).le.trans (Nat.pow_le_pow_right (by omega) h)
   exact (step 600 (600*k^96) big).trans ((Nat.le_mul_of_pos_right V pq.pos).trans (gap.trans ay))
 have tc:T*t≤t^1200:=by
   dsimp only [T];rw [←pow_succ];apply Nat.pow_le_pow_right (by omega);decide
 have wexp:1200≤300*k^99:=by
   have p:=Nat.pow_le_pow_right (n:=k) (by omega) (by decide:2≤99)
   have s:=Nat.pow_le_pow_left hk 2
   omega
 have tt:t≤T:=by simpa only [pow_one] using Nat.pow_le_pow_right (n:=t) (by omega) (by decide:1≤600)
 have kt':k≤t:=(Nat.lt_two_pow_self).le.trans kt
 have spec:SeparatedRowSpec t k Y Q g q f ps i j u h:=
   ⟨hk,ht,kt,qt,gt,fs,pq,fun p hp=>(psp p hp).1,nd,nmem,cnt,
    ⟨tq.le,gap.trans ay⟩,fun p hp=>⟨(psp p hp).2.1.le,(psp p hp).2.2.trans ay⟩,
    ij,(labels j).of_dvd qv,kt'.trans (tt.trans tq.le),hpos,ht'.trans_lt (tt.trans_lt tq)⟩
 have yb:2*y≤Y:=Nat.mul_le_mul_left _ (ye.trans (min_le_left ..))
 have yp:Y<P:=by have s:=Nat.div_le_self (2*X) D;dsimp [Y,P];omega
 have less:T*t<q:=by
   have aux (a b q:ℕ) (p:a+1≤b) (h:t^b<q):t^a*t<q:=by rw [←pow_succ];exact (Nat.pow_le_pow_right (n:=t) (by omega) p).trans_lt h
   exact aux 600 (300*k^99) q (by omega) wq
 have eq:M*g=(Q*g*∏l,f l)*fG q ps:=by dsimp only [M,D];rw [prod];ring
 have nz:0<(Q*g*∏l,f l)*fG q ps:=eq ▸ Nat.mul_pos (Nat.mul_pos qp dp) gp
 let _:NeZero (Q*g*∏l,f l):=⟨(Nat.pos_of_mul_pos_right nz).ne'⟩
 let _:NeZero (fG q ps):=⟨(Nat.pos_of_mul_pos_left nz).ne'⟩
 have cg:g.Coprime (fG q ps):=r.symm.coprime_dvd_right ((prod ▸ dvd_mul_left _ _).trans (dvd_mul_left D Q))
 have cg':(Q*g*∏l,f l).Coprime (fG q ps):=by rw [Nat.mul_right_comm];exact co.mul_left cg
 have rough:=separated_rough_interval spec t P T y L (pow_pos (by omega) _) (by omega)
    tc less ly yb limit yp cg'
 have pref:‖∑e∈(Ioc L y).filter (bh T),cx (M*g)
     ((h:ZMod (M*g))*((u:ZMod (M*g))-i.val)) (e:ZMod (M*g))‖≤(24*(Y:ℝ)*(t:ℝ)^(-(1/(2:ℝ)^k)))*(1+log t)+
      (Nat.log 2 (T*t)+1:ℕ)*((1+log P)*((1+log P)*(Y*sqrt (1/(t:ℝ)+24*((t:ℝ)^(-(1/(2:ℝ)^k))))))) :=by
   have transfer (m n:ℕ) [NeZero m] [NeZero n] (mn:m=n):
       (∑e∈(Ioc L y).filter (bh T),cx m ((h:ZMod m)*((u:ZMod m)-i.val)) (e:ZMod m)) =
       ∑e∈(Ioc L y).filter (bh T),cx n ((h:ZMod n)*((u:ZMod n)-i.val)) (e:ZMod n):=by subst n;rfl
   rw [transfer _ _ eq]
   exact rough
 obtain ⟨rho,root⟩:=separated_prefix_saving t k (by omega)
 have yd:(Y:ℝ)*D≤4*X:=by
   exact_mod_cast (show Y*D≤4*X by dsimp [Y];rw [Nat.mul_assoc];have:=Nat.div_mul_le_self (2*X) D;omega)
 apply (le_div_iff₀ dr).mpr
 apply (mul_le_mul_of_nonneg_right (weighted.trans
   (mul_le_mul_of_nonneg_right pref (by positivity))) dr.le).trans
 simp only [Nat.cast_add,Nat.cast_one] at *
 calc
   _ ≤ ((24*(Y:ℝ)*σ)*(1+log t)+((Nat.log 2 (T*t):ℝ)+1)*
          ((1+log P)*((1+log P)*(Y*(5*σ)))))*
          (X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2))*D:=by gcongr
   _ = ((24*(1+log t)+5*((Nat.log 2 (T*t):ℝ)+1)*(1+log P)^2)*
       σ)*((Y:ℝ)*D)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)):=by ring
   _ ≤ _:=by gcongr
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 Erdos387.Kloosterman

/-- Uniform envelope for the interval-completion factor in both medium terms. -/
private lemma medium_completion {t d m Y q A l:ℝ} (tp:0<t) (qp:0<q)
    (ap:0≤A) (lp:0≤l) (yp:0≤Y)
    (short:d*m*t^20≤Y) (long:d*m*t^20≤q) :
    (l+Y/q)*(A*d*m)≤(l+1)*A*(Y/t^20):=by
 have s:d*m≤Y/t^20:=(le_div_iff₀ (by positivity)).mpr short
 have b:d*m≤q/t^20:=(le_div_iff₀ (by positivity)).mpr long
 calc _=(l*(d*m)+(Y/q)*(d*m))*A:=by ring
      _≤(l*(Y/t^20)+(Y/q)*(q/t^20))*A:=by gcongr
      _=_:=by field_simp

/-- The medium Type I and crossing bounds save a full factor of t at R=t^8. -/
private lemma medium_box_envelope {t K S Y J N C F P:ℝ}
    (tp:1≤t) (kp:1≤K) (sp:1≤S) (yp:0≤Y) (jp:0≤J) (np:0≤N)
    (cp:0≤C) (fp:0≤F) (pp:1≤P)
    (j:J≤t^9) (n:N≤Y/t^8) (c:C≤K*(Y/t^20)) (f:F≤t) :
    t^8*(C*F)+P*(P*sqrt (N*(J*N+C*(J*(2*F*(J*S)))))) ≤
      4*K*S*P^2*(Y/t):=by
 have pos:0<t:=by linarith
 have kn:0≤K:=by linarith
 have sn:0≤S:=by linarith
 have pn:0≤P:=by linarith
 have pow (a b:ℕ) (ab:a≤b):t^a≤t^b:=pow_le_pow_right₀ tp ab
 have scale (a b:ℕ) (ab:a≤b):1/t^b≤1/t^a:=
   one_div_le_one_div_of_le (by positivity) (pow a b ab)
 have s7:=scale 2 7 (by decide)
 have s9:=scale 2 9 (by decide)
 have s11:=scale 1 11 (by decide)
 have diag:N*(J*N)≤Y^2*(1/t^2):=by
   calc _≤(Y/t^8)*(t^9*(Y/t^8)):=by gcongr
        _=Y^2*(1/t^7):=by field_simp
        _≤_:=by gcongr
 have off:N*(C*(J*(2*F*(J*S))))≤(2*K*S)*Y^2*(1/t^2):=by
   calc _≤(Y/t^8)*((K*(Y/t^20))*(t^9*(2*t*(t^9*S)))):=by gcongr
        _=(2*K*S)*Y^2*(1/t^9):=by field_simp
        _≤_:=by gcongr
 have ks:1≤K*S:=one_le_mul_of_one_le_of_one_le kp sp
 have root:sqrt (N*(J*N+C*(J*(2*F*(J*S)))))≤2*K*S*(Y/t):=by
   apply Real.sqrt_le_iff.mpr
   refine ⟨by positivity,?_⟩
   rw [mul_add]
   have v:1+2*(K*S)≤(2*(K*S))^2:=by nlinarith only [ks,sq_nonneg (K*S-1)]
   calc _≤Y^2*(1/t^2)+(2*K*S)*Y^2*(1/t^2):=add_le_add diag off
        _=(1+2*(K*S))*(Y^2*(1/t^2)):=by ring
        _≤(2*(K*S))^2*(Y^2*(1/t^2)):=by gcongr
        _=_:=by ring
 have one:t^8*(C*F)≤K*(Y/t):=by
   calc _≤t^8*((K*(Y/t^20))*t):=by gcongr
        _=(K*Y)*(1/t^11):=by field_simp
        _≤(K*Y)*(1/t^1):=by gcongr
        _=_:=by ring
 have ps:1≤S*P^2:=one_le_mul_of_one_le_of_one_le sp (one_le_pow₀ pp)
 calc _≤K*(Y/t)+P*(P*(2*K*S*(Y/t))):=by gcongr
      _≤(K*(Y/t))*(S*P^2)+P*(P*(2*K*S*(Y/t))):=add_le_add (le_mul_of_one_le_right (by positivity) ps) le_rfl
      _≤_:=by nlinarith only [show 0≤K*S*P^2*(Y/t) by positivity]

end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 Erdos387.Kloosterman

/-- The medium window puts sqrt D strictly inside the range needed for completion. -/
lemma medium_row_geometry {t n B D e m:ℕ} (ht:2≤t) (hn:11≤n) (bt:B≤t)
    (mt:m≤t^2) (u:t^(202*n)<e) (l:e≤t^(303*n))
    (x:t^(600*n)<B*(D*e)) (ed:e*D≤2*t^(600*n)) :
    sqrt (D:ℝ)*m*(t:ℝ)^20 ≤ (e:ℝ) ∧
    sqrt (D:ℝ)*m*(t:ℝ)^20 ≤ ((m*D:ℕ):ℝ):=by
 have pw {a b:ℕ} (h:a≤b):t^a≤t^b:=Nat.pow_le_pow_right (by omega) h
 have p:t^(202*n)*D≤t^(202*n)*t^(400*n):=by
   calc _≤e*D:=Nat.mul_le_mul_right _ u.le
        _≤2*t^(600*n):=ed
        _≤t^1*t^(600*n):=Nat.mul_le_mul_right _ (by simpa only [pow_one] using ht)
        _≤_:=by rw [←pow_add,←pow_add];apply pw;omega
 have upper:D≤t^(400*n):=Nat.le_of_mul_le_mul_left p (pow_pos (by omega) _)
 have lower:t^40≤D:=by
   by_contra! d
   have s:B*(D*e)≤t^1*(t^40*t^(303*n)):=Nat.mul_le_mul (by simpa only [pow_one] using bt) (Nat.mul_le_mul d.le l)
   rw [←pow_add,←pow_add] at s
   exact x.not_ge (s.trans (pw (by omega)))
 have upper':sqrt (D:ℝ)≤((t^(200*n):ℕ):ℝ):=by
   apply Real.sqrt_le_iff.mpr
   refine ⟨by positivity,?_⟩
   exact_mod_cast (show D≤(t^(200*n))^2 by rw [←pow_mul];exact upper.trans (pw (by omega)))
 have lower':(t:ℝ)^20≤ sqrt D:=by
   apply Real.le_sqrt_of_sq_le
   exact_mod_cast (show (t^20)^2≤D by rw [←pow_mul];exact lower)
 constructor
 · calc _≤((t^(200*n):ℕ):ℝ)*(t^2:ℕ)*(t:ℝ)^20:=by gcongr
        _≤_:=by exact_mod_cast (show t^(200*n)*t^2*t^20≤e by rw [←pow_add,←pow_add];exact (pw (by omega)).trans u.le)
 · push_cast
   calc _≤ sqrt (D:ℝ)*m*sqrt D:=by gcongr
        _=_:=by rw [mul_right_comm,Real.mul_self_sqrt (by positivity),mul_comm]
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 Erdos387.Kloosterman

lemma squarefree_divisor_weight {D:ℕ} (sq:Squarefree D) :
    (∑r∈D.divisors,1/sqrt (r:ℝ))≤(2:ℝ)^D.primeFactors.card:=by
 have sub (r:ℕ) (hr:r∈D.divisors):r.primeFactors∈D.primeFactors.powerset:=by
   apply mem_powerset.mpr
   intro p hp
   exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
     (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hr),sq.ne_zero⟩
 have card:=card_le_card_of_injOn Nat.primeFactors sub (by
   intro r hr s hs eq
   rw [←Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)),
     ←Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hs))]
   rw [eq])
 calc _≤∑_r∈D.divisors,(1:ℝ):=by
        apply sum_le_sum;intro r hr
        have p:=Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr) sq.ne_zero.bot_lt
        have a:1≤ sqrt (r:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast p)
        exact (div_le_one (by linarith)).mpr a
      _≤_:=by simpa using (show (D.divisors.card:ℝ)≤D.primeFactors.powerset.card by exact_mod_cast card)

/-- The unweighted estimate is uniform in every truncated endpoint of a medium row. -/
lemma medium_prefix_saving {k:ℕ} (i:Fin k) (v:F9 k) (a m h P t z L y Y:ℕ)
    [NeZero m] [NeZero P] (tp:2≤t) (zh:z≤t) (hpos:0<h) (ht:h≤t)
    (zy:z≤Y/t^8) (yp:Y<P) (ly:L≤y) (yy:y≤Y)
    (labels:∀j:Fin k,a≡j.val [MOD v j]) (pr:∀j,∀p:ℕ,p.Prime→p∣v j→k≤p) :
    let D:=∏j∈univ.erase i,v j
    ∀[NeZero D], m.Coprime D→Squarefree D→(∀p∈D.primeFactors,2<p)→
    sqrt (D:ℝ)*m*(t:ℝ)^20≤Y→sqrt (D:ℝ)*m*(t:ℝ)^20≤(m*D:ℕ)→
    ‖∑e∈(Ioc L y).filter (bh z),cx (m*D) ((h:ZMod (m*D))*((a:ZMod (m*D))-i.val)) (e:ZMod (m*D))‖≤
    4*((1+log (m*D:ℕ))*4^D.primeFactors.card)*(2:ℝ)^D.primeFactors.card*
      (1+log P)^2*((Y:ℝ)/t):=by
 intro D _ cop sq odd short long
 let J:=z*t^8
 let N:=Y/t^8
 let r:=D.primeFactors.card
 let K:ℝ:=(1+log (m*D:ℕ))*4^r
 let S:ℝ:=2^r
 let C:ℝ:=(log (m*D:ℕ)+(Y:ℝ)/(m*D:ℕ))*(4^r*sqrt D*m)
 have tn:(1:ℝ)≤t:=by exact_mod_cast (by omega:1≤t)
 have tu:0<t:=by omega
 have n0:N≤Y:=Nat.div_le_self .. 
 have n:(N:ℝ)≤(Y:ℝ)/(t:ℝ)^8:=by
   apply (le_div_iff₀ (by positivity)).mpr
   exact_mod_cast Nat.div_mul_le_self Y (t^8)
 have j:(J:ℝ)≤(t:ℝ)^9:=by exact_mod_cast (show J≤t^9 by dsimp [J];rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ zh)
 have f:sqrt (D.gcd h:ℕ)≤(t:ℝ):=by
   apply Real.sqrt_le_iff.mpr;constructor
   · positivity
   · exact_mod_cast (Nat.gcd_le_right D hpos).trans (ht.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (n:=t) tu (by decide:1≤2)))
 have lg:=Real.log_natCast_nonneg (m*D)
 have lp:=Real.log_natCast_nonneg P
 have kp:1≤K:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
 have cp:0≤C:=by dsimp only [C];positivity
 have c:C≤K*((Y:ℝ)/(t:ℝ)^20):=by
   dsimp only [C,K];rw [add_comm (1:ℝ)]
   exact medium_completion (by exact_mod_cast tu) (by exact_mod_cast Nat.mul_pos (NeZero.pos m) (NeZero.pos D)) (by positivity) lg (by positivity) short long
 have cb (x:ℕ) (p:x≤Y):(log (m*D:ℕ)+(x:ℝ)/(m*D:ℕ))*(4^r*sqrt D*m)≤C:=by
   dsimp only [C];gcongr
 have box:=medium_box_envelope tn kp (one_le_pow₀ (a:=(2:ℝ)) (by norm_num) : 1≤S)
    (Nat.cast_nonneg Y) (Nat.cast_nonneg J) (Nat.cast_nonneg N) cp (sqrt_nonneg (D.gcd h))
    (by linarith:1≤1+log P) j n c f
 have raw:=medium_rough_interval i v a m h J N P z (t^8) y L zy (n0.trans_lt yp)
    (pow_pos tu _) ly le_rfl (Nat.div_le_div_right yy) labels pr cop sq odd
 apply raw.trans (le_trans ?_ box)
 rw [Nat.gcd_comm h D]
 apply add_le_add
 · rw [Nat.cast_pow]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   convert mul_le_mul_of_nonneg_right (cb y yy) (sqrt_nonneg (D.gcd h)) using 1;ring
 · have divs:=squarefree_divisor_weight sq
   have nc:=cb N n0
   gcongr
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 Erdos387.Kloosterman

set_option maxHeartbeats 3000000 in
/-- Every weighted medium row has a uniform 1/(t D) saving. -/
lemma medium_weighted_saving {k n t Q b B z g h:ℕ} (i:Fin k) (v:F9 k) (a:ℕ)
    (ht:2≤t) (hn:11≤n) (hk:3≤k) (kz:k≤z) (zt:z≤t) (bt:B≤t)
    (qt:Q≤t) (gt:g≤t) (hh:0<h) (ft:h≤t) (qp:0<Q) (bp:0<B) (gp:0<g)
    (qg:Q.Coprime g) (small:∀p∈g.primeFactors,p<z) :
    let X:=t^(600*n)
    let U:=t^(202*n)
    let L:=t^(303*n)
    let D:=∏j,v j
    let M:=Q*D
    let P:=4*X+1
    let u:=if c:M.Coprime g then (Nat.chineseRemainder c (fV Q b Fin.val v) a).val else 0
    let cols:=(Icc 1 (2*X/D)).filter fun e=>bh z e∧X<B*(D*e)∧8*B≤e∧U<e∧e≤L∧M.Coprime e
    ∀l:F9 k→Prop,v∈fourierRows Q b X z k l→v i=1→i.val≤X→
    ‖∑e∈cols,mediumRowTerm (M*g) X i.val h u e‖ ≤
      (8*((1+log ((Q*g)*D:ℕ))*4^D.primeFactors.card)*(2:ℝ)^D.primeFactors.card*
       (1+log P)^2*((X:ℝ)/t)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by
 intro X U L D M P u cols l hv vi ix
 have mem:=mem_filter.mp hv
 have sq:Squarefree D:=mem.2.1
 have dp:=sq.ne_zero.bot_lt
 have dr:(0:ℝ)<D:=by exact_mod_cast dp
 have xp:0<X:=pow_pos (by omega) _
 have lp:=Real.log_natCast_nonneg P
 have lg:=Real.log_natCast_nonneg ((Q*g)*D)
 have nn:0≤(8*((1+log ((Q*g)*D:ℕ))*4^D.primeFactors.card)*(2:ℝ)^D.primeFactors.card*
       (1+log P)^2*((X:ℝ)/t)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by positivity
 by_cases pop:cols.Nonempty
 swap
 · simpa only [not_nonempty_iff_eq_empty.mp pop,sum_empty,norm_zero] using nn
 obtain ⟨e,he⟩:=pop
 obtain ⟨bounds,_,x,_,ue,el,_⟩:=mem_filter.mp he
 have ed:=mem_Icc.mp bounds
 let Y:=2*X/D
 let E:=min Y L
 let A:=max U (max (8*B-1) (X/(B*D)))
 let m:=Q*g
 let _:NeZero g:=⟨gp.ne'⟩
 let _:NeZero m:=⟨(Nat.mul_pos qp gp).ne'⟩
 let _:NeZero (M*g):=⟨(Nat.mul_pos (Nat.mul_pos qp dp) gp).ne'⟩
 let _:NeZero P:=⟨Nat.succ_ne_zero _⟩
 have colsEq:=medium_columns B D M g X z U L bp dp small
 change cols=(Ioc A E).filter _ at colsEq
 have win:=he
 rw [colsEq] at win
 have w:=mem_Ioc.mp (mem_filter.mp win).1
 have denom:B*D≤B*(M*g):=Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left D qp).trans (Nat.le_mul_of_pos_right M gp))
 have dl:X/(B*D)≤A:=(le_max_right ..).trans (le_max_right ..)
 have start:X≤B*((M*g)*(A+1)):=by
   rw [←Nat.mul_assoc]
   exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos bp dp)).mp (Nat.lt_succ_of_le dl) |>.le.trans
     (by simpa only [Nat.mul_comm (A+1)] using Nat.mul_le_mul_right (A+1) denom)
 obtain ⟨y,ay,ye,weighted⟩:=weighted_rough_row (M*g) X B i.val h u z A E xp ix (w.1.trans_le w.2) start
 rw [←colsEq] at weighted
 have pr (j:Fin k) (p:ℕ) (pp:p.Prime) (dv:p∣v j):k≤p:=by
   apply kz.trans
   exact le_of_not_gt fun h=>(dK.mp (Fintype.mem_piFinset.mp mem.1 j)).2.2 p pp h dv
 have prD p (hp:p∈D.primeFactors):2<p:=by
   obtain ⟨j,_,dv⟩:=((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff v).mp (Nat.dvd_of_mem_primeFactors hp)
   have := pr j p (Nat.prime_of_mem_primeFactors hp) dv
   omega
 have deq:(∏j∈univ.erase i,v j)=D:=by simpa only [vi,one_mul] using mul_prod_erase univ v (mem_univ i)
 obtain ⟨cg,labels⟩:=fourier_row_crt hv qg small a
 have cop:m.Coprime D:=mem.2.2.1.mul_left (cg.symm.coprime_dvd_right (dvd_mul_left D Q))
 have mt:m≤t^2:=by simpa only [pow_two] using Nat.mul_le_mul qt gt
 have geo:=medium_row_geometry ht hn bt mt ue el x ((Nat.le_div_iff_mul_le dp).mp ed.2)
 have zy:z≤Y/t^8:=by
   apply (Nat.le_div_iff_mul_le (pow_pos (by omega) _)).mpr
   calc z*t^8≤t*t^8:=Nat.mul_le_mul_right _ zt
        _=t^9:=by rw [Nat.mul_comm];rfl
        _≤U:=Nat.pow_le_pow_right (by omega) (by omega)
        _≤Y:=ue.le.trans ed.2
 have yp:Y<P:=by have :=Nat.div_le_self (2*X) D;dsimp [P,Y];omega
 let _:NeZero D:=⟨dp.ne'⟩
 have arg:=fun [nz:NeZero (∏j∈univ.erase i,v j)]=>@medium_prefix_saving k i v u m h P t z A y Y _ _ ht zt hh ft zy yp ay (ye.trans (min_le_left ..)) labels pr nz
 rw [deq] at arg
 specialize arg cop sq prD
 have raw:=arg (geo.1.trans (by exact_mod_cast ed.2)) geo.2
 have modEq:M*g=m*D:=Nat.mul_right_comm Q D g
 have transfer (j l:ℕ) [NeZero j] [NeZero l] (eq:j=l):
     (∑e∈(Ioc A y).filter (bh z),cx j ((h:ZMod j)*((u:ZMod j)-i.val)) (e:ZMod j)) =
     ∑e∈(Ioc A y).filter (bh z),cx l ((h:ZMod l)*((u:ZMod l)-i.val)) (e:ZMod l):=by subst l;rfl
 rw [transfer _ _ modEq] at weighted
 have yd:(Y:ℝ)*D≤2*X:=by exact_mod_cast Nat.div_mul_le_self (2*X) D
 apply (le_div_iff₀ dr).mpr
 apply (mul_le_mul_of_nonneg_right (weighted.trans (mul_le_mul_of_nonneg_right raw (by positivity))) dr.le).trans
 let K:ℝ:=(1+log (m*D:ℕ))*4^D.primeFactors.card*(2:ℝ)^D.primeFactors.card*(1+log P)^2
 let F:ℝ:=X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)
 have kn:0≤K:=by dsimp only [K,m];positivity
 have fn:0≤F:=by dsimp only [F];positivity
 calc _=(4*K/t*F)*((Y:ℝ)*D):=by dsimp [K,F];ring
      _≤(4*K/t*F)*(2*X):=by gcongr
      _=_:=by dsimp [K,F,m];ring
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 Erdos387.Kloosterman

/-- Restrict to occupied rows before charging the divisor multiplicities. -/
lemma sum_labelled_populated {Q b X z k A:ℕ} {l:F9 k→Prop}
    (cols:F9 k→Finset ℕ) (f:(F9 k)→ℕ→ℂ)
    (zp:1<z) (size:2*X≤z^A) (K:ℝ) (nn:0≤K)
    (row:∀v∈fourierRows Q b X z k l, cols v⊆Icc 1 (2*X/(∏j,v j)))
    (bound:∀v∈fourierRows Q b X z k l, (cols v).Nonempty→
       (∏j,v j)≤2*X→(∏j,v j).primeFactors.card≤A→
       ‖∑e∈cols v,f v e‖≤K/(∏j,v j:ℕ)) :
    ‖∑v∈fourierRows Q b X z k l,∑e∈cols v,f v e‖≤
      (K*((2^A)^k:ℕ))*(1+log (2*X:ℕ)):=by
 let R:=fourierRows Q b X z k l
 let S:=R.filter fun v=>(cols v).Nonempty
 have eq:(∑v∈R,∑e∈cols v,f v e)=∑v∈S,∑e∈cols v,f v e:=by
   symm;apply sum_subset (filter_subset ..)
   intro v hv absent
   have nil:¬(cols v).Nonempty:=fun h=>absent (mem_filter.mpr ⟨hv,h⟩)
   rw [not_nonempty_iff_eq_empty.mp nil,sum_empty]
 have facts (v:F9 k) (hv:v∈S):Squarefree (∏j,v j)∧(∏j,v j)≤2*X∧(∏j,v j).primeFactors.card≤A:=by
   obtain ⟨mem,e,he⟩:=mem_filter.mp hv
   have h:=mem_filter.mp mem
   let D:=∏j,v j
   have sq:Squarefree D:=h.2.1
   obtain ⟨one,len⟩:=mem_Icc.mp (row v mem he)
   have top:D≤2*X:=(Nat.le_mul_of_pos_left D one).trans ((Nat.le_div_iff_mul_le sq.ne_zero.bot_lt).mp len)
   refine ⟨sq,top,?_⟩
   have pow:z^D.primeFactors.card≤D:=calc
     _=∏_p∈D.primeFactors,z:=by simp
     _≤∏p∈D.primeFactors,p:=by
       apply prod_le_prod' ; intro p hp
       have pp:=Nat.prime_of_mem_primeFactors hp
       obtain ⟨j,_,dv⟩:=(pp.prime.dvd_finsetProd_iff v).mp (Nat.dvd_of_mem_primeFactors hp)
       exact le_of_not_gt fun lt=>(dK.mp (Fintype.mem_piFinset.mp h.1 j)).2.2 p pp lt dv
     _=D:=Nat.prod_primeFactors_of_squarefree sq
   exact (Nat.pow_le_pow_iff_right zp).mp (pow.trans (top.trans size))
 change ‖∑v∈R,_‖≤_
 rw [eq]
 apply (norm_sum_le ..).trans
 apply complementary_row_sum S (2*X) A K nn _ facts
 intro v hv
 exact bound v (mem_filter.mp hv).1 (mem_filter.mp hv).2 (facts v hv).2.1 (facts v hv).2.2
end Erdos387H2

namespace Erdos387H2
open Finset Real Erdos387 S9 Erdos387.Kloosterman

private def rowConstant (B A:ℕ):ℝ:=10000*(4:ℝ)^A*2^A*(2*B+12*π*(B:ℝ)^2)
private def rowCharge (B A X H:ℕ) (δ:ℝ):ℝ:=
  rowConstant B A*(log X)^3*(X:ℝ)^2*(H*δ)

private lemma count_decay {t k:ℕ} (ht:2≤t) (hk:3≤k) :
    let X:=t^(600*k^100)
    let δ:=(X:ℝ)^(-(1/((k:ℝ)^110*2^k)))
    1/(t:ℝ)≤δ ∧ (t:ℝ)^(-(1/(2*(2:ℝ)^k)))≤δ:=by
 intro X δ
 have t1:(1:ℝ)≤t:=by exact_mod_cast (by omega:1≤t)
 have k3:(3:ℝ)≤k:=by exact_mod_cast hk
 have kp:(0:ℝ)<k:=by linarith
 have p:1200≤(k:ℝ)^10:=(by norm_num : (1200:ℝ)≤3^10).trans (pow_le_pow_left₀ (by norm_num) k3 _)
 have q:0<(2:ℝ)^k:=by positivity
 have pow:δ=(t:ℝ)^(-(600/((k:ℝ)^10*2^k))):=by
   dsimp only [X,δ];rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity)]
   congr 1;push_cast
   rw [show (k:ℝ)^110=(k:ℝ)^100*(k:ℝ)^10 from pow_add (k:ℝ) 100 10]
   field_simp
 rw [pow]
 have m:600/((k:ℝ)^10*2^k)≤1/(2*2^k):=by
   apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
   nlinarith only [mul_le_mul_of_nonneg_right p q.le]
 have u:1/(2*(2:ℝ)^k)≤1:=by
   apply (div_le_one (by positivity)).mpr
   linarith [one_le_pow₀ (by norm_num:1≤(2:ℝ)) (n:=k)]
 constructor
 · rw [one_div,←Real.rpow_neg_one]
   exact Real.rpow_le_rpow_of_exponent_le t1 (neg_le_neg (m.trans u))
 · exact Real.rpow_le_rpow_of_exponent_le t1 (neg_le_neg m)

private lemma row_log_scales {t X m D:ℕ} (hx:8≤X) (tx:t≤X)
    (md:m*D≤(4*X+1)^3) (ts:t^600*t≤X) (mp:0 < m*D) (tp:0<t) :
    let P:=4*X+1
    1≤log (X:ℝ)∧1+log (P:ℝ)≤3*log X ∧1+log (m*D:ℕ)≤7*log X∧
    1+log (t:ℝ)≤2*log X∧(Nat.log 2 (t^600*t)+1:ℕ)≤3*log (X:ℝ)∧
    1+log (2*X:ℕ)≤3*log (X:ℝ):=by
 intro P
 have xp:(0:ℝ)<X:=by positivity
 have l:=Real.log_le_log (by norm_num:0<(2:ℝ)^3) (by exact_mod_cast hx : (2:ℝ)^3≤X)
 rw [Real.log_pow] at l
 norm_num only [Nat.cast_ofNat] at l
 have one:1≤log (X:ℝ):=by linarith [Real.log_two_gt_d9]
 have pp:0<P:=Nat.succ_pos _
 have big:P≤X^2:=by dsimp [P];nlinarith only [hx,Nat.mul_le_mul_right X hx]
 have lg:=Real.log_le_log (by exact_mod_cast pp:0<(P:ℝ)) (by exact_mod_cast big:(P:ℝ)≤(X:ℝ)^2)
 rw [Real.log_pow] at lg
 norm_num only [Nat.cast_ofNat] at lg
 have modl:=Real.log_le_log (by exact_mod_cast mp:0<((m*D:ℕ):ℝ)) (by exact_mod_cast md:((m*D:ℕ):ℝ)≤(P:ℝ)^3)
 rw [Real.log_pow] at modl
 norm_num only [Nat.cast_ofNat] at modl
 let n:=Nat.log 2 (t^600*t)
 have np:0<t^600*t:=Nat.mul_pos (pow_pos tp _) tp
 have pov:(2:ℝ)^n≤X:=by exact_mod_cast (Nat.pow_log_le_self 2 np.ne').trans ts
 have nl:=Real.log_le_log (by positivity) pov
 rw [Real.log_pow] at nl
 refine ⟨one,by linarith,by linarith,?_,?_,?_⟩
 · linarith [Real.log_le_log (by exact_mod_cast tp:0<(t:ℝ)) (by exact_mod_cast tx:(t:ℝ)≤X)]
 · change ((n+1:ℕ):ℝ)≤_;push_cast
   nlinarith only [one,nl,mul_nonneg (Nat.cast_nonneg n:0≤(n:ℝ)) (show 0≤log 2-1/2 by linarith [Real.log_two_gt_d9])]
 · have tw:2*X≤P:=by dsimp[P];omega
   have lg':=Real.log_le_log (by positivity:0<((2*X:ℕ):ℝ)) (by exact_mod_cast tw:((2*X:ℕ):ℝ)≤P)
   linarith
end Erdos387H2

namespace Erdos387H2
open Real
private lemma row_charges {X t m D B h H A k:ℕ} (ht:2≤t) (hk:3≤k)
    (hx:X=t^(600*k^100)) (x8:8≤X) (mt:m≤t^2) (mp:0 < m*D) (dx:D≤2*X)
    (card:D.primeFactors.card≤A) (hh:h≤H) (hp:1≤H) :
    let P:=4*X+1
    let F:ℝ:=X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)
    let δ:=(X:ℝ)^(-(1/((k:ℝ)^110*2^k)))
    8*((1+log (m*D:ℕ))*4^D.primeFactors.card)*(2:ℝ)^D.primeFactors.card*
       (1+log P)^2*((X:ℝ)/t)*F≤rowCharge B A X H δ ∧
    (24*(1+log t)+5*(Nat.log 2 (t^600*t)+1:ℕ)*(1+log P)^2)*
       (t:ℝ)^(-(1/(2*(2:ℝ)^k)))*(4*X)*F≤rowCharge B A X H δ:=by
 intro P F δ
 have pow {j:ℕ} (b:j≤600*k^100):t^j≤X:=hx ▸ Nat.pow_le_pow_right (by omega) b
 have k1:1≤k^100:=Nat.one_le_pow _ _ (by omega)
 have k2:2≤k^100:=by have :=Nat.pow_le_pow_right (n:=k) (by omega) (by decide:1≤100);simpa only [pow_one] using (show 2≤k^100 by simp only [pow_one] at *;omega)
 have tx:t≤X:=by simpa only [pow_one] using pow (j:=1) (by omega)
 have ts:t^600*t≤X:=by rw [←pow_succ];apply pow;omega
 have md:m*D≤P^3:=by
   have l:t≤P:=tx.trans (by dsimp[P];omega)
   have d:D≤P:=dx.trans (by dsimp[P];omega)
   exact Nat.mul_le_mul (mt.trans (Nat.pow_le_pow_left l 2)) d
 obtain ⟨xl,pl,ml,tl,dl,_⟩:=row_log_scales x8 tx md ts mp (by omega)
 have dec:=count_decay ht hk
 rw [←hx] at dec
 let b:ℝ:=2*B+12*π*(B:ℝ)^2
 let s:=log (X:ℝ)
 have sn:0≤ s:=xl.trans' (by norm_num: (0:ℝ)≤1)
 have bn:0≤b:=by dsimp [b];positivity
 have fn:0≤F:=by dsimp [F];positivity
 have fee:F≤X*(b*H):=by
   dsimp only [F,b];apply mul_le_mul_of_nonneg_left _ (by positivity)
   have h':(h:ℝ)≤H:=by exact_mod_cast hh
   have u:(1:ℝ)≤H:=by exact_mod_cast hp
   calc _≤(2*(B:ℝ))*H+12*π*H*(B:ℝ)^2:=add_le_add (le_mul_of_one_le_right (by positivity) u) (by gcongr)
        _=_:=by ring
 have d0:0≤δ:=Real.rpow_nonneg (by positivity) _
 have pow4:(4:ℝ)^D.primeFactors.card≤4^A:=pow_le_pow_right₀ (by norm_num) card
 have pow2:(2:ℝ)^D.primeFactors.card≤2^A:=pow_le_pow_right₀ (by norm_num) card
 have p0:=Real.log_natCast_nonneg P
 have t0:=Real.log_natCast_nonneg t
 have m0:=Real.log_natCast_nonneg (m*D)
 have s3:s≤ s^3:=by simpa only [pow_one] using pow_le_pow_right₀ xl (by decide:1≤3)
 have s3n:0≤ s^3:=by positivity
 have K1:1≤(4:ℝ)^A*2^A:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
 constructor
 · rw [div_eq_mul_one_div (X:ℝ)]
   calc _≤8*((7*s)*4^A)*(2:ℝ)^A*(3*s)^2*(X*δ)*(X*(b*H)):=by gcongr;exact dec.1
        _≤rowCharge B A X H δ:=by
          dsimp only [rowCharge,rowConstant,b,s]
          apply le_of_sub_nonneg
          ring_nf
          positivity
 · have sum:(24*(1+log t)+5*(Nat.log 2 (t^600*t)+1:ℕ)*(1+log P)^2:ℝ)≤183*s^3:=by
     calc _≤24*(2*s)+5*(3*s)*(3*s)^2:=by gcongr
          _≤_:=by nlinarith only [s3]
   calc _≤183*s^3*δ*(4*X)*(X*(b*H)):=by gcongr;exact dec.2
        _≤(183*s^3*δ*(4*X)*(X*(b*H)))*(4^A*2^A):=le_mul_of_one_le_right (by positivity) K1
        _≤rowCharge B A X H δ:=by
          dsimp only [rowCharge,rowConstant,b,s]
          apply le_of_sub_nonneg
          ring_nf
          positivity
end Erdos387H2

namespace Erdos387H2
open Finset Real Filter Erdos387 S9 Erdos387.Kloosterman

private def modeRows (sep:Bool) {k:ℕ} (i:Fin k) (v:F9 k):Prop:=
  if sep then True else v i=1
private def modeCols (sep:Bool) {k:ℕ} (i:Fin k) (t:ℕ) (v:F9 k) (e:ℕ):Prop:=
  if sep then bh (t^600) e∧separatedShape (t^600) (t^(300*k^99)) (t^(600*k^96)) i v e else True
private def modeLo (sep:Bool) (t k:ℕ):ℕ:=if sep then t^(300*k^99) else t^(202*k^100)
private def modeHi (sep:Bool) (t k:ℕ):ℕ:=if sep then t^(202*k^100) else t^(303*k^100)
private noncomputable def modeWindow (sep:Bool) {k:ℕ} (i:Fin k) (t Q b B X z:ℕ):=
  (labelledWindow Q b B X z (modeLo sep t k) (modeHi sep t k) Fin.val).filter
     fun c=>modeRows sep i c.1∧modeCols sep i t c.1 c.2

set_option maxHeartbeats 1200000 in
private lemma two_mode_budgets :
    ∀ᶠ k:ℕ in atTop,∀ (Q b B:ℕ) (lam:ℝ),0<Q→0<B→0<lam→∀ᶠ t:ℕ in atTop,
    let X:=t^(600*k^100)
    let Z:=⌈(X:ℝ)^((3:ℝ)^k)⁻¹⌉₊
    let G:=Z^(400*k^2+2)
    let H:=G^4
    ∀ (d:L9) (v S:ℝ),k≤Z→1<Z→2*X≤Z^(3^k+1)→
    (∀p∈d,p.Prime∧p<Z∧Q.Coprime p)→d.Pairwise (·>·)→
    lam/(log X)^k≤v→((X:ℝ)/Q)*(v/8)<S→∀ sep:Bool,
    64*(∑i:Fin k, allocationLowModes (modeWindow sep i t Q b B X Z)
      (fun c=>(Q*∏j,c.1 j)*c.2) (labelledResidue Q b i.val Fin.val) k X H G d)<X*S:=by
 filter_upwards [labelled_outer_budget 1 110 4 2 (by norm_num) (by norm_num),iH,
   eventually_ge_atTop 12] with k outer freq hk
 intro Q b B lam qp bp lp
 let A:=3^k+1
 let C:=3*rowConstant B A*((2^A)^k:ℕ)
 have cpos:0<C:=by dsimp [C,rowConstant];positivity
 have tend:Tendsto (fun t:ℕ=>t^(600*k^100)) atTop atTop:=tendsto_pow_atTop (by positivity)
 filter_upwards [tend.eventually (outer Q C lam qp cpos lp),freq,eventually_ge_atTop 8,
   eventually_ge_atTop Q,eventually_ge_atTop B,eventually_ge_atTop (2^k),
   tend.eventually_ge_atTop k,tend.eventually_ge_atTop 8] with t endgame small t8 qt bt kt kx x8
 intro X Z G H d v S kz zp size primes order density sample sep
 let _:NeZero Q:=⟨qp.ne'⟩
 let D:=fun u:F9 k=>∏j,u j
 let M:=fun u=>Q*D u
 let crt:=fun (u:F9 k) (g a:ℕ)=>if c:(M u).Coprime g then (Nat.chineseRemainder c (fV Q b Fin.val u) a).val else 0
 let cols:=fun (i:Fin k) (u:F9 k)=>(Icc 1 (2*X/D u)).filter fun e=>
   bh Z e∧X<B*(D u*e)∧8*B≤e∧modeLo sep t k < e∧e ≤ modeHi sep t k∧
     (M u).Coprime e∧modeCols sep i t u e
 let F:=fun (i:Fin k) (h g a:ℕ)=>∑u∈fourierRows Q b X Z k (modeRows sep i),
   ∑e∈cols i u,mediumRowTerm (M u*g) X i.val h (crt u g a) e
 have eq i:allocationLowModes (modeWindow sep i t Q b B X Z) (fun c=>(Q*∏j,c.1 j)*c.2)
     (labelledResidue Q b i.val Fin.val) k X H G d =
     ∑h∈Icc 1 H,‖∑g∈al true (400*(k:ℝ)^2) G d,(en true (400*(k:ℝ)^2) G d g:ℂ)*
       ∑a∈eA 1 0 k g,F i h g a‖:=labelled_low_modes_rows _ _ _ _ _ _ _ _ _ _ i _ _ d primes
 simp_rw [eq]
 apply endgame d v S F (fun p h=>(primes p h).1) order density sample
 intro i h hh g hg a _
 let δ:=(X:ℝ)^(-(1/((k:ℝ)^110*2^k)))
 let K:=rowCharge B A X H δ
 have K0:0≤K:=by dsimp [K,rowCharge,rowConstant,δ];positivity
 have freqBound:H≤t:=small
 have zp':0<Z:=by omega
 have Gp:0<G:=pow_pos zp' _
 have hp:1≤H:=Nat.one_le_pow _ _ Gp
 have zg:Z≤G:=by simpa only [pow_one] using Nat.pow_le_pow_right (n:=Z) zp' (by omega:1≤400*k^2+2)
 have gh:G≤H:=by simpa only [pow_one] using Nat.pow_le_pow_right (n:=G) Gp (by decide:1≤4)
 have gs:=gm true (400*(k:ℝ)^2) G d (fun p hm=>(primes p hm).1) g hg
 have gb:=jQ true (400*(k:ℝ)^2) G d (by positivity) (fun p hm=>(primes p hm).1) order (by exact_mod_cast Gp) (by simp) g hg
 have gt:g≤t:=(show g≤G by exact_mod_cast gb.2).trans (gh.trans freqBound)
 have qg:Q.Coprime g:=by
   apply Nat.coprime_of_dvd;intro p pp pq pg
   exact (pp.coprime_iff_not_dvd.mp (primes p (gs.2 p (Nat.mem_primeFactors.mpr ⟨pp,pg,gs.1.ne'⟩))).2.2.symm) pq
 have sm p (hg:p∈g.primeFactors):p<Z:=(primes p (gs.2 p hg)).2.1
 have ft:=mem_Icc.mp hh
 have zt:=zg.trans (gh.trans freqBound)
 have tn:11≤k^100:=by have n:=Nat.pow_le_pow_right (n:=k) (by omega) (by decide:1≤100);simp only [pow_one] at n;omega
 have lx:=Real.log_natCast_nonneg X
 have R:=sum_labelled_populated (l:=modeRows sep i) (Q:=Q) (b:=b) (X:=X) (cols i)
    (fun u e=>mediumRowTerm (M u*g) X i.val h (crt u g a) e) zp size K K0
    (fun _ _=>filter_subset ..) (by
     intro u hu _ dx card
     have dp:0<D u:=(mem_filter.mp hu).2.1.ne_zero.bot_lt
     have c:=row_charges (k:=k) (m:=Q*g) (B:=B) (h:=h) (by omega:2≤t) (by omega) (rfl:X=t^(600*k^100)) x8
       (by simpa only [pow_two] using Nat.mul_le_mul qt gt) (Nat.mul_pos (Nat.mul_pos qp gs.1) dp) dx card ft.2 hp
     cases sep with
     | false =>
       have u1:modeRows false i u:=(mem_filter.mp hu).2.2.2.2
       have w:=medium_weighted_saving i u a (by omega:2≤t) tn (by omega) kz zt bt qt gt ft.1 (ft.2.trans freqBound)
          qp bp gs.1 qg sm (modeRows false i) hu u1 (i.isLt.le.trans kx)
       apply le_trans _ (div_le_div_of_nonneg_right c.1 (Nat.cast_nonneg _))
       simpa only [cols,modeLo,modeHi,modeCols,Bool.false_eq_true,if_false,and_true] using w
     | true =>
       have zT:Z≤t^600:=zt.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (n:=t) (by omega) (by decide:1≤600))
       have w:=separated_weighted_saving (U:=t^(202*k^100)) i u a hu (by omega) (by omega) kt qt gt ft.1
          (ft.2.trans freqBound) qp bp gs.1 (pow_pos (by omega) _) (i.isLt.le.trans kx) zT qg sm
       apply le_trans _ (div_le_div_of_nonneg_right c.2 (Nat.cast_nonneg _))
       simpa only [cols,modeLo,modeHi,modeCols,if_true] using w)
 have log2:1+log (2*X:ℕ)≤3*log (X:ℝ):=by
   have x8':8≤X:=x8
   have big:2*X≤X^2:=by rw [pow_two];exact Nat.mul_le_mul_right X (by omega)
   have b:=Real.log_le_log (by positivity:0<((2*X:ℕ):ℝ)) (by exact_mod_cast big:((2*X:ℕ):ℝ)≤(X:ℝ)^2)
   rw [Real.log_pow] at b
   norm_num only [Nat.cast_ofNat] at b
   have l:=Real.log_le_log (by norm_num:0<(2:ℝ)^3) (by exact_mod_cast x8:(2:ℝ)^3≤X)
   rw [Real.log_pow] at l
   norm_num only [Nat.cast_ofNat] at l
   linarith [Real.log_two_gt_d9]
 apply R.trans
 calc _≤(K*((2^A)^k:ℕ))*(3*log X):=by gcongr
      _=_:=by dsimp [C,K,rowCharge,δ];ring
end Erdos387H2

open Erdos387H2 Erdos387 S9 Filter Real Finset in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1.H2:=by
 apply h2_of_medium_separated
 intro B bp
 filter_upwards [two_mode_budgets,iH,hL 1 1 1 (by norm_num) (by norm_num),fd 12] with k budget freq level hk
 intro γ Q w b qp kw lw qc low g _ pg prog
 have lp:0<aZ k:=zX _
 have med:=medium_sixteenth_of_modes k Q b B w qp (by omega) hk kw lw (aZ k) lp
 have sep:=separated_quarter_of_modes k Q b B w qp (by omega) hk kw lw (aZ k) lp
 have tN:Tendsto (fun N:ℕ=>2^N) atTop atTop:=GE (by decide)
 apply tN.eventually (p:=fun t:ℕ=>let X:=t^(600*k^100);let P:=(Ico (w+1) ⌈(X:ℝ)^((3:ℝ)^k)⁻¹⌉₊).filter Nat.Prime;mediumSeparatedCounts B k t g ((io X Q b k (P.sort (·≥·))).filter fun n=>Squarefree (n.choose k)))
 have xp:Tendsto (fun t:ℕ=>t^(600*k^100)) atTop atTop:=tendsto_pow_atTop (by positivity)
 have zr:=((tendsto_rpow_atTop (by positivity:0<((3:ℝ)^k)⁻¹)).comp tendsto_natCast_atTop_atTop).comp xp
 filter_upwards [budget Q b B _ qp (by omega) lp,freq,xp.eventually level,xp.eventually med,
   xp.eventually sep,xp.eventually low,zr.eventually_gt_atTop (w:ℝ),xp.eventually_ge_atTop k,
   eventually_ge_atTop (8*B+2)] with t modes freq cut medium separated density wz kx tb
 intro X P
 let z:=(X:ℝ)^((3:ℝ)^k)⁻¹
 let Z:=⌈z⌉₊
 let d:=P.sort (·≥·)
 let S:=(io X Q b k d).filter fun n=>Squarefree (n.choose k)
 let G:=Z^(400*k^2+2)
 let H:=G^4
 let U:=t^(202*k^100)
 let L:=t^(303*k^100)
 let W:=t^(300*k^99)
 let V:=t^(600*k^96)
 let T:=t^600
 have mem p:p∈d↔p∈P:=Fv _
 have pr p (hp:p∈d):p.Prime∧w<p∧(p:ℝ)<z∧Q.Coprime p:=by
   obtain ⟨inside,pp⟩:=mem_filter.mp ((mem p).mp hp)
   obtain ⟨l,u⟩:=mem_Ico.mp inside
   exact ⟨pp,l,zQ.mp u,qc p pp l⟩
 have nd:=P.sort_nodup (·≥·)
 have eq:Ck k d=∏p∈P,(1-(k:ℝ)/p):=by rw[dM _ _ nd];congr 1;ext p;exact Ba.trans (mem p)
 have den:=density.2
 change aZ k/(log X)^k≤∏p∈P,(1-(k:ℝ)/p)∧_ at den
 rw [←eq] at den
 have wind:S⊆Ioc X (2*X):=by intro n hn;exact(mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
 have rough n (hn:n∈S):∀p∈d,¬n%p<k:=(mem_filter.mp (mem_filter.mp hn).1).2
 have spec n (hn:n∈S):k≤n∧n≡b [MOD Q]∧Squarefree (n.choose k)∧bh Z (n.choose k)∧∀j:Fin k,g j∣n-j:=by
   have c:=mem_filter.mp (density.1 hn)
   have m:=kx.trans_lt (mem_Ioc.mp c.1).1
   exact ⟨m.le,(mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).2,(mem_filter.mp hn).2,
     fun p pp small dv=>(zQ.mp small).not_ge (c.2.2 p pp dv),(prog n m c.2.1).1⟩
 have wz':(w:ℝ)<z:=wz
 have wzN:w<Z:=by exact_mod_cast wz'.trans_le (Nat.le_ceil z)
 have zp:1<Z:=by omega
 have avoid p (pp:p.Prime) (up:Z≤p):Q.Coprime p:=qc p pp (wzN.trans_le up)
 have sz:2*X≤Z^(3^k+1):=by
   have pos:0<(X:ℝ):=by exact_mod_cast (pow_pos (by omega:0<t) (600*k^100))
   have c:=pow_le_pow_left₀ (Real.rpow_nonneg pos.le _) (Nat.le_ceil z) (3^k)
   have e:z^(3^k:ℕ)=(X:ℝ):=by dsimp only [z];rw[←Ay,←Am pos.le];simp
   rw [e] at c;rw [pow_succ,Nat.mul_comm 2 X];exact Nat.mul_le_mul (by exact_mod_cast c) (by omega)
 have small:2*H*B≤X:=by
   calc _=H*(2*B):=by ring
        _≤t*t:=Nat.mul_le_mul freq (by omega)
        _=t^2:=(pow_two _).symm
        _≤_:=Nat.pow_le_pow_right (by omega) (by have :=Nat.one_le_pow 100 k (by omega);omega)
 have pw {n:ℕ} (np:1≤n):t≤t^n:=by simpa only [pow_one] using Nat.pow_le_pow_right (n:=t) (by omega) np
 have wu:t≤W:=pw (by have :=Nat.one_le_pow 99 k (by omega);omega)
 have uu:t≤U:=pw (by have :=Nat.one_le_pow 100 k (by omega);omega)
 have order:=kd (pairwise_sort P (·≥·)) nd
 have budget':=modes d (Ck k d) S.card (by omega:k≤Z) zp sz
   (fun p hp=>⟨(pr p hp).1,zQ.mpr (pr p hp).2.2.1,(pr p hp).2.2.2⟩) order den.1 den.2
 have gp:0<G:=pow_pos (by omega:0<Z) _
 constructor
 · apply medium U L G d S g gp wz' cut.1 cut.2.1 small (by omega) order pr avoid den.1 den.2 pg wind rough spec
   simpa only [modeWindow,modeLo,modeHi,modeRows,modeCols,Bool.false_eq_true,if_false,and_true] using (budget' false).le
 · have q:=separated T U W V G d S g gp wz' cut.1 cut.2.1 small (by omega) (by omega) order pr avoid den.1 den.2 pg wind rough spec
   have h:=budget' true
   simp only [modeWindow,modeLo,modeHi,modeRows,modeCols,if_true,true_and] at h
   have shrink (x s:ℝ) (p:0≤x) (b:64*x<s):16*x ≤ s:=by linarith
   apply lt_of_le_of_lt _ (q (shrink _ _ (by unfold Erdos387.Kloosterman.allocationLowModes;positivity) (by simpa only [separatedRows,T,U,W,V] using h)))
   apply Nat.mul_le_mul_left
   apply card_le_card
   intro n hn
   obtain ⟨ns,u,a,l,f,r,dec,i,j,hit⟩:=mem_filter.mp hn
   exact mem_filter.mpr ⟨ns,i,u,a,l,f,r,dec,j,hit⟩
