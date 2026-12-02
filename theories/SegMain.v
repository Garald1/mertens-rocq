(* SegMain.v — the segment theorem: after sieving with the primes of Pr, every entry of
   segment np ps s satisfies Ent (the primes >= 17 of Pr and 2..13 as multiplier list,
   all of Pr and 2, 3 as square-kill list). *)
From Stdlib Require Import ZArith Lia List Uint63 ZifyUint63 PArray Znumtheory.
From Mertens Require Import Kernel Loop Arr Sieve Ent Segment.
Import ListNotations.
Open Scope Z_scope.

Lemma length_pattern : length pattern = L.
Proof.
  rewrite pattern_eq.
  destruct (setloop (fun j _ => pat_entry j) pat_set 0 1 L (make L 0)%uint63 0) as [_ Hl].
  - reflexivity.
  - change (φ 1) with 1; lia.
  - rewrite phiL; change (φ 1) with 1; unfold wB63; lia.
  - rewrite phiL; change (φ 1) with 1; lia.
  - rewrite length_make_small; rewrite phiL; lia.
  - rewrite Hl. apply length_make_small. rewrite phiL; lia.
Qed.

Lemma firstn_snoc {A} (l : list A) k d : (k < List.length l)%nat ->
  firstn (S k) l = firstn k l ++ [nth k l d].
Proof.
  revert k; induction l as [|x l IH]; intros k Hk; [simpl in Hk; lia|].
  destruct k as [|k]; [reflexivity|].
  rewrite firstn_cons. change (firstn (S k) (x :: l)) with (x :: firstn k l).
  rewrite IH by (simpl in Hk; lia). reflexivity.
Qed.

Lemma prodS_ext l n m : (forall p, In p l -> n mod p = m mod p) -> prodS l n = prodS l m.
Proof.
  induction l as [|p l IH]; intro H; cbn [prodS]; [reflexivity|].
  rewrite (H p (or_introl eq_refl)), IH; [reflexivity|]. intros; apply H; right; auto.
Qed.

Lemma cntS_ext l n m : (forall p, In p l -> n mod p = m mod p) -> cntS l n = cntS l m.
Proof.
  induction l as [|p l IH]; intro H; cbn [cntS]; [reflexivity|].
  rewrite (H p (or_introl eq_refl)), IH; [reflexivity|]. intros; apply H; right; auto.
Qed.

(* the multiplier of an entry is bounded by n *)
Lemma ent_bound p Sm Sk n e : Ent Sm Sk n e -> In 2 Sk -> NoDup (p :: Sm) ->
  (forall q, In q (p :: Sm) -> prime q) -> n mod p = 0 -> 0 <= n ->
  0 <= p * (e - e mod 2) <= 2 * n.
Proof.
  intros [[Hk He]|[Hk He]] H2 Hnd Hpr Hp Hn.
  - assert (E : e - e mod 2 = 0) by (destruct He as [-> | ->]; reflexivity). rewrite E. lia.
  - assert (Hp2 : 2 <= p) by (apply prime_ge_2, Hpr; left; auto).
    assert (HP : 1 <= prodS Sm n)
      by (apply prodS_pos; intros q Hq; apply prime_ge_2, Hpr; right; auto).
    assert (Hc : 0 <= cntS Sm n mod 2 < 2) by (apply Z.mod_pos_bound; lia).
    assert (Hm : e mod 2 = cntS Sm n mod 2).
    { rewrite He. replace (2 * prodS Sm n + cntS Sm n mod 2) with (cntS Sm n mod 2 + prodS Sm n * 2) by ring.
      rewrite Z_mod_plus_full. apply Z.mod_mod; lia. }
    rewrite Hm, He. replace (2 * prodS Sm n + cntS Sm n mod 2 - cntS Sm n mod 2) with (2 * prodS Sm n) by ring.
    assert (Hn0 : n <> 0).
    { intro E. apply Hk. exists 2. split; [auto|]. rewrite E. reflexivity. }
    pose proof (prodS_div (p :: Sm) n Hnd Hpr) as Hd. cbn [prodS] in Hd.
    rewrite Hp in Hd. cbn in Hd.
    apply Z.divide_pos_le in Hd; [|lia]. nia.
Qed.

Section Seg.
Variable Pr : list Z.
Variables (np : int) (ps : array int) (s : int).
Hypothesis HPr : forall p, In p Pr -> prime p /\ 5 <= p <= 2000000.
Hypothesis HNd : NoDup Pr.
Hypothesis Hnp : φ np = Z.of_nat (List.length Pr).
Hypothesis Hnpb : φ np <= 2000000.
Hypothesis Hps : forall t, 0 <= t < φ np -> φ ps.[of_Z t] = nth (Z.to_nat t) Pr 0.
Hypothesis Hs : φ s mod 180180 = 0.
Hypothesis Hsb : φ s + 1441440 <= 2 ^ 50.

Definition Smk (k : nat) : list Z := rev (filter (fun p => 17 <=? p) (firstn k Pr)) ++ pl.
Definition Skk (k : nat) : list Z := rev (firstn k Pr) ++ [2; 3].

Definition segInv (k : nat) (a : array int) : Prop :=
  length a = L /\ forall j, 0 <= φ j < φ L -> Ent (Smk k) (Skk k) (φ s + φ j) (φ a.[j]).

Lemma in_firstn_Pr k p : In p (firstn k Pr) -> prime p /\ 5 <= p <= 2000000.
Proof. intro H. apply HPr. rewrite <- (firstn_skipn k Pr). apply in_or_app; left; auto. Qed.

Lemma Smk_ok k : NoDup (Smk k) /\ forall q, In q (Smk k) -> prime q.
Proof.
  unfold Smk. split.
  - apply NoDup_app.
    + apply NoDup_rev, NoDup_filter. rewrite <- (firstn_skipn k Pr) in HNd.
      eapply NoDup_app_remove_r; eauto.
    + unfold pl. repeat constructor; simpl; intuition lia.
    + intros a Ha Hb. apply in_rev in Ha. apply filter_In in Ha as [_ Ha]. apply Z.leb_le in Ha.
      unfold pl in Hb. simpl in Hb. lia.
  - intros q Hq. apply in_app_or in Hq as [Hq|Hq].
    + apply in_rev, filter_In in Hq as [Hq _]. apply in_firstn_Pr in Hq. tauto.
    + unfold pl in Hq. simpl in Hq.
      destruct Hq as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; apply prime_alt; split; try lia;
        intros n Hn Hd; apply Z.mod_divide in Hd; try lia;
        assert (n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8 \/ n = 9 \/ n = 10
                \/ n = 11 \/ n = 12) by lia; intuition (subst; discriminate).
Qed.

Lemma n_mod (j : int) d : (d | 180180) -> 0 < d ->
  (φ s + φ j) mod d = (φ j mod 180180) mod d.
Proof.
  intros Hd Hd0. rewrite Z.mod_mod_divide by auto.
  assert (E : φ s = 180180 * (φ s / 180180)) by (pose proof (Z.div_mod (φ s) 180180); lia).
  destruct Hd as [t Ht].
  rewrite E. replace (180180 * (φ s / 180180) + φ j) with (φ j + (φ s / 180180 * t) * d) by (rewrite Ht; ring).
  apply Z_mod_plus_full.
Qed.

Lemma pl_div p : In p pl -> (p | 180180) /\ 0 < p.
Proof.
  unfold pl; simpl. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; split; try lia;
    apply Z.mod_divide; try lia; reflexivity.
Qed.

Lemma segInv_0 : segInv 0 (copy pattern).
Proof.
  split; [rewrite length_copy; apply length_pattern|].
  intros j Hj. rewrite get_copy.
  rewrite (pattern_get j Hj), pat_entry_ok.
  set (r := φ j mod 180180). set (n := φ s + φ j).
  assert (H4 : n mod 4 = r mod 4) by (apply n_mod; [exists 45045; reflexivity|lia]).
  assert (H9 : n mod 9 = r mod 9) by (apply n_mod; [exists 20020; reflexivity|lia]).
  assert (HP : prodS pl n = prodS pl r /\ cntS pl n = cntS pl r).
  { split; [apply prodS_ext|apply cntS_ext]; intros p Hp; destruct (pl_div p Hp); apply n_mod; auto. }
  unfold pat_expected, Smk, Skk, Ent, killed. cbn [firstn filter rev app].
  rewrite <- H4, <- H9, <- (proj1 HP), <- (proj2 HP).
  destruct (Z.eqb_spec (n mod 4) 0) as [E4|E4]; [|destruct (Z.eqb_spec (n mod 9) 0) as [E9|E9]]; simpl.
  - left. split; [|auto]. exists 2; simpl; auto.
  - left. split; [|auto]. exists 3; simpl; auto.
  - right. split; [|reflexivity]. intros [p [Hp Hd]]. simpl in Hp.
    destruct Hp as [<-|[<-|[]]]; simpl in Hd; auto.
Qed.

(* ---- the upd stage ---- *)
Lemma upd_stage Sm Sk (pi : int) (a : array int) :
  17 <= φ pi <= 2000000 -> NoDup (φ pi :: Sm) -> (forall q, In q (φ pi :: Sm) -> prime q) -> In 2 Sk ->
  length a = L -> (forall j, 0 <= φ j < φ L -> Ent Sm Sk (φ s + φ j) (φ a.[j])) ->
  let a' := loop (upd pi) (first s pi) pi L a in
  length a' = L /\ forall j, 0 <= φ j < φ L -> Ent (φ pi :: Sm) Sk (φ s + φ j) (φ a'.[j]).
Proof.
  intros Hp Hnd Hpr H2 Hl HE a'.
  assert (Hc1 : 0 < φ pi) by lia.
  assert (Hc2 : 4 * φ L + 16 * φ pi < wB63) by (rewrite phiL; unfold wB63; lia).
  assert (Hc3 : φ L <= 2 ^ 42 * φ pi) by (rewrite phiL; lia).
  assert (Hc4 : φ L <= φ (length a)) by (rewrite Hl; lia).
  pose (g := fun (_ : int) (e : int) => (pi * (e - (e land 1)) + (1 - (e land 1)))%uint63).
  assert (Hf : forall i b, upd pi i b = b.[i <- g i b.[i]]) by reflexivity.
  split.
  - destruct (setloop g (upd pi) (first s pi) pi L a 0 Hf Hc1 Hc2 Hc3 Hc4) as [_ HL].
    unfold a'. rewrite HL; auto.
  - intros j Hj.
    assert (Hj0 : 0 <= φ j) by lia.
    assert (Hjb : (φ j <? φ L) = true) by (apply Z.ltb_lt; lia).
    assert (Hn0 : 0 <= φ s + φ j) by (pose proof (phi_bnd s); lia).
    assert (Hnb : φ s + φ j < 2 ^ 50) by (pose proof phiL; pose proof Hsb; lia).
    pose proof (first_spec s pi (φ j) Hc1 Hj0) as Hfs.
    pose proof (upd_ent (φ pi) Sm Sk (φ s + φ j) (φ a.[j]) ltac:(lia)
                  ltac:(intros q Hq; apply prime_ge_2, Hpr; right; auto) (HE j Hj)) as HU.
    pose proof (ent_bound (φ pi) Sm Sk (φ s + φ j) (φ a.[j]) (HE j Hj) H2 Hnd Hpr) as HB.
    destruct (setloop g (upd pi) (first s pi) pi L a j Hf Hc1 Hc2 Hc3 Hc4) as [Hg _].
    unfold a'. rewrite Hg, Hjb, Bool.andb_true_r.
    destruct (Z.eqb_spec ((φ s + φ j) mod φ pi) 0) as [E|E].
    + rewrite (proj2 Hfs E). unfold g. rewrite upd_val; [exact HU|].
      specialize (HB E Hn0). unfold wB63; lia.
    + destruct ((φ (first s pi) <=? φ j) && ((φ j - φ (first s pi)) mod φ pi =? 0)) eqn:Ec.
      * exfalso. apply E, Hfs. first [exact Ec | reflexivity].
      * exact HU.
Qed.

(* ---- the kill stage ---- *)
Lemma kill_stage Sm Sk (pi : int) (a : array int) :
  2 <= φ pi <= 2000000 ->
  length a = L -> (forall j, 0 <= φ j < φ L -> Ent Sm Sk (φ s + φ j) (φ a.[j])) ->
  let a' := loop kill (first s (pi * pi)) (pi * pi) L a in
  length a' = L /\ forall j, 0 <= φ j < φ L -> Ent Sm (φ pi :: Sk) (φ s + φ j) (φ a'.[j]).
Proof.
  intros Hp Hl HE a'.
  assert (Hq : φ (pi * pi) = φ pi * φ pi) by (apply mul_nov; unfold wB63; nia).
  assert (Hc1 : 0 < φ (pi * pi)) by nia.
  assert (Hc2 : 4 * φ L + 16 * φ (pi * pi) < wB63) by (rewrite phiL, Hq; unfold wB63; nia).
  assert (Hc3 : φ L <= 2 ^ 42 * φ (pi * pi)) by (rewrite phiL; lia).
  assert (Hc4 : φ L <= φ (length a)) by (rewrite Hl; lia).
  pose (g := fun (_ : int) (_ : int) => 0%uint63).
  assert (Hf : forall i b, kill i b = b.[i <- g i b.[i]]) by reflexivity.
  split.
  - destruct (setloop g kill (first s (pi * pi)) (pi * pi) L a 0 Hf Hc1 Hc2 Hc3 Hc4) as [_ HL].
    unfold a'. rewrite HL; auto.
  - intros j Hj.
    assert (Hj0 : 0 <= φ j) by lia.
    assert (Hjb : (φ j <? φ L) = true) by (apply Z.ltb_lt; lia).
    pose proof (first_spec s (pi * pi) (φ j) Hc1 Hj0) as Hfs. rewrite Hq in Hfs.
    pose proof (kill_ent (φ pi) Sm Sk (φ s + φ j) (φ a.[j]) (HE j Hj)) as HK.
    destruct (setloop g kill (first s (pi * pi)) (pi * pi) L a j Hf Hc1 Hc2 Hc3 Hc4) as [Hg _].
    unfold a'. rewrite Hg, Hjb, Bool.andb_true_r. rewrite Hq.
    destruct (Z.eqb_spec ((φ s + φ j) mod (φ pi * φ pi)) 0) as [E|E].
    + rewrite (proj2 Hfs E). exact HK.
    + destruct ((φ (first s (pi * pi)) <=? φ j) && ((φ j - φ (first s (pi * pi))) mod (φ pi * φ pi) =? 0)) eqn:Ec.
      * exfalso. apply E, Hfs. first [exact Ec | reflexivity].
      * exact HK.
Qed.

Lemma segInv_step k a : (k < List.length Pr)%nat -> segInv k a ->
  segInv (S k) (sieve_prime ps s (of_Z (Z.of_nat k)) a).
Proof.
  intros Hk [Hl HE].
  set (p := nth k Pr 0).
  assert (Hpi : φ ps.[of_Z (Z.of_nat k)] = p).
  { rewrite Hps by lia. rewrite Nat2Z.id. reflexivity. }
  assert (HpP : In p Pr) by (apply nth_In; auto).
  destruct (HPr p HpP) as [Hpp Hpb].
  assert (Hfs : firstn (S k) Pr = firstn k Pr ++ [p]) by (apply firstn_snoc; auto).
  assert (HSk : Skk (S k) = p :: Skk k) by (unfold Skk; rewrite Hfs, rev_app_distr; reflexivity).
  assert (HnotIn : ~ In p (firstn k Pr)).
  { intro Hin. rewrite <- (firstn_skipn (S k) Pr), Hfs, <- app_assoc in HNd.
    apply NoDup_remove_2 in HNd. apply HNd, in_or_app; left; auto. }
  unfold sieve_prime. cbv zeta.
  set (pi := ps.[of_Z (Z.of_nat k)]) in *.
  assert (H2 : In 2 (Skk k)) by (unfold Skk; apply in_or_app; right; left; auto).
  destruct (17 <=? pi)%uint63 eqn:H17.
  - assert (H17' : 17 <= p) by (rewrite <- Hpi; apply leb_spec in H17; exact H17).
    assert (HSm : Smk (S k) = p :: Smk k).
    { unfold Smk. rewrite Hfs, filter_app. cbn [filter]. rewrite (proj2 (Z.leb_le 17 p) H17').
      rewrite rev_app_distr. reflexivity. }
    destruct (Smk_ok (S k)) as [Hnd Hpr]. rewrite HSm, <- Hpi in Hnd, Hpr.
    destruct (upd_stage (Smk k) (Skk k) pi a ltac:(lia) Hnd Hpr H2 Hl HE) as [Hl1 HE1].
    destruct (kill_stage _ _ pi _ ltac:(lia) Hl1 HE1) as [Hl2 HE2].
    split; [exact Hl2|]. rewrite HSm, HSk, <- Hpi. exact HE2.
  - assert (H17' : p < 17) by (rewrite <- Hpi; apply leb_false in H17; change (φ 17) with 17 in H17; lia).
    assert (HSm : Smk (S k) = Smk k).
    { unfold Smk. rewrite Hfs, filter_app. cbn [filter]. rewrite (proj2 (Z.leb_gt 17 p) H17').
      rewrite app_nil_r. reflexivity. }
    destruct (kill_stage _ _ pi _ ltac:(lia) Hl HE) as [Hl2 HE2].
    split; [exact Hl2|]. rewrite HSm, HSk, <- Hpi. exact HE2.
Qed.

Theorem segment_spec : segInv (List.length Pr) (segment np ps s).
Proof.
  unfold segment.
  assert (h1 : 0 < φ 1) by (apply Z.ltb_lt; vm_compute; reflexivity).
  assert (h2 : 4 * φ np + 16 * φ 1 < wB63) by (change (φ 1) with 1; unfold wB63; lia).
  assert (h3 : φ np <= 2 ^ 42 * φ 1) by (change (φ 1) with 1; lia).
  rewrite (loop_spec _ 0 1 np _ h1 h2 h3).
  assert (Hc : Z.to_nat (cnt (φ 0) (φ 1) (φ np)) = List.length Pr).
  { change (φ 0) with 0. change (φ 1) with 1. unfold cnt.
    destruct (Z.ltb_spec 0 (φ np)); [|lia].
    replace (φ np - 0 + 1 - 1) with (φ np) by ring. rewrite Z.div_1_r, Hnp, Nat2Z.id. reflexivity. }
  rewrite Hc.
  pose (P := fun (k : Z) (a : array int) => segInv (Z.to_nat k) a).
  match goal with |- segInv _ ?x =>
    enough (H : P (Z.of_nat (List.length Pr)) x) by (unfold P in H; rewrite Nat2Z.id in H; exact H) end.
  apply zfold_inv; unfold P.
  - exact segInv_0.
  - intros k y Hk Hy. change (φ 0) with 0. change (φ 1) with 1.
    replace (0 + k * 1) with (Z.of_nat (Z.to_nat k)) by lia.
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    apply segInv_step; [lia|exact Hy].
Qed.

End Seg.
