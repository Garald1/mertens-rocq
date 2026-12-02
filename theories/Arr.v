(* Arr.v — loops of pointwise array updates, and a general invariant rule for loops. *)
From Stdlib Require Import ZArith Lia List Uint63 ZifyUint63 PArray.
From Mertens Require Import Kernel Loop.
Import ListNotations.
Open Scope Z_scope.

(* invariant rule for zfold over a progression *)
Lemma zfold_inv {A} (f : int -> A -> A) n : forall (P : Z -> A -> Prop) j st x,
  P 0 x ->
  (forall k y, 0 <= k < Z.of_nat n -> P k y -> P (k + 1) (f (of_Z (j + k * st)) y)) ->
  P (Z.of_nat n) (zfold f (zrng n j st) x).
Proof.
  induction n as [|n IH]; intros P j st x H0 Hs; [exact H0|].
  cbn [zrng]. rewrite zfold_cons.
  set (Q := fun k y => P (k + 1) y).
  replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
  apply (IH Q (j + st) st); unfold Q.
  - replace (of_Z j) with (of_Z (j + 0 * st)) by (f_equal; lia). apply Hs; [lia|exact H0].
  - intros k y Hk Hy. replace (j + st + k * st) with (j + (k + 1) * st) by ring.
    apply Hs; [lia|exact Hy].
Qed.

Lemma of_Z_phi (i : Z) : 0 <= i < wB63 -> φ (of_Z i) = i.
Proof. intro H. rewrite of_Z_spec, Z.mod_small; [lia|]. rewrite wB_eq; lia. Qed.

Lemma length_le (a : array int) : φ (length a) <= 4194303.
Proof. pose proof (leb_length _ a) as H. apply leb_spec in H. exact H. Qed.

(* pointwise updates over a list of distinct in-range indices *)
Lemma setlist_get (g : int -> int -> int) (f : int -> array int -> array int) (l : list Z) :
  (forall i a, f i a = a.[i <- g i a.[i]]) -> forall (a : array int) (m : int),
  NoDup l -> (forall i, In i l -> 0 <= i < φ (length a)) ->
  (zfold f l a).[m] = (if in_dec Z.eq_dec (φ m) l then g m a.[m] else a.[m])
  /\ length (zfold f l a) = length a.
Proof.
  intro Hf. induction l as [|i l IH]; intros a m Hnd Hr; [simpl; auto|].
  rewrite zfold_cons, Hf. inversion Hnd as [|? ? Hni Hnd']; subst.
  assert (Hi : 0 <= i < φ (length a)) by (apply Hr; left; auto).
  pose proof (length_le a).
  assert (Hphi : φ (of_Z i) = i) by (apply of_Z_phi; unfold wB63; lia).
  destruct (IH (a.[of_Z i <- g (of_Z i) a.[of_Z i]]) m Hnd') as [IHg IHl].
  { intros i' Hi'. rewrite length_set. apply Hr. right; auto. }
  rewrite IHg, IHl, length_set. split; [|auto].
  destruct (in_dec Z.eq_dec (φ m) l) as [Hin|Hnin]; destruct (in_dec Z.eq_dec (φ m) (i :: l)) as [Hin'|Hnin'].
  - assert (m <> of_Z i) by (intro; subst; rewrite Hphi in Hin; contradiction).
    rewrite get_set_other; auto.
  - exfalso; apply Hnin'; right; auto.
  - destruct Hin' as [Heq|]; [|contradiction].
    assert (m = of_Z i) by (apply to_Z_inj; rewrite Hphi; auto). subst m.
    rewrite get_set_same; auto. apply ltb_spec. lia.
  - assert (m <> of_Z i) by (intro; subst; apply Hnin'; left; auto).
    rewrite get_set_other; auto.
Qed.

Lemma zrng_nodup n j st : 0 < st -> NoDup (zrng n j st).
Proof.
  intro Hst. revert j; induction n as [|n IH]; intro j; cbn [zrng]; constructor; auto.
  rewrite in_zrng. intros [k [Hk E]]. lia.
Qed.

Lemma in_zrng_cnt i j st stop : 0 < st ->
  In i (zrng (Z.to_nat (cnt j st stop)) j st) <-> j <= i < stop /\ (i - j) mod st = 0.
Proof.
  intro Hst. rewrite in_zrng. split.
  - intros [k [Hk ->]]. destruct (Z.ltb_spec j stop) as [Hj|Hj].
    + pose proof (cnt_spec j st stop Hst Hj). rewrite Z2Nat.id in Hk by lia.
      split; [nia|]. replace (j + k * st - j) with (k * st) by ring. apply Z.mod_mul; lia.
    + rewrite cnt_ge in Hk by lia. simpl in Hk. lia.
  - intros [[H1 H2] H3]. pose proof (cnt_spec j st stop Hst ltac:(lia)) as [Hp [Ha Hb]].
    pose proof (Z.div_mod (i - j) st ltac:(lia)) as E. rewrite H3, Z.add_0_r in E.
    exists ((i - j) / st). rewrite Z2Nat.id by lia. split; [split|].
    + apply Z.div_pos; lia.
    + assert (~ cnt j st stop <= (i - j) / st); [|lia]. intro. nia.
    + lia.
Qed.

(* a loop of pointwise updates: get and length *)
Lemma setloop (g : int -> int -> int) (f : int -> array int -> array int) j step stop (a : array int) m :
  (forall i a, f i a = a.[i <- g i a.[i]]) ->
  0 < φ step -> 4 * φ stop + 16 * φ step < wB63 -> φ stop <= 2 ^ 42 * φ step ->
  φ stop <= φ (length a) ->
  (loop f j step stop a).[m] =
    (if (φ j <=? φ m) && (φ m <? φ stop) && ((φ m - φ j) mod φ step =? 0)
     then g m a.[m] else a.[m])
  /\ length (loop f j step stop a) = length a.
Proof.
  intros Hf Hst Hov Hcap Hlen.
  rewrite loop_spec by auto.
  destruct (setlist_get g f (zrng (Z.to_nat (cnt (φ j) (φ step) (φ stop))) (φ j) (φ step)) Hf a m)
    as [Hg Hl].
  - apply zrng_nodup; auto.
  - intros i Hi. apply in_zrng_cnt in Hi; [|auto]. pose proof (phi_bnd j). lia.
  - split; [|auto]. rewrite Hg.
    destruct (in_dec _ _ _) as [Hin|Hnin].
    + apply in_zrng_cnt in Hin; [|auto].
      destruct Hin as [[H1 H2] H3].
      destruct (Z.leb_spec (φ j) (φ m)); [|lia]. destruct (Z.ltb_spec (φ m) (φ stop)); [|lia].
      rewrite H3. reflexivity.
    + destruct (Z.leb_spec (φ j) (φ m)); destruct (Z.ltb_spec (φ m) (φ stop));
        destruct (Z.eqb_spec ((φ m - φ j) mod φ step) 0); simpl; auto.
      exfalso. apply Hnin. apply in_zrng_cnt; auto.
Qed.
