(* Loop.v — iter, grow and loop are folds over arithmetic progressions. *)
From Stdlib Require Import ZArith Lia List Uint63 ZifyUint63.
From Mertens Require Import Kernel.
Import ListNotations.
Open Scope Z_scope.

(* j, j+st, ..., n terms *)
Fixpoint zrng (n : nat) (j st : Z) : list Z :=
  match n with O => [] | S n => j :: zrng n (j + st) st end.

Lemma zrng_app m n j st : zrng (m + n) j st = zrng m j st ++ zrng n (j + Z.of_nat m * st) st.
Proof.
  revert j; induction m as [|m IH]; intro j; cbn [zrng Nat.add app].
  - replace (j + Z.of_nat 0 * st) with j by lia. reflexivity.
  - rewrite IH. replace (j + st + Z.of_nat m * st) with (j + Z.of_nat (S m) * st) by lia.
    reflexivity.
Qed.

Lemma in_zrng n j st i : In i (zrng n j st) <-> exists k, 0 <= k < Z.of_nat n /\ i = j + k * st.
Proof.
  revert j; induction n as [|n IH]; intro j; cbn [zrng In].
  - split; [tauto|]. intros [k Hk]; lia.
  - rewrite IH. split.
    + intros [<-|[k Hk]]; [exists 0; lia|exists (k + 1); lia].
    + intros [k [Hk ->]]. destruct (Z.eq_dec k 0) as [->|Hk0]; [left; lia|right].
      exists (k - 1); split; lia.
Qed.

(* number of terms of j, j+st, ... below stop *)
Definition cnt (j st stop : Z) : Z := if j <? stop then (stop - j + st - 1) / st else 0.

Lemma cnt_spec j st stop : 0 < st -> j < stop ->
  0 < cnt j st stop /\ j + (cnt j st stop - 1) * st < stop <= j + cnt j st stop * st.
Proof.
  intros Hst Hj. unfold cnt. destruct (Z.ltb_spec j stop); [|lia].
  set (u := stop - j + st - 1).
  pose proof (Z.div_mod u st ltac:(lia)). pose proof (Z.mod_pos_bound u st Hst).
  set (q := u / st) in *. set (r := u mod st) in *. nia.
Qed.

Lemma cnt_unique j st stop c : 0 < st -> 0 <= c ->
  (j + (c - 1) * st < stop \/ c = 0) -> stop <= j + c * st -> (j < stop -> 0 < c) ->
  c = cnt j st stop.
Proof.
  intros Hst Hc H1 H2 H3. destruct (Z.ltb_spec j stop) as [Hj|Hj].
  - pose proof (cnt_spec j st stop Hst Hj) as [Hp [Ha Hb]].
    destruct H1 as [H1|H1]; [|lia].
    set (c' := cnt j st stop) in *.
    assert (~ c < c') by (intro; nia). assert (~ c' < c) by (intro; nia). lia.
  - unfold cnt. destruct (Z.ltb_spec j stop); [lia|].
    destruct H1 as [H1|H1]; [|lia]. destruct (Z.eq_dec c 0); [lia|]. nia.
Qed.

Lemma cnt_ge j st stop : j >= stop -> cnt j st stop = 0.
Proof. intros. unfold cnt. destruct (Z.ltb_spec j stop); lia. Qed.

Lemma cnt_shift j st stop m : 0 < st -> 0 <= m -> m <= cnt j st stop ->
  cnt (j + m * st) st stop = cnt j st stop - m.
Proof.
  intros Hst Hm Hmc. destruct (Z.ltb_spec j stop) as [Hj|Hj].
  - pose proof (cnt_spec j st stop Hst Hj) as [Hp [Ha Hb]].
    set (c := cnt j st stop) in *.
    symmetry; apply cnt_unique; [lia|lia| | | ].
    + destruct (Z.eq_dec m c); [right; lia|left; nia].
    + nia.
    + intro. destruct (Z.eq_dec m c) as [E|E]; [subst m; nia|lia].
  - rewrite cnt_ge in Hmc by lia. rewrite cnt_ge by lia. rewrite cnt_ge; lia.
Qed.

Definition zfold {A} (f : int -> A -> A) (l : list Z) (x : A) : A :=
  fold_left (fun x i => f (of_Z i) x) l x.

Lemma zfold_cons {A} (f : int -> A -> A) i l x : zfold f (i :: l) x = zfold f l (f (of_Z i) x).
Proof. reflexivity. Qed.

Lemma zfold_app {A} (f : int -> A -> A) l1 l2 x : zfold f (l1 ++ l2) x = zfold f l2 (zfold f l1 x).
Proof. unfold zfold. apply fold_left_app. Qed.

Definition wB63 : Z := 9223372036854775808.

Lemma wB_eq : wB = wB63.
Proof. reflexivity. Qed.

Lemma phi_bnd (x : int) : 0 <= φ x < wB63.
Proof. rewrite <- wB_eq. apply to_Z_bounded. Qed.

(* φ (x + y) = φ x + φ y without overflow *)
Lemma add_nov (x y : int) : φ x + φ y < wB63 -> φ (x + y) = φ x + φ y.
Proof. intro H. rewrite add_spec, Z.mod_small; [lia|]. pose proof (phi_bnd x); pose proof (phi_bnd y). rewrite wB_eq. lia. Qed.

Lemma Z_of_nat_min a b : Z.of_nat (Nat.min a b) = Z.min (Z.of_nat a) (Z.of_nat b).
Proof. lia. Qed.

Lemma ltb_Z (x y : int) : (x <? y)%uint63 = (φ x <? φ y).
Proof. destruct (x <? y)%uint63 eqn:E; destruct (Z.ltb_spec (φ x) (φ y)); auto; lia. Qed.

(* the model: n steps from j, each one guarded by j < stop *)
Fixpoint run_n {A} (n : nat) (f : int -> A -> A) (j st stop : Z) (x : A) : A :=
  match n with
  | O => x
  | S n => if j <? stop then run_n n f (j + st) st stop (f (of_Z j) x) else x
  end.

Lemma run_n_ge {A} n (f : int -> A -> A) j st stop x : stop <= j -> 0 <= st -> run_n n f j st stop x = x.
Proof.
  revert j. induction n; intros j Hj Hst; simpl; auto.
  destruct (Z.ltb_spec j stop); [lia|auto].
Qed.

Lemma run_n_add {A} a b (f : int -> A -> A) j st stop x : 0 <= st ->
  run_n (a + b) f j st stop x = run_n b f (j + Z.of_nat a * st) st stop (run_n a f j st stop x).
Proof.
  intro Hst. revert j x. induction a as [|a IH]; intros j x; cbn [run_n Nat.add].
  - replace (j + Z.of_nat 0 * st) with j by lia. reflexivity.
  - destruct (Z.ltb_spec j stop).
    + rewrite IH. replace (j + st + Z.of_nat a * st) with (j + Z.of_nat (S a) * st) by lia. reflexivity.
    + symmetry. apply run_n_ge; nia.
Qed.

Lemma run_n_zrng {A} N (f : int -> A -> A) j st stop x : 0 < st -> cnt j st stop <= Z.of_nat N ->
  run_n N f j st stop x = zfold f (zrng (Z.to_nat (cnt j st stop)) j st) x.
Proof.
  intro Hst. revert j x. induction N as [|N IH]; intros j x Hc.
  - destruct (Z.ltb_spec j stop) as [Hj|Hj].
    + pose proof (cnt_spec j st stop Hst Hj). lia.
    + rewrite cnt_ge by lia. reflexivity.
  - cbn [run_n]. destruct (Z.ltb_spec j stop) as [Hj|Hj].
    + pose proof (cnt_spec j st stop Hst Hj) as [Hp _].
      replace (Z.to_nat (cnt j st stop)) with (S (Z.to_nat (cnt (j + 1 * st) st stop))).
      * cbn [zrng]. rewrite zfold_cons.
        assert (Hc' : cnt (j + 1 * st) st stop = cnt j st stop - 1) by (apply cnt_shift; lia).
        replace (j + 1 * st) with (j + st) in * by lia. apply IH. lia.
      * rewrite cnt_shift by lia. lia.
    + rewrite cnt_ge by lia. reflexivity.
Qed.

Lemma iter_spec {A} (f : int -> A -> A) d : forall j w stop x st,
  0 < st -> φ w = 4 * st * 2 ^ Z.of_nat d -> φ stop + φ w < wB63 ->
  iter d f j w stop x = run_n (4 * 2 ^ d) f (φ j) st (φ stop) x.
Proof.
  induction d as [|d IH]; intros j w stop x st Hst Hw Hov; cbn [iter]; rewrite ltb_Z.
  - replace (4 * 2 ^ 0)%nat with 4%nat by reflexivity. cbn [run_n].
    assert (Hs : φ (w >> 2) = st).
    { rewrite lsr_spec, Hw. change (2 ^ φ 2) with 4. change (2 ^ Z.of_nat 0) with 1.
      rewrite Z.mul_1_r, (Z.mul_comm 4 st), Z.div_mul; lia. }
    change (2 ^ Z.of_nat 0) with 1 in Hw.
    rewrite of_to_Z.
    destruct (Z.ltb_spec (φ j) (φ stop)) as [H0|H0]; [|reflexivity].
    assert (E1 : φ (j + (w >> 2)) = φ j + st) by (rewrite add_nov, Hs; lia).
    assert (E2 : φ (j + (w >> 2) + (w >> 2)) = φ (j + (w >> 2)) + st) by (rewrite add_nov, Hs; lia).
    assert (E3 : φ (j + (w >> 2) + (w >> 2) + (w >> 2)) = φ (j + (w >> 2) + (w >> 2)) + st)
      by (rewrite add_nov, Hs; lia).
    rewrite <- E1, <- E2, <- E3, !of_to_Z, !ltb_Z. reflexivity.
  - destruct (Z.ltb_spec (φ j) (φ stop)) as [H0|H0].
    2:{ rewrite run_n_ge; auto; lia. }
    assert (Hh : φ (w >> 1) = 4 * st * 2 ^ Z.of_nat d).
    { rewrite lsr_spec. change (2 ^ φ 1) with 2. rewrite Hw, Nat2Z.inj_succ, Z.pow_succ_r by lia.
      replace (4 * st * (2 * 2 ^ Z.of_nat d)) with (4 * st * 2 ^ Z.of_nat d * 2) by ring.
      rewrite Z.div_mul; lia. }
    assert (Hp : 0 < 2 ^ Z.of_nat d) by (apply Z.pow_pos_nonneg; lia).
    assert (Hov' : φ stop + φ (w >> 1) < wB63).
    { rewrite Hh. rewrite Hw in Hov. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hov by lia. lia. }
    rewrite (IH j _ stop x st Hst Hh Hov'), (IH (j + (w >> 1))%uint63 _ stop _ st Hst Hh Hov').
    replace (4 * 2 ^ S d)%nat with (4 * 2 ^ d + 4 * 2 ^ d)%nat by (simpl; lia).
    rewrite run_n_add by lia. f_equal.
    rewrite add_nov, Hh.
    + rewrite Nat2Z.inj_mul, Nat2Z.inj_pow. simpl (Z.of_nat 4). simpl (Z.of_nat 2). ring.
    + rewrite Hh. rewrite Hw in Hov. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hov by lia. lia.
Qed.

Lemma run_n_min {A} N (f : int -> A -> A) j st stop x : 0 < st ->
  run_n N f j st stop x = zfold f (zrng (Nat.min N (Z.to_nat (cnt j st stop))) j st) x.
Proof.
  intro Hst. revert j x. induction N as [|N IH]; intros j x; [reflexivity|].
  cbn [run_n]. destruct (Z.ltb_spec j stop) as [Hj|Hj].
  - pose proof (cnt_spec j st stop Hst Hj) as [Hp _].
    assert (Hc' : cnt (j + 1 * st) st stop = cnt j st stop - 1) by (apply cnt_shift; lia).
    replace (j + 1 * st) with (j + st) in Hc' by lia.
    replace (Nat.min (S N) (Z.to_nat (cnt j st stop)))
      with (S (Nat.min N (Z.to_nat (cnt (j + st) st stop)))) by lia.
    cbn [zrng]. rewrite zfold_cons. apply IH.
  - rewrite cnt_ge by lia. replace (Nat.min (S N) (Z.to_nat 0)) with O by lia. reflexivity.
Qed.

Fixpoint G (d k : nat) : nat := match d with O => 4 * 2 ^ k | S d => 4 * 2 ^ k + G d (S k) end.

Lemma G_Z d : forall k, Z.of_nat (G d k) = 4 * 2 ^ Z.of_nat k * (2 ^ (Z.of_nat d + 1) - 1).
Proof.
  induction d as [|d IH]; intro k; cbn [G].
  - rewrite Nat2Z.inj_mul, Nat2Z.inj_pow. simpl. lia.
  - rewrite Nat2Z.inj_add, IH, Nat2Z.inj_mul, Nat2Z.inj_pow.
    change (Z.of_nat 4) with 4. change (Z.of_nat 2) with 2.
    rewrite (Nat2Z.inj_succ k), (Nat2Z.inj_succ d).
    replace (Z.succ (Z.of_nat d) + 1) with ((Z.of_nat d + 1) + 1) by lia.
    rewrite Z.pow_succ_r, (Z.pow_add_r 2 (Z.of_nat d + 1) 1) by lia. ring.
Qed.

Lemma grow_spec {A} (f : int -> A -> A) d : forall k j wk stop x st,
  0 < st -> φ wk = 4 * st * 2 ^ Z.of_nat k -> φ wk <= φ j + 4 * st -> 4 * φ stop + 16 * st < wB63 ->
  grow d k f j wk stop x = run_n (G d k) f (φ j) st (φ stop) x.
Proof.
  induction d as [|d IH]; intros k j wk stop x st Hst Hw Hinv Hov; cbn [grow G]; rewrite ltb_Z;
    destruct (Z.ltb_spec (φ j) (φ stop)) as [H0|H0];
    try (rewrite run_n_ge; auto; lia).
  - apply iter_spec; auto; lia.
  - assert (Hp : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
    assert (Hj' : φ (j + wk) = φ j + Z.of_nat (4 * 2 ^ k) * st).
    { rewrite add_nov; [|lia]. rewrite Hw, Nat2Z.inj_mul, Nat2Z.inj_pow. simpl (Z.of_nat 4). simpl (Z.of_nat 2). ring. }
    assert (Hw' : φ (wk << 1) = 2 * φ wk).
    { rewrite lsl_spec. change (2 ^ φ 1) with 2. rewrite Z.mod_small; [lia|].
      pose proof (phi_bnd wk). rewrite wB_eq. lia. }
    rewrite (IH (S k) (j + wk)%uint63 (wk << 1) stop _ st Hst); try lia.
    + rewrite (iter_spec f k j wk stop x st Hst Hw) by lia.
      rewrite Hj', <- run_n_add by lia. reflexivity.
    + rewrite Hw', Hw, Nat2Z.inj_succ, Z.pow_succ_r; lia.
Qed.

Lemma loop_spec {A} (f : int -> A -> A) j step stop x :
  0 < φ step -> 4 * φ stop + 16 * φ step < wB63 -> φ stop <= 2 ^ 42 * φ step ->
  loop f j step stop x = zfold f (zrng (Z.to_nat (cnt (φ j) (φ step) (φ stop))) (φ j) (φ step)) x.
Proof.
  intros Hst Hov Hcap. unfold loop.
  assert (Hw : φ (step << 2) = 4 * φ step * 2 ^ Z.of_nat 0).
  { rewrite lsl_spec. change (2 ^ φ 2) with 4. change (2 ^ Z.of_nat 0) with 1.
    rewrite Z.mod_small; [lia|].
    pose proof (phi_bnd step). rewrite wB_eq. lia. }
  rewrite (grow_spec f 40 0 j (step << 2) stop x (φ step)); auto.
  2:{ rewrite Hw. pose proof (phi_bnd j). change (2 ^ Z.of_nat 0) with 1. lia. }
  assert (HG := G_Z 40 0). revert HG. generalize (G 40 0). intros N HG.
  change (Z.of_nat 0) with 0 in HG. change (Z.of_nat 40) with 40 in HG.
  change (2 ^ (40 + 1)) with 2199023255552 in HG. change (2 ^ 0) with 1 in HG.
  rewrite run_n_min by auto.
  assert (Hc : cnt (φ j) (φ step) (φ stop) <= 2 ^ 42).
  { unfold cnt. destruct (Z.ltb_spec (φ j) (φ stop)); [|lia].
    assert ((φ stop - φ j + φ step - 1) / φ step < 2 ^ 42 + 1); [|lia].
    apply Z.div_lt_upper_bound; [lia|]. pose proof (phi_bnd j). lia. }
  assert (0 <= cnt (φ j) (φ step) (φ stop))
    by (unfold cnt; destruct (Z.ltb_spec (φ j) (φ stop)); [apply Z.div_pos|]; lia).
  replace (Nat.min N (Z.to_nat (cnt (φ j) (φ step) (φ stop)))) with (Z.to_nat (cnt (φ j) (φ step) (φ stop)))
    by lia.
  reflexivity.
Qed.
