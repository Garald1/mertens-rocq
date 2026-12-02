(* Sieve.v — composites B marks exactly the composite numbers in [2, B]; primes5 B lists exactly the
   primes in [5, B], in increasing order. Primality: Stdlib's Znumtheory.prime. *)
From Stdlib Require Import ZArith Lia List Uint63 ZifyUint63 PArray Znumtheory.
From Mertens Require Import Kernel Loop Arr.
Import ListNotations.
Open Scope Z_scope.

Lemma mul_nov (x y : int) : φ x * φ y < wB63 -> φ (x * y) = φ x * φ y.
Proof.
  intro H. rewrite mul_spec, Z.mod_small; [lia|]. pose proof (phi_bnd x); pose proof (phi_bnd y).
  rewrite wB_eq. nia.
Qed.

Lemma sub_nov (x y : int) : φ y <= φ x -> φ (x - y) = φ x - φ y.
Proof. intro H. rewrite sub_spec, Z.mod_small; [lia|]. pose proof (phi_bnd x); pose proof (phi_bnd y). rewrite wB_eq. lia. Qed.

Lemma leb_false (x y : int) : (x <=? y)%uint63 = false -> φ y < φ x.
Proof. intro H. destruct (Z.le_gt_cases (φ x) (φ y)) as [H'|H']; auto. apply leb_spec in H'. congruence. Qed.

Lemma ltb_false (x y : int) : (x <? y)%uint63 = false -> φ y <= φ x.
Proof. intro H. destruct (Z.lt_ge_cases (φ x) (φ y)) as [H'|H']; auto. apply ltb_spec in H'. congruence. Qed.

Lemma length_make_small (n : int) (v : int) : φ n <= 4194303 -> length (make n v) = n.
Proof.
  intro H. rewrite length_make. destruct (n <=? max_length)%uint63 eqn:E; auto.
  exfalso. assert (φ n <= φ max_length) by (change (φ max_length) with 4194303; lia).
  apply leb_spec in H0. congruence.
Qed.

(* a composite has a prime factor p with p * p <= m *)
Lemma prime_factor_exists : forall e, 2 <= e -> exists p, prime p /\ (p | e) /\ p <= e.
Proof.
  intros e He. assert (He0 : 0 <= e) by lia. revert He. pattern e. apply Z_lt_induction; [|exact He0].
  intros x IH Hx. destruct (prime_dec x) as [Hp|Hnp].
  - exists x. split; [auto|]. split; [apply Z.divide_refl|lia].
  - destruct (not_prime_divide x ltac:(lia) Hnp) as [d [Hd Hdx]].
    destruct (IH d ltac:(lia) ltac:(lia)) as [p [Hp [Hpd Hpl]]].
    exists p. split; [auto|]. split; [eapply Z.divide_trans; eauto|lia].
Qed.

Lemma small_prime_factor m : 2 <= m -> ~ prime m -> exists p, prime p /\ (p | m) /\ p * p <= m.
Proof.
  intros Hm Hnp. destruct (not_prime_divide m ltac:(lia) Hnp) as [d [Hd [q Hq]]].
  assert (Hq2 : 2 <= q) by nia.
  destruct (Z.le_ge_cases d q) as [Hdq|Hdq].
  - destruct (prime_factor_exists d ltac:(lia)) as [p [Hp [Hpd Hpl]]].
    exists p. split; [auto|]. split; [apply Z.divide_trans with d; [auto|exists q; lia]|].
    pose proof (prime_ge_2 p Hp). nia.
  - destruct (prime_factor_exists q ltac:(lia)) as [p [Hp [Hpd Hpl]]].
    exists p. split; [auto|]. split; [apply Z.divide_trans with q; [auto|exists d; lia]|].
    pose proof (prime_ge_2 p Hp). nia.
Qed.

Section Composites.
Variable B : int.
Hypothesis HB : 2 <= φ B <= 2000000.

(* the invariant after the outer steps 2, ..., i - 1 *)
Definition cinv (i : Z) (c : array int) : Prop :=
  length c = (B + 1)%uint63 /\
  (forall m, c.[m] = 0%uint63 \/ c.[m] = 1%uint63) /\
  (forall m, c.[m] = 1%uint63 -> 2 <= φ m /\ ~ prime (φ m)) /\
  (forall m p, φ m <= φ B -> prime p -> p < i -> p * p <= φ m -> (p | φ m) -> c.[m] = 1%uint63).

Lemma B1 : φ (B + 1) = φ B + 1.
Proof. apply add_nov. change (φ 1) with 1. unfold wB63; lia. Qed.

Lemma mark_loop (i : int) (c : array int) :
  2 <= φ i -> φ i * φ i <= φ B -> length c = (B + 1)%uint63 ->
  forall m, (loop mark (i * i) i (B + 1) c).[m] =
    (if (φ i * φ i <=? φ m) && (φ m <=? φ B) && ((φ m - φ i * φ i) mod φ i =? 0) then 1%uint63 else c.[m])
  /\ length (loop mark (i * i) i (B + 1) c) = length c.
Proof.
  intros Hi Hii Hl m.
  assert (Eii : φ (i * i) = φ i * φ i) by (apply mul_nov; unfold wB63; lia).
  destruct (setloop (fun _ _ => 1%uint63) mark (i * i) i (B + 1) c m) as [Hg Hlen].
  - reflexivity.
  - lia.
  - rewrite B1. assert (φ i <= φ B) by nia. unfold wB63; lia.
  - rewrite B1. nia.
  - rewrite Hl. lia.
  - split; [|auto]. rewrite Hg, Eii, B1.
    destruct (Z.leb_spec (φ i * φ i) (φ m)); destruct (Z.ltb_spec (φ m) (φ B + 1));
      destruct (Z.leb_spec (φ m) (φ B)); simpl; auto; lia.
Qed.

Lemma cinv_step (k : Z) (c : array int) :
  0 <= k < φ B - 1 -> cinv (2 + k) c -> cinv (2 + (k + 1)) (sieve_step B (of_Z (2 + k * 1)) c).
Proof.
  intros Hk [Hl [H01 [Hs Hc]]].
  set (i := of_Z (2 + k * 1)).
  assert (Ei : φ i = 2 + k) by (unfold i; rewrite of_Z_phi; unfold wB63; lia).
  unfold sieve_step. fold i.
  destruct (c.[i] =? 0)%uint63 eqn:E0.
  2:{ (* c[i] = 1: i is composite, nothing new *)
    split; [auto|]. split; [auto|]. split; [auto|].
    intros m p Hm Hp Hpi Hpp Hpm. destruct (Z.eq_dec p (2 + k)) as [->|Hne]; [|apply Hc with p; auto; lia].
    exfalso. destruct (H01 i) as [Hz|Ho]; [rewrite Hz in E0; discriminate|].
    apply Hs in Ho. rewrite Ei in Ho. tauto. }
  destruct (i * i <=? B)%uint63 eqn:Eb.
  2:{ split; [auto|]. split; [auto|]. split; [auto|].
    intros m p Hm Hp Hpi Hpp Hpm. destruct (Z.eq_dec p (2 + k)) as [->|Hne]; [|apply Hc with p; auto; lia].
    exfalso. apply leb_false in Eb. rewrite mul_nov in Eb by (unfold wB63; nia). lia. }
  apply leb_spec in Eb. rewrite mul_nov in Eb by (unfold wB63; nia).
  pose proof (mark_loop i c ltac:(lia) Eb Hl) as Hm.
  split; [destruct (Hm 0%uint63) as [_ ->]; auto|].
  split; [intro m; destruct (Hm m) as [-> _]; destruct (_ && _ && _); auto|].
  split.
  - intros m Hm1. destruct (Hm m) as [Hg _]. rewrite Hg in Hm1.
    destruct ((φ i * φ i <=? φ m) && (φ m <=? φ B) && ((φ m - φ i * φ i) mod φ i =? 0)) eqn:Ec; [|auto].
    apply andb_prop in Ec as [Ec Ed]. apply andb_prop in Ec as [Ea Eb'].
    apply Z.leb_le in Ea. apply Z.eqb_eq in Ed.
    split; [nia|]. intro Hpm.
    assert (Hdiv : (φ i | φ m)).
    { apply Z.mod_divide; [lia|].
      replace (φ m) with ((φ m - φ i * φ i) + φ i * φ i) by ring.
      rewrite Z.add_mod, Ed by lia. rewrite Z.mul_mod, Z.mod_same by lia. reflexivity. }
    destruct (prime_divisors (φ m) Hpm (φ i) Hdiv) as [H|[H|[H|H]]]; nia.
  - intros m p Hm1 Hp Hpi Hpp Hpm. destruct (Hm m) as [Hg _]. rewrite Hg.
    destruct (Z.eq_dec p (2 + k)) as [->|Hne].
    + rewrite Ei. destruct (Z.leb_spec ((2 + k) * (2 + k)) (φ m)); [|lia].
      destruct (Z.leb_spec (φ m) (φ B)); [|lia].
      replace ((φ m - (2 + k) * (2 + k)) mod (2 + k)) with 0; [reflexivity|].
      destruct Hpm as [q Hq]. rewrite Hq. replace (q * (2 + k) - (2 + k) * (2 + k)) with ((q - (2 + k)) * (2 + k)) by ring.
      rewrite Z.mod_mul; lia.
    + destruct (_ && _ && _); [reflexivity|]. apply Hc with p; auto. lia.
Qed.

Theorem composites_spec m : 2 <= φ m <= φ B ->
  ((composites B).[m] = 0%uint63 <-> prime (φ m)) /\ length (composites B) = (B + 1)%uint63.
Proof.
  intro Hm. unfold composites.
  rewrite loop_spec by (rewrite ?B1; change (φ 1) with 1; unfold wB63; lia).
  change (φ 2) with 2. change (φ 1) with 1. rewrite B1.
  assert (Hc : cnt 2 1 (φ B + 1) = φ B - 1) by (unfold cnt; destruct (Z.ltb_spec 2 (φ B + 1)); [|lia];
    rewrite Z.div_1_r; lia).
  rewrite Hc.
  assert (Hinv : cinv (2 + Z.of_nat (Z.to_nat (φ B - 1))) (zfold (sieve_step B) (zrng (Z.to_nat (φ B - 1)) 2 1)
                   (make (B + 1) 0)%uint63)).
  { apply (zfold_inv (sieve_step B) _ (fun k c => cinv (2 + k) c)).
    - split; [apply length_make_small; rewrite B1; lia|].
      split; [intro; rewrite get_make; auto|].
      split; [intros m' H; rewrite get_make in H; discriminate|].
      intros m' p _ Hp Hp2. pose proof (prime_ge_2 p Hp). lia.
    - intros k y Hk Hy. rewrite Z2Nat.id in Hk by lia. apply cinv_step; auto. }
  rewrite Z2Nat.id in Hinv by lia.
  destruct Hinv as [Hl [H01 [Hs Hc']]]. split; [|auto]. split.
  - intro H0. destruct (prime_dec (φ m)) as [Hp|Hnp]; [auto|].
    destruct (small_prime_factor (φ m) ltac:(lia) Hnp) as [p [Hp [Hpm Hpp]]].
    pose proof (prime_ge_2 p Hp).
    rewrite (Hc' m p) in H0; [discriminate|lia|auto|nia|auto|auto].
  - intro Hp. destruct (H01 m) as [H|H]; [auto|]. apply Hs in H. tauto.
Qed.

End Composites.

Definition isprimeb (z : Z) : bool := if prime_dec z then true else false.

(* the primes in [5, 5 + k) *)
Definition P5k (k : Z) : list Z := filter isprimeb (zrng (Z.to_nat k) 5 1).

Section Primes5.
Variable B : int.
Hypothesis HB : 13 <= φ B <= 2000000.

Definition pinv (c : array int) (k : Z) (st : int * array int) : Prop :=
  let (np, ps) := st in
  length ps = (B + 1)%uint63 /\ φ np = Z.of_nat (List.length (P5k k)) /\
  forall t, 0 <= t < φ np -> φ ps.[of_Z t] = nth (Z.to_nat t) (P5k k) 0.

Lemma P5k_succ k : 0 <= k -> P5k (k + 1) = P5k k ++ (if isprimeb (5 + k) then [5 + k] else []).
Proof.
  intro Hk. unfold P5k. rewrite Z2Nat.inj_add by lia. rewrite zrng_app, filter_app. f_equal.
  rewrite Z2Nat.id by lia. change (Z.to_nat 1) with 1%nat. cbn [zrng filter].
  replace (5 + k * 1) with (5 + k) by ring. destruct (isprimeb (5 + k)); reflexivity.
Qed.

Lemma P5k_len k : 0 <= k -> Z.of_nat (List.length (P5k k)) <= k.
Proof.
  intro Hk. unfold P5k. pose proof (filter_length_le isprimeb (zrng (Z.to_nat k) 5 1)) as H.
  assert (Hl : forall n j, List.length (zrng n j 1) = n) by (induction n; simpl; auto).
  rewrite Hl in H. lia.
Qed.

Lemma pinv_step (k : Z) st :
  0 <= k < φ B - 4 -> pinv (composites B) k st ->
  pinv (composites B) (k + 1) (collect (composites B) (of_Z (5 + k * 1)) st).
Proof.
  destruct st as [np ps]. intros Hk [Hl [Hn Hg]].
  set (i := of_Z (5 + k * 1)).
  assert (Ei : φ i = 5 + k) by (unfold i; rewrite of_Z_phi; unfold wB63; lia).
  pose proof (P5k_len k ltac:(lia)) as Hlen.
  destruct (composites_spec B ltac:(lia) i ltac:(lia)) as [Hc _].
  unfold collect, pinv.
  destruct ((composites B).[i] =? 0)%uint63 eqn:E;
    rewrite P5k_succ by lia; rewrite <- Ei.
  - apply eqb_spec in E. apply Hc in E.
    assert (Hb : isprimeb (φ i) = true) by (unfold isprimeb; destruct (prime_dec (φ i)); tauto).
    rewrite Hb.
    assert (Enp : φ (np + 1) = φ np + 1) by (apply add_nov; change (φ 1) with 1; unfold wB63; lia).
    split; [rewrite length_set; auto|]. split.
    + rewrite Enp, app_length. simpl. lia.
    + intros t Ht. rewrite Enp in Ht. destruct (Z.eq_dec t (φ np)) as [->|Hne].
      * rewrite of_to_Z, get_set_same.
        -- rewrite app_nth2 by lia. replace (Z.to_nat (φ np) - List.length (P5k k))%nat with O by lia. reflexivity.
        -- apply ltb_spec. rewrite Hl, B1 by lia. lia.
      * rewrite get_set_other.
        -- rewrite Hg by lia. rewrite app_nth1 by lia. reflexivity.
        -- intro E'. apply Hne. rewrite E', of_Z_phi; unfold wB63; lia.
  - assert (Hb : isprimeb (φ i) = false).
    { unfold isprimeb; destruct (prime_dec (φ i)) as [Hp|]; auto. apply Hc in Hp. rewrite Hp in E. discriminate. }
    rewrite Hb, app_nil_r. split; [auto|]. split; [auto|]. auto.
Qed.

Theorem primes5_spec :
  let (np, ps) := primes5 B in
  φ np = Z.of_nat (List.length (P5k (φ B - 4))) /\
  forall t, 0 <= t < φ np -> φ ps.[of_Z t] = nth (Z.to_nat t) (P5k (φ B - 4)) 0.
Proof.
  unfold primes5.
  rewrite loop_spec by (rewrite ?B1; change (φ 1) with 1; unfold wB63; lia).
  change (φ 5) with 5. change (φ 1) with 1. rewrite B1 by lia.
  assert (Hc : cnt 5 1 (φ B + 1) = φ B - 4) by (unfold cnt; destruct (Z.ltb_spec 5 (φ B + 1)); [|lia];
    rewrite Z.div_1_r; lia).
  rewrite Hc.
  assert (H := zfold_inv (collect (composites B)) (Z.to_nat (φ B - 4)) (pinv (composites B)) 5 1
                 (0%uint63, make (B + 1) 0%uint63)).
  rewrite Z2Nat.id in H by lia.
  destruct (zfold (collect (composites B)) (zrng (Z.to_nat (φ B - 4)) 5 1) (0%uint63, make (B + 1) 0%uint63))
    as [np ps].
  destruct H as [_ [Hn Hg]]; [| |split; auto].
  - split; [apply length_make_small; rewrite B1; lia|]. split; [reflexivity|]. intros t Ht. change (φ 0) with 0 in Ht. lia.
  - intros k y Hk Hy. apply pinv_step; auto.
Qed.

End Primes5.
