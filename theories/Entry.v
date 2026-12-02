(* Entry.v — one step of the scan adds mu(n): step_M on the entry of n in segment np ps s. *)
From Stdlib Require Import ZArith Lia List Uint63 ZifyUint63 PArray Znumtheory.
From Mertens Require Import Kernel Loop Arr Sieve Ent Segment SegMain Mu MuZ.
Import ListNotations.
Open Scope Z_scope.

Lemma int_eqb_Z (x y : int) : (x =? y)%uint63 = (φ x =? φ y).
Proof.
  apply Bool.eq_iff_eq_true. rewrite eqb_spec, Z.eqb_eq. split; [intros ->; auto|apply to_Z_inj].
Qed.

Lemma killed_ext l1 l2 n : (forall p, In p l1 <-> In p l2) -> killed l1 n -> killed l2 n.
Proof. intros H [p [Hp Hd]]. exists p. split; [apply H|]; auto. Qed.

(* the step, for any two lists of the primes <= B *)
Lemma step_M_mu (Bz : Z) Sm Sk (n e Mo : int) :
  0 <= Bz -> 0 < φ n < (Bz + 1) * (Bz + 1) ->
  NoDup Sm -> (forall p, In p Sm <-> prime p /\ p <= Bz) -> (forall p, In p Sk <-> prime p /\ p <= Bz) ->
  Ent Sm Sk (φ n) (φ e) -> 1 <= φ Mo < wB63 - 1 ->
  φ (step_M n e Mo) = φ Mo + mu (Z.to_nat (φ n)).
Proof.
  intros HB Hn Hnd HSm HSk HE HMo.
  destruct (mu_Z Bz Sm (φ n) ltac:(lia) ltac:(lia) HB Hnd HSm) as [Hmk Hmn].
  assert (Hpos : forall p, In p Sm -> 2 <= p) by (intros p Hp; apply HSm in Hp as [Hp _]; apply prime_ge_2; auto).
  assert (Hm1 : φ (Mo - 1) = φ Mo - 1) by (rewrite sub_nov; change (φ 1) with 1; lia).
  assert (Hp1 : φ (Mo + 1) = φ Mo + 1) by (rewrite add_nov; change (φ 1) with 1; lia).
  unfold step_M. rewrite ltb_Z. change (φ 2) with 2.
  destruct HE as [[Hk He]|[Hk He]].
  - assert (Hk' : killed Sm (φ n)) by (apply (killed_ext Sk); [intro p; rewrite HSk, HSm; tauto|auto]).
    rewrite (Hmk Hk'). destruct He as [-> | ->]; simpl; lia.
  - assert (Hk' : ~ killed Sm (φ n)) by (intro K; apply Hk; apply (killed_ext Sm); [intro p; rewrite HSk, HSm; tauto|auto]).
    rewrite (Hmn Hk'). cbv zeta.
    set (P := prodS Sm (φ n)) in *. set (c := cntS Sm (φ n)) in *.
    assert (HP : 1 <= P) by (apply prodS_pos; auto).
    assert (Hc : 0 <= c mod 2 < 2) by (apply Z.mod_pos_bound; lia).
    assert (E2 : (φ e <? 2) = false) by (apply Z.ltb_ge; lia).
    rewrite E2.
    assert (Esh : φ (e >> 1) = P).
    { rewrite lsr_spec. change (φ 1) with 1. rewrite He.
      replace (2 * P + c mod 2) with (c mod 2 + P * 2) by ring. rewrite Z.div_add by lia.
      rewrite Z.div_small by lia. lia. }
    assert (Ela : φ (e land 1) = c mod 2).
    { rewrite land1, He. replace (2 * P + c mod 2) with (c mod 2 + P * 2) by ring.
      rewrite Z_mod_plus_full. apply Z.mod_mod; lia. }
    rewrite !int_eqb_Z, Esh, Ela. change (φ 1) with 1.
    destruct (P =? φ n); destruct (c mod 2 =? 1); simpl; lia.
Qed.

Section E.
Variable B : int.
Hypothesis HB : 13 <= φ B <= 2000000.

Definition Pr : list Z := P5k (φ B - 4).

Lemma isprimeb_spec p : isprimeb p = true <-> prime p.
Proof. unfold isprimeb. destruct (prime_dec p); split; auto; discriminate. Qed.

Lemma Pr_char p : In p Pr <-> prime p /\ 5 <= p <= φ B.
Proof.
  unfold Pr, P5k. rewrite filter_In, in_zrng, isprimeb_spec. split.
  - intros [[k [Hk ->]] Hp]. rewrite Z2Nat.id in Hk by lia. split; [auto|lia].
  - intros [Hp Hr]. split; [|auto]. exists (p - 5). rewrite Z2Nat.id by lia. split; lia.
Qed.

Lemma Pr_nodup : NoDup Pr.
Proof. unfold Pr, P5k. apply NoDup_filter, zrng_nodup. lia. Qed.

Lemma Pr_ok : forall p, In p Pr -> prime p /\ 5 <= p <= 2000000.
Proof. intros p Hp. apply Pr_char in Hp. split; [tauto|lia]. Qed.

Lemma not_prime_small p : 0 <= p <= 16 -> ~ In p [13; 11; 7; 5; 3; 2] -> ~ prime p.
Proof.
  intros Hr Hn Hp. apply prime_alt in Hp as [H1 H2].
  assert (p = 4 \/ p = 6 \/ p = 8 \/ p = 9 \/ p = 10 \/ p = 12 \/ p = 14 \/ p = 15 \/ p = 16
          \/ In p [13; 11; 7; 5; 3; 2]) as Hc
    by (simpl; lia).
  destruct Hc as [->|[->|[->|[->|[->|[->|[->|[->|[->|Hc]]]]]]]]]; try contradiction.
  all: first [apply (H2 2); [lia|exists 2; reflexivity]
             |apply (H2 2); [lia|exists 3; reflexivity]
             |apply (H2 2); [lia|exists 4; reflexivity]
             |apply (H2 3); [lia|exists 3; reflexivity]
             |apply (H2 2); [lia|exists 5; reflexivity]
             |apply (H2 2); [lia|exists 6; reflexivity]
             |apply (H2 2); [lia|exists 7; reflexivity]
             |apply (H2 3); [lia|exists 5; reflexivity]
             |apply (H2 2); [lia|exists 8; reflexivity]].
Qed.

Lemma small_primes_prime p : In p [13; 11; 7; 5; 3; 2] -> prime p.
Proof.
  intro Hp. apply prime_alt. simpl in Hp.
  split; [lia|]. intros d Hd Hdv. apply Z.mod_divide in Hdv; [|lia].
  destruct Hp as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
    assert (d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9 \/ d = 10
            \/ d = 11 \/ d = 12) by lia; intuition (subst; discriminate).
Qed.

Lemma Smk_char p : In p (Smk Pr (List.length Pr)) <-> prime p /\ p <= φ B.
Proof.
  unfold Smk. rewrite firstn_all, in_app_iff, <- in_rev, filter_In, Pr_char, Z.leb_le. unfold pl.
  split.
  - intros [[[Hp Hr] H17]|Hs]; [split; [auto|lia]|].
    split; [apply small_primes_prime; auto|simpl in Hs; lia].
  - intros [Hp Hr]. destruct (Z.le_gt_cases 17 p) as [H17|H17]; [left; split; [split|]; auto; lia|].
    right. pose proof (prime_ge_2 p Hp).
    destruct (in_dec Z.eq_dec p [13; 11; 7; 5; 3; 2]) as [Hi|Hi]; [auto|].
    exfalso. apply (not_prime_small p); auto; lia.
Qed.

Lemma Skk_char p : In p (Skk Pr (List.length Pr)) <-> prime p /\ p <= φ B.
Proof.
  unfold Skk. rewrite firstn_all, in_app_iff, <- in_rev, Pr_char. split.
  - intros [[Hp Hr]|Hs]; [split; [auto|lia]|].
    split; [apply small_primes_prime; simpl in *; tauto|simpl in Hs; lia].
  - intros [Hp Hr]. pose proof (prime_ge_2 p Hp).
    destruct (Z.le_gt_cases 5 p) as [H5|H5]; [left; split; [auto|lia]|].
    right. assert (Hc : p = 2 \/ p = 3 \/ p = 4) by lia. destruct Hc as [-> | [-> | ->]]; simpl; auto.
    exfalso. apply (not_prime_small 4); [lia|simpl; lia|auto].
Qed.

(* the entry of n = s + j in a segment adds mu(n) *)
Theorem seg_entry (np : int) (ps : array int) (s j Mo : int) :
  primes5 B = (np, ps) ->
  φ s mod 180180 = 0 -> φ s + 1441440 <= 2 ^ 50 -> 0 <= φ j < φ L ->
  0 < φ s + φ j < (φ B + 1) * (φ B + 1) -> 1 <= φ Mo < wB63 - 1 ->
  φ (step_M (s + j) (segment np ps s).[j] Mo) = φ Mo + mu (Z.to_nat (φ s + φ j)).
Proof.
  intros Hp5 Hs Hsb Hj Hn HMo.
  assert (Hsj : φ (s + j) = φ s + φ j) by (rewrite add_nov; [auto|pose proof phiL; unfold wB63; lia]).
  pose proof (primes5_spec B HB) as Hsp. rewrite Hp5 in Hsp. destruct Hsp as [Hnp Hps].
  assert (Hnpb : φ np <= 2000000).
  { rewrite Hnp. pose proof (P5k_len B (φ B - 4) ltac:(lia)). lia. }
  destruct (segment_spec Pr np ps s Pr_ok Pr_nodup Hnp Hnpb Hps Hs Hsb) as [_ HE].
  specialize (HE j Hj). rewrite <- Hsj in HE, Hn |- *.
  apply (step_M_mu (φ B) (Smk Pr (List.length Pr)) (Skk Pr (List.length Pr))).
  - lia.
  - exact Hn.
  - exact (proj1 (Smk_ok _ np s Pr_ok Pr_nodup _)).
  - exact Smk_char.
  - exact Skk_char.
  - exact HE.
  - exact HMo.
Qed.

End E.
