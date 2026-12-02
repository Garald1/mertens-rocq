(* Check.v — what check B a b m0 m1 = true means: if M(a-1) = m0, then M(b) = m1 and both
   bounds hold at every n in [a, b]. *)
From Stdlib Require Import ZArith Lia List Uint63 ZifyUint63 PArray Znumtheory.
From Mertens Require Import Kernel Loop Arr Sieve Ent Segment SegMain Mu Entry.
Import ListNotations.
Open Scope Z_scope.

Lemma phiOFF : φ OFF = 2 ^ 40. Proof. reflexivity. Qed.
Lemma phiLIM : φ LIM = 2 ^ 22. Proof. reflexivity. Qed.
Lemma phiC18 : φ C18 = 85346. Proof. reflexivity. Qed.
Lemma phiVSHI : φ VSHI = 7725038628. Proof. reflexivity. Qed.

Lemma leb_Z (x y : int) : (x <=? y)%uint63 = (φ x <=? φ y).
Proof. apply Bool.eq_iff_eq_true. rewrite leb_spec, Z.leb_le. reflexivity. Qed.

(* ---------- M on Z ---------- *)

Definition Mz (n : Z) : Z := M (Z.to_nat n).

Lemma Mz_succ n : 0 < n -> Mz n = Mz (n - 1) + mu (Z.to_nat n).
Proof.
  intro Hn. assert (E : Z.to_nat n = S (Z.to_nat (n - 1))) by lia.
  unfold Mz. rewrite E. reflexivity.
Qed.

Lemma mu_bound k : -1 <= mu k <= 1.
Proof.
  unfold mu. destruct (eqtype.eq_op _ _); [lia|]. destruct (seq.all _ _); [|lia].
  rewrite sgn_pow. unfold sgn. destruct (ssrnat.odd _); lia.
Qed.

Lemma Mz_bound n : 0 <= n -> - n <= Mz n <= n.
Proof.
  intro Hn. rewrite <- (Z2Nat.id n) by lia. unfold Mz. rewrite Nat2Z.id.
  induction (Z.to_nat n) as [|k IH]; [simpl; lia|].
  change (M (S k)) with (M k + mu (S k)). pose proof (mu_bound (S k)). lia.
Qed.

(* ---------- the bounds ---------- *)

Definition goodm (n m : Z) : Prop :=
  (33 <= n -> 7766842813 * (m * m) <= 2528681796 * n) /\
  (201 <= n <= 7725038628 -> 4 * (m * m) <= n).

Definition good (n : Z) : Prop := goodm n (Mz n).

Lemma sharp_from_C18 n m : 262144 * (m * m) <= n * 85346 -> 7766842813 * (m * m) <= 2528681796 * n.
Proof. intro H. set (q := m * m) in *. assert (0 <= q) by (unfold q; nia). lia. Qed.

Lemma sqrt_le (x : int) : φ (sqrt x) * φ (sqrt x) <= φ x.
Proof. pose proof (sqrt_spec x) as [H _]. rewrite Z.pow_2_r in H. exact H. Qed.

Lemma thr_ok (n0 : int) n m : φ n0 <= n <= 2 ^ 44 -> Z.abs m <= φ (thr n0) -> goodm n m /\ φ (thr n0) <= 2 ^ 22.
Proof.
  intros Hn Hm. pose proof (phi_bnd n0) as Hb0.
  assert (Hm2 : forall t, Z.abs m <= t -> m * m <= t * t) by (intros t Ht; nia).
  unfold thr in Hm |- *. rewrite ltb_Z in Hm |- *. change (φ 201) with 201 in Hm |- *.
  revert Hm. destruct (Z.ltb_spec (φ n0) 201) as [Hs|Hs]; intro Hm.
  - change (φ 0) with 0 in Hm |- *. assert (m = 0) by lia. subst m. unfold goodm. lia.
  - assert (HC : φ (n0 * C18) = φ n0 * 85346) by (rewrite mul_nov; rewrite phiC18; [lia|unfold wB63; lia]).
    assert (Ht1 : φ ((n0 * C18) >> 18) = φ n0 * 85346 / 262144)
      by (rewrite lsr_spec, HC; reflexivity).
    set (t1 := sqrt ((n0 * C18) >> 18)) in *.
    pose proof (sqrt_le ((n0 * C18) >> 18)) as Hs1. fold t1 in Hs1. rewrite Ht1 in Hs1.
    assert (Hs1' : 262144 * (φ t1 * φ t1) <= φ n0 * 85346)
      by (pose proof (Z.mul_div_le (φ n0 * 85346) 262144 ltac:(lia)); lia).
    assert (Ht1b : φ t1 <= 2 ^ 22) by (pose proof (phi_bnd t1); nia).
    assert (G1 : Z.abs m <= φ t1 -> 33 <= n -> 7766842813 * (m * m) <= 2528681796 * n).
    { intros H _. specialize (Hm2 _ H). apply sharp_from_C18. nia. }
    change (φ VSHI) with 7725038628 in *. rewrite leb_Z, phiVSHI in Hm |- *.
    revert Hm. destruct (Z.leb_spec (φ n0) 7725038628) as [Hv|Hv]; intro Hm.
    + assert (Ht2 : φ (n0 >> 2) = φ n0 / 4) by (rewrite lsr_spec; reflexivity).
      set (t2 := sqrt (n0 >> 2)) in *.
      pose proof (sqrt_le (n0 >> 2)) as Hs2. fold t2 in Hs2. rewrite Ht2 in Hs2.
      assert (Hs2' : 4 * (φ t2 * φ t2) <= φ n0)
        by (pose proof (Z.mul_div_le (φ n0) 4 ltac:(lia)); lia).
      assert (G2 : Z.abs m <= φ t2 -> 4 * (m * m) <= n) by (intro H; specialize (Hm2 _ H); nia).
      rewrite ltb_Z in Hm |- *.
      revert Hm. destruct (Z.ltb_spec (φ t2) (φ t1)); intro Hm; split; try lia; split; intros; [apply G1|apply G2| apply G1|apply G2]; lia.
    + split; [|lia]. split; [apply G1; lia|lia].
Qed.

(* the exact check at one n *)
Lemma slow_ok (n Mo : int) : φ n <= 2 ^ 44 ->
  0 <= φ Mo <= 2 ^ 42 ->
  slow n Mo <> 0%uint63 -> slow n Mo = Mo /\ goodm (φ n) (φ Mo - 2 ^ 40) /\
     (33 <= φ n -> Z.abs (φ Mo - 2 ^ 40) < 2 ^ 22).
Proof.
  intros Hn HMo. unfold slow.
  assert (Ha : φ (absM Mo) = Z.abs (φ Mo - 2 ^ 40)).
  { unfold absM. rewrite leb_Z, phiOFF. destruct (Z.leb_spec (2 ^ 40) (φ Mo)).
    - rewrite sub_nov; rewrite phiOFF; lia.
    - rewrite sub_nov; rewrite phiOFF; lia. }
  set (am := absM Mo) in *. set (m := φ Mo - 2 ^ 40) in *.
  assert (Hm2 : φ am * φ am = m * m) by (rewrite Ha; nia).
  unfold sharp_ok, vs_ok. rewrite !ltb_Z, phiLIM, phiVSHI. change (φ 33) with 33. change (φ 201) with 201.
  destruct (Z.ltb_spec (φ n) 33) as [H33|H33].
  - rewrite (proj2 (Z.ltb_lt (φ n) 201)) by lia. intros _. split; [auto|]. split; [|lia].
    split; lia.
  - destruct (Z.ltb_spec (φ am) (2 ^ 22)) as [HL|HL]; [|intro H; exfalso; apply H; reflexivity].
    assert (Hsharp : (if (am * am * 262144 <=? n * C18)%uint63 then true
                      else (7766842813 * (φ am * φ am) <=? 2528681796 * φ n)) = true ->
                     7766842813 * (m * m) <= 2528681796 * φ n).
    { assert (E1 : φ (am * am * 262144) = φ am * φ am * 262144)
        by (rewrite !mul_nov; change (φ 262144) with 262144; unfold wB63; nia).
      assert (E2 : φ (n * C18) = φ n * 85346) by (rewrite mul_nov; rewrite phiC18; [lia|unfold wB63; lia]).
      rewrite leb_Z, E1, E2, <- Hm2.
      destruct (Z.leb_spec (φ am * φ am * 262144) (φ n * 85346)).
      - intros _. apply sharp_from_C18. lia.
      - intro Hq. apply Z.leb_le in Hq. exact Hq. }
    destruct (if (am * am * 262144 <=? n * C18)%uint63 then true
              else (7766842813 * (φ am * φ am) <=? 2528681796 * φ n)) eqn:Es;
      [|intro H; exfalso; apply H; reflexivity].
    specialize (Hsharp eq_refl).
    destruct (Z.ltb_spec (φ n) 201) as [H201|H201].
    + intros _. split; [auto|]. split; [|lia]. split; [auto|lia].
    + destruct (Z.ltb_spec 7725038628 (φ n)) as [Hv|Hv].
      * intros _. split; [auto|]. split; [|lia]. split; [auto|lia].
      * idtac.
        assert (Hsq : 0 <= φ am * φ am < 2 ^ 44) by (pose proof (phi_bnd am); nia).
        assert (Ea : φ (4 * am) = 4 * φ am) by (rewrite mul_nov; change (φ 4) with 4; unfold wB63; lia).
        assert (E3 : φ (4 * am * am) = 4 * (φ am * φ am))
          by (rewrite mul_nov; rewrite Ea; unfold wB63; lia).
        rewrite leb_Z, E3, Hm2.
        destruct (Z.leb_spec (4 * (m * m)) (φ n)); [|intro Hq; exfalso; apply Hq; reflexivity].
        intros _. split; [auto|]. split; [|lia]. split; [auto|lia].
Qed.
