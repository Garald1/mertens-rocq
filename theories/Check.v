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

(* ---------- the scan ---------- *)

Definition St (a0 e : Z) (Mo : int) : Prop :=
  φ Mo = Mz e + 2 ^ 40 /\ Z.abs (Mz e) <= 2 ^ 39 /\ forall k, a0 <= k <= e -> good k.

Definition Inv (a0 e : Z) (Mo : int) : Prop := Mo <> 0%uint63 -> St a0 e Mo.

Lemma thr_bnd (n0 : int) : φ n0 <= 2 ^ 44 -> φ (thr n0) <= 2 ^ 22.
Proof. intro H. apply (thr_ok n0 (φ n0) 0); [lia|simpl; pose proof (phi_bnd (thr n0)); lia]. Qed.

Lemma eqb0 (x : int) : (x =? 0)%uint63 = true <-> x = 0%uint63.
Proof. apply eqb_spec. Qed.

Section Scan.
Variable B : int.
Hypothesis HB : 13 <= φ B <= 2000000.
Variables (np : int) (ps : array int).
Hypothesis Hp5 : primes5 B = (np, ps).
Variable a0 : Z.
Hypothesis Ha0 : 1 <= a0.

Lemma scan1_ok (s T j Mo : int) (n0 : int) :
  φ s mod 180180 = 0 -> φ s + 1441440 <= 2 ^ 50 -> 0 <= φ j < φ L ->
  a0 <= φ s + φ j < (φ B + 1) * (φ B + 1) -> φ s + φ j <= 2 ^ 44 ->
  T = thr n0 -> φ n0 <= φ s + φ j ->
  Inv a0 (φ s + φ j - 1) Mo -> Inv a0 (φ s + φ j) (scan1 (segment np ps s) s T j Mo).
Proof.
  intros Hs Hsb Hj Hn Hn44 HT Hn0 HI. unfold scan1.
  destruct (Mo =? 0)%uint63 eqn:E0; [intro H; exfalso; apply H; reflexivity|].
  assert (HMo0 : Mo <> 0%uint63) by (intro E; subst; discriminate).
  destruct (HI HMo0) as [HMo [HMb HG]].
  set (n := φ s + φ j) in *. cbv zeta.
  assert (Hsj : φ (s + j) = n) by (unfold n; rewrite add_nov; [auto|pose proof phiL; unfold wB63; lia]).
  assert (HMo1 : 1 <= φ Mo < wB63 - 1) by (unfold wB63; lia).
  pose proof (seg_entry B HB np ps s j Mo Hp5 Hs Hsb Hj ltac:(lia) HMo1) as Hstep.
  fold n in Hstep.
  assert (HMn : Mz n = Mz (n - 1) + mu (Z.to_nat n)) by (apply Mz_succ; lia).
  set (Mo' := step_M (s + j) (segment np ps s).[j] Mo) in *.
  assert (HMo' : φ Mo' = Mz n + 2 ^ 40) by lia.
  assert (Hmu := mu_bound (Z.to_nat n)).
  assert (HTb : φ T <= 2 ^ 22) by (rewrite HT; apply thr_bnd; lia).
  assert (HSlow : slow (s + j) Mo' <> 0%uint63 -> St a0 n (slow (s + j) Mo')).
  { intro Hne. destruct (slow_ok (s + j) Mo' ltac:(lia) ltac:(lia) Hne) as [Heq [Hgood H33]].
    rewrite Heq. rewrite Hsj in Hgood, H33. split; [auto|]. split.
    - destruct (Z.le_gt_cases 33 n) as [H|H]; [specialize (H33 H); lia|].
      pose proof (Mz_bound n ltac:(lia)). lia.
    - intros k Hk. destruct (Z.eq_dec k n) as [->|Hkn]; [|apply HG; lia].
      unfold good. replace (Mz n) with (φ Mo' - 2 ^ 40) by lia. exact Hgood. }
  rewrite !leb_Z.
  assert (E1 : φ (OFF - T) = 2 ^ 40 - φ T) by (rewrite sub_nov; rewrite phiOFF; lia).
  assert (E2 : φ (OFF + T) = 2 ^ 40 + φ T) by (rewrite add_nov; rewrite phiOFF; unfold wB63; lia).
  rewrite E1, E2.
  destruct (Z.leb_spec (2 ^ 40 - φ T) (φ Mo')); [|exact HSlow].
  destruct (Z.leb_spec (φ Mo') (2 ^ 40 + φ T)); [|exact HSlow].
  intros _. split; [auto|].
  assert (Hab : Z.abs (Mz n) <= φ T) by lia.
  rewrite HT in Hab. destruct (thr_ok n0 n (Mz n) ltac:(lia) Hab) as [Hgood _].
  split; [lia|].
  intros k Hk. destruct (Z.eq_dec k n) as [->|Hkn]; [exact Hgood|apply HG; lia].
Qed.

Lemma Inv_eq e e' Mo : e = e' -> Inv a0 e Mo -> Inv a0 e' Mo.
Proof. intros ->; auto. Qed.

Lemma Inv_zero e : Inv a0 e 0%uint63.
Proof. intro H; exfalso; apply H; reflexivity. Qed.

Lemma seg_run_ok (lo hi s Mo : int) :
  φ lo = a0 -> a0 <= φ hi <= 10000000000000 -> φ hi < (φ B + 1) * (φ B + 1) ->
  φ s mod 180180 = 0 -> φ s <= φ hi -> a0 <= φ s + 1441440 - 1 ->
  Inv a0 (Z.max (a0 - 1) (φ s - 1)) Mo ->
  Inv a0 (Z.min (φ hi) (φ s + 1441440 - 1)) (seg_run np ps lo hi s Mo).
Proof.
  intros Hlo Hhi HhiB Hs Hshi HsL HI. unfold seg_run.
  destruct (Mo =? 0)%uint63 eqn:E0; [apply Inv_zero|]. cbv zeta.
  pose proof phiL as HL.
  assert (Hj0 : φ (if (s <? lo)%uint63 then lo - s else 0%uint63) = Z.max a0 (φ s) - φ s).
  { rewrite ltb_Z. destruct (Z.ltb_spec (φ s) (φ lo)).
    - rewrite sub_nov; lia.
    - change (φ 0) with 0. lia. }
  assert (Hj1 : φ (if (hi - s <? L)%uint63 then hi - s + 1 else L) = Z.min (φ hi) (φ s + 1441440 - 1) - φ s + 1).
  { assert (Ehs : φ (hi - s) = φ hi - φ s) by (rewrite sub_nov; lia).
    rewrite ltb_Z, Ehs. destruct (Z.ltb_spec (φ hi - φ s) (φ L)).
    - rewrite add_nov; rewrite Ehs; change (φ 1) with 1; unfold wB63; lia.
    - lia. }
  set (j0 := (if s <? lo then lo - s else 0)%uint63) in *.
  set (j1 := (if hi - s <? L then hi - s + 1 else L)%uint63) in *.
  set (n0 := (s + j0)%uint63).
  assert (Hn0 : φ n0 = Z.max a0 (φ s)) by (unfold n0; rewrite add_nov; unfold wB63; lia).
  assert (h1 : 0 < φ 1) by (change (φ 1) with 1; lia).
  assert (h2 : 4 * φ j1 + 16 * φ 1 < wB63) by (change (φ 1) with 1; unfold wB63; lia).
  assert (h3 : φ j1 <= 2 ^ 42 * φ 1) by (change (φ 1) with 1; lia).
  rewrite (loop_spec _ j0 1 j1 Mo h1 h2 h3).
  change (φ 1) with 1.
  set (C := cnt (φ j0) 1 (φ j1)).
  assert (HC : C = φ j1 - φ j0).
  { unfold C, cnt. destruct (Z.ltb_spec (φ j0) (φ j1)); [|lia].
    replace (φ j1 - φ j0 + 1 - 1) with (φ j1 - φ j0) by ring. apply Z.div_1_r. }
  set (E := Z.max (a0 - 1) (φ s - 1)) in *.
  apply (Inv_eq (E + Z.of_nat (Z.to_nat C))); [lia|].
  apply (zfold_inv _ (Z.to_nat C) (fun k y => Inv a0 (E + k) y)).
  - apply (Inv_eq E); [lia|exact HI].
  - intros k y Hk Hy.
    assert (Hjk : φ (of_Z (φ j0 + k * 1)) = φ j0 + k) by (rewrite of_Z_phi; unfold wB63; lia).
    apply (Inv_eq (φ s + φ (of_Z (φ j0 + k * 1)))); [lia|].
    apply (scan1_ok s (thr n0) (of_Z (φ j0 + k * 1)) y n0); try lia; auto.
    apply (Inv_eq (E + k)); [lia|exact Hy].
Qed.

Lemma run_ok (a b Mo : int) :
  φ a = a0 -> a0 <= φ b <= 10000000000000 -> φ b < (φ B + 1) * (φ B + 1) ->
  Inv a0 (a0 - 1) Mo -> Inv a0 (φ b) (run B a b Mo).
Proof.
  intros Ha Hb HbB HI. unfold run. rewrite Hp5. cbv beta iota zeta.
  pose proof phiL as HL. pose proof phiW as HW.
  assert (Hs0 : φ (a - a mod W) = a0 - a0 mod 180180).
  { rewrite sub_nov; rewrite mod_spec, HW, Ha; [lia|]. pose proof (Z.mod_le a0 180180); lia. }
  assert (Hb1 : φ (b + 1) = φ b + 1) by (rewrite add_nov; change (φ 1) with 1; unfold wB63; lia).
  set (s0 := a0 - a0 mod 180180) in *.
  assert (Hm : 0 <= a0 mod 180180 < 180180) by (apply Z.mod_pos_bound; lia).
  assert (h1 : 0 < φ L) by lia.
  assert (h2 : 4 * φ (b + 1) + 16 * φ L < wB63) by (unfold wB63; lia).
  assert (h3 : φ (b + 1) <= 2 ^ 42 * φ L) by lia.
  rewrite (loop_spec _ (a - a mod W) L (b + 1) Mo h1 h2 h3).
  rewrite Hs0, HL, Hb1.
  set (C := cnt s0 1441440 (φ b + 1)).
  destruct (cnt_spec s0 1441440 (φ b + 1) ltac:(lia) ltac:(lia)) as [HC1 [HC2 HC3]]. fold C in HC1, HC2, HC3.
  set (ek := fun k => Z.max (a0 - 1) (Z.min (φ b) (s0 + k * 1441440 - 1))).
  apply (Inv_eq (ek (Z.of_nat (Z.to_nat C)))); [unfold ek; lia|].
  apply (zfold_inv _ (Z.to_nat C) (fun k y => Inv a0 (ek k) y)).
  - apply (Inv_eq (a0 - 1)); [unfold ek; lia|exact HI].
  - intros k y Hk Hy.
    assert (Hsk : φ (of_Z (s0 + k * 1441440)) = s0 + k * 1441440) by (rewrite of_Z_phi; unfold wB63; lia).
    apply (Inv_eq (Z.min (φ b) (φ (of_Z (s0 + k * 1441440)) + 1441440 - 1))); [unfold ek; lia|].
    apply seg_run_ok; rewrite ?Hsk; try lia.
    + apply (Inv_eq (ek k)); [unfold ek; lia|exact Hy].
Qed.

End Scan.

(* ---------- the check ---------- *)

Theorem check_spec (B a b : int) (m0 m1 : Z) :
  check B a b m0 m1 = true -> Mz (φ a - 1) = m0 ->
  Mz (φ b) = m1 /\ forall n, φ a <= n <= φ b -> good n.
Proof.
  unfold check. destruct (Zpre B a b m0 m1) eqn:HZ; [|discriminate].
  unfold Zpre in HZ. rewrite !Bool.andb_true_iff in HZ.
  destruct HZ as [[[[[[HB1 HB2] Ha1] Hab] Hb] HbB] [[[Hm0a Hm0b] Hm1a] Hm1b]].
  apply leb_spec in HB1, HB2, Ha1, Hab, Hb. apply ltb_spec in HbB.
  apply Z.leb_le in Hm0a, Hm0b, Hm1a, Hm1b.
  change (φ 13) with 13 in HB1. change (φ 2000000) with 2000000 in HB2.
  change (φ 1) with 1 in Ha1. change (φ 10000000000000) with 10000000000000 in Hb.
  assert (HB : 13 <= φ B <= 2000000) by lia.
  assert (HB1' : φ (B + 1) = φ B + 1) by (rewrite add_nov; change (φ 1) with 1; unfold wB63; lia).
  assert (HBB : φ ((B + 1) * (B + 1)) = (φ B + 1) * (φ B + 1))
    by (rewrite mul_nov; rewrite HB1'; unfold wB63; nia).
  rewrite HBB in HbB.
  intros Hfin Hm0. cbv zeta in Hfin.
  destruct (primes5 B) as [np ps] eqn:Hp5.
  change (to_Z OFF) with (2 ^ 40) in Hfin.
  set (Mo0 := of_Z (m0 + 2 ^ 40)) in *.
  assert (HMo0 : φ Mo0 = m0 + 2 ^ 40) by (unfold Mo0; rewrite of_Z_phi; unfold wB63; lia).
  assert (HI : Inv (φ a) (φ a - 1) Mo0).
  { intros _. split; [lia|]. split; [lia|]. intros k Hk; lia. }
  assert (HR : Inv (φ a) (φ b) (run B a b Mo0)) by (eapply run_ok; eauto; lia).
  set (Mo := run B a b Mo0) in *.
  apply Bool.andb_true_iff in Hfin as [Hne Heq].
  apply Bool.negb_true_iff in Hne. apply eqb_spec in Heq.
  assert (Hne' : Mo <> 0%uint63) by (intro E; rewrite E in Hne; discriminate).
  destruct (HR Hne') as [HMo [_ HG]].
  split; [|exact HG].
  rewrite Heq, of_Z_phi in HMo; [lia|unfold wB63; lia].
Qed.
