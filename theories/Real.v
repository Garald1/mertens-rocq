(* Real.v — from the integer bounds at every n <= X to the statements for real x. *)
From Stdlib Require Import ZArith Reals Lra Lia.
From Mertens Require Import Mu Check Chain.
Open Scope R_scope.

(* M on the reals: M x := M (floor x) *)
Definition MR (x : R) : Z := M (Z.to_nat (Int_part x)).

Lemma abs_bound (m x c : R) : 0 <= c -> 0 <= x -> m * m <= c * c * x -> Rabs m <= c * sqrt x.
Proof.
  intros Hc Hx H. apply Rsqr_incr_0_var.
  - rewrite <- Rsqr_abs, Rsqr_mult, Rsqr_sqrt by exact Hx. unfold Rsqr. lra.
  - apply Rmult_le_pos; [exact Hc|apply sqrt_pos].
Qed.

Lemma floor_facts (x : R) (lo : Z) : IZR lo <= x -> (lo <= Int_part x)%Z /\ IZR (Int_part x) <= x.
Proof.
  intro H. destruct (base_Int_part x) as [H1 H2]. split; [|exact H1].
  assert (IZR lo < IZR (Int_part x) + 1) by lra.
  rewrite <- plus_IZR in H0. apply lt_IZR in H0. lia.
Qed.

Lemma Int_part_IZR (z : Z) : Int_part (IZR z) = z.
Proof.
  destruct (base_Int_part (IZR z)) as [H1 H2]. apply le_IZR in H1.
  assert (IZR (Int_part (IZR z) - z) > IZR (-1)) by (rewrite minus_IZR; lra).
  apply lt_IZR in H. lia.
Qed.

Lemma MR_IZR (z : Z) : MR (IZR z) = Mz z.
Proof. unfold MR, Mz. rewrite Int_part_IZR. reflexivity. Qed.

Section R.
Variable X : Z.
Hypothesis HG : forall n, (1 <= n <= X)%Z -> good n.

Let fl (x : R) : Z := Int_part x.

Lemma good_at (x : R) (lo : Z) : (1 <= lo)%Z -> IZR lo <= x <= IZR X ->
  (lo <= fl x)%Z /\ IZR (fl x) <= x /\ good (fl x).
Proof.
  intros Hlo [H1 H2]. destruct (floor_facts x lo H1) as [Hf1 Hf2]. unfold fl.
  split; [exact Hf1|]. split; [exact Hf2|]. apply HG. split; [lia|].
  apply le_IZR. lra.
Qed.

Theorem bound_0571 (x : R) : 33 <= x <= IZR X -> Rabs (IZR (MR x)) <= 571 / 1000 * sqrt x.
Proof.
  intro Hx. destruct (good_at x 33 ltac:(lia) Hx) as [Hf1 [Hf2 [Hs _]]].
  specialize (Hs Hf1). unfold MR. fold (fl x). unfold Mz in Hs.
  set (m := M (Z.to_nat (fl x))) in *.
  apply IZR_le in Hs. rewrite !mult_IZR in Hs.
  apply abs_bound; [lra|lra|].
  assert (0 <= IZR m * IZR m) by nra. lra.
Qed.

Theorem bound_sharp (x : R) : 33 <= x <= IZR X ->
  Rabs (IZR (MR x)) / sqrt x <= 50286 / sqrt 7766842813.
Proof.
  intro Hx. destruct (good_at x 33 ltac:(lia) Hx) as [Hf1 [Hf2 [Hs _]]].
  specialize (Hs Hf1). unfold MR. fold (fl x). unfold Mz in Hs.
  set (m := M (Z.to_nat (fl x))) in *.
  apply IZR_le in Hs. rewrite !mult_IZR in Hs.
  assert (HC : 0 < sqrt 7766842813) by (apply sqrt_lt_R0; lra).
  assert (Hsx : 0 < sqrt x) by (apply sqrt_lt_R0; lra).
  set (c := 50286 / sqrt 7766842813).
  assert (Hc2 : c * c = 2528681796 / 7766842813).
  { unfold c. replace (50286 / sqrt 7766842813 * (50286 / sqrt 7766842813))
      with (50286 * 50286 / (sqrt 7766842813 * sqrt 7766842813)) by (field; lra).
    rewrite sqrt_sqrt by lra. lra. }
  assert (Hb : Rabs (IZR m) <= c * sqrt x).
  { apply abs_bound; [unfold c; apply Rlt_le, Rdiv_lt_0_compat; lra|lra|].
    rewrite Hc2. apply (Rmult_le_reg_l 7766842813); [lra|].
    replace (7766842813 * (2528681796 / 7766842813 * x)) with (2528681796 * x) by (field; lra).
    nra. }
  apply (Rmult_le_reg_r (sqrt x)); [exact Hsx|].
  replace (Rabs (IZR m) / sqrt x * sqrt x) with (Rabs (IZR m)) by (field; lra). exact Hb.
Qed.

Theorem bound_half (x : R) : 201 <= x < 7725038629 -> x <= IZR X ->
  Rabs (IZR (MR x)) <= sqrt x / 2.
Proof.
  intros [H1 H2] H3. destruct (good_at x 201 ltac:(lia) (conj H1 H3)) as [Hf1 [Hf2 [_ Hv]]].
  assert (Hf3 : (fl x <= 7725038628)%Z).
  { assert (IZR (fl x) < 7725038629) by lra. apply lt_IZR in H. lia. }
  specialize (Hv (conj Hf1 Hf3)). unfold MR. fold (fl x). unfold Mz in Hv.
  set (m := M (Z.to_nat (fl x))) in *.
  apply IZR_le in Hv. rewrite !mult_IZR in Hv.
  replace (sqrt x / 2) with (/ 2 * sqrt x) by lra.
  apply abs_bound; [lra|lra|]. nra.
Qed.

End R.
