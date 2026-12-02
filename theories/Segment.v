(* Segment.v — every entry of segment np ps s satisfies Ent for the primes <= B. *)
From Stdlib Require Import ZArith Lia List Uint63 ZifyUint63 PArray Znumtheory.
From Mertens Require Import Kernel Loop Arr Sieve Ent.
Import ListNotations.
Open Scope Z_scope.

Lemma phiW : φ W = 180180. Proof. vm_compute. reflexivity. Qed.
Lemma phiL : φ L = 1441440. Proof. vm_compute. reflexivity. Qed.

Lemma land1 (x : int) : φ (x land 1) = φ x mod 2.
Proof. rewrite land_spec'. change (φ 1) with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma upd_val (p e : int) : 0 <= φ p * (φ e - φ e mod 2) + 1 < wB63 ->
  φ (p * (e - (e land 1)) + (1 - (e land 1))) = updZ (φ p) (φ e).
Proof.
  intro H. unfold updZ.
  assert (Hm : 0 <= φ e mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  pose proof (phi_bnd e).
  pose proof (Z.mod_le (φ e) 2 ltac:(lia) ltac:(lia)).
  assert (E1 : φ (e - (e land 1)) = φ e - φ e mod 2) by (rewrite sub_nov; rewrite land1; lia).
  assert (E2 : φ (1 - (e land 1)) = 1 - φ e mod 2)
    by (rewrite sub_nov; rewrite land1; change (φ 1) with 1; lia).
  assert (E3 : φ (p * (e - (e land 1))) = φ p * (φ e - φ e mod 2)) by (rewrite mul_nov, E1; lia).
  rewrite add_nov; rewrite E3, E2; lia.
Qed.

Lemma first_val (s q : int) : 0 < φ q -> φ (first s q) = (φ q - φ s mod φ q) mod φ q.
Proof.
  intro Hq. unfold first. rewrite mod_spec, sub_nov, mod_spec; auto.
  rewrite mod_spec. pose proof (Z.mod_pos_bound (φ s) (φ q) Hq). lia.
Qed.

Lemma first_spec (s q : int) (j : Z) : 0 < φ q -> 0 <= j ->
  ((φ (first s q) <=? j) && ((j - φ (first s q)) mod φ q =? 0) = true <-> (φ s + j) mod φ q = 0).
Proof.
  intros Hq Hj. rewrite first_val by auto.
  set (r := φ s mod φ q). pose proof (Z.mod_pos_bound (φ s) (φ q) Hq) as Hr. fold r in Hr.
  assert (Hs : φ s = φ q * (φ s / φ q) + r) by (apply Z.div_mod; lia).
  set (f := (φ q - r) mod φ q).
  assert (Hf : 0 <= f < φ q) by (apply Z.mod_pos_bound; lia).
  assert (Hfr : (f + r) mod φ q = 0).
  { unfold f. rewrite Z.add_mod_idemp_l by lia. replace (φ q - r + r) with (φ q) by ring. apply Z.mod_same; lia. }
  assert (Hsj : (φ s + j) mod φ q = (r + j) mod φ q).
  { rewrite Hs. replace (φ q * (φ s / φ q) + r + j) with (r + j + (φ s / φ q) * φ q) by ring.
    apply Z_mod_plus_full. }
  rewrite Hsj. rewrite Bool.andb_true_iff, Z.leb_le, Z.eqb_eq. split.
  - intros [H1 H2]. apply Z.mod_divide in H2; [|lia]. destruct H2 as [t Ht].
    replace (r + j) with ((f + r) + t * φ q) by lia. rewrite Z_mod_plus_full. auto.
  - intro H. apply Z.mod_divide in H; [|lia]. destruct H as [t Ht].
    apply Z.mod_divide in Hfr; [|lia]. destruct Hfr as [u Hu].
    assert (Hjf : j - f = (t - u) * φ q) by lia.
    split.
    + assert (~ j < f); [|lia]. intro. assert (t - u < 0 \/ t - u >= 0) as [Hn|Hn] by lia; nia.
    + rewrite Hjf. apply Z.mod_mul. lia.
Qed.

(* ---------- the pattern ---------- *)

Definition pl : list Z := [13; 11; 7; 5; 3; 2].

Definition pat_expected (j : Z) : Z :=
  if (j mod 4 =? 0) || (j mod 9 =? 0) then 0 else 2 * prodS pl j + cntS pl j mod 2.

Definition pat_ok (j : int) (b : bool) : bool := b && Z.eqb (φ (pat_entry j)) (pat_expected (φ j)).

Lemma pat_all_ok : loop pat_ok 0 1 W true = true.
Proof. Time vm_compute. reflexivity. Time Qed.

Lemma zfold_and (P : int -> bool) l b :
  zfold (fun j b => b && P j) l b = true -> b = true /\ forall i, In i l -> P (of_Z i) = true.
Proof.
  revert b. induction l as [|i l IH]; intros b H; [split; [auto|intros ? []]|].
  rewrite zfold_cons in H. apply IH in H as [H1 H2]. apply Bool.andb_true_iff in H1 as [H1 H3].
  split; [auto|]. intros i' [<-|Hi]; auto.
Qed.

Lemma pat_entry_ok0 (j : int) : 0 <= φ j < φ W -> φ (pat_entry j) = pat_expected (φ j).
Proof.
  intro Hj. pose proof pat_all_ok as H.
  assert (h1 : 0 < φ 1) by (apply Z.ltb_lt; vm_compute; reflexivity).
  assert (h2 : 4 * φ W + 16 * φ 1 < wB63) by (apply Z.ltb_lt; vm_compute; reflexivity).
  assert (h3 : φ W <= 2 ^ 42 * φ 1) by (apply Z.leb_le; vm_compute; reflexivity).
  pose proof (eq_trans (eq_sym (loop_spec pat_ok 0 1 W true h1 h2 h3)) H) as H'. clear H. rename H' into H.
  unfold pat_ok in H.
  apply zfold_and in H as [_ H].
  specialize (H (φ j)). rewrite of_to_Z in H. apply Z.eqb_eq, H.
  change (φ 0) with 0. change (φ 1) with 1. apply in_zrng_cnt; [lia|]. split; [lia|]. apply Z.mod_1_r.
Qed.

Lemma mod_W_int (j p : int) : (φ p | 180180) -> 0 < φ p -> (j mod p)%uint63 = ((j mod W) mod p)%uint63.
Proof.
  intros Hd Hp. apply to_Z_inj. rewrite !mod_spec. rewrite phiW.
  rewrite (Zmod_div_mod (φ p) 180180 (φ j)); auto; lia.
Qed.

Lemma pat_entry_mod (j : int) : pat_entry j = pat_entry (j mod W).
Proof.
  unfold pat_entry, pf.
  rewrite (mod_W_int j 4 ltac:(exists 45045; reflexivity) ltac:(reflexivity)),
    (mod_W_int j 9 ltac:(exists 20020; reflexivity) ltac:(reflexivity)),
    (mod_W_int j 2 ltac:(exists 90090; reflexivity) ltac:(reflexivity)),
    (mod_W_int j 3 ltac:(exists 60060; reflexivity) ltac:(reflexivity)),
    (mod_W_int j 5 ltac:(exists 36036; reflexivity) ltac:(reflexivity)),
    (mod_W_int j 7 ltac:(exists 25740; reflexivity) ltac:(reflexivity)),
    (mod_W_int j 11 ltac:(exists 16380; reflexivity) ltac:(reflexivity)),
    (mod_W_int j 13 ltac:(exists 13860; reflexivity) ltac:(reflexivity)).
  reflexivity.
Qed.

Lemma pat_entry_ok (j : int) : φ (pat_entry j) = pat_expected (φ j mod 180180).
Proof.
  rewrite pat_entry_mod, pat_entry_ok0; rewrite mod_spec; rewrite phiW; [reflexivity|].
  apply Z.mod_pos_bound; lia.
Qed.

Lemma pattern_eq : pattern = loop pat_set 0 1 L (make L 0)%uint63.
Proof. reflexivity. Qed.

(* NB: never run lia/zify with a hypothesis about a large computed array in context: it hangs. *)
Lemma pattern_get (j : int) : 0 <= φ j < φ L -> pattern.[j] = pat_entry j.
Proof.
  intro Hj.
  assert (E1 : (0 <=? φ j) = true) by (apply Z.leb_le; lia).
  assert (E2 : (φ j <? φ L) = true) by (apply Z.ltb_lt; lia).
  rewrite pattern_eq.
  destruct (setloop (fun j _ => pat_entry j) pat_set 0 1 L (make L 0)%uint63 j) as [Hg _].
  - reflexivity.
  - change (φ 1) with 1; lia.
  - rewrite phiL; change (φ 1) with 1; unfold wB63; lia.
  - rewrite phiL; change (φ 1) with 1; lia.
  - rewrite length_make_small; rewrite phiL; lia.
  - rewrite Hg. change (φ 0) with 0. change (φ 1) with 1. rewrite Z.mod_1_r.
    rewrite E1, E2, Z.eqb_refl. reflexivity.
Qed.
