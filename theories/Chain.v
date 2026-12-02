(* Chain.v — joining consecutive checked blocks. *)
From Stdlib Require Import ZArith Lia Uint63.
From Mertens Require Import Kernel Check.
Open Scope Z_scope.

(* S x m: both bounds hold on [1, x] and M(x) = m *)
Definition S (x m : Z) : Prop := (forall n, 1 <= n <= x -> good n) /\ Mz x = m.

Lemma S0 : S 0 0.
Proof. split; [intros; lia|reflexivity]. Qed.

Lemma chainS (B a b : int) (x y m0 m1 : Z) :
  φ a = x + 1 -> φ b = y -> S x m0 -> check B a b m0 m1 = true -> S y m1.
Proof.
  intros Ha Hb [HG HM] Hc.
  destruct (check_spec B a b m0 m1 Hc) as [HM1 HG1]; [rewrite Ha; replace (x + 1 - 1) with x by ring; exact HM|].
  rewrite Hb in HM1, HG1. split; [|exact HM1].
  intros n Hn. destruct (Z.le_gt_cases n x); [apply HG; lia|apply HG1; lia].
Qed.
