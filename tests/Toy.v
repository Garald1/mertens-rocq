From Stdlib Require Import ZArith Uint63 PArray ZifyUint63 Lia Reals Lra.
From Mertens Require Import Kernel.
Open Scope uint63_scope.
Check sqrt_spec.
Check get_set_same. Check get_set_other. Check get_copy. Check get_make. Check length_set. Check length_make.
Lemma toy : check 31 1 1000 0 2 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma toy2 (x y : int) : (to_Z x < 2^40 -> to_Z y < 2^40 -> to_Z (x + y) = to_Z x + to_Z y)%Z.
Proof. intros; lia. Qed.
Lemma toyR : (0 < sqrt 2)%R.
Proof. apply Rlt_le_trans with 1%R; [lra|]. rewrite <- sqrt_1. apply sqrt_le_1_alt. lra. Qed.
Print Assumptions toy.
Print Assumptions toy2.
Print Assumptions toyR.
