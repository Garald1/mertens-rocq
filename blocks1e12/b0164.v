From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0164 : check 475394 224000000001 226000000000 (-98200)%Z (-64723)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
