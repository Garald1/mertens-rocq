From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0163 : check 473286 222000000001 224000000000 (-139832)%Z (-98200)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
