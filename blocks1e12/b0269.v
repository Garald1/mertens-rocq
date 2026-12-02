From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0269 : check 660302 434000000001 436000000000 (16750)%Z (14578)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
