From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0190 : check 527257 276000000001 278000000000 (19008)%Z (75129)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
