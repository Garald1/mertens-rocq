From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0255 : check 638748 406000000001 408000000000 (98295)%Z (78350)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
