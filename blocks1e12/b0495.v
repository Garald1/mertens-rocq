From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0495 : check 942337 886000000001 888000000000 (-57622)%Z (-65929)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
