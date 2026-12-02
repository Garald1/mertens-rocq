From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0129 : check 394968 154000000001 156000000000 (59179)%Z (-1007)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
