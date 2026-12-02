From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0233 : check 603324 362000000001 364000000000 (-71563)%Z (-30969)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
