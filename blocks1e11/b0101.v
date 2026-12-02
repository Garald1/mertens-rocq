From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0101 : check 316227 99000000001 100000000000 (-82543)%Z (-87856)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
