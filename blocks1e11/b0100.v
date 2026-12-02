From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0100 : check 314642 98000000001 99000000000 (-71198)%Z (-82543)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
