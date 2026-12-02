From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0449 : check 892188 794000000001 796000000000 (-209635)%Z (-213761)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
