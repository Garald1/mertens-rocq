From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0450 : check 893308 796000000001 798000000000 (-213761)%Z (-234110)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
