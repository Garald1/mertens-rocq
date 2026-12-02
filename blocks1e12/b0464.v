From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0464 : check 908845 824000000001 826000000000 (-228773)%Z (-224750)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
