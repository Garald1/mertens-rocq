From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0066 : check 254950 64000000001 65000000000 (9752)%Z (26298)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
