From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0065 : check 252982 63000000001 64000000000 (-610)%Z (9752)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
