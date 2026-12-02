From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0334 : check 752329 564000000001 566000000000 (-206327)%Z (-191078)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
