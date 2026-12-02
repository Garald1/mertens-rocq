From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0437 : check 878635 770000000001 772000000000 (-226474)%Z (-247168)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
