From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0353 : check 777174 602000000001 604000000000 (-60751)%Z (-70065)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
