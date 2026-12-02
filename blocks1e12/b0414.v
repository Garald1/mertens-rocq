From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0414 : check 852056 724000000001 726000000000 (256755)%Z (207756)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
