From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0419 : check 857904 734000000001 736000000000 (126280)%Z (99068)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
