From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0192 : check 531036 280000000001 282000000000 (66106)%Z (84573)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
