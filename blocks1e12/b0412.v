From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0412 : check 849705 720000000001 722000000000 (290334)%Z (311121)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
