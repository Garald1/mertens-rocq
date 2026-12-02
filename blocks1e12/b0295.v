From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0295 : check 698569 486000000001 488000000000 (115352)%Z (60268)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
