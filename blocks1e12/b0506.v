From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0506 : check 953939 908000000001 910000000000 (71328)%Z (78165)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
