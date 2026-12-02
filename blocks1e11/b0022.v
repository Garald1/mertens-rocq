From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0022 : check 144913 20000000001 21000000000 (48723)%Z (-4217)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
