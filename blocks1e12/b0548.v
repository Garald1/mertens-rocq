From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0548 : check 996995 992000000001 994000000000 (124686)%Z (115945)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
