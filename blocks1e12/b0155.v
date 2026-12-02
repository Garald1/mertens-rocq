From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0155 : check 456070 206000000001 208000000000 (17544)%Z (-30715)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
