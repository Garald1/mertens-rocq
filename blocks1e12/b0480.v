From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0480 : check 926282 856000000001 858000000000 (-42199)%Z (-78941)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
