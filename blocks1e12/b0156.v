From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0156 : check 458257 208000000001 210000000000 (-30715)%Z (-12808)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
