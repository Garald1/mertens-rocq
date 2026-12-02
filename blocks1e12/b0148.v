From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0148 : check 440454 192000000001 194000000000 (69201)%Z (31016)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
