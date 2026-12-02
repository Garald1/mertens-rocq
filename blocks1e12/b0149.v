From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0149 : check 442718 194000000001 196000000000 (31016)%Z (32066)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
