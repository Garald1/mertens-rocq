From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0209 : check 562138 314000000001 316000000000 (63136)%Z (21231)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
