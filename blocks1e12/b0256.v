From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0256 : check 640312 408000000001 410000000000 (78350)%Z (80270)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
