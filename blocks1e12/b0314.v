From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0314 : check 725258 524000000001 526000000000 (6225)%Z (-8131)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
