From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0468 : check 913236 832000000001 834000000000 (-210698)%Z (-200468)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
