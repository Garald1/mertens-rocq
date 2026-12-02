From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0421 : check 860232 738000000001 740000000000 (147430)%Z (117404)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
