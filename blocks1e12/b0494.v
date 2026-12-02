From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0494 : check 941275 884000000001 886000000000 (906)%Z (-57622)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
