From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0330 : check 746993 556000000001 558000000000 (-118363)%Z (-156867)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
