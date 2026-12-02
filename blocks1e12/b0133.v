From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0133 : check 404969 162000000001 164000000000 (23751)%Z (51974)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
