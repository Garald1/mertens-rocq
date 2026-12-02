From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0260 : check 646529 416000000001 418000000000 (118971)%Z (133313)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
