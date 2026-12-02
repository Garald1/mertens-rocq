From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0370 : check 798749 636000000001 638000000000 (66320)%Z (43160)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
