From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0510 : check 958123 916000000001 918000000000 (58640)%Z (68406)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
