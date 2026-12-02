From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0486 : check 932737 868000000001 870000000000 (27748)%Z (24383)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
