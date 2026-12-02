From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0252 : check 634034 400000000001 402000000000 (202631)%Z (266096)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
