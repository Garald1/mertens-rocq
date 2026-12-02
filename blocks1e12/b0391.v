From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0391 : check 824621 678000000001 680000000000 (92705)%Z (157974)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
