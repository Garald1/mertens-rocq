From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0390 : check 823407 676000000001 678000000000 (194957)%Z (92705)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
