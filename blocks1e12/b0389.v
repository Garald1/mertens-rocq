From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0389 : check 822192 674000000001 676000000000 (197569)%Z (194957)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
