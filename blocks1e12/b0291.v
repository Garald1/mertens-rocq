From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0291 : check 692820 478000000001 480000000000 (48160)%Z (119618)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
