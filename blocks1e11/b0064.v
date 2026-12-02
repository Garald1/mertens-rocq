From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0064 : check 250998 62000000001 63000000000 (-26842)%Z (-610)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
