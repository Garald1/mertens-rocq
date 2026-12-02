From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0374 : check 803741 644000000001 646000000000 (62921)%Z (118652)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
