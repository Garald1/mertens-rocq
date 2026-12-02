From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0241 : check 616441 378000000001 380000000000 (-28698)%Z (-51112)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
