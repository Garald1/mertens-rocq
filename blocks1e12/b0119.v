From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0119 : check 368781 134000000001 136000000000 (-79983)%Z (-44075)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
