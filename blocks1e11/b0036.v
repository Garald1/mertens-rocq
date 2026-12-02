From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0036 : check 187082 34000000001 35000000000 (28281)%Z (-128)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
