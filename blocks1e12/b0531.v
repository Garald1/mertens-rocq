From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0531 : check 979795 958000000001 960000000000 (-98526)%Z (-79455)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
