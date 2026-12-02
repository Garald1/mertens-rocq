From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0492 : check 939148 880000000001 882000000000 (-33718)%Z (-62166)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
