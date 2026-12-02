From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0547 : check 995991 990000000001 992000000000 (73451)%Z (124686)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
