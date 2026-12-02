From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0244 : check 621288 384000000001 386000000000 (10829)%Z (23523)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
