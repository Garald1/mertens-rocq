From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0427 : check 867179 750000000001 752000000000 (-82721)%Z (-107569)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
