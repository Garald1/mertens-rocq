From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0428 : check 868331 752000000001 754000000000 (-107569)%Z (-87927)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
