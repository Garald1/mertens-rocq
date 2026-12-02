From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0224 : check 588217 344000000001 346000000000 (-114434)%Z (-100034)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
