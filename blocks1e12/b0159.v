From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0159 : check 464758 214000000001 216000000000 (-58113)%Z (-142806)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
