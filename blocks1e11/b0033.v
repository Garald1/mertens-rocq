From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0033 : check 178885 31000000001 32000000000 (34234)%Z (13399)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
