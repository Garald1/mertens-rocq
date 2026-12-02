From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0150 : check 444971 196000000001 198000000000 (32066)%Z (20178)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
