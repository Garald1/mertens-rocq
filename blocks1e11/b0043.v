From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0043 : check 204939 41000000001 42000000000 (-6163)%Z (12358)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
