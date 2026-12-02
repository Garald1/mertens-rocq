From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0183 : check 513809 262000000001 264000000000 (99515)%Z (71576)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
