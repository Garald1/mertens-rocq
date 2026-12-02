From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0198 : check 542217 292000000001 294000000000 (96697)%Z (117502)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
