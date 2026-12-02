From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0197 : check 540370 290000000001 292000000000 (80652)%Z (96697)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
