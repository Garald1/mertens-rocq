From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0363 : check 789936 622000000001 624000000000 (69593)%Z (91149)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
