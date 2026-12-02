From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0451 : check 894427 798000000001 800000000000 (-234110)%Z (-268434)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
