From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0532 : check 980815 960000000001 962000000000 (-79455)%Z (-57789)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
