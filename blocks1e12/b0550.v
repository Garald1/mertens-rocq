From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0550 : check 998999 996000000001 998000000000 (81978)%Z (97398)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
