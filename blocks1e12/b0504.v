From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0504 : check 951840 904000000001 906000000000 (18282)%Z (97360)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
