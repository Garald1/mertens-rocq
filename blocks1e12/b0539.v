From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0539 : check 987927 974000000001 976000000000 (45262)%Z (63420)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
