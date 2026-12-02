From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0304 : check 711336 504000000001 506000000000 (4294)%Z (28398)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
