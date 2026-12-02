From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0114 : check 354964 124000000001 126000000000 (-38293)%Z (-13716)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
