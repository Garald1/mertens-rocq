From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0087 : check 293257 85000000001 86000000000 (-2672)%Z (-24495)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
