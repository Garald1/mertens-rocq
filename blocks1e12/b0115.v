From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0115 : check 357770 126000000001 128000000000 (-13716)%Z (-16292)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
