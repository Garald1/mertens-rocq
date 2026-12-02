From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0116 : check 360555 128000000001 130000000000 (-16292)%Z (-101157)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
