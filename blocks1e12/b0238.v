From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0238 : check 611555 372000000001 374000000000 (-55000)%Z (-20657)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
