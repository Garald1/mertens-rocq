From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0239 : check 613188 374000000001 376000000000 (-20657)%Z (13412)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
