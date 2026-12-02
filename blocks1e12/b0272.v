From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0272 : check 664830 440000000001 442000000000 (-10715)%Z (-4650)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
