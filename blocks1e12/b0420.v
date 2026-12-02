From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0420 : check 859069 736000000001 738000000000 (99068)%Z (147430)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
