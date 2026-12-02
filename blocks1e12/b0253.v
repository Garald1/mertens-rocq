From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0253 : check 635609 402000000001 404000000000 (266096)%Z (207609)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
