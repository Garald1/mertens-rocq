From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0436 : check 877496 768000000001 770000000000 (-210869)%Z (-226474)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
