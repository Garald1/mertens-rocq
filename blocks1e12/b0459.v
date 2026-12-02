From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0459 : check 903327 814000000001 816000000000 (-188735)%Z (-204916)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
