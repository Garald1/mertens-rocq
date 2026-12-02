From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0240 : check 614817 376000000001 378000000000 (13412)%Z (-28698)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
