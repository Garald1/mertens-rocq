From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0250 : check 630872 396000000001 398000000000 (135351)%Z (124685)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
