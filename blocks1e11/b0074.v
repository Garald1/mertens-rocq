From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0074 : check 270185 72000000001 73000000000 (55659)%Z (56479)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
