From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0067 : check 256904 65000000001 66000000000 (26298)%Z (40733)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
