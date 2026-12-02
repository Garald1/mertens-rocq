From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0529 : check 977752 954000000001 956000000000 (-94498)%Z (-60875)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
