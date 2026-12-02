From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0418 : check 856737 732000000001 734000000000 (135760)%Z (126280)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
