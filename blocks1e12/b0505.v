From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0505 : check 952890 906000000001 908000000000 (97360)%Z (71328)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
