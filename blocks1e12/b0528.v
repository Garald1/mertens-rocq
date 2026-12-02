From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0528 : check 976729 952000000001 954000000000 (-62379)%Z (-94498)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
