From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0218 : check 577927 332000000001 334000000000 (-259822)%Z (-238914)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
