From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0515 : check 963327 926000000001 928000000000 (73114)%Z (71987)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
