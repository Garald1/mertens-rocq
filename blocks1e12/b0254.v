From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0254 : check 637181 404000000001 406000000000 (207609)%Z (98295)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
