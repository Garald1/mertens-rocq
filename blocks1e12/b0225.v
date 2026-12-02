From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0225 : check 589915 346000000001 348000000000 (-100034)%Z (-103779)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
