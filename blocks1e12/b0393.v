From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0393 : check 827042 682000000001 684000000000 (203178)%Z (168968)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
