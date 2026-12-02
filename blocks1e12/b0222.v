From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0222 : check 584807 340000000001 342000000000 (-213689)%Z (-163999)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
