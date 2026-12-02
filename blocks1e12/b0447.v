From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0447 : check 889943 790000000001 792000000000 (-135284)%Z (-192394)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
