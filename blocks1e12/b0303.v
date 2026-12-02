From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0303 : check 709929 502000000001 504000000000 (27056)%Z (4294)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
