From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0140 : check 421900 176000000001 178000000000 (-3522)%Z (21204)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
