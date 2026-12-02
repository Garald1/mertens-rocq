From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0080 : check 281069 78000000001 79000000000 (23548)%Z (-14970)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
