From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0432 : check 872926 760000000001 762000000000 (-99445)%Z (-146193)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
