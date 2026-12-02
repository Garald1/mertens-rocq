From Stdlib Require Import ZArith Uint63.
From Mertens Require Import Kernel.
Open Scope uint63_scope.

Lemma b0431 : check 871779 758000000001 760000000000 (-107676)%Z (-99445)%Z = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
