From Stdlib Require Import ZArith Uint63 PArray.
From Mertens Require Import Kernel.
Open Scope uint63_scope.
Time Eval vm_compute in (pattern.[5]).
Time Eval vm_compute in (let p := pattern in (p.[5], p.[7])).
Time Eval vm_compute in (copy pattern).[5].
Time Eval vm_compute in (loop (fun j (x:int) => x + j) 0 1 L 0).
Time Eval vm_compute in (loop (fun j (a:array int) => a.[j <- j]) 0 1 L (make L 0)).[7].
Time Eval vm_compute in fst (primes5 316227).
Time Eval vm_compute in (let (np, ps) := primes5 316227 in (segment np ps 99999999360).[3]).
