(* Mu.v — the Moebius function and the Mertens function, defined independently of the computation,
   and the fact the sieve relies on: for 1 <= n < (B+1)^2, with D the primes p <= B dividing n,
   mu n = 0 if p^2 | n for some p in D, and otherwise mu n = (-1)^|D| if prod D = n, -(-1)^|D| if not. *)
From Stdlib Require Import ZArith.
From mathcomp Require Import boot.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Definition sgn (k : nat) : Z := if odd k then (-1)%Z else 1%Z.

Definition mu (n : nat) : Z :=
  if n == 0 then 0%Z
  else if all (fun p => logn p n == 1) (primes n) then ((-1) ^ Z.of_nat (size (primes n)))%Z
  else 0%Z.

Fixpoint M (n : nat) : Z := match n with 0 => 0%Z | k.+1 => (M k + mu k.+1)%Z end.

Lemma sgn_pow k : ((-1) ^ Z.of_nat k)%Z = sgn k.
Proof.
  elim: k => [|k IH]; first by [].
  rewrite Nat2Z.inj_succ Z.pow_succ_r.
  1: exact: Nat2Z.is_nonneg.
  rewrite IH /sgn /=. by case: (odd k).
Qed.

(* the primes <= B, increasing *)
Definition primes_upto (B : nat) : seq nat := [seq p <- iota 0 B.+1 | prime p].

Lemma mem_primes_upto B p : (p \in primes_upto B) = prime p && (p <= B).
Proof. by rewrite mem_filter mem_iota add0n ltnS andbC. Qed.

Lemma primes_upto_uniq B : uniq (primes_upto B).
Proof. by rewrite filter_uniq // iota_uniq. Qed.

Section Sieve.
Variables (B n : nat).
Hypotheses (Hn : 0 < n) (HB : n < B.+1 ^ 2).

Let D := [seq p <- primes_upto B | p %| n].

Lemma sq_mu0 : has (fun p => p ^ 2 %| n) D -> mu n = 0%Z.
Proof.
  case/hasP => p; rewrite mem_filter mem_primes_upto => /andP [pn /andP [pp _]] p2n.
  rewrite /mu; case: eqP => [n0|_]; first by move: Hn; rewrite n0.
  case: allP => // H. have: p \in primes n by rewrite mem_primes pp (Hn) pn.
  move/H/eqP => lp. move: p2n; rewrite pfactor_dvdn // lp //.
Qed.

Hypothesis Hsq : ~~ has (fun p => p ^ 2 %| n) D.

Lemma sqfree_logn p : p \in primes n -> logn p n = 1.
Proof.
  rewrite mem_primes => /and3P [pp _ pn].
  have l1 : 0 < logn p n by rewrite logn_gt0 mem_primes pp (Hn) pn.
  apply/eqP; rewrite eqn_leq l1 andbT leqNgt; apply/negP => l2.
  have p2n : p ^ 2 %| n by rewrite pfactor_dvdn.
  case: (leqP p B) => pB.
  - move/hasP: Hsq; apply; exists p => //. by rewrite mem_filter pn mem_primes_upto pp pB.
  - have : p ^ 2 <= n by apply: dvdn_leq.
    have : B.+1 ^ 2 <= p ^ 2 by rewrite leq_exp2r.
    move=> h1 h2. have := leq_trans h1 h2. by rewrite leqNgt HB.
Qed.

Lemma n_prod : n = \prod_(p <- primes n) p.
Proof.
  rewrite {1}(prod_prime_decomp Hn) prime_decompE big_map /=.
  apply: eq_big_seq => p pn. by rewrite sqfree_logn // expn1.
Qed.

Lemma D_perm : perm_eq D [seq p <- primes n | p <= B].
Proof.
  apply: uniq_perm; [by rewrite /D filter_uniq // primes_upto_uniq| by rewrite filter_uniq // primes_uniq|].
  move=> p; rewrite /D !mem_filter mem_iota add0n ltnS mem_primes (Hn) /=.
  by case: (p %| n); case: (prime p); case: (p <= B).
Qed.

Let T := [seq p <- primes n | ~~ (p <= B)].

Lemma T_small : size T <= 1.
Proof.
  rewrite leqNgt; apply/negP => sT.
  case ET : T sT => [|p [|q t]] // _.
  have pT : p \in T by rewrite ET mem_head.
  have qT : q \in T by rewrite ET !inE eqxx orbT.
  move: pT qT; rewrite !mem_filter -!ltnNge => /andP [pB pn] /andP [qB qn].
  have uT : uniq T by rewrite filter_uniq // primes_uniq.
  have pq : p != q by move: uT; rewrite ET /= inE negb_or => /andP [/andP [] ].
  move: pn qn; rewrite !mem_primes => /and3P [pp _ pn'] /and3P [qp _ qn'].
  have : p * q %| n by rewrite Gauss_dvd ?pn' ?qn' // prime_coprime // dvdn_prime2.
  move/dvdn_leq => /(_ Hn) h. have : B.+1 * B.+1 <= p * q by rewrite leq_mul.
  move=> h'. have := leq_trans h' h. by rewrite mulnn leqNgt HB.
Qed.

Theorem mu_sieve : mu n = if \prod_(p <- D) p == n then sgn (size D) else (- sgn (size D))%Z.
Proof.
  have Hn' : n != 0 by rewrite -lt0n.
  have Hprod : n = (\prod_(p <- D) p) * \prod_(p <- T) p.
  { rewrite {1}n_prod (bigID (fun p => p <= B)) /= (perm_big _ D_perm) !big_filter //. }
  have Hsize : size (primes n) = size D + size T.
  { rewrite (perm_size D_perm) /T !size_filter. symmetry. exact: (count_predC (fun p => p <= B)). }
  have Hall : all (fun p => logn p n == 1) (primes n) by apply/allP => p /sqfree_logn ->.
  rewrite /mu (negbTE Hn') Hall.
  rewrite sgn_pow Hsize.
  have P0 : 0 < \prod_(p <- D) p by move: Hn; rewrite {1}Hprod muln_gt0 => /andP [].
  move: T_small Hprod; case ET : T => [|q []] // _.
  - rewrite big_nil muln1 => <-. by rewrite eqxx addn0.
  - rewrite big_seq1 => Hq.
    have qT : q \in T by rewrite ET mem_head.
    move: qT; rewrite mem_filter mem_primes => /andP [_ /and3P [qp _ _]].
    have : \prod_(p <- D) p != n.
    { apply/negP => /eqP E. move: Hq. rewrite -{1}E -{1}(muln1 (\prod_(p <- D) p)).
      move/eqP; rewrite eqn_mul2l (negbTE (lt0n_neq0 P0)) /= => /eqP q1.
      by move: qp; rewrite -q1. }
    move/negbTE => ->. rewrite /sgn /= addn1 /=. by case: (odd (size D)).
Qed.

End Sieve.

(* the same, for any duplicate-free list of the primes <= B, and with foldr products *)
Theorem mu_sieve_list (B n : nat) (l : seq nat) : 0 < n -> n < B.+1 ^ 2 -> uniq l ->
  (forall p, (p \in l) = prime p && (p <= B)) ->
  mu n = if has (fun p => p ^ 2 %| n) [seq p <- l | p %| n] then 0%Z
         else if foldr muln 1 [seq p <- l | p %| n] == n then sgn (size [seq p <- l | p %| n])
         else (- sgn (size [seq p <- l | p %| n]))%Z.
Proof.
  move=> Hn HB Hu Hl.
  have Hperm : perm_eq [seq p <- l | p %| n] [seq p <- primes_upto B | p %| n].
  { apply: uniq_perm; first by rewrite filter_uniq.
    - by rewrite filter_uniq // primes_upto_uniq.
    - move=> p; by rewrite (mem_filter _ p l) (mem_filter _ p (primes_upto B)) Hl mem_primes_upto. }
  rewrite (perm_size Hperm) (eq_has_r (perm_mem Hperm)).
  have -> : foldr muln 1 [seq p <- l | p %| n] = \prod_(p <- primes_upto B | p %| n) p.
  { rewrite -big_filter -(perm_big _ Hperm) /=.
    elim: [seq p <- l | p %| n] => [|x s IH]; first by rewrite big_nil.
    by rewrite big_cons /= IH. }
  case: ifP => Hh; first exact: (sq_mu0 Hn Hh).
  by rewrite (mu_sieve Hn HB (negbT Hh)) big_filter.
Qed.
