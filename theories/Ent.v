(* Ent.v — what an entry of the sieve means.
   Ent Sm Sk n e: either p^2 | n for some p in Sk and e is 0 or 1 ("killed"), or no such p exists and
   e = 2 * P + (c mod 2), with P the product and c the number of the p in Sm that divide n. *)
From Stdlib Require Import ZArith Lia List Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Fixpoint prodS (l : list Z) (n : Z) : Z :=
  match l with [] => 1 | p :: l => (if Z.eqb (n mod p) 0 then p else 1) * prodS l n end.

Fixpoint cntS (l : list Z) (n : Z) : Z :=
  match l with [] => 0 | p :: l => (if Z.eqb (n mod p) 0 then 1 else 0) + cntS l n end.

Definition killed (Sk : list Z) (n : Z) : Prop := exists p, In p Sk /\ (n mod (p * p) = 0).

Definition Ent (Sm Sk : list Z) (n e : Z) : Prop :=
  (killed Sk n /\ (e = 0 \/ e = 1)) \/ (~ killed Sk n /\ e = 2 * prodS Sm n + cntS Sm n mod 2).

Definition updZ (p e : Z) : Z := p * (e - e mod 2) + (1 - e mod 2).

Lemma prodS_pos l n : (forall p, In p l -> 2 <= p) -> 1 <= prodS l n.
Proof.
  induction l as [|p l IH]; intro H; simpl; [lia|].
  assert (2 <= p) by (apply H; left; auto). assert (1 <= prodS l n) by (apply IH; intros; apply H; right; auto).
  destruct (n mod p =? 0); nia.
Qed.

Lemma cntS_nonneg l n : 0 <= cntS l n.
Proof. induction l; simpl; [lia|]. destruct (n mod a =? 0); lia. Qed.

Lemma upd_ent p Sm Sk n e : 2 <= p -> (forall q, In q Sm -> 2 <= q) -> Ent Sm Sk n e ->
  Ent (p :: Sm) Sk n (if Z.eqb (n mod p) 0 then updZ p e else e).
Proof.
  intros Hp HS [[Hk He]|[Hk He]].
  - left. split; [auto|]. destruct (n mod p =? 0); [|auto]. unfold updZ.
    destruct He as [-> | ->]; [right|left]; simpl; ring.
  - right. split; [auto|]. cbn [prodS cntS]. rewrite He.
    set (c0 := cntS Sm n). set (P := prodS Sm n).
    destruct (n mod p =? 0).
    + unfold updZ.
      assert (H1 : (2 * P + c0 mod 2) mod 2 = c0 mod 2).
      { replace (2 * P + c0 mod 2) with (c0 mod 2 + P * 2) by ring. rewrite Z_mod_plus_full. apply Z.mod_mod; lia. }
      assert (Hr : 0 <= c0 mod 2 < 2) by (apply Z.mod_pos_bound; lia).
      assert (H2 : (1 + c0) mod 2 = 1 - c0 mod 2).
      { rewrite Z.add_mod by lia. destruct (Z.eq_dec (c0 mod 2) 0) as [E|E].
        - rewrite E. reflexivity.
        - replace (c0 mod 2) with 1 by lia. reflexivity. }
      rewrite H1, H2. ring.
    + replace (1 * P) with P by ring. replace (0 + c0) with c0 by ring. reflexivity.
Qed.

Lemma kill_ent p Sm Sk n e : Ent Sm Sk n e ->
  Ent Sm (p :: Sk) n (if Z.eqb (n mod (p * p)) 0 then 0 else e).
Proof.
  intros [[Hk He]|[Hk He]].
  - left. split; [destruct Hk as [q [Hq Hd]]; exists q; split; [right|]; auto|].
    destruct (n mod (p * p) =? 0); auto.
  - destruct (Z.eqb_spec (n mod (p * p)) 0) as [E|E].
    + left. split; [exists p; split; [left|]; auto|]. auto.
    + right. split; [|auto]. intros [q [[<-|Hq] Hd]]; [contradiction|]. apply Hk. exists q; auto.
Qed.

Lemma prodS_rel_prime p l n : prime p -> ~ In p l -> (forall q, In q l -> prime q) -> rel_prime p (prodS l n).
Proof.
  intros Hp. induction l as [|q l IH]; intros Hnin Hl; cbn [prodS].
  - apply rel_prime_sym, rel_prime_1.
  - apply rel_prime_mult.
    + destruct (n mod q =? 0); [|apply rel_prime_sym, rel_prime_1].
      apply prime_rel_prime; auto. intro Hd.
      apply Hnin; left. symmetry. apply prime_div_prime; auto. apply Hl; left; auto.
    + apply IH; [intro; apply Hnin; right; auto|intros; apply Hl; right; auto].
Qed.

Lemma prodS_div l n : NoDup l -> (forall q, In q l -> prime q) -> (prodS l n | n).
Proof.
  induction l as [|p l IH]; intros Hnd Hl; cbn [prodS].
  - apply Z.divide_1_l.
  - inversion Hnd as [|? ? Hnin Hnd']; subst.
    assert (Hp : prime p) by (apply Hl; left; auto).
    assert (IH' : (prodS l n | n)) by (apply IH; auto; intros; apply Hl; right; auto).
    destruct (Z.eqb_spec (n mod p) 0) as [E|E]; [|rewrite Z.mul_1_l; auto].
    apply Z.mod_divide in E; [|pose proof (prime_ge_2 p Hp); lia].
    assert (Hrp : rel_prime (prodS l n) p)
      by (apply rel_prime_sym, prodS_rel_prime; auto; intros; apply Hl; right; auto).
    set (P := prodS l n) in *. destruct E as [k Hk].
    assert (HPk : (P | k)) by (apply Gauss with p; auto; rewrite Z.mul_comm, <- Hk; auto).
    destruct HPk as [m Hm]. exists m. rewrite Hk, Hm. ring.
Qed.
