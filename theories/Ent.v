(* Ent.v — what an entry of the sieve means.
   Ent Sm Sk n e: either p^2 | n for some p in Sk and e is 0 or 1 ("killed"), or no such p exists and
   e = 2 * P + (c mod 2), with P the product and c the number of the p in Sm that divide n. *)
From Stdlib Require Import ZArith Lia List Znumtheory.
Import ListNotations.
Open Scope Z_scope.

Fixpoint prodS (S : list Z) (n : Z) : Z :=
  match S with [] => 1 | p :: S => (if Z.eqb (n mod p) 0 then p else 1) * prodS S n end.

Fixpoint cntS (S : list Z) (n : Z) : Z :=
  match S with [] => 0 | p :: S => (if Z.eqb (n mod p) 0 then 1 else 0) + cntS S n end.

Definition killed (Sk : list Z) (n : Z) : Prop := exists p, In p Sk /\ (n mod (p * p) = 0).

Definition Ent (Sm Sk : list Z) (n e : Z) : Prop :=
  (killed Sk n /\ (e = 0 \/ e = 1)) \/ (~ killed Sk n /\ e = 2 * prodS Sm n + cntS Sm n mod 2).

Definition updZ (p e : Z) : Z := p * (e - e mod 2) + (1 - e mod 2).

Lemma prodS_pos S n : (forall p, In p S -> 2 <= p) -> 1 <= prodS S n.
Proof.
  induction S as [|p S IH]; intro H; simpl; [lia|].
  assert (2 <= p) by (apply H; left; auto). assert (1 <= prodS S n) by (apply IH; intros; apply H; right; auto).
  destruct (n mod p =? 0); nia.
Qed.

Lemma cntS_nonneg S n : 0 <= cntS S n.
Proof. induction S; simpl; [lia|]. destruct (n mod a =? 0); lia. Qed.

Lemma upd_ent p Sm Sk n e : 2 <= p -> (forall q, In q Sm -> 2 <= q) -> Ent Sm Sk n e ->
  Ent (p :: Sm) Sk n (if Z.eqb (n mod p) 0 then updZ p e else e).
Proof.
  intros Hp HS [[Hk He]|[Hk He]].
  - left. split; [auto|]. destruct (n mod p =? 0); [|auto]. unfold updZ.
    destruct He as [-> | ->]; [left|right]; reflexivity.
  - right. split; [auto|]. simpl. rewrite He.
    pose proof (prodS_pos Sm n HS). pose proof (cntS_nonneg Sm n).
    destruct (n mod p =? 0).
    + unfold updZ.
      rewrite Z.add_mod, Z.mul_mod, Z.mod_same, Z.mul_0_l, Z.mod_0_l, Z.add_0_l, Z.mod_mod by lia.
      assert (0 <= cntS Sm n mod 2 < 2) by (apply Z.mod_pos_bound; lia).
      replace ((1 + cntS Sm n) mod 2) with (1 - cntS Sm n mod 2).
      * ring.
      * rewrite Z.add_mod by lia. change (1 mod 2) with 1.
        destruct (Z.eq_dec (cntS Sm n mod 2) 0) as [E|E]; rewrite ?E.
        -- reflexivity.
        -- replace (cntS Sm n mod 2) with 1 by lia. reflexivity.
    + ring.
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
