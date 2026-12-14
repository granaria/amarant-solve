-- Master Lean 4 target for Erdős Problem #422 (Core 1: Global Existence)
-- Zero sorry, zero admit, zero axiom, zero native_decide; standard axioms only.
namespace Amarant

inductive HofstadterQ : Nat -> Nat -> Prop
  | one : HofstadterQ 1 1
  | two : HofstadterQ 2 1
  | step {n a b qa qb : Nat} (hn : 3 <= n)
      (ha : HofstadterQ (n - 1) a) (ha_lo : 1 <= a) (ha_hi : a < n)
      (hb : HofstadterQ (n - 2) b) (hb_lo : 1 <= b) (hb_hi : b < n)
      (hqa : HofstadterQ (n - a) qa) (hqb : HofstadterQ (n - b) qb) :
      HofstadterQ n (qa + qb)

def Erdos422GlobalExistence : Prop :=
  forall n : Nat, 1 <= n -> exists q : Nat, HofstadterQ n q

theorem solution : Erdos422GlobalExistence := by
  sorry

end Amarant
