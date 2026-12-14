-- Warmup Lean 4 target: Hofstadter Q(1..32)
-- Must pass without sorry, admit, axiom, or native_decide.
namespace Amarant

def qFuel : Nat -> Nat -> Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | _ + 1, 2 => 1
  | fuel + 1, n =>
      let a := qFuel fuel (n - 1)
      let b := qFuel fuel (n - 2)
      qFuel fuel (n - a) + qFuel fuel (n - b)

def Q32 (n : Nat) : Nat := qFuel 40 n

theorem solution :
    Q32 32 = 17 ∧ (∀ n, 9 ≤ n → n ≤ 32 → 6 ≤ Q32 n) := by
  sorry

end Amarant
