import Mathlib

def wishpool_target_prop : Prop :=
  let g (k : ℕ) : ℚ :=
    Finset.sum k.divisors (fun d => 1 / (ArithmeticFunction.sigma 1 d : ℚ))
  IsLeast {k : ℕ | 0 < k ∧ Int.floor (g k) = (4 : ℤ)}
    4658179125600
