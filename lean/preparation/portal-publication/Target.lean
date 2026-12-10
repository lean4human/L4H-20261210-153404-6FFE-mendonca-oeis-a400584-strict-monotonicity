import Mathlib

/-- The operator choices at an internal vertex. -/
inductive A400584Op
  | plus
  | min

/-- The labelings of a perfect ordered binary tree, indexed by its depth. -/
inductive A400584Tree : ℕ → Type
  | leaf : A400584Tree 0
  | node {n : ℕ} (op : A400584Op) (left right : A400584Tree n) : A400584Tree (n + 1)

/-- Evaluate from leaves of value one, applying the chosen operator at each vertex. -/
def a400584Value : {n : ℕ} → A400584Tree n → ℕ
  | _, .leaf => 1
  | _, .node .plus left right => a400584Value left + a400584Value right
  | _, .node .min left right => min (a400584Value left) (a400584Value right)

/-- Count the labelings of the tree of depth n whose root has value k. -/
noncomputable def a400584Count (n k : ℕ) : ℕ :=
  Nat.card {t : A400584Tree n // a400584Value t = k}

def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k < 2 ^ n → a400584Count n (k + 1) < a400584Count n k
