-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Recurrence.MendoncaMinPlusTriangle

open D5.S1.Recurrence.MendoncaMinPlusTriangle

private def a400584ToUpstream : {n : ℕ} → A400584Tree n → LabeledTree n
  | _, .leaf => .leaf
  | _, .node .plus left right => .node .plus (a400584ToUpstream left) (a400584ToUpstream right)
  | _, .node .min left right => .node .min (a400584ToUpstream left) (a400584ToUpstream right)

private def a400584FromUpstream : {n : ℕ} → LabeledTree n → A400584Tree n
  | _, .leaf => .leaf
  | _, .node .plus left right =>
    .node .plus (a400584FromUpstream left) (a400584FromUpstream right)
  | _, .node .min left right =>
    .node .min (a400584FromUpstream left) (a400584FromUpstream right)

private theorem a400584_from_to {n : ℕ} (t : A400584Tree n) :
    a400584FromUpstream (a400584ToUpstream t) = t := by
  induction t with
  | leaf => rfl
  | node op left right ihLeft ihRight =>
    cases op <;> simp only [a400584ToUpstream, a400584FromUpstream, ihLeft, ihRight]

private theorem a400584_to_from {n : ℕ} (t : LabeledTree n) :
    a400584ToUpstream (a400584FromUpstream t) = t := by
  induction t with
  | leaf => rfl
  | node op left right ihLeft ihRight =>
    cases op <;> simp only [a400584ToUpstream, a400584FromUpstream, ihLeft, ihRight]

private theorem a400584_value_to_upstream {n : ℕ} (t : A400584Tree n) :
    value (a400584ToUpstream t) = a400584Value t := by
  induction t with
  | leaf => rfl
  | node op left right ihLeft ihRight =>
    cases op <;> simp only [a400584ToUpstream, value, a400584Value, ihLeft, ihRight]

private theorem a400584_count_eq_upstream (n k : ℕ) : a400584Count n k = T n k := by
  unfold a400584Count T
  exact Nat.card_congr
    { toFun := fun t => ⟨a400584ToUpstream t.val, (a400584_value_to_upstream t.val).trans t.property⟩
      invFun := fun t => ⟨a400584FromUpstream t.val, by
        calc
          a400584Value (a400584FromUpstream t.val) =
              value (a400584ToUpstream (a400584FromUpstream t.val)) :=
            (a400584_value_to_upstream (a400584FromUpstream t.val)).symm
          _ = value t.val := congrArg (fun u : LabeledTree n => value u) (a400584_to_from t.val)
          _ = k := t.property⟩
      left_inv := fun t => Subtype.ext (a400584_from_to t.val)
      right_inv := fun t => Subtype.ext (a400584_to_from t.val) }

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hn hk hkn
  have h : T n (k + 1) < T n k :=
    D5.S1.Recurrence.MendoncaMinPlusTriangle.result n k hn hk hkn
  simpa only [a400584_count_eq_upstream] using h
