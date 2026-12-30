import Constitution.Defaults
open V2 V2.Defaults

example (s : State) (es : List Edit) :
    (after s es).record = (es.filter eligible).reverse ++ s.record := by
  induction es generalizing s with
  | nil => simp [after]
  | cons e es ih =>
    change (after (applyEdit s e) es).record = _
    rw [ih]
    cases h : eligible e <;> simp [h, applyEdit]
example : eligible { editor := .user } = true := by decide
example : fits {} {} = true := by decide
