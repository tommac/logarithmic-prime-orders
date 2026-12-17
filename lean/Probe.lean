import OrderTransfer
import Mathlib.Algebra.Order.Field.Rat

example {ι : Type} [Fintype ι] (w u : ι → ℚ) (hn : ∀ i, 0 ≤ u i)
    (hW : 0 < ∑ i, w i) (hU : 0 < ∑ i, u i) (s : Finset ι) :
    |(∑ i ∈ s, w i) / (∑ i, w i) - (∑ i ∈ s, u i) / (∑ i, u i)| ≤
    (∑ i, |w i - u i|) / (∑ i, w i) :=
  OrderTransfer.normalized_event w u rfl rfl hW hU hn s

example {ι : Type} [Fintype ι] (w u : ι → ℚ) (hn : ∀ i, 0 ≤ u i)
    (hW : 0 < ∑ i, w i) (hU : 0 < ∑ i, u i) :
    (∑ i, |w i / (∑ i, w i) - u i / (∑ i, u i)|) ≤
    2 * (∑ i, |w i - u i|) / (∑ i, w i) :=
  OrderTransfer.normalized_l1 w u rfl rfl hW hU hn
