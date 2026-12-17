module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Comparison of normalized finite weights over a linearly ordered field.
Only the comparison weights need to be nonnegative. The event estimate
uses the zero total of the normalized difference and holds simultaneously
for all subsets. Deterministic relabelling is controlled by the mass of
the indices where the two labels differ.
-/

@[expose] public section
namespace OrderTransfer

variable {ι κ K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype ι]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι] in
private theorem sum_divide (s : Finset ι) (f : ι → K) (a : K) :
    (∑ i ∈ s, f i / a) = (∑ i ∈ s, f i) / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Absolute discrepancy on each event is at most half of the total
absolute discrepancy whenever the two masses agree. -/
theorem twice_event_le (f : ι → K) (hz : (∑ i, f i) = 0) (s : Finset ι) :
    2 * |∑ i ∈ s, f i| ≤ ∑ i, |f i| := by
  classical
  have h := s.sum_add_sum_compl f
  rw [hz] at h
  have hc : (∑ i ∈ sᶜ, f i) = -(∑ i ∈ s, f i) := by linarith
  have h' := Finset.abs_sum_le_sum_abs f sᶜ
  rw [hc, abs_neg] at h'
  rw [two_mul, ← s.sum_add_sum_compl (fun i => |f i|)]
  exact add_le_add (Finset.abs_sum_le_sum_abs f s) h'

variable (w u : ι → K) {W U : K}

/-- Retain the actual discrepancy of the totals. This is sharper when
the two total masses nearly agree. The first denominator may even be
an arbitrary positive reference mass. -/
theorem normalized_l1_exact (hu : (∑ i, u i) = U)
    (hW : 0 < W) (hU : 0 < U) (hn : ∀ i, 0 ≤ u i) :
    (∑ i, |w i / W - u i / U|) ≤ ((∑ i, |w i - u i|) + |W - U|) / W := by
  calc
    _ ≤ ∑ i, (|w i - u i| + (u i / U) * |W - U|) / W := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he : w i / W - u i / U = ((w i - u i) - (u i / U) * (W - U)) / W := by
        field_simp
        ring
      rw [he, abs_div, abs_of_pos hW]
      apply div_le_div_of_nonneg_right _ hW.le
      have h := abs_sub (w i - u i) ((u i / U) * (W - U))
      rw [abs_mul, abs_of_nonneg (div_nonneg (hn i) hU.le)] at h
      exact h
    _ = _ := by
      rw [sum_divide, Finset.sum_add_distrib, ← Finset.sum_mul, sum_divide,
          hu, div_self hU.ne', one_mul]

/-- Normalizing can amplify the unnormalized discrepancy by at most
the factor two divided by the first total. -/
theorem normalized_l1 (hw : (∑ i, w i) = W) (hu : (∑ i, u i) = U)
    (hW : 0 < W) (hU : 0 < U) (hn : ∀ i, 0 ≤ u i) :
    (∑ i, |w i / W - u i / U|) ≤ 2 * (∑ i, |w i - u i|) / W := by
  refine (normalized_l1_exact w u hu hW hU hn).trans ?_
  apply div_le_div_of_nonneg_right _ hW.le
  rw [two_mul]
  apply add_le_add le_rfl
  rw [← hw, ← hu, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Error bound uniform in the event. -/
theorem normalized_event (hw : (∑ i, w i) = W) (hu : (∑ i, u i) = U)
    (hW : 0 < W) (hU : 0 < U) (hn : ∀ i, 0 ≤ u i) (s : Finset ι) :
    |(∑ i ∈ s, w i) / W - (∑ i ∈ s, u i) / U| ≤ (∑ i, |w i - u i|) / W := by
  have hz : (∑ i, (w i / W - u i / U)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_divide, sum_divide, hw, hu, div_self hW.ne',
        div_self hU.ne', sub_self]
  have h := (twice_event_le (fun i => w i / W - u i / U) hz s).trans
    (normalized_l1 w u hw hu hW hU hn)
  rw [Finset.sum_sub_distrib, sum_divide, sum_divide, mul_div_assoc] at h
  exact le_of_mul_le_mul_left h (by simp)

variable [Fintype κ] [DecidableEq κ]

/-- Weight of a label under a deterministic assignment. -/
def push (m : ι → K) (f : ι → κ) (j : κ) : K :=
  ∑ i, if f i = j then m i else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem push_total (m : ι → K) (f : ι → κ) : (∑ j, push m f j) = ∑ i, m i := by
  unfold push
  rw [Finset.sum_comm]
  simp

/-- Each index whose label changes can cost at most twice its weight
in the absolute discrepancy of the two label histograms. -/
theorem reroute_l1 (m : ι → K) (hm : ∀ i, 0 ≤ m i) (f g : ι → κ) :
    (∑ j, |push m f j - push m g j|) ≤ 2 * ∑ i, if f i = g i then 0 else m i := by
  calc
    _ ≤ ∑ j, ∑ i, |(if f i = j then m i else 0) -
        (if g i = j then m i else 0)| := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold push
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases h : f i = g i
      · simp [h]
      · calc
          _ ≤ ∑ j, (|(if f i = j then m i else 0)| +
                    |(if g i = j then m i else 0)|) :=
              Finset.sum_le_sum fun j _ => abs_sub _ _
          _ = _ := by
              simp [Finset.sum_add_distrib, apply_ite abs, abs_of_nonneg (hm i), h, two_mul]

/-- An event probability changes by at most the moved mass when
the weights are normalized. -/
theorem reroute_event (m : ι → K) (hm : ∀ i, 0 ≤ m i) (f g : ι → κ) (s : Finset κ) :
    |(∑ j ∈ s, push m f j) - (∑ j ∈ s, push m g j)| ≤
      ∑ i, if f i = g i then 0 else m i := by
  have hz : (∑ j, (push m f j - push m g j)) = 0 := by
    rw [Finset.sum_sub_distrib, push_total, push_total, sub_self]
  have h := (twice_event_le (fun j => push m f j - push m g j) hz s).trans
    (reroute_l1 m hm f g)
  rw [Finset.sum_sub_distrib] at h
  exact le_of_mul_le_mul_left h (by simp)

end OrderTransfer

