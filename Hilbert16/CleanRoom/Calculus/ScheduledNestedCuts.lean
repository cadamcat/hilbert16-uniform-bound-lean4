import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.Retest.PrefixSupport
/-! # Cutting an exponent at two successive depths

Source: `03-separation.tex:132–147,1207–1255`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint
open Hilbert16.Retest (FlagExponent)

variable {m : ℕ}

theorem cut_of_later {r d : ℕ} (le : r ≤ d) (ν : FlagExponent m) :
    cut r (cut d ν) = cut r ν := by
  refine coordinates_ext fun i => ?_
  simp only [cut_coordinates]
  by_cases h : i.val < r
  · rw [ite_eq_left h, ite_eq_left (h.trans_le le), ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

#print axioms cut_of_later

end Hilbert16.CleanRoom.Series
