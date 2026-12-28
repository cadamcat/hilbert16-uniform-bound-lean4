import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OldReads
/-! # Flag scales at matched trial inputs

The logarithms of two evaluations of the same flag have the same
value at a common input and a common band mark. The statement
compares their scales even when the trials have different cuts.
Source: `02-flags.tex:352–364`; `04-calculus.tex:95–109,223–241`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {T : PacketTest F n b R} {A : PacketTest F n b W}
  {sign : Bool} {j : Fin m} {z w : ℂ}

/-- The chosen band logarithms agree when both flag evaluations use
the same input and the same mark of that band. -/
theorem logarithm_eq_of_matched_flags
    (E : PacketFlagEvaluation C T) (E' : PacketFlagEvaluation C A)
    (ht : z ∈ (T.geometry.room sign j).domain) (ha : w ∈ (A.geometry.room sign j).domain)
    (input : T.input z = A.input w) (mark : E.lift sign j = E'.lift sign j) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z =
      (A.geometry.determination sign j).logarithm l w := by
  obtain ⟨r⟩ := exists_representative (E.logarithm sign j l) ht
  obtain ⟨s⟩ := exists_representative (E'.logarithm sign j l) ha
  have vr := (evaluation_jet (E.logarithm sign j l) ht r []).symm.trans (E.logarithm_identity sign j l z ht)
  have vs := (evaluation_jet (E'.logarithm sign j l) ha s []).symm.trans (E'.logarithm_identity sign j l w ha)
  let s' : RepresentativeAt (C.logarithm sign j l) ((E.logarithm sign j l).lift) (T.input z) :=
    ⟨s.representative, by rw [input]; exact s.contains,
      s.same_lift.trans ((E'.logarithm_lift sign j l).trans (mark.symm.trans (E.logarithm_lift sign j l).symm))⟩
  have same := (representative_germ r s').eq_of_nhds
  have vs' : (C.logarithm sign j l).value s.representative (T.input z) =
      (A.geometry.determination sign j).logarithm l w := by
    rw [input]
    exact vs
  exact vr.symm.trans (same.trans vs')

/-- The rates in the exponential weights therefore agree at the
matched inputs. -/
theorem scale_eq_of_matched_flags
    (E : PacketFlagEvaluation C T) (E' : PacketFlagEvaluation C A)
    (ht : z ∈ (T.geometry.room sign j).domain) (ha : w ∈ (A.geometry.room sign j).domain)
    (input : T.input z = A.input w) (mark : E.lift sign j = E'.lift sign j) (l : Fin m) :
    (T.geometry.determination sign j).scale l z =
      (A.geometry.determination sign j).scale l w :=
  congrArg Complex.exp (logarithm_eq_of_matched_flags E E' ht ha input mark l)

#print axioms logarithm_eq_of_matched_flags
#print axioms scale_eq_of_matched_flags

end Hilbert16.CleanRoom.Series
