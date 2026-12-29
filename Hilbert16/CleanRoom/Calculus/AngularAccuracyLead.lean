import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # The lead for estimates at a prescribed accuracy -/

noncomputable section

namespace Hilbert16.CleanRoom

/-- With a prescribed lead the estimate can choose only that lead. Without one it may choose a
new lead at each accuracy. -/
abbrev AngularAccuracyLead (fixed : Option ℝ) : Type :=
  match fixed with
  | none => ℝ
  | some _ => Unit

/-- The extra distance from the physical working cut of the family. -/
def AngularAccuracyLead.value : (fixed : Option ℝ) → AngularAccuracyLead fixed → ℝ
  | none, lead => lead
  | some lead, _ => lead

/-- Use a common lead for either kind of estimate. -/
def AngularAccuracyLead.choose (fixed : Bool) (lead : ℝ) :
    AngularAccuracyLead (if fixed then some lead else none) :=
  match fixed with
  | false => lead
  | true => ()

@[simp] theorem AngularAccuracyLead.value_choose (fixed : Bool) (lead : ℝ) :
    value (if fixed then some lead else none) (choose fixed lead) = lead := by
  cases fixed <;> rfl

/-- Move a lead forward to the nonnegative part used by the target estimates. -/
def AngularAccuracyLead.nonnegative : (fixed : Option ℝ) → AngularAccuracyLead fixed →
    AngularAccuracyLead (fixed.map (max 0))
  | none, lead => by
      change ℝ
      exact max 0 (AngularAccuracyLead.value none lead)
  | some _, lead => lead

@[simp] theorem AngularAccuracyLead.value_nonnegative (fixed : Option ℝ) (lead : AngularAccuracyLead fixed) :
    value (fixed.map (max 0)) (nonnegative fixed lead) = max 0 (value fixed lead) := by
  cases fixed <;> rfl

end Hilbert16.CleanRoom
