import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CorrectionValue
import Hilbert16.CleanRoom.CoveredFormula
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
/-! # The multiplier under the retained log coordinates

Keep the old analytic evaluation on its original arguments
after projection. To write the new structural width, divide
that multiplier by the exponential of its padded affine form.
This quotient is identically one. Its two evaluations display
both ordinary tuples on the same chart.
Source: `05-elimination.tex:103–115,254–269,295–317,408–423,474–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem PacketFormula.log_opposite (c : ℝ) (a : Space n)
    (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
    (x : Space (n + k)) :
    (logUnit c a).eval base scale x * (logUnit (-c) (-a)).eval base scale x = 1 := by
  rw [FloorPlan.logUnit_value, FloorPlan.logUnit_value, ← Real.exp_add]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← neg_add, neg_neg,
    neg_add_cancel, Real.exp_zero]

namespace CommonInputs

variable {p : CommonInputs U E l} {c : ℝ} {a : Space U.n}
  {g : PacketFormula (E.d + 1) E.n E.m E.k}

def projectedLog (p : CommonInputs U E l) (c : ℝ) (a : Space U.n) :
    PacketFormula (E.d + 1) E.n E.m E.k :=
  .analytic (PacketFormula.logSupport a).card (PacketFormula.logOperation c (a ∘ PacketFormula.logInputs a)) univ
    (fun i => .ordinary (p.ordinary (PacketFormula.logInputs a i)))

/-- The projected operation is the affine remainder on the retained inputs. -/
theorem projectedLog_eq (p : CommonInputs U E l) (keep : p.retains) (c : ℝ) (a : Space U.n) :
    p.projectedLog c a = .logUnit c (PacketFormula.pad p.ordinary a) :=
  (PacketFormula.logUnit_pad p.ordinary (p.retained_mono keep) c a).symm

def logQuotient (p : CommonInputs U E l) (c : ℝ) (a : Space U.n) :
    PacketFormula (E.d + 1) E.n E.m E.k :=
  (p.projectedLog c a).mul (.logUnit (-c) (-(PacketFormula.pad p.ordinary a)))

theorem quotient_value (p : CommonInputs U E l) (c : ℝ) (a : Space U.n) (x : Space (E.n + E.k)) :
    E.history.value (p.logQuotient c a) x = 1 := by
  change E.history.value (p.projectedLog c a) x *
    E.history.value (.logUnit (-c) (-PacketFormula.pad p.ordinary a)) x = 1
  rw [projectedLog, Endpoint.projected_log]
  exact PacketFormula.log_opposite _ _ _ _ _

theorem log_product_value (p : CommonInputs U E l) (c : ℝ) (a : Space U.n)
    (g : PacketFormula (E.d + 1) E.n E.m E.k) :
    E.history.value ((p.logQuotient c a).mul g) = E.history.value g := by
  funext x
  change E.history.value (p.logQuotient c a) x * E.history.value g x = _
  rw [quotient_value, one_mul]

theorem quotient_covered (p : CommonInputs U E l) (c : ℝ) (a : Space U.n) :
    R.coveredFormula (p.logQuotient c a) :=
  LiftRequest.coveredFormula.mul (.analytic (fun _ => .ordinary)) .logUnit

theorem quotient_correction (calculus : Packages.FormulaPacketClosure source)
    (adm : Stage.wellFormed E.slots E.anchors (p.projectedLog c a))
    (good : Correction E (some g)) : Correction E (some ((p.logQuotient c a).mul g)) :=
  good.of_value_eq calculus ⟨⟨adm, E.log_unit_admissible _ _⟩, good.formed⟩
    (p.log_product_value c a g).symm

#print axioms quotient_value
#print axioms quotient_covered
#print axioms quotient_correction

end CommonInputs
end Hilbert16.CleanRoom
