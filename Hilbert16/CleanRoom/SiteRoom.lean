import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The ordinary room of an actual analytic call -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AnalyticSite

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (s : AnalyticSite source)

/-- The domain and bound here refer to the actual arguments,
with a uniform margin on an ordinary ball at the retained free
inputs. Only formation of the children is needed.
Source: `04-calculus.tex:197–209,561–586,623–652`,
`05-elimination.tex:462–493`. -/
theorem room_of_arguments
    (adm : Stage.wellFormed s.before.slots s.before.anchors
      (.analytic s.call.arity s.call.eval s.call.room s.call.args))
    (ok : ∀ i, (s.before.history.packet (s.call.args i)).isSome) :
    s.profile.isSome ∧ s.ordinaryRoom := by
  let X := s.before
  let H := X.history
  let args := s.call.args
  let Q := fun i => (H.packet (args i)).get (ok i)
  let z : ComplexSpace s.call.arity :=
    fun i => ((Q i).core.coefficient true 0).value (fun j => (X.b j : ℂ))
  obtain ⟨r,ε,hr,hε,margin⟩ :=
    H.analytic_box args ok s.call.eval s.call.room adm
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  obtain ⟨_,_,_,_,bounded,_⟩ := adm
  let good := fun x => x ∈ X.field.core.realDomain ∧
    ∀ i, |H.value (args i) x| ≤ ‖z‖ + 1
  have limits (W : PacketRegimeWitness X.field.core) :
      ∀ᶠ j in atTop, good (W.point j) := by
    have conv : Tendsto (fun j i => (H.value (args i) (W.point j) : ℂ)) atTop (𝓝 z) :=
      tendsto_pi_nhds.mpr fun i => H.tendsto_on_regime (args i) (ok i) (bounded i) W true
    filter_upwards [conv.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with j hj
    refine ⟨W.admissible _,fun i => ?_⟩
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    exact (norm_le_pi_norm (fun i => (H.value (args i) (W.point j) : ℂ)) i).trans (le_of_lt hj)
  obtain ⟨a,ha,uniform⟩ := ordinary_box X.anchors good limits
  refine ⟨?_,min r a,ε,‖z‖ + 1,lt_min hr ha,hε,by positivity,?_⟩
  · simp only [profile,PacketFormula.collect,dite_eq_left ok,Option.map_some,Option.isSome_some]
  filter_upwards [margin,uniform] with q pay boundedNow x small same
  have eq : x = Fin.append (X.field.ordinaryInput x) (packetFreeInput (X.anchors.point q)) := by
    funext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      exact congrFun same l
  have left := pay (X.field.ordinaryInput x) (mem_ball.mpr (lt_min_iff.mp small).1)
  have right := boundedNow (X.field.ordinaryInput x) (mem_ball.mpr (lt_min_iff.mp small).2)
  dsimp only at left right
  rw [← eq] at left right
  refine ⟨right.1,left.2,fun i => ⟨ok i,left.1 i,?_,?_⟩⟩
  · exact (H.packet_result _ (Option.some_get (ok i)).symm).2.2.1 (left.1 i)
  · have identity := (H.packet_result _ (Option.some_get (ok i)).symm).2.2.1 (left.1 i)
    exact (congrArg (fun y : ℝ => |y|) identity).le.trans (right.2 i)

#print axioms room_of_arguments

end Hilbert16.CleanRoom.AnalyticSite
