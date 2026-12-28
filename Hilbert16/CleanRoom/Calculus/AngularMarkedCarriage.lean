import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphSeedReference
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The real background at a marked angular seed

The first mark identifies the actual real background of the served
chart at each forward point of the real reference ray.
Source: 02-flags.tex:305–336,352–364;
04-calculus.tex:42–77,95–109,675–687,795–811.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {near : Set (ComplexSpace n)}

/-- Read the same background and logarithm determinations on the other core. -/
def _root_.Hilbert16.Blueprint.PacketFlagEvaluation.onSameDetermination
    (background : C.background = K.background)
    (logarithm : C.logarithm = K.logarithm) {T : PacketTest F n b W}
    (seed : PacketFlagEvaluation C T) : PacketFlagEvaluation K T where
  lift := seed.lift
  root_lifts := by
    have first : K.firstBand = C.firstBand := Fin.ext (K.firstBand_zero.trans C.firstBand_zero.symm)
    rw [first]
    exact seed.root_lifts
  background sign j l := (seed.background sign j l).ofEq (congrFun (congrFun (congrFun background sign) j) l)
  logarithm sign j l := (seed.logarithm sign j l).ofEq (congrFun (congrFun (congrFun logarithm sign) j) l)
  background_lift := seed.background_lift
  logarithm_lift := seed.logarithm_lift
  background_identity := seed.background_identity
  logarithm_identity := seed.logarithm_identity
  cutoffDomain _ := ∅
  cutoff _ := ⟨seed.lift true C.firstBand, fun _ _ => 0, fun _ hz => hz.elim⟩

/-- Only the free-ray inclusion and side power are needed in addition
to the fitted ordinary box, explicit paths and their marked seed. -/
theorem ServedChart.carries_of_markedFreeRay (V : ServedChart K)
    (background : C.background = V.chart.background) (logarithm : C.logarithm = V.chart.logarithm)
    (room : RealNeighbourhood V.chart near) (fit : W.ordinary.larger ⊆ near)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (mark : ∀ i, (seed i).lift = V.mark (A.test i).path.freeLog)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - W.backstep))
    (powers : ∀ i, (A.test i).geometry.sidePower ≤ V.power)
    (taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder))
    (free : ∀ i, FreeRay V.chart (A.test i).path ((A.test i).workingAnchor - W.backstep)) :
    V.carrier.Carries A := by
  refine ⟨explicit, powers, ?_, taylor⟩
  intro i t past
  let T := A.test i
  have real := T.room_ordinary_range (T.root_ray_of_cut_lt C.firstBand C.firstBand_zero true past)
  have ordinary : T.ordinary.real_reference t ∈ V.chart.ordinaryDomain := by
    apply room.real
    change (fun j => (T.ordinary.real_reference t j : ℂ)) ∈ near
    rw [← T.ordinary.real_agreement t real.1]
    exact fit real.2
  have inside : packetRealSourcePath T t ∈ V.chart.realDomain := by
    apply (V.chart.real_domain_product _).mpr
    simpa only [packetRealSourcePath, Fin.append_left, Fin.append_right] using
      And.intro ordinary (free i t past)
  let seed' (i : ι) := PacketFlagEvaluation.onSameDetermination background logarithm (seed i)
  have first : (seed' i).lift true V.chart.firstBand = V.chart.realLift (packetRealSourcePath T t) := by
    change (seed i).lift true V.chart.firstBand = _
    rw [mark i]
    exact V.first_mark T.path.freeLog true _ inside
  exact ⟨inside, seed_referenceBackground_of_real_mark seed' past inside first⟩

#print axioms ServedChart.carries_of_markedFreeRay

end Hilbert16.CleanRoom
