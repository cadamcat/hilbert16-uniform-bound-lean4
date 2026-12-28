import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarPoints
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmission
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # The bound on a single marked real ray

A far atlas read can have an ordinary neighbourhood depending on
the word. Each path eventually returns to that neighbourhood.
The first mark identifies the representative used by the read.
Source: `04-calculus.tex:46–77,95–109,494–605,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {w : List (ComplexDerivativeSlot (n + k))}

set_option maxHeartbeats 1650000 in
theorem sideRay (regime : PacketRegimeWitness C) (read : AtlasFarReads V.chart C.toPacketAtlas)
    (tuned : ∀ i, TunedFreeRules (A.test i).path)
    (labels : ∀ s (j : Fin m), (s, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ R.labels)
    (hw : w ∈ R.derivatives) (i : ι) (E : PacketEvaluation C (A.test i))
    (mark : E.lift = V.mark (A.test i).path.freeLog) :
    ∃ B, ∀ᶠ u : ℝ in atTop, ‖(E.raw true ⟨C.firstBand.castSucc, 0⟩).jet w (u : ℂ)‖ ≤ B := by
  let Q : PacketRequest m n k b := { R with ordinaryDomainRequirements := [] }
  obtain ⟨N, M, op, mem, _, estimate⟩ := read Q fun _ h => absurd h List.not_mem_nil
  obtain ⟨L, nonneg, reps⟩ := estimate 0 1 one_pos
  obtain ⟨a, ordinary⟩ := A.individual_return (N ∩ V.chart.ordinaryDomain)
    (op.inter V.chart.ordinaryDomain_open) ⟨mem, V.chart.ordinary_contains⟩ i
  obtain ⟨H, common, far⟩ := controlledFamily_farFree regime.flag_saturated A tuned nonneg
  obtain ⟨G, named, wide⟩ := controlledFamily_farFree regime.flag_saturated A tuned V.level_nonneg
  let T := A.test i
  refine ⟨max M 1, ?_⟩
  filter_upwards [common.eventually_ready i, named.eventually_ready i, E.coverage_ready,
    eventually_ge_atTop a, eventually_gt_atTop (T.workingAnchor - R.backstep)] with u h g cov ha late
  have room := T.root_ray_of_cut_lt C.firstBand C.firstBand_zero true late
  have band : (u : ℂ) ∈ (T.geometry.room true C.firstBand).belowSide := by
    refine ⟨room, ?_⟩
    simp only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re]
    let B := T.geometry.room true C.firstBand
    have past : B.start < u := room.1
    change 0 ≤ B.side u
    linarith [(B.collar_small u past).1, (B.ordered u past).2.1, B.collar_positive u past, B.side_positive u past]
  have entry := E.requested_band true C.firstBand 0 (labels true C.firstBand)
    (show (u : ℂ) ∈ T.admittedRegion E.coverageThreshold true C.firstBand .band from
      ⟨band, late.le, cov⟩)
  let v := T.ordinary.real_reference u
  let p := pathFreePoint T.path u
  let x := Fin.append v p
  have real : x ∈ V.chart.realDomain := by
    apply (V.chart.real_domain_product _).mpr
    simpa only [x, Fin.append_left, Fin.append_right] using
      And.intro (ordinary u ha).2 (V.region (wide i u late g))
  have input : T.input (u : ℂ) = Blueprint.complexify x :=
    realPathInput_eq_of_domains T (T.room_ordinary_range room).1 (T.path_backstep.trans_lt late)
  have first : C.firstBand = V.chart.firstBand := Fin.ext (C.firstBand_zero.trans V.chart.firstBand_zero.symm)
  have tag : (E.raw true ⟨C.firstBand.castSucc, 0⟩).lift = V.chart.realLift x :=
    (E.raw_lift true C.firstBand 0).trans (by rw [mark, first]; exact V.first_mark _ true _ real)
  have exists_rep : ∃ r : RepresentativeAt (C.raw true ⟨C.firstBand.castSucc, 0⟩)
      (E.raw true ⟨C.firstBand.castSucc, 0⟩).lift (T.input (u : ℂ)),
      ‖complexIndependentJet w ((C.raw true ⟨C.firstBand.castSucc, 0⟩).value r.representative)
        (T.input (u : ℂ))‖ ≤ max M 1 := by
    rw [tag, input, firstBand_label]
    obtain ⟨r, hr⟩ := reps v (ordinary u ha).1 p (far i u late h) true
    refine ⟨r, ?_⟩
    rcases PositiveAnalytic.ordinary_or_earliestFree (F := F) w with pure|⟨l, hl⟩
    · exact (hr.ordinary w hw pure).trans (le_max_left _ _)
    have small := hr.free w hw l hl
    rw [zero_mul, Real.exp_zero, one_mul] at small
    exact small.trans (le_max_right _ _)
  obtain ⟨r, bound⟩ := exists_rep
  rw [evaluation_jet_at_representative _ entry r w]
  exact bound

#print axioms sideRay

end Hilbert16.CleanRoom.Route
