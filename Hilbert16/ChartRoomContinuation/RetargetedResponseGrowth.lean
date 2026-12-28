import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ResponseGrowth
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputFamily
/-! # Growth on the retained part of a planned response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.LocalElimination

private theorem atomJet_castTest
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T U : PacketTest F n b R} (h : T = U) (E : PacketEvaluation C T)
    (a : PacketAtom C) :
    (a.evaluation (h ▸ E : PacketEvaluation C U)).jet = (a.evaluation E).jet := by
  cases h
  rfl

/-- Retarget a controlled family while retaining its threshold, band lifts
and raw label growth, with the retargeted evaluation identified. Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,288–310`. -/
theorem exists_retainedInputFamily_growth_with_evaluation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b S ι) (Ev : ∀ i, PacketEvaluation C (A.test i))
    (refines : R.Refines S) :
    ∃ (B : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (B.test i)),
      ∃ tests : B.test = (fun i => retainedInputTest (A.test i) refines),
        B.threshold = A.threshold ∧ (∀ i, (E i).lift = (Ev i).lift) ∧
          (∀ i, E i = ((congrFun tests i).symm ▸ retainedInputEvaluation (Ev i) refines)) ∧
          ∀ L K, PacketLabelGrowth A Ev L K → PacketLabelGrowth B E L K := by
  obtain ⟨B, _, _, tests, _, threshold, _, _, _, _⟩ :=
    exists_retainedInputFamily A refines
  let E (i : ι) : PacketEvaluation C (B.test i) :=
    (congrFun tests i).symm ▸ retainedInputEvaluation (Ev i) refines
  have liftEq (i : ι) :
      (E i).lift = (Ev i).lift := by
    let T := retainedInputTest (A.test i) refines
    let Ev := retainedInputEvaluation (Ev i) refines
    have castLift {U : PacketTest F n b R} (h : T = U) :
        (h ▸ Ev : PacketEvaluation C U).lift = Ev.lift := by
      cases h
      rfl
    exact castLift (congrFun tests i).symm
  have pathEq (i : ι) : (B.test i).path = (A.test i).path := by
    rw [congrFun tests i]
    rfl
  have scaleEq (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) :
      ((B.test i).geometry.determination sign j).scale j z =
        ((A.test i).geometry.determination sign j).scale j z := by
    rw [congrFun tests i]
    rfl
  have own (i : ι) (sign : Bool) (j : Fin m) (r : PacketRegion) :
      (B.test i).ownerRegion sign j r ⊆ (A.test i).ownerRegion sign j r := by
    rw [congrFun tests i]
    exact (A.test i).ownerRegion_weaken_subset refines sign j r
  have cut (i : ι) : (A.test i).workingAnchor - S.backstep ≤ (B.test i).workingAnchor - R.backstep := by
    rw [congrFun tests i]
    exact sub_le_sub_left refines.2.2.2.2.2.2.2.2.2.2.1 _
  have rawJet (i : ι) (sign : Bool) (label : PacketLabel m) :
      ((E i).raw sign label).jet = ((Ev i).raw sign label).jet :=
    atomJet_castTest (congrFun tests i).symm (retainedInputEvaluation (Ev i) refines)
      (.raw sign label)
  have backgroundJet (i : ι) (l : Fin m) (sign : Bool) (label : PacketLabel m) :
      ((E i).backgroundRaw l sign label).jet = ((Ev i).backgroundRaw l sign label).jet :=
    atomJet_castTest (congrFun tests i).symm (retainedInputEvaluation (Ev i) refines)
      (.backgroundRaw l sign label)
  refine ⟨B, E, tests, threshold, liftEq, fun _ => rfl, ?_⟩
  intro L K growth
  obtain ⟨H, shapes, bounds⟩ := growth
  refine ⟨H, by simpa only [threshold] using shapes, ?_⟩
  have ready (i : ι) (u : ℝ) (h : H.Ready (B.test i).path u) :
      H.Ready (A.test i).path u := pathEq i ▸ h
  have window (i : ι) (u : ℝ) (h : (B.test i).InWindow H u) :
      (A.test i).InWindow H u :=
    ⟨(cut i).trans h.1, ready i u h.2⟩
  constructor
  · intro i sign j α word hw z hz
    rw [rawJet, scaleEq, pathEq]
    exact bounds.raw_growth i sign j α word hw z
      (PacketTest.mainRegion_mono (own i) (cut i) (ready i) hz)
  · intro i sign j α word hw z hz demand
    rw [rawJet, scaleEq]
    exact bounds.side_growth i sign j α word hw z
      (PacketTest.admittedRegion_mono (own i sign j .fringe) (cut i) (ready i) hz)
      (PacketTest.mainDemandAt_mono (own i) demand)
  · intro i sign j α l hl word hw z hz hr demand
    rw [backgroundJet, scaleEq, pathEq]
    exact bounds.background_raw_growth i sign j α l hl word hw z
      (own i sign j .band hz) (window i z.re hr)
      (PacketTest.backgroundDemandAt_mono (own i) demand)
  · intro i sign j α l hl word hw z hz hr demand
    rw [backgroundJet, scaleEq]
    exact bounds.background_raw_side i sign j α l hl word hw z
      (own i sign j .fringe hz) (window i z.re hr)
      (PacketTest.backgroundDemandAt_mono (own i) demand)

/-- Retarget a controlled family and its raw label growth.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,288–310`. -/
theorem exists_retainedInputFamily_growth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b S ι) (Ev : ∀ i, PacketEvaluation C (A.test i))
    (refines : R.Refines S) :
    ∃ (B : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (B.test i)),
      B.test = (fun i => retainedInputTest (A.test i) refines) ∧ B.threshold = A.threshold ∧
      (∀ i, (E i).lift = (Ev i).lift) ∧
      ∀ L K, PacketLabelGrowth A Ev L K → PacketLabelGrowth B E L K := by
  obtain ⟨B, E, tests, threshold, lifts, _, growth⟩ :=
    exists_retainedInputFamily_growth_with_evaluation A Ev refines
  exact ⟨B, E, tests, threshold, lifts, growth⟩

/-- Serve the public request on the retained part of its actual response.
The shorter prescribed backstep cuts the rooms on the left. The label
estimates keep the same jets, scale, threshold and the datum's constant.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,288–310`. -/
theorem plannedResponse_retarget_growth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b (D.plan R).working ι)
    (cover : A.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) :
    let O := D.planned_response R ι A cover rooms seed
    ∃ (B : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (B.test i)),
      B.test = (fun i => retainedInputTest (O.family.test i) (D.plan R).refines) ∧
      B.threshold = O.family.threshold ∧
      (∀ i, (E i).lift = (O.evaluation i).lift) ∧
      ∀ L, L.Refines R → PacketLabelGrowth B E L (D.uniform_forward_anchors.growthBound L) := by
  let O := D.planned_response R ι A cover rooms seed
  obtain ⟨B, E, tests, threshold, lifts, growth⟩ :=
    exists_retainedInputFamily_growth O.family O.evaluation (D.plan R).refines
  exact ⟨B, E, tests, threshold, lifts, fun L hL =>
    growth L _ (plannedResponse_growth_of_refines D R A cover rooms seed L hL)⟩

#print axioms plannedResponse_retarget_growth

end Hilbert16.OneRateLayers
