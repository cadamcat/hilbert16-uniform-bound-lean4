import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.DeterminationSampleValues
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Evaluation of the initial chart at admitted independent trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RootFrame

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Evaluate the actual initial logarithm and background atlas.
The free path is fixed before the ordinary interpolant varies.
The branch is principal in the first band and uses that path in
the other bands. Source: `04-calculus.tex:93–122,141–173,839–855`. -/
def flagSeed (K : PacketCore (FlagLift F) F n b) (reg : FlagChartRegular E)
    (logs : K.logarithm = fun _ _ i => flagFrameLogarithm E reg i)
    (atlas : K.backgroundAtlas = flagFrameBackgroundAtlas E reg)
    {W : PacketRequest m n k b} (t : PacketTest F n b W)
    (rules : FollowsFreeRules t.path) (rooms : ChartTestRooms E t)
    (inside : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) :
    PacketFlagEvaluation K t := by
  classical
  set P := t.path with hP
  let U := t.ordinary.domain
  have hU : IsOpen U := t.ordinary.domain_open
  have hf : AnalyticOnNhd ℂ t.ordinary.value U := t.ordinary.holomorphic
  have hsmall : ∀ z ∈ P.domain, P.freeLog z (pathSmallestFree P) = Complex.exp z := by
    obtain ⟨l, equal, formula⟩ := followsFreeRules_smallest_global P rules
    have index : pathSmallestFree P = l :=
      F.freeNode.injective ((freeNode_pathSmallestFree P).trans equal.symm)
    intro z _
    rw [index]
    exact formula z
  have hord : ∀ z, complexOrdinaryPart (t.input z) = t.ordinary.value z := fun z =>
    complexOrdinaryPart_chartInput P t.ordinary.value z
  have hroomPre : ∀ sign j, (t.geometry.room sign j).domain ⊆ chartFramePreimage t E.domain :=
    fun sign j z hz => ⟨(t.room_ordinary_range hz).1, inside sign j z hz⟩
  have hroomDom : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      z ∈ chartDomain E P t.ordinary.value U :=
    fun sign j z hz => ⟨t.geometry.path_domain sign j hz,
      (t.room_ordinary_range hz).1, inside sign j z hz⟩
  have backgroundFormula : ∀ sign j l, K.background sign j l =
      flagFrameBackgroundRaw E reg l ⟨j.castSucc, 0⟩ := by
    intro sign j l
    rw [K.background_raw_identity, atlas]
    rfl
  have backgroundValue : ∀ sign j l z, z ∈ (t.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (K.background sign j l) (flagBandLift P j) (t.input z),
        r.value = (t.geometry.determination sign j).background z l := by
    intro sign j l z hz
    rw [backgroundFormula]
    intro r
    change (if (0 : Space j.castSucc.val) = 0 then
      E.background (complexOrdinaryPart (t.input z)) l else 0) = _
    rw [ite_eq_left rfl, hord]
    exact (rooms.1 sign j z hz l).symm
  have logarithmValue : ∀ sign j l z, z ∈ (t.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (K.logarithm sign j l) (flagBandLift P j) (t.input z),
        r.value = (t.geometry.determination sign j).logarithm l z := by
    intro sign j l z hz
    rw [logs]
    intro r
    change flagLogarithms E r.representative (t.input z) l = _
    have tag : r.representative = flagBandLift P j := r.same_lift
    rw [tag]
    have hl := flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall
      (hroomDom sign j z hz) (hlog sign j z hz)
    have values : (chartDetermination E P t.ordinary.value U hU hf).logarithm l z =
        (t.geometry.determination sign j).logarithm l z := by
      apply Eq.symm
      apply sameFreeLog_determination_values_at P P rfl
        (chartDetermination E P t.ordinary.value U hU hf)
        (t.geometry.determination sign j) z (hroomDom sign j z hz)
        (t.geometry.domain_inside sign j hz) ?_ l
      funext q
      exact (rooms.1 sign j z hz q).trans rfl
    exact (hl.2 l).trans values
  -- Global chart formulas provide all independent jets on these inputs.
  let background := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (K.background sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => by
      rw [backgroundFormula]
      exact ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw => by
        change complexOrdinaryPart (t.input w) ∈ E.domain
        rw [hord]; exact (hroomPre sign j hw.2).2⟩)
  let logarithm := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (K.logarithm sign j l) (t.geometry.room sign j).domain t.input (flagBandLift P j)
    (fun z _ => by
      rw [logs]
      exact ⟨univ, flagBandLift P j, isOpen_univ, mem_univ _, rfl, fun w hw =>
        (flagLogarithms_chartInput E P t.ordinary.value hU hf hsmall (hroomDom sign j w hw.2)
          (hlog sign j w hw.2)).1⟩)
  refine {
    lift := fun _ j => flagBandLift P j
    root_lifts := rfl
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := ?_
    logarithm_identity := ?_
    cutoffDomain := fun c => Seed.domain (K.cutoff c) t.input none
    cutoff := fun c => Seed.along (K.cutoff c) t.input none }
  · intro sign j l z hz
    obtain ⟨r, jet⟩ := (background sign j l).sample_representative hz
    exact (jet []).trans (backgroundValue sign j l z hz r)
  · intro sign j l z hz
    obtain ⟨r, jet⟩ := (logarithm sign j l).sample_representative hz
    exact (jet []).trans (logarithmValue sign j l z hz r)

/-- The scalar's own flag evaluations on these tests, with the
chart extension chosen once for all requests.
Source: `04-calculus.tex:93–122,223–241,839–855`. -/
def Supplies (K : PacketCore (FlagLift F) F n b) (E : FlagChartExtension C) : Prop :=
  ∀ (W : PacketRequest m n k b) (t : PacketTest F n b W), FollowsFreeRules t.path →
    ChartTestRooms E t →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain) →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) →
    ∃ e : PacketFlagEvaluation K t, e.lift = (fun _ j => flagBandLift t.path j) ∧
      (∀ x ∈ K.realDomain, e.lift true K.firstBand = K.realLift x) ∧
      ∀ c, e.cutoffDomain c = Seed.domain (K.cutoff c) t.input none

theorem supplies {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) :
    ∃ E : FlagChartExtension C, Supplies K E := by
  obtain ⟨_, E, reg, logs, atlas, mark⟩ := h
  refine ⟨E, ?_⟩
  intro W t rules rooms inside hlog
  refine ⟨flagSeed K reg (eq_of_heq logs) (eq_of_heq atlas) t rules rooms inside hlog,
    rfl, ?_, fun _ => rfl⟩
  intro x hx
  change flagBandLift t.path K.firstBand = K.realLift x
  rw [eq_of_heq (mark x hx)]
  simp [flagBandLift, K.firstBand_zero]

/-- The extension is fixed before the choice of a scalar, a request
or a family. Every calculated scalar retaining these determinations
admits the same flag evaluation on the admitted tests.
Source: `04-calculus.tex:95–109,223–241,839–855`. -/
theorem supplies_for {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) :
    ∃ E : FlagChartExtension C,
      ∀ Z : PacketCore (FlagLift F) F n b, PacketRestriction K Z → Supplies Z E := by
  obtain ⟨_, E, reg, logs, atlas, mark⟩ := h
  refine ⟨E, ?_⟩
  intro Z hZ W t rules rooms inside hlog
  have lg := hZ.logarithm.trans (eq_of_heq logs)
  have bg := hZ.backgroundAtlas.trans (eq_of_heq atlas)
  refine ⟨flagSeed Z reg lg bg t rules rooms inside hlog, rfl, ?_, fun _ => rfl⟩
  intro x hx
  change flagBandLift t.path Z.firstBand = Z.realLift x
  rw [hZ.lift, eq_of_heq (mark x (hZ.real_subset hx))]
  simp [flagBandLift, Z.firstBand_zero]

#print axioms supplies_for
#print axioms flagSeed
#print axioms supplies

end Hilbert16.CleanRoom.RootFrame
