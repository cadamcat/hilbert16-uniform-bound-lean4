import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FrameSeed
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.DeterminationSampleValues
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # One lift of the initial chart for each free logarithm

The free logarithms of the initial chart in a later band are read through a free path, but only its
free logarithm and its domain enter. The entire continuation of one chosen path therefore gives
the same determination to all paths with one free logarithm.
Source: `02-flags.tex:289–336,389–392`; `04-calculus.tex:95–109,223–231,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RootFrame

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- One entire path on the free rules with a given free logarithm, if there is one.
Source: `02-flags.tex:289–336,389–392`. -/
def canonicalPath (F : FlagSignature m k) (f : ℂ → Fin k → ℂ) : FlagLift F := by
  classical
  exact if h : ∃ P : FreePath F, FollowsFreeRules P ∧ P.freeLog = f then
    some (FreePath.entireContinuation h.choose h.choose_spec.1) else none

theorem canonicalPath_spec (P : FreePath F) (rules : FollowsFreeRules P) :
    ∃ Q : FreePath F, canonicalPath F P.freeLog = some Q ∧ Q.freeLog = P.freeLog ∧
      Q.domain = univ ∧ FollowsFreeRules Q := by
  have h : ∃ Q : FreePath F, FollowsFreeRules Q ∧ Q.freeLog = P.freeLog := ⟨P, rules, rfl⟩
  refine ⟨FreePath.entireContinuation h.choose h.choose_spec.1, ?_, h.choose_spec.2, rfl,
    FreePath.entireContinuation_followsFreeRules _ h.choose_spec.1⟩
  unfold canonicalPath
  rw [dif_pos h]

/-- The lift of a band over a free logarithm: principal in the first band, the chosen path in the
later bands. Source: `04-calculus.tex:95–100,223–231`. -/
def rootMark (F : FlagSignature m k) (f : ℂ → Fin k → ℂ) (_ : Bool) (j : Fin m) : FlagLift F :=
  if j.val = 0 then none else canonicalPath F f

/-- The initial chart evaluated at the lift of the free logarithm.
Source: `04-calculus.tex:93–122,141–173,839–855`. -/
def canonicalSeed (K : PacketCore (FlagLift F) F n b) (reg : FlagChartRegular E)
    (logs : K.logarithm = fun _ _ i => flagFrameLogarithm E reg i)
    (atlas : K.backgroundAtlas = flagFrameBackgroundAtlas E reg)
    {W : PacketRequest m n k b} (t : PacketTest F n b W)
    (rules : FollowsFreeRules t.path) (rooms : ChartTestRooms E t)
    (inside : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain)
    (hlog : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) :
    {e : PacketFlagEvaluation K t // e.lift = rootMark F t.path.freeLog} := by
  classical
  let Q := (canonicalPath_spec t.path rules).choose
  have spec := (canonicalPath_spec t.path rules).choose_spec
  have markQ (sign : Bool) (j : Fin m) : rootMark F t.path.freeLog sign j = flagBandLift Q j := by
    unfold rootMark flagBandLift
    split
    · rfl
    · exact spec.1
  have free : Q.freeLog = t.path.freeLog := spec.2.1
  have whole : Q.domain = univ := spec.2.2.1
  let U := t.ordinary.domain
  have hU : IsOpen U := t.ordinary.domain_open
  have hf : AnalyticOnNhd ℂ t.ordinary.value U := t.ordinary.holomorphic
  have hsmall : ∀ z ∈ Q.domain, Q.freeLog z (pathSmallestFree Q) = Complex.exp z := by
    obtain ⟨l, equal, formula⟩ := followsFreeRules_smallest_global Q spec.2.2.2
    have index : pathSmallestFree Q = l :=
      F.freeNode.injective ((freeNode_pathSmallestFree Q).trans equal.symm)
    intro z _
    rw [index]
    exact formula z
  have input : t.input = chartInput Q t.ordinary.value := by
    funext z
    unfold PacketTest.input chartInput
    rw [free]
  have hord : ∀ z, complexOrdinaryPart (t.input z) = t.ordinary.value z := fun z =>
    complexOrdinaryPart_chartInput t.path t.ordinary.value z
  have hroomDom : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      z ∈ chartDomain E Q t.ordinary.value U :=
    fun sign j z hz => ⟨whole.symm ▸ mem_univ z, (t.room_ordinary_range hz).1, inside sign j z hz⟩
  have hregion : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion Q j z := by
    intro sign j z hz
    have h := hlog sign j z hz
    unfold ChartLogRegion at h ⊢
    rw [free]
    exact h
  have backgroundFormula : ∀ sign j l, K.background sign j l =
      flagFrameBackgroundRaw E reg l ⟨j.castSucc, 0⟩ := by
    intro sign j l
    rw [K.background_raw_identity, atlas]
    rfl
  have backgroundValue : ∀ sign j l z, z ∈ (t.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (K.background sign j l) (flagBandLift Q j) (t.input z),
        r.value = (t.geometry.determination sign j).background z l := by
    intro sign j l z hz
    rw [backgroundFormula]
    intro r
    change (if (0 : Space j.castSucc.val) = 0 then
      E.background (complexOrdinaryPart (t.input z)) l else 0) = _
    rw [ite_eq_left rfl, hord]
    exact (rooms.1 sign j z hz l).symm
  have logarithmValue : ∀ sign j l z, z ∈ (t.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (K.logarithm sign j l) (flagBandLift Q j) (t.input z),
        r.value = (t.geometry.determination sign j).logarithm l z := by
    intro sign j l z hz
    rw [logs]
    intro r
    change flagLogarithms E r.representative (t.input z) l = _
    have tag : r.representative = flagBandLift Q j := r.same_lift
    rw [tag, input]
    have hl := flagLogarithms_chartInput E Q t.ordinary.value hU hf hsmall
      (hroomDom sign j z hz) (hregion sign j z hz)
    have values : (chartDetermination E Q t.ordinary.value U hU hf).logarithm l z =
        (t.geometry.determination sign j).logarithm l z := by
      apply Eq.symm
      apply sameFreeLog_determination_values_at Q t.path free.symm
        (chartDetermination E Q t.ordinary.value U hU hf)
        (t.geometry.determination sign j) z (hroomDom sign j z hz)
        (t.geometry.domain_inside sign j hz) ?_ l
      funext q
      exact (rooms.1 sign j z hz q).trans rfl
    exact (hl.2 l).trans values
  let background := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (K.background sign j l) (t.geometry.room sign j).domain t.input (flagBandLift Q j)
    (fun z _ => by
      rw [backgroundFormula]
      exact ⟨univ, flagBandLift Q j, isOpen_univ, mem_univ _, rfl, fun w hw => by
        change complexOrdinaryPart (t.input w) ∈ E.domain
        rw [hord]; exact inside sign j w hw.2⟩)
  let logarithm := fun sign j l => Hilbert16.PacketCalculus.evaluationOfLocalCoverage
    (K.logarithm sign j l) (t.geometry.room sign j).domain t.input (flagBandLift Q j)
    (fun z _ => by
      rw [logs]
      exact ⟨univ, flagBandLift Q j, isOpen_univ, mem_univ _, rfl, fun w hw => by
        have h := (flagLogarithms_chartInput E Q t.ordinary.value hU hf hsmall (hroomDom sign j w hw.2)
          (hregion sign j w hw.2)).1
        rw [input]
        exact h⟩)
  refine ⟨{
    lift := fun _ j => flagBandLift Q j
    root_lifts := rfl
    background := background
    logarithm := logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := fun _ _ _ => rfl
    background_identity := ?_
    logarithm_identity := ?_
    cutoffDomain := fun c => Seed.domain (K.cutoff c) t.input none
    cutoff := fun c => Seed.along (K.cutoff c) t.input none }, ?_⟩
  · intro sign j l z hz
    obtain ⟨r, jet⟩ := (background sign j l).sample_representative hz
    exact (jet []).trans (backgroundValue sign j l z hz r)
  · intro sign j l z hz
    obtain ⟨r, jet⟩ := (logarithm sign j l).sample_representative hz
    exact (jet []).trans (logarithmValue sign j l z hz r)
  · funext sign j
    exact (markQ sign j).symm

/-- The initial chart is evaluated on admitted tests at the lift of their free logarithm.
Source: `04-calculus.tex:93–122,223–241,839–855`. -/
def SuppliesCanonically (K : PacketCore (FlagLift F) F n b) (E : FlagChartExtension C) : Prop :=
  ∀ (W : PacketRequest m n k b) (t : PacketTest F n b W), FollowsFreeRules t.path →
    ChartTestRooms E t →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → t.ordinary.value z ∈ E.domain) →
    (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) →
    ∃ e : PacketFlagEvaluation K t, e.lift = rootMark F t.path.freeLog ∧
      ∀ sign, ∀ x ∈ K.realDomain, e.lift sign K.firstBand = K.realLift x

theorem suppliesCanonically {K : PacketCore (FlagLift F) F n b} (h : RootFrame C K) :
    ∃ E : FlagChartExtension C, SuppliesCanonically K E := by
  obtain ⟨_, E, reg, logs, atlas, mark⟩ := h
  refine ⟨E, ?_⟩
  intro W t rules rooms inside hlog
  obtain ⟨e, lift⟩ := canonicalSeed K reg (eq_of_heq logs) (eq_of_heq atlas) t rules rooms inside hlog
  refine ⟨e, lift, ?_⟩
  intro sign x hx
  rw [lift, eq_of_heq (mark x hx)]
  simp [rootMark, K.firstBand_zero]

#print axioms canonicalSeed
#print axioms suppliesCanonically

end Hilbert16.CleanRoom.RootFrame
