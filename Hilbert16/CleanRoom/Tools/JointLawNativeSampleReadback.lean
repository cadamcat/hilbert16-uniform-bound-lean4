import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawAdmittedNativeSampleCut
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawVisibleNativeSampleAdvance
import Hilbert16.CleanRoom.Tools.JointLawVisibleNativeSampleSource
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Readback of one admitted native sample family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type}

/-- An earlier admitted native offer remains available on the visible
rooms and from the visible working anchors. The independent functions
and reference data agree, while the numerical tuning may differ.
Source: 03-separation.tex:91–112,142–172,187–205;
04-calculus.tex:34–77,95–109,663–673,695–713. -/
structure NativeSampleReadback (V : RoomComplexPathSupply C D) (q : PacketRequest m n k b)
    (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)) where
  native : ControlledPacketTests F b (D.plan q).working ι
  evaluation : ∀ i, PacketEvaluation C (native.test i)
  bounds : UniformPacketBounds native evaluation
  accepted : V.evaluations.accepts q ι native evaluation
  room : V.rooms.familyRoom q ι native
  taylor : Nonempty (OrdinaryTaylorControl native (D.plan q).working.taylorOrder)
  covers : native.Covers (D.plan q).comparisons
  rates : CommonFar native native.threshold
  comparisons : ∀ e ∈ native.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  free : ∀ i, (native.test i).path.freeLog = (A.test i).path.freeLog
  referenceLog : ∀ i, (native.test i).path.referenceLog = (A.test i).path.referenceLog
  referenceBackground : ∀ i, (native.test i).path.referenceBackground = (A.test i).path.referenceBackground
  ordinary : ∀ i, (native.test i).ordinary.value = (A.test i).ordinary.value
  reference : ∀ i, (native.test i).ordinary.real_reference = (A.test i).ordinary.real_reference
  start : ∀ i, (native.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart
  anchor : ∀ i, (native.test i).workingAnchor ≤ (A.test i).workingAnchor
  inside : ∀ i sign j, ((A.test i).geometry.room sign j).domain ⊆ ((native.test i).geometry.room sign j).domain
  contours : ∀ i sign j u, (A.test i).geometry.commonStart < u →
    ((A.test i).geometry.room sign j).good u = ((native.test i).geometry.room sign j).good u ∧
    ((A.test i).geometry.room sign j).side u = ((native.test i).geometry.room sign j).side u
  marks : ∀ i sign j, (seed i).lift sign j = (evaluation i).lift sign j

variable {A B : ControlledPacketTests F b W ι}
  {seedA : ∀ i, PacketFlagEvaluation C (A.test i)}
  {seedB : ∀ i, PacketFlagEvaluation C (B.test i)}

/-- The admitted shorter-backstep offer, read on its reached visible
tests and flags. Source: 03-separation.tex:91–112,142–172;
04-calculus.tex:34–77,95–109,695–713. -/
def VisibleNativeSampleSource.readback {S : AdmittedNativeSampleCutReply V q A seedA}
    (P : VisibleNativeSampleSource S) : NativeSampleReadback V q P.family P.flags where
  native := S.family
  evaluation := S.evaluation
  bounds := S.bounds.toUniformPacketBounds
  accepted := S.accepted
  room := S.room
  taylor := S.taylor
  covers := S.covers
  rates := S.rates
  comparisons := fun e used => by
    obtain ⟨t, paid, equal⟩ := S.comparisons e used
    exact ⟨t, P.threshold.symm ▸ paid, equal⟩
  free := fun i => (S.free i).trans (congrArg FreePath.freeLog (P.path i)).symm
  referenceLog := fun i => (S.referenceLog i).trans (congrArg FreePath.referenceLog (P.path i)).symm
  referenceBackground := fun i => (S.referenceBackground i).trans (congrArg FreePath.referenceBackground (P.path i)).symm
  ordinary := fun i => (S.ordinary i).trans (congrArg OrdinaryTest.value (P.ordinary i)).symm
  reference := fun i => (S.reference i).trans (congrArg OrdinaryTest.real_reference (P.ordinary i)).symm
  start := fun i => (P.starts i).symm.le
  anchor := P.anchors
  inside := P.inside
  contours := fun i sign j u _ => ⟨congrFun (P.contours i sign j).1 u, congrFun (P.contours i sign j).2 u⟩
  marks := fun i sign j => (P.marks i sign j).trans (S.marks i sign j).symm

/-- Narrow the visible tests and advance their starts while continuing to
read the same admitted native tests and evaluations. Source:
03-separation.tex:91–112,142–172,187–205; 04-calculus.tex:34–77,95–109,695–713. -/
def NativeSampleReadback.recut (P : NativeSampleReadback V q A seedA)
    (same : ∀ i, (A.test i).SameInputs (B.test i))
    (comparisons : ∀ e ∈ A.threshold.comparisons, ∃ t ∈ B.threshold.comparisons, e.1 = t.1)
    (reference : ∀ i, (A.test i).ordinary.real_reference = (B.test i).ordinary.real_reference)
    (start : ∀ i, (A.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart)
    (inside : ∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain)
    (contours : ∀ i sign j u, ((B.test i).geometry.room sign j).start < u →
      ((A.test i).geometry.room sign j).start < u →
      ((B.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u ∧
      ((B.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u)
    (marks : ∀ i sign j, (seedB i).lift sign j = (seedA i).lift sign j) : NativeSampleReadback V q B seedB where
  native := P.native
  evaluation := P.evaluation
  bounds := P.bounds
  accepted := P.accepted
  room := P.room
  taylor := P.taylor
  covers := P.covers
  rates := P.rates
  comparisons := fun e held => by
    obtain ⟨t, ht, same⟩ := P.comparisons e held
    obtain ⟨d, paid, read⟩ := comparisons t ht
    exact ⟨d, paid, same.trans read⟩
  free := fun i => (P.free i).trans (same i).1
  referenceLog := fun i => (P.referenceLog i).trans (same i).2.1
  referenceBackground := fun i => (P.referenceBackground i).trans (same i).2.2.1
  ordinary := fun i => (P.ordinary i).trans (same i).2.2.2.2.2
  reference := fun i => (P.reference i).trans (reference i)
  start := fun i => (P.start i).trans (start i)
  anchor := fun i => (P.anchor i).trans (by
    have later := start i
    rw [(A.test i).geometry_backstep, (B.test i).geometry_backstep] at later
    linarith only [later])
  inside := fun i sign j => (inside i sign j).trans (P.inside i sign j)
  contours := fun i sign j u past => by
    have earlier := (start i).trans_lt past
    obtain ⟨good, side⟩ := contours i sign j u
      (((B.test i).geometry.common_start sign j).trans_lt past)
      (((A.test i).geometry.common_start sign j).trans_lt earlier)
    obtain ⟨nativeGood, nativeSide⟩ := P.contours i sign j u earlier
    exact ⟨good.trans nativeGood, side.trans nativeSide⟩
  marks := fun i sign j => (marks i sign j).trans (P.marks i sign j)

/-- Keep the same admitted native offer through an advance of the visible seed. -/
def NativeSampleReadback.restrict (P : NativeSampleReadback V q A seedA) {H : RateThreshold m}
    (advance : FlagSourceStartAdvance seedA seedB H)
    (reference : ∀ i, (A.test i).ordinary.real_reference = (B.test i).ordinary.real_reference)
    (start : ∀ i, (A.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart) :
    NativeSampleReadback V q B seedB :=
  P.recut advance.sameInputs advance.retainedComparisons reference start advance.inside advance.contours advance.lifts

/-- The selected native offer tracks the same band marks after replacing
the visible seed by another seed at those marks on the same tests. -/
def NativeSampleReadback.withSeed
    {new : ∀ i, PacketFlagEvaluation C (A.test i)} (P : NativeSampleReadback V q A seedA)
    (marks : ∀ i sign j, (new i).lift sign j = (seedA i).lift sign j) : NativeSampleReadback V q A new :=
  { P with marks := fun i sign j => (marks i sign j).trans (P.marks i sign j) }

#print axioms VisibleNativeSampleSource.readback
#print axioms NativeSampleReadback.recut
#print axioms NativeSampleReadback.restrict
#print axioms NativeSampleReadback.withSeed

end Hilbert16.CleanRoom.JointGrowth
