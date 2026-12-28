import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ArmedCorrections
import Hilbert16.CleanRoom.Tools.BoundedCompositeCall
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedBackgrounds
import Hilbert16.CleanRoom.Tools.ClosedFrontReplayed
import Hilbert16.CleanRoom.Tools.ClosedReaders
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RaisedTraceReceipts
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.Retest.PrefixSupport
/-! # The admission of the replayed continuation of the bounded composite

The continuation of the bounded composite is the structural prefix and the lift,
both replayed on the start of the smaller block. A structural change is admitted
everywhere, the prefix replayed on the start of the lift is admitted on its
stages, followed by the lift it is admitted since every input which the start of
the lift adds is added by the replayed start and kept by the replayed prefix, and
its replay on the start of the smaller block is admitted on its stages. A member
of the composed family replays this continuation on its realization, with as
many more names as the realization stores: each replayed change is admitted on
its own stage, read with the raised width at its boundary.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem instructions_no_restrict {m k : ℕ} (c : Change m k) (hc : ∀ l, c ≠ .restrict l) :
    ∀ i ∈ c.instructions, ∀ l, i ≠ Instruction.restrict l := by
  intro i hi l
  rintro rfl
  cases c <;> simp_all [Change.instructions, Replacement.thickness, Replacement.regular, Replacement.withFresh,
    Replacement.system, Replacement.promotion]

/-- A selection or a cut is quiet. -/
theorem Change.SelectOrCut.quiet {m k : ℕ} {c : Change m k} (h : c.SelectOrCut) : c.Quiet := by
  cases c <;> first | trivial | exact False.elim h

/-- The continuation of the bounded composite is admitted: the structural
prefix replayed on the start of the lift, followed by the lift, replayed on the
start of the smaller block. -/
theorem bounded_composite_valid (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source)
    {X W' U' D : Endpoint source} (C : Segment X X W') (structural : ∀ c ∈ C.changes, c.Structural)
    (active : 0 < C.shape.length) (VV : Segment W' U' D) (passV : VV.retention.Passive)
    (quietV : VV.retention.NoQuietStores) (validV : ∀ j c, VV.changes[j]? = some c → VV.validChange j c)
    {X' : Endpoint source} {q₁ : Retention X X'} (R₁ : Segment X X' U')
    (ins₁ : VV.retention.sameInsertion q₁) (ret₁ : R₁.retention = C.retention.compose q₁)
    (rep₁ : VV.retention.ReplayedBy VV.clock q₁ C R₁)
    {I' V' : Endpoint source} (B : Segment D I' V') {J : Endpoint source} {q₂ : Retention X' J}
    (R₂ : Segment X J I') (ins₂ : B.retention.sameInsertion q₂)
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (rep₂ : B.retention.ReplayedBy B.clock q₂ (R₁.extend VV.suffix) R₂) :
    ∀ j c, R₂.changes[j]? = some c → R₂.validChange j c := by
  have validC : ∀ j c, C.changes[j]? = some c → C.validChange j c := fun j c hc =>
    Segment.validChange_of_structural C j c (structural c (List.mem_of_getElem? hc))
  have validR₁ := rep₁.admission ins₁ ret₁ validC calculus
    (fun σ _ => Retention.stageBackgroundsAlong solved _ C R₁ σ)
  obtain ⟨σ, along⟩ := rep₁
  have rp := (along.paired quietV).imp (fun _ _ r => r) (fun _ h => Change.SelectOrCut.quiet h)
  have validW := replayed_extend_valid_paired C R₁ VV q₁ passV ins₁ ret₁ rp active validR₁ validV
  exact rep₂.admission ins₂ ret₂ validW calculus
    (fun σ _ => Retention.stageBackgroundsAlong solved _ (R₁.extend VV.suffix) R₂ σ)

/-- The continuation replayed by a member on its realization is admitted:
every replayed change is admitted on its own stage, with the raised width at
its boundary, when the continuation is admitted and has no section. -/
theorem Segment.replayed_continuation_valid (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source)
    {X J I' J₁ K : Endpoint source} (R₂ : Segment X J I') (G : Segment X J₁ K) (noR : R₂.noRestriction)
    (valid : ∀ j c, R₂.changes[j]? = some c → R₂.validChange j c)
    {p : Retention J J₁} {out : Retention I' K} (same : out.sameInsertion p) (hout : out.Passive)
    (ret : G.retention = R₂.retention.compose p)
    (raised : List.Forall₂ (RaisedReplay source (J₁.n - J.n) (J₁.d - J.d) p.free) R₂.changes G.changes)
    {flag : Retention.StoreFlag} {Cond : Bool → Prop} {js : List Instruction}
    (trace : p.StagedTrace Cond out (I'.instructions.drop J.path.length) js)
    (instr : G.changes.flatMap Change.instructions = js) (cond : ∃ strict, Cond strict) :
    ∀ j c, G.changes[j]? = some c → G.validChange j c := by
  have count : K.n - I'.n = J₁.n - J.n := same.2.2.2.symm
  rw [← count] at raised
  have noRestrict : ∀ c ∈ R₂.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l :=
    fun c hc => instructions_no_restrict c (fun l e => noR l (e ▸ hc))
  have expands : K.instructions = J₁.instructions ++ js := by
    rw [← instr]
    exact G.expands.symm
  have widths : out.BoundaryWidthsWith R₂ G (fun _ g => g.EdgeBackgrounds) :=
    Retention.StagedTrace.boundaryWidths_raised solved R₂ G trace hout noRestrict expands
      (raised.imp fun _ _ h => h.1) cond
  exact widths.lifted_admission_raised p same ret raised valid calculus

#print axioms Change.SelectOrCut.quiet
#print axioms bounded_composite_valid
#print axioms Segment.replayed_continuation_valid

end Hilbert16.CleanRoom
