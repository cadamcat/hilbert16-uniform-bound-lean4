import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.CanonicalPositive
import Hilbert16.CleanRoom.Calculus.CanonicalStart
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.StartCertificate
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ListedNativeRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeCertificate
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
/-! # The recorded initial scalar of the native recipe

The selected recipe starts on the common chart of its primitive
operands. The scalar carries both the record of its list and the
recorded retests of its own prepared certificate. It preserves the
old scalar on a tail of the old anchors.
Source: `04-calculus.tex:95–127,223–241,1107–1144`, `11-counting.tex:838–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.LocalElimination
open Joint JointGrowth CanonicalList

variable {m n k r v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K P : RealPacketField (FlagLift F) F n b}
  {A : PacketRegimeWitness P.core}

/-- The selected initial scalar supplies the two route premises and
agrees with the given scalar on its real room and its anchor tail. -/
def HasRecordedStart {Tag : Type} (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) : Prop :=
    ∃ (X : RealPacketField (FlagLift F) F n b) (B : PacketRegimeWitness X.core)
      (source : RootCertificate X B),
      X.Positive ∧ JointGrowth.Recorded X.core (fun _ : Fin 1 => X.core) ∧ RecordedRetests source.prepared ∧
      X.core.realDomain ⊆ P.core.realDomain ∧ EqOn X.value P.value X.core.realDomain ∧
      (∀ x ∈ X.core.realDomain, X.scale x = P.scale x) ∧
      ∃ offset : ℕ, ∀ q, B.point q = A.point (q + offset)

/-- The route can start on the recorded canonical member. Its value
and flag scales agree with the stored scalar on its real room, and
its anchors are a tail of the stored anchors. -/
theorem nativeRouteStart
    (positive : P.Positive) (uniform : UniformDatumLaw P.core)
    (flag : FieldFlagIdentity P C) (index : ℕ → ℕ) (strict : StrictMono index)
    (points : ∀ q, A.point q = C.reference (index q))
    (frame : RootFrame C K.core) (cut : PacketRestriction P.core K.core)
    (forward : RootForwardFreeRoom K.core)
    (T : Fin v → FrameAtom K.core) (law : ListedLaw K.core T)
    (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (selected : SelectedNativeMembers T (RootExpression.assemble f γ) P.core w)
    (replay : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf _ P.core w j).occurrence) :
    HasRecordedStart P A := by
  let e := RootExpression.assemble f γ
  have originalValue x (hx : x ∈ P.core.realDomain) : P.core.realFunction x = (e.eval x : ℂ) := by
    rw [← P.core.realFunction_identity x hx, P.actual x hx, value hx]
  have frameScales x (hx : x ∈ K.core.realDomain) : K.scale x = C.scale x := by
    funext j
    have oldRoom := cut.real_subset hx
    have compare := realScaleFunction_eq_at P.core K.core cut.logarithm (congrFun cut.lift x) oldRoom hx
    have h := congrFun (flag.scales x oldRoom) j
    unfold RealPacketField.scale at h ⊢
    rw [dif_pos hx, ← K.core.realScale_identity x hx j, compare, P.core.realScale_identity x oldRoom j]
    rwa [dif_pos oldRoom] at h
  have joint : ListedJoint := fun _ h => h.jointLaw
  obtain ⟨v', Y, out, _, listed, occurrence, realizes, eval, covers, native⟩ :=
    extend_originalNativeRecipe T (fun Y h => joint Y h) frameScales e P.core w old originalValue cut.real_subset
      selected replay T (Extends.refl T) law
  let Z := Y out
  let X := RealPacketField.ofCore Z.core ((joint Y listed).choose out)
    (fun x hx => (congrArg Complex.im (eval x hx)).trans (Complex.ofReal_im _))
  have small := listed.member_inside out
  have step : PacketRestriction K.core X.core := Z.frameRestriction small covers
  have maps : PacketRestriction P.core X.core :=
    ⟨step.backgroundAtlas.trans cut.backgroundAtlas, step.background.trans cut.background,
      step.logarithm.trans cut.logarithm, step.lift.trans cut.lift, small.trans cut.real_subset, fun R => by
        obtain ⟨S, refines, entry⟩ := cut.cofinal R
        exact ⟨S, refines, fun targets => (entry targets).mono fun _ here => covers here⟩⟩
  have priorSame x (hx : x ∈ P.core.realDomain) : P.core.realScaleFunction x = C.scale x ∧
      P.core.realBackgroundFunction x = C.background (packetOrdinaryInput x) := by
    refine ⟨?_, ?_⟩
    · funext j
      have h := congrFun (flag.scales x hx) j
      unfold RealPacketField.scale at h
      rwa [dif_pos hx, ← P.core.realScale_identity x hx j] at h
    · funext j
      change P.core.realBackgroundFunction x j = C.background (fun l : Fin n => x (Fin.castAdd k l)) j
      apply Complex.ofReal_injective
      exact (P.core.realBackground_identity x hx j).symm.trans (flag.backgrounds x hx j)
  have same x (hx : x ∈ X.core.realDomain) : X.core.realScaleFunction x = C.scale x ∧
      X.core.realBackgroundFunction x = C.background (packetOrdinaryInput x) := by
    have oldRoom := maps.real_subset hx
    have lifts := congrFun maps.lift x
    exact ⟨(realScaleFunction_eq_at P.core X.core maps.logarithm lifts oldRoom hx).trans (priorSame x oldRoom).1,
      (realBackgroundFunction_eq_at P.core X.core maps.background lifts oldRoom hx).trans (priorSame x oldRoom).2⟩
  have identity : FieldFlagIdentity X C :=
    fieldFlagIdentity_of_framed (maps.real_subset.trans flag.domain) same
      (covered_of_restriction priorSame flag.covered maps)
  have read : EqOn X.value e.eval X.core.realDomain :=
    fun _ hx => RealPacketField.ofCore_value eval hx
  have agrees : EqOn X.value P.value X.core.realDomain :=
    fun _ hx => (read hx).trans (value (maps.real_subset hx)).symm
  obtain ⟨offset, B, tail⟩ := packetRestriction_regime_tail_exists maps A (PacketRequest.nonempty m n k b).some
  have pos := positive_of_sameFrame X P X.data maps.logarithm maps.background
    (fun x _ => congrFun maps.lift x) maps.real_subset agrees B uniform.law positive
  have moved := listed.toMember out (fun i => (listed.member_inside i).trans covers) B
  have single := moved.select (u := 1) ⟨fun _ => out, fun a b _ => Subsingleton.elim a b⟩ ⟨0, rfl⟩
  have record : JointGrowth.Recorded X.core (fun _ : Fin 1 => X.core) := JointGrowth.Recorded.of_context joint single
  have forwardX : RootForwardFreeRoom X.core := RootForwardFreeRoom.of_freeDomain_eq Z.freeDomain_frame forward
  obtain ⟨source, retests⟩ := recordedCertificate_nativeRecipe f γ occurrence realizes read identity
    (frame.of_restriction step) (fun q => index (q + offset))
    (fun _ _ lt => strict (Nat.add_lt_add_right lt offset))
    (fun q => (tail q).trans (points (q + offset))) ⟨forwardX, record.uniform 0⟩ native
  exact ⟨X, B, source, pos, record, retests, maps.real_subset, agrees,
    fun x hx => (identity.scales x hx).trans (flag.scales x (maps.real_subset hx)).symm, offset, tail⟩

#print axioms nativeRouteStart

end Hilbert16.CleanRoom.Refinement
