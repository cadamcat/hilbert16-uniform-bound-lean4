import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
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
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.CleanRoom.Calculus.FarTails
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.StartCertificate
import Hilbert16.CleanRoom.Calculus.SweptListRecut
import Hilbert16.CleanRoom.Calculus.SweptRecipeRules
import Hilbert16.CleanRoom.Calculus.SweptRecordedMember
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.MatchedRoomsRecut
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.WeightedCurves.SweptListedLaw
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ListedNativeRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRouteRecut
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRouteStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedNativeRecipeCertificate
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedNativeRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptNativeRecipe
/-! # The prepared initial record of a native scalar recipe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.LocalElimination
open Joint JointGrowth CanonicalList

variable {m n k r v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K P : RealPacketField (FlagLift F) F n b}
  {A : PacketRegimeWitness P.core}

/-- The selected native scalar and its explicit recipe carry the
prepared singleton at the original anchor tail and a prepared test
at every eligible saturation. The later-word authorization can be
chosen after the scalar and its regime.
Source: `04-calculus.tex:141–158,185–241,1107–1144` and
`05-elimination.tex:233–262`. -/
def HasPreparedNativeStart {Tag : Type} (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core) : Prop :=
  ∃ (X : RealPacketField (FlagLift F) F n b) (B : PacketRegimeWitness X.core)
    (recipe : RootCertificate.Recipe X B) (uniform : UniformRootLaws X.core),
    recipe.PreparedEligible ∧ X.Positive ∧ JointGrowth.Recorded X.core (fun _ : Fin 1 => X.core) ∧
    ReserveDraft.PreparedRecorded X.core (fun _ : Fin 1 => X.core) ∧
    X.core.realDomain ⊆ P.core.realDomain ∧
    EqOn X.value P.value X.core.realDomain ∧
    (∀ x ∈ X.core.realDomain, X.scale x = P.scale x) ∧
    ∃ offset : ℕ, ∀ q, B.point q = A.point (q + offset)

/-- The prepared start also supplies the legacy start with the same
field, regime, and certificate. -/
theorem HasPreparedNativeStart.recorded {Tag : Type} {P : RealPacketField Tag F n b}
    {A : PacketRegimeWitness P.core} (h : HasPreparedNativeStart P A) :
    HasRecordedStart P A := by
  obtain ⟨X, B, recipe, uniform, tested, positive, record, _, facts⟩ := h
  let source := recipe.certificate uniform
  exact ⟨X, B, source, positive, record,
    source.recordedRetests_prepared recipe (recipe.preparedEligible_recorded tested), facts⟩

/-- A property of the actual selected scalar kept alongside its
original recipe and anchor tail. -/
def HasPreparedNativeStartWith {Tag : Type} (P : RealPacketField Tag F n b)
    (A : PacketRegimeWitness P.core) (receipt : PacketCore (FlagLift F) F n b → Prop) : Prop :=
  ∃ (X : RealPacketField (FlagLift F) F n b) (B : PacketRegimeWitness X.core)
    (recipe : RootCertificate.Recipe X B) (uniform : UniformRootLaws X.core),
    recipe.PreparedEligible ∧ X.Positive ∧ JointGrowth.Recorded X.core (fun _ : Fin 1 => X.core) ∧
    ReserveDraft.PreparedRecorded X.core (fun _ : Fin 1 => X.core) ∧ receipt X.core ∧
    ScheduledRetests X B recipe.expression ∧
    X.core.realDomain ⊆ P.core.realDomain ∧
    EqOn X.value P.value X.core.realDomain ∧
    (∀ x ∈ X.core.realDomain, X.scale x = P.scale x) ∧
    ∃ offset : ℕ, ∀ q, B.point q = A.point (q + offset)

theorem HasPreparedNativeStartWith.prepared {Tag : Type} {P : RealPacketField Tag F n b}
    {A : PacketRegimeWitness P.core} {receipt : PacketCore (FlagLift F) F n b → Prop}
    (h : HasPreparedNativeStartWith P A receipt) : HasPreparedNativeStart P A := by
  obtain ⟨X, B, recipe, uniform, tested, positive, record, prepared, _, _, facts⟩ := h
  exact ⟨X, B, recipe, uniform, tested, positive, record, prepared, facts⟩

/-- A law over the primitive library passes through the common recut
and the finite operations. Reading it at the output retains the
evidence for the same scalar at its selected regime.
Source: `04-calculus.tex:95–127,185–354,623–673,1107–1144`. -/
structure NativeStartLists (F : FlagSignature m k) (b : Space n) where
  law : ∀ {v : ℕ} (L : PacketCore (FlagLift F) F n b), (Fin v → FrameAtom L) → Prop
  receipt : PacketCore (FlagLift F) F n b → Prop
  rules : ∀ K : RealPacketField (FlagLift F) F n b, NativeRecipeListRules K (fun Y => law K.core Y)
  swept : ∀ {v : ℕ} {L : PacketCore (FlagLift F) F n b} {T : Fin v → FrameAtom L},
    law L T → SweptListedLaw L T
  select : ∀ {v : ℕ} {L : PacketCore (FlagLift F) F n b} {T : Fin v → FrameAtom L},
    law L T → ∀ i, L.realDomain ⊆ (T i).core.realDomain → PacketRegimeWitness (T i).core → receipt (T i).core
  restrict : ∀ {v : ℕ} {L : PacketCore (FlagLift F) F n b} {T : Fin v → FrameAtom L},
    law L T → ∀ {O : Set (Space n)} {W : Set (Space k)} (context : Inside L O W)
      (inside : ∀ i, Inside (T i).core O W), W.Nonempty → Nonempty (PacketRegimeWitness (recut L O W context)) →
      law (recut L O W context) (fun i => recutAtom (T i) context (inside i))

private def sweptStartLists (F : FlagSignature m k) (b : Space n) : NativeStartLists F b where
  law L T := SweptListedLaw L T
  receipt _ := True
  rules K := ⟨fun h => h.listed, fun h => h.coordinate K, fun h => h.monomial,
    fun h => h.ordinaryAnalytic, fun h => h.polynomial⟩
  swept h := h
  select _ _ _ _ := trivial
  restrict law _ _ context inside nonempty regime := law.recut context inside nonempty regime

/-- The selected native recipe supplies both singleton records for the
same scalar at its original anchor tail. -/
theorem nativeRoutePreparedStartWith (lists : NativeStartLists F b)
    (positive : P.Positive) (uniform : UniformDatumLaw P.core)
    (flag : FieldFlagIdentity P C) (index : ℕ → ℕ) (strict : StrictMono index)
    (points : ∀ q, A.point q = C.reference (index q))
    (frame : RootFrame C K.core) (cut : PacketRestriction P.core K.core)
    (forward : RootForwardFreeRoom K.core)
    (T : Fin v → FrameAtom K.core) (law : lists.law K.core T)
    (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (selected : SelectedNativeMembers T (RootExpression.assemble f γ) P.core w)
    (replay : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf _ P.core w j).occurrence) :
    HasPreparedNativeStartWith P A lists.receipt := by
  let e := RootExpression.assemble f γ
  have originalValue x (hx : x ∈ P.core.realDomain) : P.core.realFunction x = (e.eval x : ℂ) := by
    rw [← P.core.realFunction_identity x hx, P.actual x hx, value hx]
  have frameScales x (hx : x ∈ K.core.realDomain) : K.scale x = C.scale x := by
    funext j
    have oldRoom := cut.real_subset hx
    have compare := realScaleFunction_eq_at P.core K.core cut.logarithm (congrFun cut.lift x) oldRoom hx
    have h := congrFun (flag.scales x oldRoom) j
    unfold RealPacketField.scale at h ⊢
    rw [dite_eq_left hx, ← K.core.realScale_identity x hx j, compare, P.core.realScale_identity x oldRoom j]
    rwa [dite_eq_left oldRoom] at h
  have joint : ListedJoint := fun _ h => h.jointLaw
  obtain ⟨v', Y, out, _, extended, occurrence, realizes, eval, covers, native⟩ :=
    extend_nativeRecipeWith (lists.rules K) T (fun Y h => joint Y h) frameScales e P.core w old originalValue cut.real_subset
      selected replay T (Extends.refl T) law
  have swept := lists.swept extended
  have listed := swept.listed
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
      rwa [dite_eq_left hx, ← P.core.realScale_identity x hx j] at h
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
  obtain ⟨record, prepared⟩ :=
    swept.recordedSingleton out (fun i => (listed.member_inside i).trans covers) B
  have forwardX : RootForwardFreeRoom X.core := RootForwardFreeRoom.of_freeDomain_eq Z.freeDomain_frame forward
  let recipe := nativePreparedRecipe f γ occurrence realizes read identity
    (frame.of_restriction step) (fun q => index (q + offset))
    (fun _ _ lt => strict (Nat.add_lt_add_right lt offset))
    (fun q => (tail q).trans (points (q + offset))) native
  exact ⟨X, B, recipe.val, ⟨forwardX, record.uniform 0⟩, recipe.property.prepared,
    pos, record, prepared, lists.select extended out covers B, recipe.property, maps.real_subset, agrees,
    fun x hx => (identity.scales x hx).trans (flag.scales x (maps.real_subset hx)).symm, offset, tail⟩

/-- The selected native recipe supplies both singleton records for the
same scalar at its original anchor tail. -/
theorem nativeRoutePreparedStart
    (positive : P.Positive) (uniform : UniformDatumLaw P.core)
    (flag : FieldFlagIdentity P C) (index : ℕ → ℕ) (strict : StrictMono index)
    (points : ∀ q, A.point q = C.reference (index q))
    (frame : RootFrame C K.core) (cut : PacketRestriction P.core K.core)
    (forward : RootForwardFreeRoom K.core)
    (T : Fin v → FrameAtom K.core) (law : SweptListedLaw K.core T)
    (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (selected : SelectedNativeMembers T (RootExpression.assemble f γ) P.core w)
    (replay : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf _ P.core w j).occurrence) :
    HasPreparedNativeStart P A := by
  exact (nativeRoutePreparedStartWith (sweptStartLists F b) positive uniform flag index strict points frame cut
    forward T law f γ w old value selected replay).prepared

variable {L : PacketCore (FlagLift F) F n b}

/-- The fixed native members of the original chart give a recorded
start for the actual recipe, on the common recut of the chart and the
stored scalar. -/
theorem nativeRoutePreparedStartWith_on_commonFrame (lists : NativeStartLists F b)
    (positive : P.Positive) (laws : UniformRootLaws P.core)
    (flag : FieldFlagIdentity P C) (index : ℕ → ℕ) (strict : StrictMono index)
    (points : ∀ q, A.point q = C.reference (index q))
    (frame : RootFrame C L) (forward : RootForwardFreeRoom L)
    (real : ∀ x ∈ L.realDomain, (L.realFunction x).im = 0)
    (atlas : L.backgroundAtlas = P.core.backgroundAtlas)
    (background : L.background = P.core.background) (logs : L.logarithm = P.core.logarithm)
    (lift : L.realLift = P.core.realLift)
    (T : Fin v → FrameAtom L) (law : lists.law L T) (room : ∀ i, L.realDomain ⊆ (T i).core.realDomain)
    (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (slots : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      ∃ i, (T i).core = (primitiveLeaf _ P.core w j).core)
    (replay : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf _ P.core w j).occurrence) :
    HasPreparedNativeStartWith P A lists.receipt := by
  let O := L.ordinaryDomain ∩ P.core.ordinaryDomain
  let W := L.freeDomain ∩ P.core.freeDomain
  have openO : IsOpen O := L.ordinaryDomain_open.inter P.core.ordinaryDomain_open
  have center : b ∈ O := ⟨L.ordinary_contains, P.core.ordinary_contains⟩
  have openW : IsOpen W := L.freeDomain_open.inter P.core.freeDomain_open
  have insideL : Inside L O W := ⟨openO, center, openW, fun _ h => (L.real_domain_product _).2 ⟨h.1.1, h.2.1⟩⟩
  have insideP : Inside P.core O W :=
    ⟨openO, center, openW, fun _ h => (P.core.real_domain_product _).2 ⟨h.1.2, h.2.2⟩⟩
  have inside (i) : Inside (T i).core O W := ⟨openO, center, openW, insideL.2.2.2.trans (room i)⟩
  have hm : 0 < m := (Nat.zero_le _).trans_lt L.firstBand.isLt
  have far : FarPathFree F b W := FarPathFree.inter forward laws.forward
  let core := recut L O W insideL
  let members := fun i => recutAtom (T i) insideL (inside i)
  have oldCut := PrimitiveTable.CutFreeTails.restriction insideP (far.freeTails hm P.core)
  have cut : PacketRestriction P.core core :=
    ⟨atlas, background, logs, lift, insideP.2.2.2, oldCut.cofinal⟩
  obtain ⟨_, regime, _⟩ := packetRestriction_regime_tail_exists cut A (PacketRequest.nonempty m n k b).some
  have nonempty : W.Nonempty := ⟨packetFreeInput (regime.point 0), (regime.admissible 0).2⟩
  have retained : lists.law core members := lists.restrict law insideL inside nonempty ⟨regime⟩
  have listed := (lists.swept retained).listed
  have view := listed
  obtain ⟨_, _, _, _, _, _, context, isContext⟩ := view
  have uniform : UniformDatumLaw core := isContext ▸ (listed.jointLaw.uniform context)
  let K := RealPacketField.ofCore core uniform.choose (fun x hx => real x (insideL.2.2.2 hx))
  have baseCut := PrimitiveTable.CutFreeTails.restriction insideL (far.freeTails hm L)
  have selected : SelectedNativeMembers (K := K) members (RootExpression.assemble f γ) P.core w := by
    intro address
    let leaf := primitiveLeaf (RootExpression.assemble f γ) P.core w address
    have read : leaf.occurrence.Realizes leaf.core := (primitiveLeaf_reads _ _ w old address).1
    obtain ⟨i, same⟩ := slots address
    have realize : leaf.occurrence.Realizes (T i).core := same ▸ read
    obtain ⟨next, table, actual⟩ := realize.recut (inside i) (far.freeTails hm leaf.occurrence.packet.core)
    exact ⟨i, next, table, actual, Subset.rfl⟩
  exact nativeRoutePreparedStartWith (K := K) lists positive laws.uniform flag index strict points (frame.of_restriction baseCut)
    cut far members retained f γ w old value selected replay

/-- The fixed native members of the original chart give a recorded
start for the actual recipe, on the common recut of the chart and the
stored scalar. -/
theorem nativeRoutePreparedStart_on_commonFrame
    (positive : P.Positive) (laws : UniformRootLaws P.core)
    (flag : FieldFlagIdentity P C) (index : ℕ → ℕ) (strict : StrictMono index)
    (points : ∀ q, A.point q = C.reference (index q))
    (frame : RootFrame C L) (forward : RootForwardFreeRoom L)
    (real : ∀ x ∈ L.realDomain, (L.realFunction x).im = 0)
    (atlas : L.backgroundAtlas = P.core.backgroundAtlas)
    (background : L.background = P.core.background) (logs : L.logarithm = P.core.logarithm)
    (lift : L.realLift = P.core.realLift)
    (T : Fin v → FrameAtom L) (law : SweptListedLaw L T) (room : ∀ i, L.realDomain ⊆ (T i).core.realDomain)
    (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (slots : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      ∃ i, (T i).core = (primitiveLeaf _ P.core w j).core)
    (replay : ∀ j : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf _ P.core w j).occurrence) :
    HasPreparedNativeStart P A := by
  exact (nativeRoutePreparedStartWith_on_commonFrame (sweptStartLists F b) positive laws flag index strict points
    frame forward real atlas background logs lift T law room f γ w old value slots replay).prepared

#print axioms nativeRoutePreparedStartWith
#print axioms nativeRoutePreparedStartWith_on_commonFrame
#print axioms HasPreparedNativeStart.recorded
#print axioms nativeRoutePreparedStart
#print axioms nativeRoutePreparedStart_on_commonFrame

end Hilbert16.CleanRoom.Refinement
