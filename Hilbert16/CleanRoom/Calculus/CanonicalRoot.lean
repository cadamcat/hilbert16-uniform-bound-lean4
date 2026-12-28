import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.CanonicalStart
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The start of a root certificate from the canonical list

The base of the canonical list is the constant scalar of the root chart (`04-calculus.tex:90–158,1107–1144`): on the
free room of the field which it starts, it is a root frame with the room service below one ceiling of the angles and
read at the marks, so the list of its repetitions has the law of a list (`initialChart_finiteListLaw`). Cut to the rooms
of the field, it keeps that law, its scales are those of the chart, and a tail of the references of the chart along the
anchors of the field is a regime (`CanonicalList.rootBase`). So the start from the canonical list holds over it
(`CanonicalList.rootStart`): a new scalar on the root frame which realizes the presentation, with the value of the field
on its real room inside the field's, a regime and the law of its one-member list. For a root certificate this is the
start of the calculation (`CanonicalList.certificateStart`), with the primitive packets, the analytic functions of the
ordinary coordinates and the joint law of a list as named premises.
Source: `04-calculus.tex:90–158,185–241,245–354,1107–1144`; `11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CanonicalList

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAtlas Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag₀ : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The constant scalar of the root chart cut to the rooms of a field which holds a subsequence of the references of the
chart: a field on the root frame of a given extension, whose scales are those of the chart, with a regime along a tail of
the references, a list with the law of a list which has it as a member, and its real room inside the field's. -/
theorem rootBase (hm : 0 < m) (joint : ∀ K : PacketCore (FlagLift F) F n b, JointOfListed K)
    (P : RealPacketField Tag₀ F n b) {s : ℕ → ℕ} (hs : StrictMono s)
    (anchored : ∀ q, C.reference (s q) ∈ P.core.realDomain) (E : FlagChartExtension C) (reg : FlagChartRegular E) :
    ∃ (PK : RealPacketField (FlagLift F) F n b) (Y : Fin 1 → FrameAtom PK.core),
      (∀ x ∈ PK.core.realDomain, PK.scale x = C.scale x) ∧ RootFrame C PK.core ∧
      (∃ (W : PacketRegimeWitness PK.core) (N : ℕ), ∀ q, W.point q = C.reference (s (q + N))) ∧
      ListedLaw PK.core Y ∧ (Y 0).core = PK.core ∧
      PK.core.realDomain ⊆ P.core.realDomain ∧
      (HEq PK.core.logarithm (fun (_ : Bool) (_ : Fin m) i => flagFrameLogarithm E reg i) ∧
        HEq PK.core.backgroundAtlas (flagFrameBackgroundAtlas E reg) ∧ ∀ x, PK.core.realLift x = none) ∧
      (∀ x ∈ PK.core.realDomain, PK.core.realScaleFunction x = C.scale x ∧
        PK.core.realBackgroundFunction x = C.background (packetOrdinaryInput x)) ∧
      PK.core.freeDomain = P.core.freeDomain ∩ C.freeDomain ∧
      PK.core.realDomain = productSet (P.core.ordinaryDomain ∩ Metric.ball b E.radius)
        (P.core.freeDomain ∩ C.freeDomain) := by
  let U : Set (Space n) := P.core.ordinaryDomain ∩ Metric.ball b E.radius
  let V : Set (Space k) := P.core.freeDomain ∩ C.freeDomain
  have hU : IsOpen U := P.core.ordinaryDomain_open.inter Metric.isOpen_ball
  have hbU : b ∈ U := ⟨P.core.ordinary_contains, Metric.mem_ball_self E.radius_positive⟩
  have hV : IsOpen V := P.core.freeDomain_open.inter C.free_open
  have hVsub : V ⊆ C.freeDomain := inter_subset_right
  have eventuallyIn : ∀ᶠ q in atTop, C.reference (s q) ∈ productSet U V :=
    ((C.ordinary_limit.comp hs.tendsto_atTop).eventually (hU.mem_nhds hbU)).mono fun q h =>
      ⟨h, ((P.core.real_domain_product _).mp (anchored q)).2, C.reference_free (s q)⟩
  let K₀ := initialChartCore C hm E V hV hVsub
  have frame₀ : RootFrame C K₀ := ⟨rfl, E, reg, HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
  have inside₀ : Inside K₀ U V :=
    ⟨hU, hbU, hV, fun x hx => (K₀.real_domain_product x).mpr ⟨hx.1.2, hx.2⟩⟩
  let K := recut K₀ U V inside₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventuallyIn
  have shift : Tendsto (fun q : ℕ => q + N) atTop atTop :=
    tendsto_atTop.mpr fun Q => eventually_atTop.mpr ⟨Q, fun q hq => by omega⟩
  have hN₀ (q : ℕ) : C.reference (s (q + N)) ∈ K₀.realDomain := inside₀.2.2.2 (hN (q + N) (by omega))
  let regime₀ : PacketRegimeWitness K₀ :=
    { point := fun q => C.reference (s (q + N))
      admissible := hN₀
      ordinary_converges := (C.ordinary_limit.comp hs.tendsto_atTop).comp shift
      flag := (C.flag.reindex s hs).tail N
      flag_saturated := (C.flag_saturated.reindex s hs).tail N
      flag_scale := by
        intro q i
        change C.flag.scale (s (q + N)) i = _
        rw [C.reference_scale]
        exact K₀.realScale_identity _ (hN₀ q) i
      flag_background := by
        intro q i
        change C.flag.background (s (q + N)) i = _
        rw [C.reference_background]
        exact (congrArg Complex.re (K₀.realBackground_identity _ (hN₀ q) i)).symm }
  obtain ⟨Z, near, service, one, reads⟩ := frame₀.roomService_oneCeiling regime₀
  have law₀ : ListedLaw K₀ (fun _ : Fin 1 => FrameAtom.context K₀) :=
    ⟨Z, near, 0, initialChart_finiteListLaw service
      (reads (fun _ _ _ t' _ r => ⟨⟨t', r.contains, rfl⟩, EventuallyEq.rfl⟩) Z.carrier) 1, one, ⟨regime₀⟩, 0, rfl⟩
  let regime : PacketRegimeWitness K :=
    { point := fun q => C.reference (s (q + N))
      admissible := fun q => hN (q + N) (by omega)
      ordinary_converges := (C.ordinary_limit.comp hs.tendsto_atTop).comp shift
      flag := (C.flag.reindex s hs).tail N
      flag_saturated := (C.flag_saturated.reindex s hs).tail N
      flag_scale := by
        intro q i
        change C.flag.scale (s (q + N)) i = _
        rw [C.reference_scale]
        exact K.realScale_identity _ (hN (q + N) (by omega)) i
      flag_background := by
        intro q i
        change C.flag.background (s (q + N)) i = _
        rw [C.reference_background]
        exact (congrArg Complex.re (K.realBackground_identity _ (hN (q + N) (by omega)) i)).symm }
  have law := law₀.recut inside₀ (fun _ => inside₀) ⟨_, (regime.admissible 0).2⟩ ⟨regime⟩
  let PK : RealPacketField (FlagLift F) F n b :=
    { core := K
      data := (joint K _ law).choose 0
      path_supply := ((joint K _ law).choose 0).pathSupply
      value := fun _ => 1
      analytic := analyticOnNhd_const
      actual := fun x hx => (K.realFunction_identity x hx).trans Complex.ofReal_one.symm }
  refine ⟨PK, _, fun x hx => funext fun i => ?_, ⟨rfl, E, reg, HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩,
    ⟨regime, N, fun _ => rfl⟩, law, rfl, fun x hx => (P.core.real_domain_product x).mpr ⟨hx.1.1, hx.2.1⟩,
    ⟨HEq.rfl, HEq.rfl, fun _ => rfl⟩, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  exact (dite_eq_left hx).trans (K.realScale_identity x hx i).symm

/-- The start from the canonical list over the constant scalar of the root chart: a field which covers the references
of the chart and realizes a presentation with its value gives a new scalar on the root frame which realizes the
presentation, with a regime along a tail of the references, the value of the field on its real room inside the field's,
and the law of its one-member list. -/
theorem rootStart (hm : 0 < m) (joint : ∀ K : PacketCore (FlagLift F) F n b, JointOfListed K)
    (prim : ∀ K : PacketCore (FlagLift F) F n b, PrimitiveLeaf (C := C) Tag₀ K)
    (analytic : ∀ K : PacketCore (FlagLift F) F n b, AnalyticLeaf (C := C) Tag₀ K)
    (P : RealPacketField Tag₀ F n b) {s : ℕ → ℕ} (hs : StrictMono s)
    (anchored : ∀ q, C.reference (s q) ∈ P.core.realDomain) (E : FlagChartExtension C) (reg : FlagChartRegular E)
    (f : RootExpression C) (w : Occurrences Tag₀ f) (realizes : RealizesAt f w P.core)
    (value : EqOn P.value f.eval P.core.realDomain) :
    ∃ (X : RealPacketField (FlagLift F) F n b) (B : PacketRegimeWitness X.core), RootFrame C X.core ∧
      X.core.realDomain ⊆ P.core.realDomain ∧ EqOn X.value P.value X.core.realDomain ∧
      (∃ w' : Occurrences (FlagLift F) f, RealizesAt f w' X.core) ∧
      ListedLaw X.core (fun _ : Fin 1 => FrameAtom.context X.core) ∧
      ∃ N, ∀ q, B.point q = C.reference (s (q + N)) := by
  obtain ⟨PK, Y, scales, frame, ⟨anchors, N₀, base⟩, law, isContext, room, -⟩ := rootBase hm joint P hs anchored E reg
  obtain ⟨X, B, frameX, roomX, valueX, realizesX, listedX, -, -, -, N₁, tail⟩ :=
    start (joint PK.core) (prim PK.core) (analytic PK.core) scales frame anchors law 0 isContext P room f w realizes value
  exact ⟨X, B, frameX, roomX, valueX, realizesX, listedX, N₁ + N₀, fun q => by rw [tail q, base, Nat.add_assoc]⟩

/-- The start of the calculation for a root certificate, from the canonical list of its presentation: on the chart of
the certificate, a new scalar on the root frame which realizes the presentation, with a regime along a tail of the
anchors of the certificate, the value of the field on its real room inside the field's, and the law of its one-member
list. -/
theorem certificateStart {P : RealPacketField Tag₀ F n b} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) (hm : 0 < m)
    (joint : ∀ K : PacketCore (FlagLift F) F n b, JointOfListed K)
    (prim : ∀ (C : RealFlagCoordinates F n b) (K : PacketCore (FlagLift F) F n b), PrimitiveLeaf (C := C) Tag₀ K)
    (analytic : ∀ (C : RealFlagCoordinates F n b) (K : PacketCore (FlagLift F) F n b), AnalyticLeaf (C := C) Tag₀ K) :
    ∃ (C : RealFlagCoordinates F n b) (r : ℕ) (f : Fin r → RootExpression C) (γ : Fin r → Option (Space m))
      (X : RealPacketField (FlagLift F) F n b) (B : PacketRegimeWitness X.core), RootFrame C X.core ∧
      X.core.realDomain ⊆ P.core.realDomain ∧ EqOn X.value P.value X.core.realDomain ∧
      (∃ w' : Occurrences (FlagLift F) (RootExpression.assemble f γ),
        RealizesAt (RootExpression.assemble f γ) w' X.core) ∧
      ListedLaw X.core (fun _ : Fin 1 => FrameAtom.context X.core) ∧ ∃ N, ∀ q, B.point q = A.point (q + N) := by
  obtain ⟨-, C, s, -, mono, hit, frame, r, f, γ, w, accepts⟩ := source
  obtain ⟨E, reg, -⟩ := frame.2
  obtain ⟨X, B, frameX, roomX, valueX, realizesX, listedX, N, tail⟩ :=
    rootStart hm joint (prim C) (analytic C) P mono (fun q => hit q ▸ A.admissible q) E reg _ w accepts.1 accepts.2.1
  exact ⟨C, r, f, γ, X, B, frameX, roomX, valueX, realizesX, listedX, N, fun q => (tail q).trans (hit (q + N)).symm⟩

#print axioms rootBase
#print axioms rootStart
#print axioms certificateStart

end Hilbert16.CleanRoom.CanonicalList
