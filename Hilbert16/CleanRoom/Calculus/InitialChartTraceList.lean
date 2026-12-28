import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.CleanRoom.Calculus.StartCertificate
import Hilbert16.CleanRoom.Calculus.TraceChartCopies
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.OneRateLayers.Pending.FlagReferenceCovered
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The initial list on the rooms of a primitive replay

The constant chart on the common ordinary and free rooms has a regime
on the reference tail. A primitive with plans and column estimates on
that chart is appended on those rooms and read at the same marks.
Source: `04-calculus.tex:90–158,223–241,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {G : PrimitiveFlagMap model D} {word : List (Fin a)} {E : FlagChartExtension D} {V : Set (Space k)}
  (hm : 0 < m) (opened : IsOpen V) (free : V ⊆ D.freeDomain)

local notation "L" => initialChartCore D hm E V opened free

/-- A packet of the same chart frame is an atom on the constant chart. -/
def initialChartAtom (U : ChartFramePacket G word E V) : FrameAtom L where
  core := U.core
  backgroundAtlas_frame := U.backgroundAtlas_frame
  background_frame := by
    funext sign j i
    rw [U.core.background_raw_identity, U.backgroundAtlas_frame] <;> rfl
  logarithm_frame := U.logarithm_frame
  realLift_frame := U.realLift_frame
  freeDomain_frame := U.freeDomain_frame

/-- The selected primitive has precisely the real points of the initial chart. -/
theorem initialChartAtom_realDomain (U : ChartFramePacket G word E V) :
    (initialChartAtom hm opened free U).core.realDomain = (L).realDomain := by
  ext x
  change x ∈ U.core.realDomain ↔ x ∈ (L).realDomain
  rw [U.core.real_domain_product, (L).real_domain_product, U.ordinaryDomain_frame, U.freeDomain_frame]; rfl

/-- The selected reference tail gives a regime of the common constant chart. -/
theorem initialChartTrace_regime
    (tail : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ V) :
    ∃ N : ℕ, ∃ A : PacketRegimeWitness L, ∀ q, A.point q = D.reference (q + N) := by
  obtain ⟨N, covered⟩ := eventually_atTop.mp (flagReference_covered E tail)
  exact ⟨N, referencesRegime L D (fun _ _ => ⟨rfl, rfl⟩) N
    (fun q => covered (q + N) (Nat.le_add_left N q)), fun _ => rfl⟩

/-- A further primitive with the same chart frame is appended on the
common product of the list. Its fitted plans retain its own column bounds.
Source: `04-calculus.tex:95–127,223–241,1121–1133`. -/
theorem listed_initialChart_append {v : ℕ} {T : Fin v → FrameAtom L}
    (old : ListedLaw L T) (U : ChartFramePacket G word E V) (plans : ChartPlans U)
    (bounds : PlannedChartBounds U)
    (copies : ∀ sign α, let g := U.core.raw sign α
      ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (injective : Function.Injective U.core.primitiveLift) (pruned : ZeroPrefixPruned U.core) :
    ListedLaw L (Fin.snoc (α := fun _ => FrameAtom L) T (initialChartAtom hm opened free U)) := by
  let Z := initialChartAtom hm opened free U
  exact old.appendOwn_of_rawCopies Z copies injective
    (fun W => ⟨U.growthBound, U.growthBound_sameShape, plans.ownPlans bounds W Z rfl⟩)
    (initialChartAtom_realDomain hm opened free U).le pruned

/-- The constant chart and the selected primitive form a recorded list
on the chart extension and free room shared by both packets. -/
theorem listed_initialChart_primitive (U : ChartFramePacket G word E V) (plans : ChartPlans U)
    (bounds : PlannedChartBounds U) (anchors : PacketRegimeWitness L)
    (copies : ∀ sign α, let g := U.core.raw sign α
      ∀ (t : FlagLift F) (r : g.Representative), ∃ s : g.Representative,
        g.tag s = t ∧ g.domain s = g.domain r ∧ g.value s = g.value r)
    (injective : Function.Injective U.core.primitiveLift) (pruned : ZeroPrefixPruned U.core) :
    let Z := initialChartAtom hm opened free U
    ListedLaw L (Fin.snoc (α := fun _ => FrameAtom L) (fun _ : Fin 1 => FrameAtom.context L) Z) := by
  intro Z
  have frame : RootFrame D L := ⟨rfl, E, U.regular, HEq.rfl, HEq.rfl, fun _ _ => HEq.rfl⟩
  obtain ⟨chart, near, service, one, reads⟩ := frame.roomService_oneCeiling anchors
  have law : ListedLaw L (fun _ : Fin 1 => FrameAtom.context L) :=
    ⟨chart, near, 0, initialChart_finiteListLaw service
      (reads (fun _ _ _ t' _ r => ⟨⟨t', r.contains, rfl⟩, EventuallyEq.rfl⟩) chart.carrier) 1,
      one, ⟨anchors⟩, 0, rfl⟩
  exact listed_initialChart_append hm opened free law U plans bounds copies injective pruned

#print axioms initialChartAtom
#print axioms initialChartAtom_realDomain
#print axioms initialChartTrace_regime
#print axioms listed_initialChart_append
#print axioms listed_initialChart_primitive

end Hilbert16.CleanRoom.JointGrowth
