import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.MatchedMinimalFloor
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.PromotionTaylorTerms
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The promotion exit on the selected physical clock

A nonzero promoted Taylor limit gives a visible normalized scalar
on the selected clock. For an inherited negligible scalar it instead
shows that the leading monomial is negligible on that clock. The
immediate coarse construction then applies at the selected chart.
Source: `05-elimination.tex:636–673,687–705,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- The selected coarse exit is read at the original chart by
composing its clock with the cofinal selection. -/
def CoarseSelection (source : RootCertificate P A) : Prop :=
  ∀ (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (s : ℕ → ℕ) (hs : StrictMono s),
    CoarseOutput (X.select s hs) i (alongFloor δ s hs) → CoarseOutput X i δ

namespace PromotionCall

variable (Q : PromotionCall origin)

/-- The actual Taylor comparison at the selected final hit. The
normalized Taylor scalar is divided by the promoted physical width,
and the original scalar includes its own leading monomial. -/
structure ExitRead where
  clock : ℕ → ℕ
  strict : StrictMono clock
  nz : ¬ (Q.X.slots Q.i).core.tree.array.IsZero
  width : NumericalWidth
  normalized : ℕ → ℝ
  c : ℝ
  nonzero : c ≠ 0
  limit : Tendsto (fun a => normalized a / width.value a ^ Q.r) atTop (𝓝 c)
  factor : ∀ᶠ a in atTop,
    Q.X.samples Q.i (clock a) = Q.X.leadingSize Q.i nz (clock a) * normalized a
  transverse : ∀ δ, Q.mode = .coarse δ → Visible (alongFloor δ clock strict) width.value
  visible : ∀ δ, Q.mode = .visible δ → VisibleOutput Q.X Q.i

/-- The large-transverse limit proves the answer in the visible and
exact modes. In the coarse mode one uses the immediate coarse exit
on the selected clock where the leading size is negligible. -/
theorem ExitRead.answer (read : Q.ExitRead) (insert : InsertFloor origin.prepared)
    (room : InitialRoom origin.prepared) (selection : CoarseSelection origin.prepared) :
    answer Q.X Q.i Q.mode := by
  have ask := Q.active.1
  cases mode : Q.mode with
  | zeros =>
    have vanish : asks Q.X Q.i .zeros := mode ▸ ask
    obtain ⟨a,eq,nonzero⟩ := (read.factor.and (read.limit.eventually_ne read.nonzero)).exists
    have hl : Q.X.leadingSize Q.i read.nz (read.clock a) ≠ 0 := Real.exp_ne_zero _
    have hG : read.normalized a ≠ 0 := fun h => nonzero (by rw [h,zero_div])
    exact ((mul_ne_zero hl hG) (eq.symm.trans (vanish _))).elim
  | visible δ => exact read.visible δ mode
  | coarse δ =>
    have small : asks Q.X Q.i (.coarse δ) := mode ▸ ask
    have negligible := VisibleCenter.leading_negligible_of_promoted_limit
      read.width.positive (read.transverse δ mode) read.nonzero read.limit read.factor
        (negligible_reindex (show FloorNegligible δ (Q.X.samples Q.i) from small) read.clock read.strict)
    let Y := Q.X.select read.clock read.strict
    have leading : ∀ nz : ¬ (Y.slots Q.i).core.tree.array.IsZero,
        FloorNegligible (alongFloor δ read.clock read.strict) (Y.leadingSize Q.i nz) := by
      intro nz
      exact negligible
    exact selection Q.X Q.i δ read.clock read.strict
      (immediate _ Q.available.1 Q.available.2.1 insert room Y Q.i _ leading)

/-- The selected center call may end with cofinal selections after
the zero section. These selections are included in the calculation
from the immediate section used by the ambient lift. Both readings
of the center member retain its actual final endpoint and the same
record values. -/
structure TransportedFamily {I V : Endpoint origin.prepared} (B : Segment Q.Z I V)
    {r : ℕ} (refs : Fin r ↪ Fin (I.n+I.k)) (plan : List (PendingStep I.m I.k))
    (centers : List (ActiveCenter origin.prepared)) (floor : FloorPlan I) where
  J₀ : Endpoint origin.prepared
  retain : Retention I J₀
  clock : ℕ → ℕ
  regular : StageWidth J₀
  width_matches : HEq regular.exponent floor.exponent
  start : retain.Starts clock
  profile : PrefixData J₀
  family : CenterRequests centers
  tolerance : ℕ
  order : ℕ
  accuracy : ℕ
  powers : Powers
  physical : Endpoint origin.prepared
  augmented : Endpoint origin.prepared
  Y : Endpoint origin.prepared
  J : Endpoint origin.prepared
  centerEarlier : Y.Earlier Q.Z
  startEarlier : J.Earlier J₀
  D : ℕ → Endpoint origin.prepared
  original : ∀ a, Segment Q.Z J₀ (D a)
  originalLayout : ∀ a, Layout (original a) 1 r
  member : ∀ a, CoarseMember Q.j B plan family refs retain clock regular tolerance
    (max order 2) a profile (original a) (originalLayout a)
  C : ∀ a, Segment Y J (D a)
  L : ∀ a, Layout (C a) 1 r
  sameClock : ∀ a t, Y.index ((C a).index t) = Q.Z.index ((original a).index t)
  sameRecords : ∀ a, (L a).record = (originalLayout a).record
  sameExogenous : ∀ a, HEq (L a).exogenous (originalLayout a).exogenous
  R : ∀ a, LiftRequest physical augmented (L a)
  mode : ∀ a, (R a).mode = (R 0).mode
  width : ∀ a, (R a).width = (R 0).width
  promotion : ∀ a, (R a).mode.promoted = 1
  moderate : ∀ a, (R a).Moderate powers order
  schur : ∀ a, (R a).SchurAt powers (max order 2+1) a
  calibrated : ∀ a, (R a).Calibrated ∧ (R a).CalibratedAt a

/-- The exact choice that precedes the lift: realize the selected
center floor at the desired physical reference records, and read
its family as a calculation from the actual immediate section.
Source: `05-elimination.tex:233–252,383–401,836–864`. -/
def PrepareTransported : Prop :=
  ∀ (I V : Endpoint origin.prepared) (B : Segment Q.Z I V) (r : ℕ)
    (refs : Fin r ↪ Fin (I.n+I.k)) (plan : List (PendingStep I.m I.k))
    (centers : List (ActiveCenter origin.prepared)) (floor : FloorPlan I),
    B.committed Q.j plan centers → References B refs → floor.Realizes B Q.θ →
    floor.Permitted B centers → floor.OneResidual →
    (floor.OnChart fun J p s w => ∀ M order : ℕ,
      ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
        Reached origin.prepared fun E => ∃ (C : Segment Q.Z J E) (e : ℕ) (L : Layout C e r),
          CoarseMember Q.j B plan family refs p s w M (max order 2) accuracy D C L) →
    Nonempty (Q.TransportedFamily B refs plan centers floor)

/-- Read the actual normalized Taylor limit, the signed transverse
visibility on its physical clock, and unit conditioning from the
corrected promotion lift. -/
def ReadExit : Prop :=
  ∀ (I V : Endpoint origin.prepared) (B : Segment Q.Z I V) (r : ℕ)
    (refs : Fin r ↪ Fin (I.n+I.k)) (plan : List (PendingStep I.m I.k))
    (centers : List (ActiveCenter origin.prepared)) (floor : FloorPlan I),
    B.committed Q.j plan centers → References B refs → floor.Realizes B Q.θ →
    floor.Permitted B centers → floor.OneResidual →
    ∀ (family : Q.TransportedFamily B refs plan centers floor),
    ∀ a, family.accuracy ≤ a → ∀ (E : Endpoint origin.prepared)
      (V' : Segment family.physical family.augmented E) (M : Layout V' 0 (r+1))
      (profile : PrefixData family.augmented),
      (family.R a).keeps M →
      (family.R a).Corrected M (family.R a).ambientReferenceTransverse family.powers
        (profile.powers profile.shape.length) family.accuracy →
      LiftRequest.moderateOutput V' (family.R a).ambientReferenceTransverse →
      PrefixInvariant V' profile (family.R a).ambientReferenceTransverse family.order →
      M.Bounds (V'.hitScale (family.R a).ambientReferenceTransverse) family.order
        (profile.powers profile.shape.length) none → Nonempty Q.ExitRead

/-- Select the actual matched minimal floor and its calibrated lift.
The final mode is decided on the selected physical clock. -/
theorem answer_of_selected_replay (coarse : CoarseOutput Q.Z Q.j Q.θ)
    (library : RelativePrimitiveLibrary origin.prepared)
    (prepare : Q.PrepareTransported) (readExit : Q.ReadExit)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (selection : CoarseSelection origin.prepared) : answer Q.X Q.i Q.mode := by
  have specialized := coarse.at_matched_promotion_floor library
  apply Reached.elim specialized
  intro I hI
  apply Reached.elim hI
  intro V hV
  obtain ⟨B,r,refs,plan,centers,floor,stored,record,realizes,matched,one,onChart⟩ := hV
  obtain ⟨family⟩ := prepare I V B r refs plan centers floor stored record realizes matched one onChart
  obtain ⟨a,prec,out⟩ := LiftRequest.corrected_single_promotion Q.available.2.2.1
    family.D family.C family.L family.R family.order family.powers family.mode family.width
    family.promotion family.moderate family.schur family.calibrated family.accuracy
  apply Reached.elim out
  intro E hE
  obtain ⟨V',M,profile,keeps,correction,moderate,invariant,bounds⟩ := hE
  obtain ⟨read⟩ := readExit I V B r refs plan centers floor stored record realizes matched one
    family a prec E V' M profile keeps correction moderate invariant bounds
  exact ExitRead.answer Q read insert room selection

end PromotionCall

theorem promote_of_selected_replay (library : RelativePrimitiveLibrary origin.prepared)
    (prepare : ∀ Q : PromotionCall origin, Q.PrepareTransported)
    (readExit : ∀ Q : PromotionCall origin, Q.ReadExit)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (selection : CoarseSelection origin.prepared) : Promote origin := by
  intro available X i r mode large active Z j l s w θ center _ coarse transverse
  let Q : PromotionCall origin := ⟨X,i,r,mode,available,large,active,Z,j,l,s,w,θ,center,transverse⟩
  exact Q.answer_of_selected_replay coarse library (prepare Q) (readExit Q) insert room selection

#print axioms PromotionCall.ExitRead.answer
#print axioms PromotionCall.answer_of_selected_replay
#print axioms promote_of_selected_replay

end Hilbert16.CleanRoom.InductionCases
