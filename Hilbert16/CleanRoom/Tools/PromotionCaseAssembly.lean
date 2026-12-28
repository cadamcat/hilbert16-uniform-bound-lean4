import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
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
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.JointOccurrences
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
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! Simultaneous elimination in the negligible-center promotion case.
Source: `05-elimination.tex:836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (origin : RootCertificate P A)

/-- The selected center call before the single new residual is chosen. -/
structure PromotionCall where
  X : Endpoint origin.prepared
  i : Fin (X.d + 1)
  r : ℕ
  mode : Mode
  available : available origin
  large : 1 < r
  active : active X i mode r
  Z : Endpoint origin.prepared
  j : Fin (Z.d + 1)
  multiple : ℕ
  clock : ℕ → ℕ
  w : ℕ → ℝ
  θ : NumericalWidth
  center : centerCall X i r mode Z j multiple clock w θ
  transverse : transverse mode clock w θ

namespace PromotionCall

variable {origin} (Q : PromotionCall origin)

/-- Select the single residual on the reference chart of the completed
lower active block. The ordinary and free additions together have
one degree. Source: `05-elimination.tex:836–845,1009–1015`. -/
def SelectFloor : Prop :=
  ∀ (I V : Endpoint origin.prepared) (B : Segment Q.Z I V) (r : ℕ)
    (refs : Fin r ↪ Fin (I.n + I.k)) (plan : List (PendingStep I.m I.k))
    (centers : List (ActiveCenter origin.prepared)),
    B.committed Q.j plan centers → References B refs →
    ∃ R : FloorPlan I, R.Realizes B Q.θ ∧ R.Permitted B centers ∧ R.OneResidual

variable {I V : Endpoint origin.prepared} {r : ℕ} (B : Segment Q.Z I V)
  (refs : Fin r ↪ Fin (I.n + I.k)) (plan : List (PendingStep I.m I.k))
  (centers : List (ActiveCenter origin.prepared)) (floor : FloorPlan I)

/-- The prepared family is based on the actual chosen center floor.
Each member is from its accuracy family and has just one exogenous
coordinate. The ambient section, calibration and inverse-record
estimates use the same physical reference records. -/
structure ReplayFamily where
  J : Endpoint origin.prepared
  retain : Retention I J
  clock : ℕ → ℕ
  regular : StageWidth J
  width_matches : HEq regular.exponent floor.exponent
  start : retain.Starts clock
  powers : Powers
  profile : PrefixData J
  family : CenterRequests centers
  tolerance : ℕ
  order : ℕ
  accuracy : ℕ
  physical : Endpoint origin.prepared
  augmented : Endpoint origin.prepared
  D : ℕ → Endpoint origin.prepared
  C : ∀ a, Segment Q.Z J (D a)
  L : ∀ a, Layout (C a) 1 r
  member : ∀ a, CoarseMember Q.j B plan family refs retain clock regular tolerance
    (max order 2) a profile (C a) (L a)
  R : ∀ a, LiftRequest physical augmented (L a)
  mode : ∀ a, (R a).mode = (R 0).mode
  width : ∀ a, (R a).width = (R 0).width
  promotion : ∀ a, (R a).mode.promoted = 1
  moderate : ∀ a, (R a).Moderate powers order
  schur : ∀ a, (R a).SchurAt powers (max order 2 + 1) a
  calibrated : ∀ a, (R a).Calibrated ∧ (R a).CalibratedAt a

/-- Choose the fixed lower tolerance and powers and the calibrated
lift family before its member index or Taylor replay accuracy.
Source: `05-elimination.tex:836–864`. -/
def PrepareReplay : Prop :=
  ∀ (I V : Endpoint origin.prepared) (B : Segment Q.Z I V) (r : ℕ)
    (refs : Fin r ↪ Fin (I.n + I.k)) (plan : List (PendingStep I.m I.k))
    (centers : List (ActiveCenter origin.prepared)) (R : FloorPlan I),
    B.committed Q.j plan centers → References B refs → R.Realizes B Q.θ →
    R.Permitted B centers → R.OneResidual →
    (R.OnChart fun J p s w => ∀ M order : ℕ,
      ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
        Reached origin.prepared fun E => ∃ (C : Segment Q.Z J E) (e : ℕ) (L : Layout C e r),
          CoarseMember Q.j B plan family refs p s w M (max order 2) accuracy D C L) →
    Nonempty (Q.ReplayFamily B refs plan centers R)

/-- The terminal estimate at the actual corrected lift: the
normalized output is a unit with controls in the sampled scalar size.
The large-transverse estimate rules out the other two modes.
Source: `05-elimination.tex:862–869,1016–1028`. -/
def FinishReplay : Prop :=
  ∀ (I V : Endpoint origin.prepared) (B : Segment Q.Z I V) (r : ℕ)
    (refs : Fin r ↪ Fin (I.n + I.k)) (plan : List (PendingStep I.m I.k))
    (centers : List (ActiveCenter origin.prepared)) (floor : FloorPlan I),
    B.committed Q.j plan centers → References B refs → floor.Realizes B Q.θ →
    floor.Permitted B centers → floor.OneResidual →
    ∀ (family : Q.ReplayFamily B refs plan centers floor),
    ∀ a, family.accuracy ≤ a → ∀ (E : Endpoint origin.prepared)
      (V' : Segment family.physical family.augmented E) (M : Layout V' 0 (r + 1))
      (profile : PrefixData family.augmented),
      (family.R a).keeps M →
      (family.R a).Corrected M (family.R a).ambientReferenceTransverse family.powers
        (profile.powers profile.shape.length) family.accuracy →
      LiftRequest.moderateOutput V' (family.R a).ambientReferenceTransverse →
      PrefixInvariant V' profile (family.R a).ambientReferenceTransverse family.order →
      M.Bounds (V'.hitScale (family.R a).ambientReferenceTransverse) family.order
        (profile.powers profile.shape.length) none →
      VisibleOutput Q.X Q.i ∧ (Q.mode = .zeros → ¬ asks Q.X Q.i .zeros) ∧
        ∀ δ, Q.mode = .coarse δ → ¬ FloorNegligible δ (Q.X.samples Q.i)

/-- Apply the given lower assertion at the selected floor, then invoke
its conditioned promotion lift at the required precision. -/
theorem answer_of_replay (coarse : CoarseOutput Q.Z Q.j Q.θ) (select : Q.SelectFloor) (prepare : Q.PrepareReplay)
    (finish : Q.FinishReplay) : answer Q.X Q.i Q.mode := by
  have specialized := coarse.at_promotion_floor (origin := origin) select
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
  obtain ⟨visible,nonzero,noncoarse⟩ := finish I V B r refs plan centers floor stored record
    realizes matched one family a prec E V' M profile keeps correction moderate invariant bounds
  have ask := Q.active.1
  cases mode : Q.mode with
  | zeros => exact (nonzero mode (mode ▸ ask)).elim
  | visible δ => exact visible
  | coarse δ =>
    have hAsk : asks Q.X Q.i (.coarse δ) := mode ▸ ask
    exact (noncoarse δ mode hAsk).elim

end PromotionCall

/-- Assembly of the negligible-center promotion from the indicated
reference-floor selection, calibrated replay and terminal estimate. -/
theorem promote_of_replay
    (select : ∀ Q : PromotionCall origin, Q.SelectFloor)
    (prepare : ∀ Q : PromotionCall origin, Q.PrepareReplay)
    (finish : ∀ Q : PromotionCall origin, Q.FinishReplay) : Promote origin := by
  intro available X i r mode large active Z j l s w θ center _ coarse transverse
  let Q : PromotionCall origin := ⟨X,i,r,mode,available,large,active,Z,j,l,s,w,θ,center,transverse⟩
  exact Q.answer_of_replay coarse (select Q) (prepare Q) (finish Q)

#print axioms PromotionCall.answer_of_replay
#print axioms promote_of_replay

end Hilbert16.CleanRoom.InductionCases
