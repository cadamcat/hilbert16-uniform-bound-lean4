import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.ChartFrameGrowthRegistration
import Hilbert16.ChartRoomContinuation.NormalizedOwnerTailState
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.NestedChartContinuation
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-! # Later growth on retained chart paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

private theorem laterRequest_self {m n k : ℕ} {b : Space n} (R : PacketRequest m n k b) :
    LaterRequestExtension R R :=
  ⟨R.refines_refl, fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl,
    fun _ h hn => (hn h).elim, fun _ h _ => h⟩

private theorem samePath_trans {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Q R S : PacketRequest m n k b} {T : PacketTest F n b Q} {U : PacketTest F n b R}
    {V : PacketTest F n b S} (first : SamePacketPath T U) (second : SamePacketPath U V) :
    SamePacketPath T V := by
  obtain ⟨free₁, log₁, bg₁, cap₁, anchor₁, ordinary₁⟩ := first
  obtain ⟨free₂, log₂, bg₂, cap₂, anchor₂, ordinary₂⟩ := second
  exact ⟨free₁.trans free₂, log₁.trans log₂, bg₁.trans bg₂, cap₁.trans cap₂,
    anchor₁.trans anchor₂, ordinary₁.trans ordinary₂⟩

theorem chartContext_of_identical_determinations
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {P P' : FreePath F} {f f' : ℂ → ComplexSpace n}
    {D : Bool → Fin m → BandDetermination P} {D' : Bool → Fin m → BandDetermination P'}
    (path : P' = P) (ordinary : f' = f) (det : ∀ sign j, HEq (D' sign j) (D sign j))
    (old : ∃ X : ChartPathContext E P f, ∀ sign j,
      D sign j = chartDetermination E P f X.region X.region_open X.analytic) :
    ∃ X : ChartPathContext E P' f', ∀ sign j,
      D' sign j = chartDetermination E P' f' X.region X.region_open X.analytic := by
  subst P'
  subst f'
  obtain ⟨X, hX⟩ := old
  exact ⟨X, fun sign j => (eq_of_heq (det sign j)).trans (hX sign j)⟩

/-- A later request on a retained chart path has a state with
the datum's growth bounds for all demands in its working request.
Use the working request once as a public demand, then retain it on the
same path with its differentiated bounds and fixed joins.
Source: `03-separation.tex:91–112,141–147,1211–1287`,
`04-calculus.tex:34–77,93–109,288–310`. -/
theorem chartFramePacket_ownerTailState_continue
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ (tag : FlagLift F) (r : g.Representative), ∃ rep : g.Representative,
        g.tag rep = tag ∧ g.domain rep = g.domain r ∧ g.value rep = g.value r)
    (s : PacketPathState P.core) (selected : ChartFrameRetainedState (P := P) s)
    (R : PacketRequest m n k b) (later : LaterRequestExtension s.request R) :
    ∃ s' : PacketPathState P.core, ChartFrameRetainedState (P := P) s' ∧
      PathContinuation s R s' ∧ s'.request = (P.data.plan R).working ∧
      ∀ L, L.Refines s'.request →
        PacketLabelGrowth s'.family s'.evaluation L (P.data.uniform_forward_anchors.growthBound L) := by
  let Q := (P.data.plan R).working
  obtain ⟨t, ctx₁, step₁, request₁⟩ :=
    chartFramePacket_retainedState_continue_nested P copies s selected R later
  have next : LaterRequestExtension t.request Q := by
    rw [request₁]
    exact laterRequest_self Q
  obtain ⟨u, ctx₂, step₂, request₂⟩ :=
    chartFramePacket_retainedState_continue_nested P copies t ctx₁ Q next
  obtain ⟨request, T, Ev, bounds⟩ := u
  change request = (P.data.plan Q).working at request₂
  subst request
  obtain ⟨chart₂, half₂, X, det⟩ := ctx₂
  have chartT (i : Unit) : ChartTestRooms E (T.test i) := by
    cases i
    exact chart₂
  obtain ⟨s', req, chart, evalLift, path, value, anchor, epsilon, rooms, growth⟩ :=
    chartFramePacket_ownerTailState P admission R Q Q.refines_refl T Ev chartT
      (PacketFamilyCoverage.of_bounds bounds.toUniformPacketBounds) ()
  have context : ChartFrameRetainedState (P := P) s' := by
    refine ⟨chart, fun j => ?_, ?_⟩
    · rw [epsilon]
      exact half₂ j
    · exact chartContext_of_identical_determinations path value (fun sign j => (rooms sign j).1) ⟨X, det⟩
  obtain ⟨⟨refines₁, later₁, joins₁, path₁, anchor₁, lift₁, contours₁⟩, collars₁, window₁⟩ := step₁
  obtain ⟨⟨_, _, _, path₂, anchor₂, lift₂, contours₂⟩, collars₂, _⟩ := step₂
  have path₃ : SamePacketPath (T.test ()) (s'.family.test ()) := by
    unfold SamePacketPath
    rw [path, value]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have start₁ (sign : Bool) (j : Fin m) :
      ((t.family.test ()).geometry.room sign j).start ≤ ((s'.family.test ()).geometry.room sign j).start := by
    rw [(t.family.test ()).geometry.common_start, (s'.family.test ()).geometry.common_start,
      (t.family.test ()).geometry_backstep, (s'.family.test ()).geometry_backstep,
      congrArg PacketRequest.backstep request₁, congrArg PacketRequest.backstep req, anchor]
    exact sub_le_sub_right anchor₂ _
  have joins_t (j : Fin m) (hj : j ∈ s.request.retainedJoins) : j ∈ t.request.retainedJoins := by
    rw [joins₁]
    exact later.1.2.1 hj
  refine ⟨s', context, ⟨⟨?_, ?_, ?_, samePath_trans (samePath_trans path₁ path₂) path₃,
    anchor₁.trans (anchor₂.trans anchor.ge), evalLift.trans (lift₂.trans lift₁),
    ?_⟩, ?_, ?_⟩, req, growth⟩
  · rw [req, ← request₁]
    exact refines₁
  · rw [req, ← request₁]
    exact later₁
  · rw [req, ← request₁]
    exact joins₁
  · intro sign j hj
    have h₁ := contours₁ sign j hj
    have h₂ := contours₂ sign j (joins_t j hj)
    obtain ⟨_, start, good, _⟩ := rooms sign j
    refine ⟨(congrFun epsilon j).trans (h₂.1.trans h₁.1), ?_⟩
    intro x hnew hold
    have middle := (start₁ sign j).trans_lt hnew
    exact (congrFun good x).trans ((h₂.2 x (start.trans_lt hnew) middle).trans (h₁.2 x middle hold))
  · intro sign j hj z hz hold
    have middle := (start₁ sign j).trans_lt hz.1.1
    exact collars₁ sign j hj z (collars₂ sign j (joins_t j hj) z ((rooms sign j).2.2.2 hz) middle) hold
  · rw [req, ← request₁]
    exact window₁

/-- The selected states register with the original chart datum and its
growth bound on every later demand.
Source: `03-separation.tex:91–147,1211–1287`, `04-calculus.tex:34–77,288–310`. -/
theorem chartFrameGrowthSupply_of_owner_tails
    {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {C : RealFlagCoordinates F n b} {A : PrimitiveFlagMap model C}
    {word : List (Fin a)} {E : FlagChartExtension C} {V : Set (Space k)}
    (P : ChartFramePacket A word E V)
    (admission : ∀ (R : PacketRequest m n k b) (ι : Type)
      (T : ControlledPacketTests F b (P.data.plan R).working ι),
      P.data.familyRooms R ι T ↔ ∀ i, ChartTestRooms E (T.test i))
    (copies : ∀ sign α, let g := P.core.raw sign α
      ∀ tag (r : g.Representative), ∃ r' : g.Representative,
        g.tag r' = tag ∧ g.domain r' = g.domain r ∧ g.value r' = g.value r) :
    Hilbert16.FramePolynomial.ChartRoomAssembly.ChartFrameGrowthSupply P := by
  apply chartFrameGrowthSupply_of_continuation P
  intro s selected R later _
  obtain ⟨s', retained, step, _, growth⟩ :=
    chartFramePacket_ownerTailState_continue P admission copies s selected.1 R later
  exact ⟨s', ⟨retained, growth⟩, step.1, fun sign j h _ z hz after => step.2.1 sign j h z hz after,
    step.2.2⟩

#print axioms chartFrameGrowthSupply_of_owner_tails

end Hilbert16.InversePackets.DatumEstimates
