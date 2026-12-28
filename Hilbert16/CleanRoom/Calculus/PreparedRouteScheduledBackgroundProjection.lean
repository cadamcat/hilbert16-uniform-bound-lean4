import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitialProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
/-! # Evaluation of initial background functions on the current ordinary product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint.InitialProjection

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D I : ScheduledPreparedEndpoint source} {l : ℕ} (J : D.InitialProjection I l)

private theorem background_eq {T V : Type} {m M k K n N : ℕ} {G : FlagSignature m k}
    {H : FlagSignature M K} {b : Space n} {c : Space N}
    (scales : m = M) (frees : k = K) (signature : HEq G H)
    (X : RealPacketField T G n b) (Y : RealPacketField V H N c)
    {x : Space (n + k)} {y : Space (N + K)} (hx : x ∈ X.core.realDomain) (hy : y ∈ Y.core.realDomain)
    (read : ∀ (i : Fin m) (j : Fin M), i.val = j.val → X.scale x i = Y.scale y j)
    (i : Fin m) (j : Fin M) (eq : i.val = j.val) (dep : j ∉ range H.freeNode) :
    X.core.realBackgroundFunction x i = Y.core.realBackgroundFunction y j := by
  subst M K
  cases eq_of_heq signature
  obtain rfl := Fin.ext eq
  have same : X.core.realScaleFunction x = Y.core.realScaleFunction y := by
    rw [← RealPacketField.scale_eq_real _ _ hx, ← RealPacketField.scale_eq_real _ _ hy]
    exact funext fun a => read a a rfl
  have old := Target.dependent X.core x hx i dep
  rw [same, Target.dependent Y.core y hy i dep] at old
  exact (add_left_cancel old).symm

/-- Recover a dependent background from its real triangular equation.
The initial and final scale tuples are evaluated at corresponding
inputs. Source: `02-flags.tex:94–130`, `05-elimination.tex:103–155`. -/
theorem background (scales : D.m = I.m) (frees : D.k = I.k) (shape : HEq D.F I.F)
    (x : Space (D.n + D.k)) (hx : x ∈ D.field.core.realDomain)
    (i : Fin D.m) (j : Fin I.m) (eq : i.val = j.val) (dep : j ∉ range I.F.freeNode) :
    D.field.core.realBackgroundFunction x i = I.field.core.realBackgroundFunction (J.input x) j :=
  background_eq scales frees shape D.field I.field hx (J.inside hx) (J.scale x hx) i j eq dep

/-- A germ on the initial ordinary block pulls back to full input
germs at every point of one fixed smaller source ball. -/
theorem pullback_germ (uncut : D.NoCut) {test : Space I.n → Prop}
    (valid : ∀ᶠ u in 𝓝 I.b, test u) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ D.sourceBall r a,
      ∀ᶠ y in 𝓝 x, y ∈ D.field.core.realDomain ∧ test (packetOrdinaryInput (J.input y)) := by
  obtain ⟨ε, hε, good⟩ := Metric.mem_nhds_iff.mp valid
  obtain ⟨r, hr, room⟩ := J.sends _ (half_pos hε)
  obtain ⟨s, hs, inside⟩ := uncut.sourceBall
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [room, inside, J.strict.tendsto_atTop.eventually
    (I.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hε)))] with a maps legal near x hx
  have domain := legal (sourceBall_mono (min_le_right _ _) a hx)
  have short : dist (packetOrdinaryInput (J.input x))
      (packetOrdinaryInput (I.anchors.point (J.index a))) < ε / 2 := by
    have read := maps (sourceBall_mono (min_le_left _ _) a hx)
    apply (dist_pi_lt_iff (half_pos hε)).mpr
    intro j
    exact (dist_le_pi_dist (J.input x) (I.anchors.point (J.index a))
      (Fin.castAdd I.k j)).trans_lt (mem_ball.mp read.1)
  have close : packetOrdinaryInput (J.input x) ∈ ball I.b ε :=
    mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      ((add_lt_add short (mem_ball.mp near)).trans_eq (add_halves ε)))
  have projection : Continuous (packetOrdinaryInput (n := I.n) (k := I.k)) :=
    continuous_pi fun _ => continuous_apply _
  have atX := (projection.continuousAt.comp (J.analytic x domain).continuousAt).tendsto
  filter_upwards [D.field.core.realDomain_open.mem_nhds domain,
    atX.eventually (isOpen_ball.mem_nhds close)] with y hy here
  exact ⟨hy, good here⟩

#print axioms background
#print axioms pullback_germ

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint.InitialProjection
