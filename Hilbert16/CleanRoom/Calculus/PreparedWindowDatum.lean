import Hilbert16.CleanRoom.Calculus.CertifiedFrameDatum
import Hilbert16.CleanRoom.Calculus.ContinuationNewCertification
import Hilbert16.CleanRoom.Calculus.PreparedWindowStarts
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
/-! # The angular continuation on the bounded certification of a datum

The scalar plans, carrier and individual history states stay the same.
Certifying bounded strips changes which selected families may take the
later-family step. The ordinary and complex continuation already read
the scalar's replies on its carried tests.
Source: `03-separation.tex:91–112,142–172,1211–1287,1335–1392`;
`04-calculus.tex:46–77,95–158,223–241,695–817`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)
local notation "Old" => (P.trackedHistories service regime within)

/-- The selected samples have the same marks when the datum only changes
which of its path families are certified. -/
theorem _root_.Hilbert16.CleanRoom.JointGrowth.MarkedSamples.withAnchorProduction
    {D : PacketData C} {S : RoomComplexPathSupply C D}
    (marked : MarkedSamples V.mark S.rooms S.evaluations S.ready)
    (production : UniformForwardAnchorProduction C D.plan D.availability)
    (same : production.growthBound = D.uniform_forward_anchors.growthBound) :
    let next := S.withAnchorProduction production same
    MarkedSamples V.mark next.rooms next.evaluations next.ready := by
  intro next R Q ready ι A E held covers inRoom taylor atoms order μ
  obtain ⟨K, G, comparisons, serve⟩ := marked R Q ready ι A E held covers inRoom taylor atoms order μ
  refine ⟨K, G, comparisons, fun points sample => ?_⟩
  obtain ⟨L, req, inRoomL, acceptL, prefixL, carried, lifted, zero, affine⟩ := serve points
    ⟨sample.anchor, sample.jets, sample.ready, sample.domain, sample.inside, sample.occurs, sample.nonreal,
      sample.incident, sample.ordinary⟩
  let U : ComplexPacketLiftFamily (D := D.withAnchorProduction production same) (R := Q) A E atoms points K := { L with }
  exact ⟨U, req, inRoomL, acceptL, ⟨same.symm ▸ prefixL.growth, prefixL.bands⟩, carried, lifted, zero, affine⟩

/-- The original slow point samples also certify on the bounded strip
histories, on exactly the same state and request. -/
theorem certifiedThrough_windowHistories_slow (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (lifts : ∀ R, TrackedLiftThrough P near (P.first R)) :
    CertifiedThrough ((H).datum regime later targets probes order coherence) V.mark := by
  intro L₀ hL₀
  obtain ⟨jets, side, θ, Dfix, θ0, lift⟩ := lifts L₀
  refine ⟨P.answers.working (P.first L₀), (P.answers.working (P.first L₀)).ordinary.smaller, jets, side, θ, Dfix,
    (P.answers.working (P.first L₀)).ordinary.smaller_open, (P.answers.working (P.first L₀)).ordinary.contains_germ, θ0,
    (P.paid L₀).1, (P.joins L₀).trans hL₀,
    fun W jetW taylorW sideW epsW boxes ι A lift' controls inControls carries marks => ?_⟩
  obtain ⟨K, G, points⟩ := lift W jetW taylorW sideW epsW boxes ι A lift' controls inControls carries marks
  refine ⟨K, G, fun Lc sign j i z inRoom height belowSide dist far => ?_⟩
  obtain ⟨ψ, B, E, bounds, controls, mono, held, forward, split, anchorsFar, rate, withinK, strip, anchored, behind, clauses⟩ :=
    points Lc sign j i z inRoom height belowSide dist far
  exact ⟨ψ, selectTracked service regime within (P.first L₀) bounds held forward split controls anchorsFar rate, mono,
    ⟨P.first L₀, rfl, held.window⟩, selectTracked_growth (P := P) (S := service) (regime := regime) (within := within)
      (P.first L₀) bounds held forward split controls anchorsFar rate (PacketRequest.refines_refl _),
    (fun _ _ => by
      obtain ⟨width, slope, wpos, lim, hs⟩ := strip
      exact ⟨width, slope, wpos, lim, fun q z _ hz => hs q z hz⟩), withinK, anchored, behind, clauses⟩

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
