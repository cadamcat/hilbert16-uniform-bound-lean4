import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # Cofinal readback on certified rebases -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Filter Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
  {plan : ∀ R, PlannedPacketRequest C R} {V : PacketAvailability C plan}
  {U : UniformForwardAnchorProduction C plan V}

/-- Once the original native family fits the later room, rebase that family
and read the same selected indices on the successor. The later family has
the same common shift, and the original certified successor witnesses the
selected histories at their literal indices.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287,1335–1392;
04-calculus.tex:34–77,95–127. -/
theorem CertifiedFamilyRebaseDomains.onCofinal
    (rebase : CertifiedFamilyRebaseDomains U)
    (S : SelectedHistoryFamily V U.rateConstant R) (certified : U.certified R S)
    (index : ℕ → ℕ) (cofinal : Tendsto index atTop atTop)
    (later : LaterRequestExtension R Q) (held : HeldDemandsKept R Q)
    (range : ∀ i sign (j : Fin m) z, z ∈ ((S.family.test i).geometry.room sign j).domain →
      (S.family.test i).ordinary.value z ∈ Q.ordinary.larger)
    (fit : OrdinaryRoomFits C (R.withRoom Q.ordinary) Q)
    (background : BackgroundRoomFits C (R.withRoom Q.ordinary) Q) :
    ∃ W : PacketRequest m n k b, Q.Refines W ∧ LaterRequestExtension R W ∧
      OrdinaryRoomFits C (R.withRoom Q.ordinary) W ∧ W.retainedJoins = Q.retainedJoins ∧
      Q.collarWindowConstant ≤ W.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ W.backstep ≤ R.backstep + minShift ∧
      ∀ shift ≥ minShift, ∃ T : SelectedHistoryFamily V U.rateConstant W,
        U.certified W T ∧
        let A := S.reindexCofinal index cofinal
        let B := T.reindexCofinal index cofinal
        B.Exact ∧ B.StartFloor ∧ A.Successor shift B ∧ ExpressionsKept A.family B.family ∧
        (∃ t ∈ B.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase B.family ∧ B.GrowthAt Q U.growthBound ∧
        ∀ i sign j, ((B.family.test i).geometry.room sign j).domain ⊆
          ((A.family.test i).geometry.room sign j).domain := by
  obtain ⟨W, refines, compatible, domains, joins, collar, minShift, nonnegative, backstep, moved⟩ :=
    rebase R S certified Q later held range fit background
  refine ⟨W, refines, compatible, domains, joins, collar, minShift, nonnegative, backstep, fun shift allowed => ?_⟩
  obtain ⟨T, states, floor, successor, names, clock, phase, certified, growth, nested⟩ := moved shift allowed
  obtain ⟨constant, start, phase⟩ := phase
  refine ⟨T, certified, T.reindexCofinal_exact index cofinal states, cofinal.eventually floor,
    fun i => successor (index i), names, clock,
    ⟨constant, start, fun i => phase (index i)⟩, ?_, fun i => nested (index i)⟩
  intro L extension
  obtain ⟨labels, states⟩ := growth L extension
  exact ⟨framePolyLabelGrowth_reindex T.family T.evaluation index L _ labels, fun i => states (index i)⟩

#print axioms CertifiedFamilyRebaseDomains.onCofinal

end Hilbert16.OneRateLayers.PathSupply
