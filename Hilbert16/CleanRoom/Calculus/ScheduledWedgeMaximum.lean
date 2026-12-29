import Hilbert16.CleanRoom.Calculus.ScheduledBandBackstep
import Hilbert16.CleanRoom.Calculus.ScheduledBandPropagation
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeGeometry
/-! # A uniform left cut for the two-barrier estimate

Use two consecutive backward windows. The earlier reference
logarithm is then at most a ninth of its target value. After
normalizing by the desired boundary bound, every fixed growth
constant can be absorbed at a numerical threshold.
Source: `03-separation.tex:435–481,1197–1209,1335–1374`,
`04-calculus.tex:34–77,540–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

theorem wedgeLeftColumn (regime : PacketRegimeWitness C) (O : FlagPacketResponse A seed)
    (rates : CommonFar A A.threshold)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (short : R.safeIntervalLength ≤ 1) {H : RateThreshold m} (common : CommonFar A H) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ i u, (A.test i).geometry.commonStart + 2 * bandDelay ≤ u → gate.Ready (A.test i).path u →
        ∃ a : ℝ, (O.family.test i).geometry.commonStart < a ∧ u - 2 * bandSpan ≤ a ∧ a < u ∧
          SafeColumn (O.evaluation i) O.bounds.threshold O.bounds.constant a ∧
          (∀ j, 9 * (O.family.test i).path.referenceLog j a ≤ (O.family.test i).path.referenceLog j u) ∧
          ∀ t, a ≤ t → H.Ready (A.test i).path t := by
  obtain ⟨G, named, early⟩ := safeLeftColumn regime O rates explicit short common
  obtain ⟨N, numerical, pick⟩ := safeLeftColumn regime O rates explicit short named
  refine ⟨N, numerical, fun i u late ready => ?_⟩
  unfold bandDelay at late
  obtain ⟨v, _, later, before, _, factor, enough⟩ := pick i u (by linarith [bandSpan_pos]) ready
  obtain ⟨a, started, first, left, safe, small, after⟩ := early i v (by linarith) (enough _ le_rfl)
  exact ⟨a, started, by linarith, left.trans before, safe, fun j => by linarith [small j, factor j], after⟩

end Hilbert16.CleanRoom.Route
