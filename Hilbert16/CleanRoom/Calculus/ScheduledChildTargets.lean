import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLevel
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Individual negative jet bounds at the forward targets

The positive gap request places every negative child on the original
fringe. The common response threshold and the marked decay threshold
give its domain and the estimate at the same point.
Source: `03-separation.tex:132–147,1335–1354`, `04-calculus.tex:46–77,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}

def TargetChildJets {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    (asked : PacketRequest m n k b) (rate lead : ℝ) : Prop :=
  ∃ (K : ℝ) (far : RateThreshold m), 0 ≤ K ∧ CommonFar A far ∧ ResponseAtTargets O far ∧
    ∀ i sign (j : Fin m) z, j.val + 1 < m → z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z → lead ≤ familyLead A i z →
      ∀ a ∈ C.tree.children sign j 0, a < 0 →
        z ∈ (O.evaluation i).domain sign (PacketLabel.child j 0 a) ∧
        ∀ word ∈ asked.derivatives, ‖((O.evaluation i).raw sign (PacketLabel.child j 0 a)).jet word z‖ ≤
          K * Real.exp (-rate * (A.test i).path.joinCost j z.re)

theorem CoreConfiguration.targetChildJets (c : CoreConfiguration D S room words)
    (gaps : GapTransitionsAtBands c.request') {rate lead : ℝ}
    (decay : c.ChildDecayAtOn rate (fun p => lead ≤ familyLead c.A p.i p.z)) :
    TargetChildJets c.O c.request' rate lead := by
  obtain ⟨q, uniform⟩ := c.exists_child_level decay
  obtain ⟨gate, common, started⟩ := c.atTargets
  obtain ⟨H, numerical, ready, window⟩ := exists_response_window c.O common started
  let level := rateGapLevelThreshold m (q : ℝ)
  let far : RateThreshold m := ⟨H.comparisons ++ level.comparisons⟩
  refine ⟨q, far, Nat.cast_nonneg _, numerical.append (rateGapLevelThreshold_commonFar c.A q), ready.append level, ?_⟩
  intro i sign j z next fringe target after a child neg
  obtain ⟨⟨s, l, α, budget⟩, ht, hs, hl, zero, pos⟩ := gaps sign j
  dsimp only at hs hl zero pos
  subst s l
  rw [zero] at ht
  let t : TransitionRequest m := ⟨sign, j, 0, budget⟩
  have asked : t ∈ (D.plan c.Q).working.transitions := c.working.2.2.2.2.2.2.1 _ ht
  have clock := (ready i z target.left).2
  obtain ⟨_, children⟩ := PositiveAnalytic.transition_paid_domains t _ ((c.O.bounds.transition t asked).evaluation i)
    (z := z) ⟨fringe, window i z target.left, clock⟩
  have mem : a ∈ ((D.plan c.Q).truncation t asked).terms :=
    (((D.plan c.Q).truncation t asked).exact_terms a).mpr
      ⟨child, neg.trans (pos.trans ((D.plan c.Q).truncation t asked).deeper)⟩
  have paid : z ∈ (c.O.evaluation i).domain sign (PacketLabel.child j 0 a) := by
    apply children a
    rw [c.cuts.1]
    exact mem
  refine ⟨paid, fun word hw => ?_⟩
  let point : c.Point := ⟨i, t, asked, Or.inl ht, rfl, word, hw, z, fringe⟩
  have estimate := uniform point next after target.right a mem neg word (List.Sublist.refl _)
  have cost : c.joinAt point = (c.A.test i).path.joinCost j z.re := by
    change (c.O.family.test i).path.joinCost j z.re = _
    simp only [FreePath.joinCost, FreePath.rate, FreePath.scale, c.O.referenceLog_eq i]
  rw [cost] at estimate
  exact estimate

#print axioms CoreConfiguration.targetChildJets

end Hilbert16.CleanRoom
