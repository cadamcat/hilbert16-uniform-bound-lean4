import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedWords
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointWiring
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Separation.SuccessorFamilies
/-! # The joint transport into a ball from the datum certified through points

For a bound `L` on the word lengths and a radius `r > 0`, ask the datum certified through points at the joinless request
whose ordinary rooms are the concentric balls of radii `r / 2` and `r` about the germ, together with the base requests
of all words up to `L` (`certifiedThrough_words`). The requests of the words refine it, so their larger boxes lie in the
ball. A marked configuration whose room lies in the neighbourhood given there, with orders, side weight and angles within
the thresholds, gives through its working request a carried family in its angular rooms with the marks as lifts; its
working request has at least the orders of the request, the same angles at the retained joins and its larger box in the
room, and the family is within some controls. So the families of all words come from one family of the packet on the same tests, along one subsequence, within
the controls fixed before the points, at the points of lead at least `Dfix + 2 max Lc 0` for every width `Lc`, with the
certified families at least `Lc` behind the points (the transport of the words reads the datum at a fixed distance).
Source: `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–90,245–313,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The joint transport into balls of the chain of the words of a positive packet, from the datum certified through
points. Source: `03-separation.tex:78–112,1211–1299,1335–1392`; `04-calculus.tex:34–90,245–313,494–537`. -/
theorem jointThrough_of_certifiedThrough (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (positive : C.tree.array.IsPositive)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (h : CertifiedThrough D mark) :
    JointThrough D continuation (retainedChain hm C D positive) mark := by
  intro L r hr
  set L₀ : PacketRequest m n k b := PacketRequest.empty (concentricRoom b (half_pos hr)) with hL₀
  have joins₀ : L₀.retainedJoins = ∅ := rfl
  have box₀ : L₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r := by
    intro x hx
    have hx' : dist x (complexify b) < 2 * (r / 2) := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by unfold complexify at hx'; linarith)
  obtain ⟨R₀, U, jets, side, θ, Dfix, Uopen, Ugerm, θpos, -, words, clause⟩ :=
    JointGrowth.certifiedThrough_words hm C D h L L₀ joins₀
  refine ⟨U, jets, side, θ, Dfix, Uopen, Ugerm, θpos,
    fun Lc room asked c inside marked within hL jet taylor hside hret hnon => ?_⟩
  obtain ⟨-, -, -, -, -, heps, -, -, hjet, htaylor, -, -, -, -⟩ := c.working
  have angles : ∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j := by
    intro j
    by_cases hj : j ∈ c.request'.retainedJoins
    · exact (heps j).trans (hret j hj)
    · exact hnon j hj
  have boxW : (D.plan c.Q).working.ordinary.larger ⊆ U := subset_closure.trans (c.closed.trans inside)
  obtain ⟨controls, withinA⟩ := within
  obtain ⟨Kc, Hc, points⟩ := clause (D.plan c.Q).working (jet.trans hjet) (taylor.trans htaylor) hside angles boxW
    c.ι c.A (fun i => (c.seed i).lift) controls withinA c.carried marked
  refine ⟨fun w => JointGrowth.wordRequest hm C D R₀ w L₀, Kc.constant, side, Kc.polylogPower, ?_, ?_⟩
  · intro w hw
    obtain ⟨ref, joins⟩ := words w (hw.trans hL)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, larger, -⟩ := ref
    exact ⟨joins, larger.trans box₀⟩
  · intro sign j i z inRoom height below lead far
    obtain ⟨ψ, S₀, mono, fam⟩ := points Lc sign j i z inRoom height below
      (Filter.Eventually.of_forall fun q => by
        have hq := lead q
        unfold familyLead at hq
        linarith) far
    refine ⟨ψ, R₀, fun q => S₀.family.test q, mono, fun w hw => ?_⟩
    obtain ⟨S, cert, -, slow, within', anchored, behind, clauses, same⟩ := fam w (hw.trans hL)
    exact ⟨S, cert, slow, anchored, behind,
      fun q => ⟨(S.family.geometry_bound q).trans within'.2.1, (within'.2.2.2.2 q).2.2, (within'.2.2.2.2 q).1⟩,
      clauses, same⟩

theorem jointThrough_of_certifiedBoundedThrough (hm : 0 < m) (C : PacketCore Tag F n b) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (positive : C.tree.array.IsPositive)
    {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} (h : CertifiedBoundedThrough D mark) :
    JointThroughUsing .bounded D continuation (retainedChain hm C D positive) mark := by
  intro L r hr
  set L₀ : PacketRequest m n k b := PacketRequest.empty (concentricRoom b (half_pos hr)) with hL₀
  have joins₀ : L₀.retainedJoins = ∅ := rfl
  have box₀ : L₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r := by
    intro x hx
    have hx' : dist x (complexify b) < 2 * (r / 2) := Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by unfold complexify at hx'; linarith)
  obtain ⟨R₀, U, jets, side, θ, width, Uopen, Ugerm, θpos, -, words, clause⟩ :=
    JointGrowth.certifiedBoundedThrough_words hm C D h L L₀ joins₀
  refine ⟨U, jets, side, θ, width, Uopen, Ugerm, θpos,
    fun Lc room asked c inside marked within hL jet taylor hside hret hnon => ?_⟩
  obtain ⟨-, -, -, -, -, heps, -, -, hjet, htaylor, -, -, -, -⟩ := c.working
  have angles : ∀ j, (D.plan c.Q).working.maximumJoinEpsilon j ≤ θ j := by
    intro j
    by_cases hj : j ∈ c.request'.retainedJoins
    · exact (heps j).trans (hret j hj)
    · exact hnon j hj
  have boxW : (D.plan c.Q).working.ordinary.larger ⊆ U := subset_closure.trans (c.closed.trans inside)
  obtain ⟨controls, withinA⟩ := within
  obtain ⟨Kc, Hc, points⟩ := clause (D.plan c.Q).working (jet.trans hjet) (taylor.trans htaylor) hside angles boxW
    c.ι c.A (fun i => (c.seed i).lift) controls withinA c.carried marked
  refine ⟨fun w => JointGrowth.wordRequest hm C D R₀ w L₀, Kc.constant, side, Kc.polylogPower, ?_, ?_⟩
  · intro w hw
    obtain ⟨ref, joins⟩ := words w (hw.trans hL)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, larger, -⟩ := ref
    exact ⟨joins, larger.trans box₀⟩
  · intro sign j i z inRoom height below lead far
    obtain ⟨ψ, S₀, mono, fam⟩ := points Lc sign j i z inRoom height below
      (Filter.Eventually.of_forall fun q => by
        have hq := lead q
        unfold familyLead at hq
        linarith) far
    refine ⟨ψ, R₀, fun q => S₀.family.test q, mono, fun w hw => ?_⟩
    obtain ⟨S, cert, -, strip, within', -, behind, clauses, same⟩ := fam w (hw.trans hL)
    exact ⟨S, cert, strip, True.intro,
      behind,
      fun q => ⟨(S.family.geometry_bound q).trans within'.2.1, (within'.2.2.2.2 q).2.2, (within'.2.2.2.2 q).1⟩,
      clauses, same⟩

#print axioms jointThrough_of_certifiedBoundedThrough
#print axioms jointThrough_of_certifiedThrough

end Hilbert16.CleanRoom
