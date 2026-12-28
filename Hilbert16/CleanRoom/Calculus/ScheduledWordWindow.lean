import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRuleReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # A zero-prefix window determined by the words

The zero-prefix part of an operand reading is independent of every
transition budget. Remove the other finite items while keeping the
working controls and the given words. The resulting window reads
the original jets on exactly the same raw domains.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O Q R S : PacketRequest m n k b} {ι : Type}

/-- Retain just the derivative words as the finite output inventory. -/
def wordInventory (Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { (PacketRequest.empty Q.ordinary : PacketRequest m n k b) with
    retainedJoins := Q.retainedJoins
    derivatives := Q.derivatives
    derivatives_sublist := Q.derivatives_sublist }

theorem wordInventory_refines (H : RegularOperation A B) (O Q : PacketRequest m n k b) :
    (memberDemand H O (wordInventory Q)).Refines (memberDemand H O Q) := by
  apply DemandsIn.refines
  refine ⟨?_, Finset.Subset.rfl, ?_, ?_, Finset.empty_subset _, ?_⟩
  · simp [memberRequest, sourceRequest, childUses, wordInventory, PacketRequest.empty, sourceLabels]
  · simp [memberRequest, sourceRequest, childUses, wordInventory, PacketRequest.empty, sourceDomainUses]
  · simp [memberRequest, wordInventory, PacketRequest.empty]
  · simp [memberRequest, sourceRequest, childUses, wordInventory, PacketRequest.empty]

theorem readAtFewerItems (family : ControlledPacketTests F b O ι)
    (small : (O.withItems S).Refines (O.withItems R))
    (E : ∀ i, PacketEvaluation C ((family.withItems R).test i))
    (bounds : DifferentiatedPacketBounds (family.withItems R) E) :
    ∃ (E' : ∀ i, PacketEvaluation C ((family.withItems S).test i)),
      Nonempty (DifferentiatedPacketBounds (family.withItems S) E') ∧
      (∀ i, (E' i).lift = (E i).lift) ∧ (∀ i, (E' i).domain = (E i).domain) ∧
      ∀ i sign α word z, ((E' i).raw sign α).jet word z = ((E i).raw sign α).jet word z := by
  rw [← withItems_weaken family small]
  exact ⟨fun i => (E i).weaken small,
    ⟨Hilbert16.InversePackets.DifferentiatedPacketBounds.weaken bounds small rfl rfl rfl⟩,
    fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

set_option maxHeartbeats 2600000 in
theorem window_of_wordInventory (H : RegularOperation A B) (family : ControlledPacketTests F b O ι)
    (read : AnalyticOperandReadsAt H family (wordInventory Q))
    (E₀ : ∀ i, PacketEvaluation C ((memberFamily H family Q).test i))
    (Em : ∀ i e, PacketEvaluation (A.core e) ((memberFamily H family Q).test i))
    (bounds : ∀ e, DifferentiatedPacketBounds (memberFamily H family Q) (fun i => Em i e))
    (lifts : ∀ i e, (Em i e).lift = (E₀ i).lift) :
    ∃ (far : RateThreshold m) (window : ZeroPrefixWindow H (memberFamily H family Q) Em far
        (Q.derivatives.sup List.length)),
      (∀ d ∈ far.comparisons, ∃ t ∈ family.threshold.comparisons, d.1 = t.1) ∧
        window.center = ordinaryLimitTuple B (Blueprint.complexify b) ∧ window.radius = admissionBall H := by
  let small := wordInventory_refines H O Q
  have context : ∃ T : ∀ i, PacketEvaluation C ((memberFamily H family (wordInventory Q)).test i),
      ∀ i, (T i).lift = (E₀ i).lift := by
    unfold memberFamily
    rw [← withItems_weaken family small]
    exact ⟨fun i => (E₀ i).weaken small, fun _ => rfl⟩
  obtain ⟨T, base⟩ := context
  choose short available lift domain jet using fun e => readAtFewerItems family small
    (fun i => Em i e) (bounds e)
  let eval := fun i e => short e i
  obtain ⟨⟨far, window, names, center, radius⟩, _⟩ := read T eval (fun e => (available e).some)
    (fun i e => (lift e i).trans ((lifts i e).trans (base i).symm)) (fun e t ht => (List.not_mem_nil ht).elim)
  have readAt (i sign d z) (here : ZeroPrefixReadAt ((memberFamily H family Q).test i) (Em i) sign d z) :
      ZeroPrefixReadAt ((memberFamily H family (wordInventory Q)).test i) (eval i) sign d z :=
    ⟨fun e => (domain e i).symm ▸ here.1 e, here.2⟩
  refine ⟨far, ⟨window.center, window.radius, window.radius_positive, window.ball, window.jetBound,
    window.jetBound_one, ?_, ?_⟩, names, center, radius⟩
  · intro i sign d z inside here
    have same : (fun e => ((Em i e).raw sign ⟨d, 0⟩).jet [] z) =
        (fun e => ((eval i e).raw sign ⟨d, 0⟩).jet [] z) := funext fun e => (jet e i _ _ _ _).symm
    rw [same]
    exact window.admit i sign d z inside (readAt i sign d z here)
  · intro i sign d z inside here e word lower upper
    rw [← jet e i]
    exact window.base i sign d z inside (readAt i sign d z here) e word lower upper

#print axioms wordInventory_refines
#print axioms readAtFewerItems
#print axioms window_of_wordInventory

end Hilbert16.CleanRoom.PositiveAnalytic
