import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.ScheduledChartChildren
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPrograms
import Hilbert16.CleanRoom.Calculus.ScheduledFullMarkedRate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # A common child reading on an already cleaned tree

The zeroth order selection supplies a response on the marked paths.
If all nonterminal children of zero prefixes are nonnegative, the relevant part
of that response is empty at every order. Thus neither the domain nor
the angles nor the reserve change when the requested words grow.
Source: `04-calculus.tex:494–537,795–817,1006–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
  {rate lead : ℝ} {Q : ChildCut m k b} {R : PacketRequest m n k b}

def NonnegativeInnerChildren (T : PacketTree m n b) : Prop :=
  ∀ (sign : Bool) (j : Fin m), j.val + 1 < m → ∀ a ∈ T.children sign j 0, 0 ≤ a

theorem ChildJetReply.of_nonnegative (reply : ChildJetReply D mark Q R rate lead)
    (clean : NonnegativeInnerChildren C.tree) (R' : PacketRequest m n k b) :
    ChildJetReply D mark Q R' rate lead := by
  intro ι A seed controls within admitted lifts gaps
  obtain ⟨O, joins, K, far, low, same, starts, _⟩ := reply A seed within admitted lifts gaps
  refine ⟨O, joins, K, far, low, same, starts, ?_⟩
  intro i sign j z inner _ _ _ a used neg
  exact (neg.not_ge (clean sign j inner a used)).elim

theorem ChildJetSelection.common_of_nonnegative (selection : ChildJetSelection D mark 0 rate)
    (clean : NonnegativeInnerChildren C.tree) : CommonChildSelections D mark rate := by
  obtain ⟨model, cap, lead, reserve, low, credit, pos, select⟩ := selection
  refine ⟨model.ordinary.larger, cap, model.ordinary.larger_open,
    model.ordinary.closure_inside (subset_closure model.ordinary.contains_germ),
    fun N => ⟨model, Subset.rfl, lead, reserve, low, credit, pos, ?_⟩⟩
  intro back angles positive below
  obtain ⟨Q, R, same, fits, exactAngles, late, _, reply⟩ := select back positive below
  let W := windowWordRequest m k b N 0 back Finset.univ positive
  exact ⟨Q, W, same, fits, exactAngles, late, Finset.Subset.rfl, reply.of_nonnegative clean W⟩

#print axioms ChildJetReply.of_nonnegative
#print axioms ChildJetSelection.common_of_nonnegative

namespace Route

variable {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C}

theorem ScheduledSourcedChart.fixedChildren (H : ScheduledSourcedChart V near order Y)
    (e : Fin v) (positive : (Y e).core.tree.array.IsPositive)
    (clean : NonnegativeInnerChildren (Y e).core.tree) :
    ∃ r, 0 < r ∧ CarriedOn (H.datum e) V.chart V.power ∧ CommonChildSelections (H.datum e) V.mark r := by
  obtain ⟨r, pos, selected⟩ :=
    childJetSelection (H.forward e) (H.data e).2.2.2.2 (H.prepared e positive)
      positive (H.law.zero_pruned e) (H.cleanup e positive).comparisonRate 0
  refine ⟨r, pos, ?_, selected.common_of_nonnegative clean⟩
  unfold CarriedOn
  rw [H.carriers]
  exact ⟨rfl, rfl, rfl⟩

theorem ScheduledSourcedOn.commonChildren {q : ℕ} {u : Space q}
    {K : PacketCore Tag F (n + q) (Fin.append b u)} {W : ServedChart K}
    {area : ℕ → Set (ComplexSpace (n + q))} {X : Fin s → FrameAtom K}
    (stored : ScheduledSourcedOn W area order (fun i => (X i).core))
    (clean : ∀ i, (X i).core.tree.array.IsPositive → NonnegativeInnerChildren (X i).core.tree) :
    Series.HasCommonChildren W X := by
  obtain ⟨_, members, index, same, ⟨H⟩⟩ := stored
  intro i positive
  have pos := clean i positive
  have eq : (members (index i)).core = (X i).core := same i
  rw [← eq] at positive pos ⊢
  obtain ⟨r, low, carried, selected⟩ := H.fixedChildren (index i) positive pos
  exact ⟨H.datum (index i), H.paths (index i), r, low, H.data (index i), carried, selected⟩

#print axioms ScheduledSourcedChart.fixedChildren
#print axioms ScheduledSourcedOn.commonChildren

end Route
end Hilbert16.CleanRoom
