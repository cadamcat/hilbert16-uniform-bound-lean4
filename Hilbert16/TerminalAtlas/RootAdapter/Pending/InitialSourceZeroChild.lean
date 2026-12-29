import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.CleanRoom.Room
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.CleanRoom.AnalyticProduct
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartPlanItems
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.CleanRoom.FormalChildren
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.HolomorphicRealUniqueness
import Hilbert16.CleanRoom.LabelBandDomains
import Hilbert16.CleanRoom.TransferAlgebra
/-! # The zero child of a used transition

The full source window of a request contains the zero child of each used
transition whenever the tree has that child, even if the transition's own cut
is shorter.
Source: `03-separation.tex:91–147`, `04-calculus.tex:95–109,280–304`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Calculation
open Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.OrdinaryPacketPackages

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero child of a used transition is requested on its parent's
fringe whenever the actual tree has that child. -/
theorem initial_source_zero_child_label (C₀ : PacketCore T F n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (used : t ∈ (buildInitialSourcePlan C₀ R).working.transitions)
    (child : 0 ∈ C₀.tree.children t.sign t.band t.prefixValues) :
    (buildInitialSourcePlan C₀ R).working.RequestedMainLabel t.sign (PacketLabel.child t.band t.prefixValues 0) := by
  let plan := buildInitialSourcePlan C₀ R
  have term : 0 ∈ (plan.truncation t used).terms :=
    (plan.truncation t used).exact_terms 0 |>.mpr ⟨child, plan.truncation_positive t used⟩
  exact Or.inr ⟨_, plan.child_use t used 0 term, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

end Hilbert16.CleanRoom.Refinement
