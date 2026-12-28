import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.ThicknessCaseAssembly
import Hilbert16.CleanRoom.Tools.ThicknessSelectedEstimate
import Hilbert16.Retest.FormalArray
/-! # The inherited-floor case on the selected leading clock

A cofinal center selection may leave the original leading monomial
below every power of the inherited floor. In that case the immediate
coarse exit applies on a further common selection. Otherwise the
committed lower family uses a visible leading monomial on the
selected clock. Source: `05-elimination.tex:687–705,870–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The non-immediate ambient commitment, with the original leading
monomial visible on the actual inherited center clock. -/
def CommitThicknessVisibleLeading (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.coarse δ) r → ∀ Z j l s w θ,
    centerCall X i r (.coarse δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseOutput Z j θ → inherited (.coarse δ) s θ → FloorNegligible θ w →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero, Visible θ (X.leadingSize i nz ∘ s)) →
    Reached origin.prepared fun I => Reached origin.prepared fun V =>
      ∃ (B : Segment X I V) (count : ℕ) (refs : Fin count ↪ Fin (I.n+I.k))
        (plan : List (PendingStep I.m I.k)) (head : ActiveCenter origin.prepared)
        (rest : List (ActiveCenter origin.prepared)),
        ThicknessCommitment i j l θ B refs plan head rest ∧ B.ReferenceAligned ∧ B.retention.LiteralStart B.clock

/-- The actual selected Taylor estimate rules out the visible mode.
In coarse mode use the immediate selected exit or the committed
family with visible leading size. -/
theorem thickness_of_selected_members (origin : RootCertificate P A)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (commit : CommitThicknessVisibleLeading origin) (matched : MatchThickness origin)
    (members : ThicknessMembers origin) : Thickness origin := by
  intro given X i r mode high act Z j l s w θ call small output inherit wt
  obtain ⟨δ, hm | hm, hθ⟩ := inherit
  · subst mode
    have vis := Visible.reindex act.1 s call.1.2.1
    have seen : Visible θ (X.samples i ∘ s) := by
      obtain ⟨p,hp,bound⟩ := vis
      refine ⟨p,hp,?_⟩
      rw [hθ]
      exact bound
    exact False.elim (seen.not_negligible (thickness_selected_estimate origin given X i r (.visible δ) high act
      Z j l s w θ call small wt))
  · subst mode
    have inheritedFloor : inherited (.coarse δ) s θ := ⟨δ,Or.inr rfl,hθ⟩
    obtain ⟨nz,_,_,_,_,_⟩ := act.2.2.1
    rcases visible_or_negligible_selection θ (X.leadingSize i nz ∘ s) with visible | ⟨u,hu,positive,negligible⟩
    · have all : ∀ nz' : ¬ (X.slots i).core.tree.array.IsZero, Visible θ (X.leadingSize i nz' ∘ s) := fun _ => visible
      obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,Tag',M',K',N',d',G',c',Y',A',H',B,count,refs,plan,head,rest,ready,aligned,literal⟩ :=
        commit given X i r δ high act Z j l s w θ call small output inheritedFloor wt all
      change CoarseOutput X i δ
      apply H.endpoint.reached
      apply H'.endpoint.reached
      refine ⟨B,count,refs,plan,head :: rest,ready.1,ready.2.1,aligned,literal,?_ ,?_⟩
      · exact matched given i j l δ θ B refs plan head rest ready
      · exact members given i j l r s w δ θ B refs plan head rest high act call small inheritedFloor wt ready
    · have hs : StrictMono s := call.1.2.1
      have mono := hs.comp hu
      have pos : 0 < (s ∘ u) 0 := (Nat.zero_le (s 0)).trans_lt (hs positive)
      apply coarse_of_selected_leading given.1 given.2.1 insert room X i δ (s ∘ u) mono pos
      intro nz' N
      filter_upwards [negligible N] with a ha
      change ‖X.leadingSize i nz' (s (u a))‖ ≤ δ.value (s (u a)) ^ N
      change ‖X.leadingSize i nz (s (u a))‖ ≤ θ.value (u a) ^ N at ha
      rw [hθ] at ha
      exact ha

#print axioms thickness_of_selected_members

end Hilbert16.CleanRoom.InductionCases
