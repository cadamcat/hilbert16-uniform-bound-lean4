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
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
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
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The inherited-floor thickness case

Transfer the selected center family to the ambient committed block
before realizing the floor. For each matched realization, choose the
full family of thickness and trial powers before the member accuracy.
Source: `05-elimination.tex:636–673,870–1036`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The selected original scalar is negligible when both the even
sum on the center and the transverse derivative are negligible. -/
def ThicknessSelectedEstimate (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r mode, 1 < r →
    active X i mode r → ∀ Z j l s w θ,
    centerCall X i r mode Z j l s w θ → FloorNegligible θ (Z.samples j) →
    FloorNegligible θ w → FloorNegligible θ (X.samples i ∘ s)

/-- The lower block's witnesses have already fixed all active choices.
They still supply a quantitative family for each matched realization. -/
def ActiveCenterFamily (c : ActiveCenter source) (rest : List (ActiveCenter source))
    (θ : NumericalWidth) : Prop :=
  (∃ R : FloorPlan c.augmented, R.Realizes c.block θ ∧ R.Permitted c.block rest) ∧
  ∀ R : FloorPlan c.augmented, R.Realizes c.block θ → R.Permitted c.block rest →
    R.OnChart fun J p s w => ∀ M order : ℕ,
      ∃ (D : PrefixData J) (family : CenterRequests rest), ∀ accuracy : ℕ,
        Reached source fun E =>
          ∃ (C : Segment c.physical J E) (e : ℕ) (L : Layout C e c.count),
            CoarseMember c.slot c.block c.pending family c.references p s w M
              (max order 2) accuracy D C L

/-- The ambient prefix and the actual retained lower block are fixed,
including the common physical center, its stored sum and its clock.
All pending exponents remain unassigned. -/
def ThicknessCommitment {X Z I V : Endpoint source} (i : Fin (X.d+1)) (j : Fin (Z.d+1))
    (l : ℕ) (θ : NumericalWidth) (B : Segment X I V) {count : ℕ}
    (refs : Fin count ↪ Fin (I.n+I.k)) (plan : List (PendingStep I.m I.k))
    (head : ActiveCenter source) (rest : List (ActiveCenter source)) : Prop :=
  B.committed i plan (head :: rest) ∧ References B refs ∧
    head.multiple = l ∧ head.physical.index = Z.index ∧
    head.physical.samples head.slot = Z.samples j ∧
    (∃ (v : ℕ → ℕ), StrictMono v ∧ ∀ center ∈ head :: rest,
      ∃ (s : ℕ → ℕ), StrictMono s ∧ ∀ a, center.completed.index (s a) = V.index (v a)) ∧
    ActiveCenterFamily head rest θ

/-- Revalidate the ambient regular-coordinate prefix on exactly the
center's active augmentation. Transfer the given center family on
its retained clock, including its universal realization clause. -/
def CommitThickness (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.coarse δ) r → ∀ Z j l s w θ,
    centerCall X i r (.coarse δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseOutput Z j θ → inherited (.coarse δ) s θ → FloorNegligible θ w →
    Reached origin.prepared fun I => Reached origin.prepared fun V =>
      ∃ (B : Segment X I V) (count : ℕ) (refs : Fin count ↪ Fin (I.n+I.k))
        (plan : List (PendingStep I.m I.k)) (head : ActiveCenter origin.prepared)
        (rest : List (ActiveCenter origin.prepared)),
        ThicknessCommitment i j l θ B refs plan head rest ∧ B.ReferenceAligned ∧ B.retention.LiteralStart B.clock

/-- Realize a floor on the completed ambient and lower blocks using
one permitted matched clock. -/
def MatchThickness (origin : RootCertificate P A) : Prop :=
  available origin → ∀ {X Z I V : Endpoint origin.prepared} (i : Fin (X.d+1)) (j : Fin (Z.d+1)) l δ θ
    (B : Segment X I V) {count : ℕ} (refs : Fin count ↪ Fin (I.n+I.k))
    (plan : List (PendingStep I.m I.k)) (head : ActiveCenter origin.prepared) rest,
    ThicknessCommitment i j l θ B refs plan head rest →
    ∃ R : FloorPlan I, R.Realizes B δ ∧ R.Permitted B (head :: rest)

/-- For every matched ambient realization, transfer its width to the
center family, preassign all thickness powers, and produce the joint
lifted member at arbitrary record accuracy. -/
def ThicknessMembers (origin : RootCertificate P A) : Prop :=
  available origin → ∀ {X Z I V : Endpoint origin.prepared} (i : Fin (X.d+1)) (j : Fin (Z.d+1)) l r s transverse δ θ
    (B : Segment X I V) {count : ℕ} (refs : Fin count ↪ Fin (I.n+I.k))
    (plan : List (PendingStep I.m I.k)) (head : ActiveCenter origin.prepared) rest,
    1 < r → active X i (.coarse δ) r → centerCall X i r (.coarse δ) Z j l s transverse θ →
    FloorNegligible θ (Z.samples j) → inherited (.coarse δ) s θ → FloorNegligible θ transverse →
    ThicknessCommitment i j l θ B refs plan head rest →
    ∀ R : FloorPlan I, R.Realizes B δ → R.Permitted B (head :: rest) →
      R.OnChart fun J p t w => ∀ M order : ℕ,
        ∃ (D : PrefixData J) (family : CenterRequests (head :: rest)), ∀ accuracy : ℕ,
          Reached origin.prepared fun E => ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e count),
            CoarseMember i B plan family refs p t w M (max order 2) accuracy D C L

theorem thickness_of_members (origin : RootCertificate P A)
    (selected : ThicknessSelectedEstimate origin)
    (commit : CommitThickness origin) (matched : MatchThickness origin)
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
    exact False.elim (seen.not_negligible (selected given X i r (.visible δ) high act
      Z j l s w θ call small wt))
  · subst mode
    have inheritedFloor : inherited (.coarse δ) s θ := ⟨δ,Or.inr rfl,hθ⟩
    obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,Tag',M',K',N',d',G',c',Y',A',H',B,count,refs,plan,head,rest,ready,aligned,literal⟩ :=
      commit given X i r δ high act Z j l s w θ call small output inheritedFloor wt
    change CoarseOutput X i δ
    apply H.endpoint.reached
    apply H'.endpoint.reached
    refine ⟨B,count,refs,plan,head :: rest,ready.1,ready.2.1,aligned,literal,?_ ,?_⟩
    · exact matched given i j l δ θ B refs plan head rest ready
    · exact members given i j l r s w δ θ B refs plan head rest high act call small inheritedFloor wt ready

#print axioms thickness_of_members

end Hilbert16.CleanRoom.InductionCases
