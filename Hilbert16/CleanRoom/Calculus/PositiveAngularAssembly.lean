import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.CertifiedThroughTheta
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCleanedGaps
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The angular positive estimates of a datum, assembled

When the continuation answers on forward targets, the responses of a datum and its continuation carry the angular
positive estimates once the analytic core of the separation argument holds on such responses: the
deleted negative children of the planned truncations are exponentially small against their budgets, and inside the
contours the ordinary jets of the zero-prefix raws are bounded, converge to the exponent-zero germ and decay after a
free derivative, at every band.

The cuts are the source cuts below one more than the budget. Their finitely many children, together with the finitely
many strictly positive children of zero prefixes below the ceiling of the gap budgets, fix the margin `η` of the side
weight. The cleaned transitions, the gaps, the presence of the zero-prefix raws and the estimates on the owning
fringes are proved from these inputs.

The kept children of a gap transition of the working request which is not one of the asking request are read through
the label growth of a growth extension; the terminal ones ask the closed larger box in their coefficient domains, which
the planned truncations of the datum give.
Source: `03-separation.tex:91–147,263–265`; `04-calculus.tex:34–77,128–134,197–205,223–231,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One margin for the strictly positive children of all zero prefixes up to a bound: a positive number at most a
quarter of each of them. Source: `04-calculus.tex:291–309,494–537`. -/
theorem exists_zero_children_margin (C : PacketCore Tag F n b) (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ sign (j : Fin m) (a : ℝ), a ∈ C.tree.children sign j 0 → 0 < a → a ≤ B → 4 * η ≤ a := by
  classical
  let X : Finset ℝ := Finset.univ.biUnion fun sj : Bool × Fin m =>
    ((C.tree.children_left_finite sj.1 sj.2 0 B).toFinset.filter (0 < ·)).image (· / 4)
  have positive : ∀ x ∈ X, 0 < x := by
    intro x hx
    obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have := (Finset.mem_filter.mp ha).2
    positivity
  have member : ∀ sign (j : Fin m) (a : ℝ), a ∈ C.tree.children sign j 0 → 0 < a → a ≤ B → a / 4 ∈ X := by
    intro sign j a child pos le
    refine Finset.mem_biUnion.mpr ⟨(sign, j), Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨child, le⟩, pos⟩
  by_cases nonempty : X.Nonempty
  · refine ⟨X.min' nonempty, positive _ (X.min'_mem nonempty), fun sign j a child pos le => ?_⟩
    have := X.min'_le _ (member sign j a child pos le)
    linarith
  · exact ⟨1, one_pos, fun sign j a child pos le => absurd ⟨_, member sign j a child pos le⟩ nonempty⟩

section Assembly

variable {C : PacketCore Tag F n b}

/-- The planned truncations of a datum leave the closed larger box of the working request inside the coefficient domains
of their strictly positive terminal children at the zero prefixes.
Source: `03-separation.tex:132–147`; `04-calculus.tex:46–50,95–109,494–537`. -/
def PlannedTerminalFit (D : PacketData C) : Prop :=
  ∀ (Q : PacketRequest m n k b) t (ht : t ∈ (D.plan Q).working.transitions), t.prefixValues = 0 →
    ∀ a ∈ ((D.plan Q).truncation t ht).terms, 0 < a →
    ∀ terminal : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m,
      closure (D.plan Q).working.ordinary.larger ⊆
        (C.coefficient t.sign ((PacketLabel.child t.band t.prefixValues a).terminalExponent terminal)).domain

/-- The analytic core of the angular estimates of a positive scalar on a datum: a request fixes one open room about
the ordinary point; every finite set of derivative words fixes an order; a later request which keeps its labels, asks
only these words and has its orders at least this order fixes a lower bound of the side weight, then a bound of the
orders of the working requests fixes one positive ceiling of the retained angles; a request which agrees with it before the ceiling, has its retained angles below the ceiling and a gap
transition at every retained join fixes a ceiling of the other angles and
a ceiling of the budgets of new gap transitions. At every ready input whose working request works for the later
request with these bounds, with its orders at most the bound and its side weight at least the lower bound, on every admitted response of a family in the rooms which is started and ready at the forward
targets, the deleted negative children of the planned truncations at the zero-prefix transitions of the later request
and at the gap transitions below the budget ceiling are exponentially small against their budgets, and inside the
contours the ordinary jets of the zero-prefix raws are bounded, converge to the exponent-zero germ and decay after a free
derivative, for the later request's words, on every band at the forward targets of the working request.
Source: `03-separation.tex:91–147,222–262,1211–1427`; `04-calculus.tex:46–77,128–134,494–605`. -/
def PositiveAnalyticCore (D : PacketData C) (continuation : RoomComplexPathSupply C D) : Prop :=
  CertifiedThroughTheta D → C.tree.array.IsPositive → ZeroPrefixBranches C →
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∃ room : Set (ComplexSpace n), IsOpen room ∧ complexify b ∈ room ∧
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (lead : ℝ),
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J ≤ words.jetOrder → J ≤ words.taylorOrder →
    ∃ lower : ℝ, ∀ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ angle gapBudget : ℝ, 0 < angle ∧ 0 < gapBudget ∧
          ∀ demand Q : PacketRequest m n k b,
            let W := (D.plan Q).working
            request'.RefinesExceptAngles demand → continuation.ready demand Q →
            request'.Refines W → W.jetOrder ≤ bound → W.taylorOrder ≤ bound →
            closure W.ordinary.larger ⊆ room →
            lower ≤ W.minimumSideWeight →
            (∀ j, j ∉ request'.retainedJoins → W.maximumJoinEpsilon j ≤ angle) →
            (∀ sign, closure W.ordinary.larger ⊆ (C.coefficient sign 0).domain) →
            EqOn (C.coefficient true 0).value (C.coefficient false 0).value (closure W.ordinary.larger) →
            (∀ sign (j : Fin m), (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ W.labels) →
            ∀ (ι : Type) (A : ControlledPacketTests F b W ι) (seed : ∀ i, PacketFlagEvaluation C (A.test i)),
              A.Covers (D.plan Q).comparisons → A.InAngularRooms → D.carrier.Carries A →
              Blueprint.FamilyCapControl A.test → continuation.rooms.familyRoom Q ι A →
              OrdinaryTaylorControl A W.taylorOrder → (∀ e ∈ A.threshold.comparisons, RateGapExpression e.1) →
              ∀ O : FlagPacketResponse A seed, O.KeepsJoins →
                continuation.evaluations.accepts Q ι O.family O.evaluation →
                continuation.rooms.familyRoom Q ι O.family →
                Nonempty (OrdinaryTaylorControl O.family W.taylorOrder) → PlannedCuts (D.plan Q) O →
                (∃ far : RateThreshold m, CommonFar A far ∧ ResponseAtTargets O far) →
                NegativeChildrenSmall (D.plan Q) request'
                    (fun t => t ∈ request'.transitions ∨ t.budget ≤ gapBudget) O ∧
                  (ZeroPrefixGaps request' O →
                    ZeroPrefixJetBoundsInside request' O lead ∧ ZeroPrefixJetLimitsInside request' O ∧
                      ZeroPrefixFreeDecayInside request' O)

/-- Small deleted negative children at the transitions of one selection give them at the transitions of a smaller
one. -/
theorem NegativeChildrenSmall.mono {Q asked : PacketRequest m n k b} {P : PlannedPacketRequest C Q} {ι : Type}
    {A : ControlledPacketTests F b P.working ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    {O : FlagPacketResponse A seed} {selected selected' : TransitionRequest m → Prop}
    (h : NegativeChildrenSmall P asked selected O) (fewer : ∀ t, selected' t → selected t) :
    NegativeChildrenSmall P asked selected' O := by
  obtain ⟨K, H, hK, common, small⟩ := h
  exact ⟨K, H, hK, common, fun i t ht sel => small i t ht (fewer t sel)⟩

/-- A child label of a band below the last is not terminal. -/
theorem child_ne_last {j : Fin m} (h : j.val + 1 < m) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).1 ≠ Fin.last m := by
  intro eq
  have := congrArg Fin.val eq
  simp only [PacketLabel.child, Fin.val_last] at this
  omega

end Assembly

#print axioms exists_zero_children_margin

end Hilbert16.CleanRoom
