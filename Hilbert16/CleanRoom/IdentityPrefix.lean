import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityBounds
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Unit
/-! # The uniform prefix invariant at an immediate unit exit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (X : Endpoint source)

theorem Endpoint.at_end : X.atStep X.instructions.length = X := by
  simp [Endpoint.atStep, Endpoint.instructions]

/-- At the identity exit no argument, record or scaling power varies
with record accuracy. Source: `05-elimination.tex:653–673,676–689`. -/
def PrefixData.empty : PrefixData X where
  shape := []
  equations _ := []
  arguments _ := []
  generators := ∅
  powers _ := Powers.constant
  trial _ := 0
  graphDerivative _ _ := 0
  regularInverse _ := 0
  recordOrder _ := []
  exogenousOrder _ := []

theorem Segment.identity_agrees : (PrefixData.empty X).agrees (Segment.identity X) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro a
    simp [Segment.equations, Segment.interval, Segment.identity, PrefixData.empty]
  · intro a
    simp [Segment.sites, Segment.interval, Segment.identity, PrefixData.empty, AnalyticSite.signatures]
  · intro a
    simp [Segment.sites, Segment.interval, Segment.identity]
  · simp [Segment.identity, Factors.inventory]

theorem Segment.identity_stage (j : ℕ) : (Segment.identity X).stage j = X := by
  unfold Segment.stage
  rw [show (Segment.identity X).boundary j = X.instructions.length by
    simp [Segment.boundary, Segment.identity]]
  exact X.at_end

theorem Segment.identity_completed (ρ : ℕ → ℝ) (order : ℕ) :
    (Segment.identity X).Completed 0 ρ order (PrefixData.empty X) := by
  unfold Segment.Completed
  rw [Segment.identity_stage]
  have center := (Layout.identity X).assemble_anchor (Segment.identity_hits X)
  have hin : X.Earlier X := Or.inl rfl
  have input := X.inputAt_self hin
  have index := X.indexAt_self hin
  refine ⟨Segment.identity X, hin, rfl, rfl, rfl, ?_, 0, 0, Layout.identity X,
    ?_, List.ofFn_zero, List.ofFn_zero, ?_⟩
  · intro a
    simp only [Segment.hitAt, input, id_eq]
    exact ⟨X.anchors.admissible a, trivial⟩
  · refine Eventually.of_forall (fun a => ?_)
    simp only [Segment.hitAt, index, input, id_eq]
    change (Layout.identity X).assemble a ((Layout.identity X).anchor a) = X.anchors.point a
    exact center a
  · simp only [Segment.hitScale, X.indexAt_self, Function.comp_id, Segment.hitAt, input, id_eq]
    exact ((Layout.boundsAt_self _ ρ order Powers.constant none).2 (Layout.identity_bounds X ρ order)).forward

/-- All prefix properties hold on the unchanged independent
coordinates, with no pending trial equation.
Source: `05-elimination.tex:653–673,676–689`. -/
theorem identity_prefix (ρ : ℕ → ℝ) (order : ℕ) :
    PrefixInvariant (Segment.identity X) (PrefixData.empty X) ρ order := by
  refine ⟨Segment.identity_agrees X, Segment.identity_noRestriction X, ?_, ?_, ?_⟩
  · simp [Segment.generatorRoom, PrefixData.empty]
  · intro j hj
    have eq : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    refine ⟨Segment.identity_completed X ρ order, ?_⟩
    rw [Segment.identity_stage]
    exact ⟨Or.inl rfl, rfl, by simp [PrefixData.empty]⟩
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim

theorem identity_controlled (ρ : ℕ → ℝ) (order : ℕ) :
    (Layout.identity X).Controlled (PrefixData.empty X) ρ order none :=
  ⟨Segment.identity_hits X, identity_prefix X ρ order, List.ofFn_zero, List.ofFn_zero,
    Layout.identity_bounds X _ order⟩

/-- The selected coefficient is already a unit, so dividing by
its leading monomial requires no coordinate replacement.
Source: `05-elimination.tex:687–708`. -/
theorem visible_of_unit (i : Fin (X.d + 1)) (h : X.UnitAt i) : VisibleOutput X i := by
  apply X.reached
  apply X.reached
  refine ⟨Segment.identity X, 0, Layout.identity X, Layout.regular_identity X, h, ?_⟩
  exact fun order => ⟨PrefixData.empty X, identity_controlled X _ order⟩

#print axioms identity_prefix
#print axioms visible_of_unit

end Hilbert16.CleanRoom
