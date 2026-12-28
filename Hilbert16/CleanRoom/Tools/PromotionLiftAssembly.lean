import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseSelection
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! Specialty of the coarse center family for one promoted residual,
and conditioning of the selected lifted member.
Source: `05-elimination.tex:836–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}

namespace FloorPlan

/-- The selected saturation adds exactly the one degree consumed by
this promotion. -/
def OneResidual {source : RootCertificate P A} {I : Endpoint source} (R : FloorPlan I) : Prop :=
  R.extension.ordinaryCount + R.extension.freeCount = I.n + I.k + 1

end FloorPlan

/-- The universal part of the center assertion is used at the
one-residual extension chosen on its completed reference records. -/
theorem CoarseOutput.at_promotion_floor {Z : Endpoint origin.prepared} {j : Fin (Z.d + 1)}
    {θ : NumericalWidth} (h : CoarseOutput Z j θ)
    (select : ∀ (I V : Endpoint origin.prepared) (B : Segment Z I V) (r : ℕ)
      (refs : Fin r ↪ Fin (I.n + I.k)) (plan : List (PendingStep I.m I.k))
      (centers : List (ActiveCenter origin.prepared)),
      B.committed j plan centers → References B refs →
      ∃ R : FloorPlan I, R.Realizes B θ ∧ R.Permitted B centers ∧ R.OneResidual) :
    Reached origin.prepared fun I => Reached origin.prepared fun V =>
      ∃ (B : Segment Z I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n + I.k))
        (plan : List (PendingStep I.m I.k)) (centers : List (ActiveCenter origin.prepared))
        (R : FloorPlan I), B.committed j plan centers ∧ References B refs ∧
        R.Realizes B θ ∧ R.Permitted B centers ∧ R.OneResidual ∧
        R.OnChart fun J p s w => ∀ M order : ℕ,
          ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
            Reached origin.prepared fun E => ∃ (C : Segment Z J E) (e : ℕ) (L : Layout C e r),
              CoarseMember j B plan family refs p s w M (max order 2) accuracy D C L := by
  apply Reached.elim h
  intro I hI
  apply I.reached
  apply Reached.elim hI
  intro V hV
  apply V.reached
  obtain ⟨B,r,refs,plan,centers,active,record,_,_,_,family⟩ := hV
  obtain ⟨R,realizes,matched,one⟩ := select I V B r refs plan centers active record
  exact ⟨B,r,refs,plan,centers,R,active,record,realizes,matched,one,family R realizes matched⟩

namespace LiftRequest

/-- A promotion lift of a one-exogenous-input family consumes its
single new degree. The conditioning and correction times come from
the threshold of the lift itself. -/
theorem corrected_single_promotion (lift : Packages.EliminationLift origin)
    {X I Y J : Endpoint origin.prepared} {r : ℕ}
    (D : ℕ → Endpoint origin.prepared) (C : ∀ a, Segment Y J (D a))
    (L : ∀ a, Layout (C a) 1 r) (R : ∀ a, LiftRequest X I (L a))
    (order : ℕ) (powers : Powers)
    (mode : ∀ a, (R a).mode = (R 0).mode)
    (width : ∀ a, (R a).width = (R 0).width)
    (promotion : ∀ a, (R a).mode.promoted = 1)
    (moderate : ∀ a, (R a).Moderate powers order)
    (schur : ∀ a, (R a).SchurAt powers (max order 2 + 1) a)
    (calibrated : ∀ a, (R a).Calibrated ∧ (R a).CalibratedAt a)
    (accuracy : ℕ) :
    ∃ a : ℕ, accuracy ≤ a ∧ Reached origin.prepared fun E =>
      ∃ (V : Segment X I E) (M : Layout V 0 (r + 1)) (profile : PrefixData I),
        (R a).keeps M ∧ (R a).Corrected M (R a).ambientReferenceTransverse powers
          (profile.powers profile.shape.length) accuracy ∧
        moderateOutput V (R a).ambientReferenceTransverse ∧
        PrefixInvariant V profile (R a).ambientReferenceTransverse order ∧
        M.Bounds (V.hitScale (R a).ambientReferenceTransverse) order
          (profile.powers profile.shape.length) none := by
  obtain ⟨threshold, produce⟩ := lift order powers
  let a := threshold + accuracy
  obtain ⟨N,trial,out⟩ := produce D C L R mode width moderate a accuracy
  refine ⟨a, Nat.le_add_left _ _, ?_⟩
  apply Reached.elim out
  intro E hE
  apply E.reached
  obtain ⟨V,e',r',M,keeps,_,_,_,_,modest,_,condition⟩ := hE
  obtain ⟨time, counts⟩ := keeps
  have num := counts.1
  have records := counts.2.1
  rw [promotion a] at num records
  have ez : e' = 0 := by omega
  have rz : r' = r + 1 := records
  subst e'
  subst r'
  obtain ⟨profile,invariant,bounds,correct⟩ := condition (Or.inr ⟨Nat.le_add_right _ _,schur⟩)
  have cal := calibrated a
  exact ⟨V,M,profile,⟨time,counts⟩,(correct cal.1).2 accuracy le_rfl cal.2,
    modest cal.1,invariant,bounds⟩

end LiftRequest

#print axioms CoarseOutput.at_promotion_floor
#print axioms LiftRequest.corrected_single_promotion

end Hilbert16.CleanRoom
