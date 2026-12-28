import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExistsFloor
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnitOrders
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Specializing the deferred construction at the numerical floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {i : Fin (X.d + 1)} {δ : NumericalWidth}

/-- Neither branch of the reference width introduces a divisor
in the unit. This holds for every preceding list of stored slots.
Source: `05-elimination.tex:593–605,636–649,836–845`. -/
theorem FloorPlan.reference_unit_at {I : Endpoint source} (R : FloorPlan I) (d : ℕ)
    (ps : List Instruction) (scale : ℕ → Space R.extension.scaleCount) (w : ℕ → ℝ) :
    (R.widthAt d).unit.moderateDivisors ps scale w := by
  apply PacketFormula.moderateDivisors_of_zero
  unfold FloorPlan.widthAt
  cases R.remainder with
  | none => exact PacketFormula.zero_const_orders ps 1
  | some p => exact PacketFormula.zero_log_orders ps p.1 p.2

/-- The same numerical unit is independent of the stored scalar tuple. -/
theorem FloorPlan.reference_unit {I : Endpoint source} (R : FloorPlan I)
    (ps : List Instruction) (scale : ℕ → Space R.extension.scaleCount) (w : ℕ → ℝ) :
    R.width.unit.moderateDivisors ps scale w :=
  R.reference_unit_at I.d ps scale w

#print axioms FloorPlan.reference_unit

/-- Apply the uniform assertion to the matched realization of
the numerical floor. All completed choices remain fixed throughout
the family. In particular there is an actual chart on which the
logarithms of the width and the given floor are comparable along
the selected clock.
Source: `05-elimination.tex:593–605,636–673,870–909`. -/
theorem CoarseOutput.at_floor (h : CoarseOutput X i δ) :
    Reached source fun I => Reached source fun V =>
      ∃ (B : Segment X I V) (r : ℕ) (refs : Fin r ↪ Fin (I.n + I.k))
        (plan : List (PendingStep I.m I.k)) (centers : List (ActiveCenter source)),
      B.committed i plan centers ∧ References B refs ∧
      Reached source fun J =>
        ∃ (p : Retention I J) (s : ℕ → ℕ) (w : StageWidth J),
          p.Starts s ∧ w.Regular J ∧
          (∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ a in atTop,
            let M := |Real.log (δ.value (B.clock (s a)))|
            let N := |Real.log (w.current J (J.anchors.point a))|
            c * M ≤ N ∧ N ≤ K * M) ∧
          ∀ M order : ℕ, ∃ (D : PrefixData J) (family : CenterRequests centers), ∀ accuracy : ℕ,
            Reached source fun E => ∃ (C : Segment X J E) (e : ℕ) (L : Layout C e r),
              CoarseMember i B plan family refs p s w M (max order 2) accuracy D C L := by
  apply Reached.elim h
  intro I hI
  apply I.reached
  apply Reached.elim hI
  intro V hV
  apply V.reached
  obtain ⟨B,r,refs,plan,centers,active,record,_,_,⟨R,ok,matched⟩,family⟩ := hV
  obtain ⟨_,d,_,_,H,p,t,strict,_,_,_,_,_,_,start,reg,width,all⟩ := family R ok matched
  refine ⟨B,r,refs,plan,centers,active,record,?_⟩
  apply H.endpoint.reached
  obtain ⟨c,K,hc,hK,tail⟩ := ok.2
  refine ⟨p,R.extension.subsequence ∘ t,R.widthAt d,start.starts,reg,⟨c,K,hc,hK,?_⟩,
    all (R.widthAt d) rfl reg (R.reference_unit_at d _ _ _)⟩
  filter_upwards [strict.tendsto_atTop.eventually tail, width] with a ha width
  dsimp only [Function.comp_apply]
  erw [width]
  exact ha

#print axioms CoarseOutput.at_floor

end Hilbert16.CleanRoom
