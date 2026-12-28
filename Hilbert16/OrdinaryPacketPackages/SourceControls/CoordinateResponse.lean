import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Coordinate.SourceDemand
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateBaseDemandCapture
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePlannedResponses
import Hilbert16.OrdinaryPacketPackages.SourceControls.Coordinate
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
/-!
# Numerical laws of the selected coordinate response

One response is selected with its parent metadata. The original finite
source demand, full source control carrier and both actual collar starts
are retained before constructing the coordinate packet data.
Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:46–77,101–158,407–452.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected response of the coordinate plan. -/
def coordinateResponseOf (P : RealPacketField Tag F n b) (j : Fin n) :
    ∀ (R : PacketRequest m n k b) (ι : Type)
      (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
      (hA : A.Covers (coordinatePlan P j R).comparisons)
      (hr : coordinateFamilyRooms P j R ι A)
      (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i)),
      FlagPacketResponse A E :=
  (coordinate_plannedResponses_numerical P j).choose

/-- The selected response retains its parent's numerical and geometric metadata. -/
theorem coordinateResponseOf_metadata (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons) (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i)) :
    CoordinateResponseMetadata P j R ι A hA hr E
      (coordinateResponseOf P j R ι A hA hr E) :=
  (coordinate_plannedResponses_numerical P j).choose_spec.2.2.2 R ι A hA hr E

/-- The selected coordinate response retains the supplied parent common source floor. -/
theorem coordinateResponseOf_sourcePrecision (P : RealPacketField Tag F n b) (j : Fin n)
    (S : FamilyControlSystem P.data.plan)
    (floor : CapFreeDemand m n k b → S.Carrier → ℝ)
    (hparent : ∀
      (R₀ : PacketRequest m n k b) (ι₀ : Type)
      (A₀ : ControlledPacketTests F b (P.data.plan R₀).working ι₀)
      (h₀ : A₀.Covers (P.data.plan R₀).comparisons)
      (hr₀ : P.data.familyRooms R₀ ι₀ A₀)
      (E₀ : ∀ i, PacketFlagEvaluation P.core (A₀.test i)) (Q₀ : S.Carrier),
      S.Bounds R₀ ι₀ A₀ Q₀ →
        floor R₀.capFree Q₀ ≤ (P.data.planned_response R₀ ι₀ A₀ h₀ hr₀ E₀).bounds.sourcePrecision)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons)
    (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i))
    (Q : S.Carrier) (hQ : (coordinateControlSystem P j S).Bounds R ι A Q) :
    floor (coordinateBaseDemandKey P j R.capFree) Q ≤
      (coordinateResponseOf P j R ι A hA hr E).bounds.sourcePrecision := by
  -- The parent floor at the prepared request, on the retyped family and the
  -- same carrier `Q`, is the base response's source precision.
  have hparent' :=
    hparent (coordinatePrepare (coordinatePreplan P j R).working) ι (retypeFamily A) hA hr
      (coordinateBaseFlags P j R ι A E) Q hQ
  rw [coordinateBaseDemandKey_eq, (coordinateResponseOf_metadata P j R ι A hA hr E).1]
  exact hparent'

/-- The selected coordinate response retains the supplied parent join precision floor. -/
theorem coordinateResponseOf_joinPrecision (P : RealPacketField Tag F n b) (j : Fin n)
    (S : FamilyControlSystem P.data.plan)
    (floor : CapFreeDemand m n k b → S.Carrier → ℝ)
    (hparent : ∀
      (R₀ : PacketRequest m n k b) (ι₀ : Type)
      (A₀ : ControlledPacketTests F b (P.data.plan R₀).working ι₀)
      (h₀ : A₀.Covers (P.data.plan R₀).comparisons)
      (hr₀ : P.data.familyRooms R₀ ι₀ A₀)
      (E₀ : ∀ i, PacketFlagEvaluation P.core (A₀.test i)) (Q₀ : S.Carrier),
      S.Bounds R₀ ι₀ A₀ Q₀ →
        floor R₀.capFree Q₀ ≤ (P.data.planned_response R₀ ι₀ A₀ h₀ hr₀ E₀).bounds.joinPrecision)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons)
    (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i))
    (Q : S.Carrier) (hQ : (coordinateControlSystem P j S).Bounds R ι A Q) :
    floor (coordinateBaseDemandKey P j R.capFree) Q ≤
      (coordinateResponseOf P j R ι A hA hr E).bounds.joinPrecision := by
  rw [coordinateBaseDemandKey_eq P j R]
  exact (hparent (coordinatePrepare (coordinatePreplan P j R).working) ι (retypeFamily A) hA hr
    (coordinateBaseFlags P j R ι A E) Q hQ).trans
      (le_of_eq (coordinateResponseOf_metadata P j R ι A hA hr E).2.1.symm)

/-- The selected coordinate response retains the supplied parent contour loss estimate. -/
theorem coordinateResponseOf_joinLoss (P : RealPacketField Tag F n b) (j : Fin n)
    (S : FamilyControlSystem P.data.plan)
    (loss : CapFreeDemand m n k b → S.Carrier → ℝ)
    (hparent : ∀
      (R₀ : PacketRequest m n k b) (ι₀ : Type)
      (A₀ : ControlledPacketTests F b (P.data.plan R₀).working ι₀)
      (h₀ : A₀.Covers (P.data.plan R₀).comparisons)
      (hr₀ : P.data.familyRooms R₀ ι₀ A₀)
      (E₀ : ∀ i, PacketFlagEvaluation P.core (A₀.test i)) (Q₀ : S.Carrier),
      S.Bounds R₀ ι₀ A₀ Q₀ → ∀ i,
        (P.data.planned_response R₀ ι₀ A₀ h₀ hr₀ E₀).bounds.joinWeight *
            ((P.data.planned_response R₀ ι₀ A₀ h₀ hr₀ E₀).family.test i).geometry.constant ≤
          loss R₀.capFree Q₀ * (P.data.planned_response R₀ ι₀ A₀ h₀ hr₀ E₀).bounds.joinReserve)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons)
    (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i))
    (Q : S.Carrier) (hQ : (coordinateControlSystem P j S).Bounds R ι A Q) :
    ∀ i, (coordinateResponseOf P j R ι A hA hr E).bounds.joinWeight *
        ((coordinateResponseOf P j R ι A hA hr E).family.test i).geometry.constant ≤
      loss (coordinateBaseDemandKey P j R.capFree) Q *
        (coordinateResponseOf P j R ι A hA hr E).bounds.joinReserve := by
  intro i
  rcases coordinateResponseOf_metadata P j R ι A hA hr E with
    ⟨_, _, hweight, hreserve, hconst, _, _⟩
  have hparent_i :=
    hparent (coordinatePrepare ((coordinatePreplan P j R).working)) ι (retypeFamily A) hA hr
      (coordinateBaseFlags P j R ι A E) Q hQ i
  rw [hweight, hconst i, hreserve, coordinateBaseDemandKey_eq P j R]
  exact hparent_i

/-- The selected coordinate response retains the supplied parent seed collars after both starts. -/
theorem coordinateResponseOf_seedCollars (P : RealPacketField Tag F n b) (j : Fin n)
    (hparent : ∀
      (R₀ : PacketRequest m n k b) (ι₀ : Type)
      (A₀ : ControlledPacketTests F b (P.data.plan R₀).working ι₀)
      (h₀ : A₀.Covers (P.data.plan R₀).comparisons)
      (hr₀ : P.data.familyRooms R₀ ι₀ A₀)
      (E₀ : ∀ i, PacketFlagEvaluation P.core (A₀.test i)) (i₀ : ι₀) (sign : Bool) (band : Fin m) (u : ℝ),
      ((A₀.test i₀).geometry.room sign band).start < u →
      ((((P.data.planned_response R₀ ι₀ A₀ h₀ hr₀ E₀).family.test i₀).geometry.room sign band)).start < u →
      ((((P.data.planned_response R₀ ι₀ A₀ h₀ hr₀ E₀).family.test i₀).geometry.room sign band)).collarWidth u =
        ((A₀.test i₀).geometry.room sign band).collarWidth u)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (coordinatePlan P j R).working ι)
    (hA : A.Covers (coordinatePlan P j R).comparisons)
    (hr : coordinateFamilyRooms P j R ι A)
    (E : ∀ i, PacketFlagEvaluation (coordinateCore P j) (A.test i))
    (i : ι) (sign : Bool) (band : Fin m) (u : ℝ)
    (hstart : ((A.test i).geometry.room sign band).start < u)
    (hresponse : ((((coordinateResponseOf P j R ι A hA hr E).family.test i).geometry.room sign band)).start < u) :
    ((((coordinateResponseOf P j R ι A hA hr E).family.test i).geometry.room sign band)).collarWidth u =
      ((A.test i).geometry.room sign band).collarWidth u := by
  have hstartEq :=
    (coordinateResponseOf_metadata P j R ι A hA hr E).2.2.2.2.2.1 i sign band
  have hwidthEq :=
    (coordinateResponseOf_metadata P j R ι A hA hr E).2.2.2.2.2.2 i sign band u
  have hresponseParent :
      ((((coordinateBaseResponse P j R ι A hA hr E).family.test i).geometry.room sign band)).start <
        u := by
    rw [← hstartEq]
    exact hresponse
  rw [hwidthEq]
  exact hparent (coordinatePrepare (coordinatePreplan P j R).working) ι (retypeFamily A) hA hr
    (coordinateBaseFlags P j R ι A E) i sign band u hstart hresponseParent

end Hilbert16.OrdinaryPacketPackages
