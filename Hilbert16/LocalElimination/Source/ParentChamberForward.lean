import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.FarChamber
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ChartUniformScales
/-! # Forward free room for parent chambers

A chart whose free room is reached far along the paths keeps finitely many strict affine margins on one closed
ordinary ball far along the paths (`FarPathFree.of_chamber`), so a chamber containing every free input of the chart
which satisfies them over the ball is a forward free set (`ForwardFreeSet.of_chamber`), and with the positive orthant in
the free room of the chart, a core containing the chamber has the forward free room (`forwardFreeRoom_of_chamber`).
Source: 02-flags.tex:197–259,288–336; 03-separation.tex:78–112; 04-calculus.tex:46–72. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets Set Filter

/-- A chart whose free room is a forward free set retains finitely many strict affine margins on one closed ordinary
ball: the chamber they cut out is a forward free set, with the refinement of the free room of the chart.
Source: 02-flags.tex:197–259,288–336; 03-separation.tex:78–112. -/
theorem ForwardFreeSet.of_chamber {I : Type} [Fintype I]
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {V : Set (Space k)}
    (C : RealFlagCoordinates F n b) {r : ℝ} (radius : 0 < r)
    (ordinary : Metric.closedBall b r ⊆ C.ordinaryDomain)
    (prior : ForwardFreeSet F b C.freeDomain)
    (f : I → Space (n + k) → ℝ) (lower : I → ℝ) (affine : ∀ i, FlagAffine C (f i))
    (seed : ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (realFlagFixedFreePoint C q t))
    (room : ∀ v ∈ C.freeDomain, (∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (Fin.append t v)) → v ∈ V) :
    ForwardFreeSet F b V :=
  FarPathFree.of_chamber C radius ordinary prior f lower affine seed room

/-- A chamber containing every free input that satisfies its finite strict inequalities over one closed ordinary ball
supplies the parent forward room. The same ball works for every family.
Source: 02-flags.tex:197–259,288–336; 03-separation.tex:78–112. -/
theorem forwardFreeRoom_of_chamber {Tag I : Type} [Fintype I]
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
    (C : RealFlagCoordinates F n b) {r : ℝ} (radius : 0 < r)
    (ordinary : Metric.closedBall b r ⊆ C.ordinaryDomain)
    (full : ∀ v : Space k, (∀ j, 0 < v j) → v ∈ C.freeDomain)
    (f : I → Space (n + k) → ℝ) (lower : I → ℝ) (affine : ∀ i, FlagAffine C (f i))
    (seed : ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (realFlagFixedFreePoint C q t))
    (room : ∀ v ∈ C.freeDomain, (∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (Fin.append t v)) → v ∈ K.freeDomain) :
    RootForwardFreeRoom K :=
  farPathFree_of_chamber C radius ordinary full f lower affine seed room

#print axioms ForwardFreeSet.of_chamber
#print axioms forwardFreeRoom_of_chamber

end Hilbert16.LocalElimination
