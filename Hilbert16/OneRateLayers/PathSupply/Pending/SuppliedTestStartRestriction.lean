import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Context
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

/- Keep the lift equality through h.path and the epsilon bound through
h.epsilon. Transport the old chart context along h.path and h.ordinary.
After those equalities, h.determination becomes an ordinary equality by
eq_of_heq; rewrite the old determination identity. The context's region,
analyticity and smallest-free witness are retained, with no new estimates.
Source: 03-separation.tex:106–112; 04-calculus.tex:46–77. -/

/-- Equal paths and equal ordinary values keep a chart path, and band
determinations equal by `HEq` become the same determination. -/
private theorem supplied_context_transport
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {P Q : FreePath F} {f g : ℂ → ComplexSpace n}
    {G : AngularGeometry P} {H : AngularGeometry Q}
    (hP : Q = P) (hf : g = f)
    (hD : HEq H.determination G.determination)
    (Cx : ChartPathContext E P f)
    (hCx : ∀ sign j, G.determination sign j =
      chartDetermination E P f Cx.region Cx.region_open Cx.analytic) :
    ∃ Cx' : ChartPathContext E Q g, ∀ sign j,
      H.determination sign j =
        chartDetermination E Q g Cx'.region Cx'.region_open Cx'.analytic := by
  subst hP
  subst hf
  have hDeq : H.determination = G.determination := eq_of_heq hD
  refine ⟨Cx, fun sign j => ?_⟩
  rw [hDeq]
  exact hCx sign j

/-- A selected chart test stays selected when only angular starts and its
working anchor change, with the same lifts and determinations. -/
theorem SuppliedTest.of_startRestriction
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {R : PacketRequest m n k b} {T U : PacketTest F n b R} {s anchor : ℝ}
    {lift : Bool → Fin m → FlagLift F}
    (h : PacketTestStartRestriction T U s anchor)
    (hT : SuppliedTest E T lift) : SuppliedTest E U lift := by
  obtain ⟨hlift, heps, Cx, hCx⟩ := hT
  refine ⟨?_, ?_, supplied_context_transport h.path
      (congrArg (fun O : OrdinaryTest n b R.jetOrder => O.value) h.ordinary)
      h.determination Cx hCx⟩
  · rw [hlift, h.path]
  · intro j
    rw [h.epsilon]
    exact heps j

end Hilbert16.OneRateLayers.PathSupply
