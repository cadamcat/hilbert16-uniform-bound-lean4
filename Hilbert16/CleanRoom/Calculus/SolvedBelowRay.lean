import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedFirstBand
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The solved first band below the real ray

Below the real ray of one sign, a point of the first band where the solved determinations of both signs are defined
is a point above the real ray of the other sign. When the marks of the first band do not depend on the sign, the two
solved backgrounds agree near it, so the vertical gap jets of the first sign are those of the second.
Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:93–122,233–241,675–687,905–922`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The vertical gap jets of the solved first band of two signs at a point where both are defined and the marks
agree. -/
theorem firstBand_gap_flip {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (D₀ : BandDetermination T.path)
    {sign sign' : Bool}
    (sameMark : G.old T.path.freeLog sign S.context.firstBand = G.old T.path.freeLog sign' S.context.firstBand)
    {z : ℂ} (hz : z ∈ (solvedDetermination G T sign S.context.firstBand).domain)
    (hz' : z ∈ (solvedDetermination G T sign' S.context.firstBand).domain) (l : Fin m) (r : ℕ) :
    iteratedDeriv r (backgroundGap (solvedDetermination G T sign S.context.firstBand) D₀ z.re l) z.im =
      iteratedDeriv r (backgroundGap (solvedDetermination G T sign' S.context.firstBand) D₀ z.re l) z.im := by
  have agree := G.solvedFirstBand_eventually T l sameMark hz hz'
  have line : Tendsto (fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ)) (𝓝 z.im) (𝓝 z) := by
    have h : Continuous fun w : ℝ => (z.re : ℂ) + Complex.I * (w : ℂ) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    have e := h.tendsto z.im
    rwa [vertical_line_eq] at e
  have vertical : backgroundGap (solvedDetermination G T sign S.context.firstBand) D₀ z.re l =ᶠ[𝓝 z.im]
      backgroundGap (solvedDetermination G T sign' S.context.firstBand) D₀ z.re l := by
    filter_upwards [line.eventually agree] with w hw
    simp only [backgroundGap]
    rw [hw]
  exact vertical.iteratedDeriv_eq r

/-- Below the real ray of one sign, the gap jets of the solved first band are bounded as above the ray of the other
sign. -/
theorem firstBand_gap_below {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (D₀ : BandDetermination T.path)
    {sign : Bool} {Cg : ℝ} {N : ℕ} {s₂ : ℝ}
    (up : ∀ z, s₂ < z.re → z ∈ usablePacketBand T (!sign) S.context.firstBand → 0 < signedHeight (!sign) z →
      z ∈ (solvedDetermination G T (!sign) S.context.firstBand).domain ∧
      (∀ s₁ s₃ : Bool, G.old T.path.freeLog s₁ S.context.firstBand = G.old T.path.freeLog s₃ S.context.firstBand) ∧
      ∀ l, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (solvedDetermination G T (!sign) S.context.firstBand) D₀ z.re l)
        z.im‖ ≤ Cg * |z.im| ^ N)
    {z : ℂ} (late : s₂ < z.re) (below : signedHeight sign z < 0) (room : z ∈ G.firstBandRoom T)
    (short : -signedHeight sign z ≤ (T.geometry.room (!sign) S.context.firstBand).side z.re) :
    ∀ l, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (solvedDetermination G T sign S.context.firstBand) D₀ z.re l)
      z.im‖ ≤ Cg * |z.im| ^ N := by
  have flipHeight : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have mem := mem_iInter.mp room
  have usable : z ∈ usablePacketBand T (!sign) S.context.firstBand :=
    ⟨(mem (!sign)).2.1, by rw [flipHeight]; exact short⟩
  have upward : 0 < signedHeight (!sign) z := by rw [flipHeight]; linarith
  obtain ⟨hz', marks, bound⟩ := up z late usable upward
  intro l r hr
  rw [G.firstBand_gap_flip T D₀ (marks sign (!sign)) (mem sign).1 hz' l r]
  exact bound l r hr

end SheetGraph

end Hilbert16.CleanRoom
