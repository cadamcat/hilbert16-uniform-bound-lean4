import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.SetupNesting
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagEvaluation
import Hilbert16.CleanRoom.Calculus.TagInclusion
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeLogs
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The flag evaluation of the solved chart along a test of the solved determinations

A chart whose backgrounds and logarithms are those of the old chart pulled back along the band sheets of the graph
is evaluated at the marks of the path along a test whose geometry has the solved determinations on rooms inside a
region of the bands. At the far upward points of the usable bands the solved logarithms are covered and are the
logarithms of the solved determinations; at the points of the first band in the tube about the real ray they are so
by the flag identities and the agreement on the ray.
Source: `02-flags.tex:288–364`; `04-calculus.tex:90–127,141–158,223–241,905–939`. -/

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

/-- The flag evaluation of the solved chart along a test whose geometry carries the solved determinations of another
test with the same input on rooms inside a region of its bands, where every point is either a far upward point of a
usable band or a point of the first-band tube over the real ray.
Source: `04-calculus.tex:90–127,141–158,223–241,905–939`. -/
theorem exists_solvedEvaluation {Z : PacketCore G.graph.Lift F n b}
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {Q R : PacketRequest m n k b} (Pt : PacketTest F n b Q) (T : PacketTest F n b R)
    (input : ∀ z, T.input z = Pt.input z) {region : Bool → Fin m → Set ℂ} {s₂ : ℝ}
    (rooms : ∀ sign j, (T.geometry.room sign j).domain ⊆ (solvedDetermination G Pt sign j).domain ∩ region sign j)
    (background : ∀ sign j z l, (T.geometry.determination sign j).background z l =
      (solvedDetermination G Pt sign j).background z l)
    (logarithm : ∀ sign j z l, (T.geometry.determination sign j).logarithm l z =
      (solvedDetermination G Pt sign j).logarithm l z)
    (classify : ∀ sign j z, z ∈ region sign j →
      (s₂ < z.re ∧ z ∈ usablePacketBand Pt sign j ∧ 0 < signedHeight sign z) ∨
        (j = S.context.firstBand ∧ s₂ < z.re ∧
          ∀ v ∈ uIcc 0 z.im, (z.re : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Pt))
    (upLogs : ∀ sign j z, s₂ < z.re → z ∈ usablePacketBand Pt sign j → 0 < signedHeight sign z → ∀ l,
      Pt.input z ∈ liftedTagDomain (solvedLogarithms G sign j l)
          (pathMark G.old S.context.firstBand Pt.path.freeLog sign j) ∧
        liftedTagValue (solvedLogarithms G sign j l) (pathMark G.old S.context.firstBand Pt.path.freeLog sign j)
            (Pt.input z) = (solvedDetermination G Pt sign j).logarithm l z)
    (realLogs : ∀ sign (t : ℝ), s₂ < t → ∀ l,
      liftedTagValue (solvedLogarithms G sign S.context.firstBand l)
          (pathMark G.old S.context.firstBand Pt.path.freeLog sign S.context.firstBand) (Pt.input (t : ℂ)) =
        (solvedDetermination G Pt sign S.context.firstBand).logarithm l (t : ℂ))
    (root : G.old Pt.path.freeLog true S.context.firstBand = G.old Pt.path.freeLog false S.context.firstBand) :
    ∃ e : PacketFlagEvaluation Z T,
      e.lift = fun sign j => pathMark G.old S.context.firstBand Pt.path.freeLog sign j := by
  classical
  let τ : Bool → Fin m → G.graph.Lift := fun sign j => pathMark G.old S.context.firstBand Pt.path.freeLog sign j
  have fb : Z.firstBand = S.context.firstBand := Fin.ext (Z.firstBand_zero.trans S.context.firstBand_zero.symm)
  have rootτ : τ true Z.firstBand = τ false Z.firstBand := by
    show pathMark G.old S.context.firstBand Pt.path.freeLog true Z.firstBand =
      pathMark G.old S.context.firstBand Pt.path.freeLog false Z.firstBand
    rw [fb]
    unfold pathMark
    rw [root]
  -- the solved logarithms at the points of the rooms
  have logsAt (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) (l : Fin m) :
      Pt.input z ∈ liftedTagDomain (solvedLogarithms G sign j l) (τ sign j) ∧
        liftedTagValue (solvedLogarithms G sign j l) (τ sign j) (Pt.input z) =
          (solvedDetermination G Pt sign j).logarithm l z := by
    rcases classify sign j z (rooms sign j hz).2 with ⟨late, usable, upward⟩ | ⟨j0, late, segment⟩
    · exact upLogs sign j z late usable upward l
    · subst j0
      have line : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := vertical_line_eq z
      have inTube := segment z.im right_mem_uIcc
      rw [line] at inTube
      refine ⟨?_, ?_⟩
      · have h : Pt.input z ∈ ⋂ l, liftedTagDomain (solvedLogarithms G sign S.context.firstBand l)
            (pathMark G.old S.context.firstBand Pt.path.freeLog sign S.context.firstBand) :=
          (mem_iInter.mp inTube sign).2.2
        exact mem_iInter.mp h l
      · have h := G.tube_logs Pt sign segment (realLogs sign z.re late) l
        rw [line] at h
        exact h
  refine ⟨flagEvaluation_of_tags Z T τ rootτ (fun sign j l z hz => ?_) (fun sign j l z hz => ?_)
    (fun sign j l z hz => ?_) (fun sign j l z hz => ?_), rfl⟩
  · rw [input]
    have h : z ∈ (Pt.ordinary.domain ∩ Pt.path.domain) ∩ Pt.input ⁻¹'
        (⋂ l, liftedTagDomain (solvedBackgrounds G sign j l) (τ sign j)) := (rooms sign j hz).1
    exact (liftedTag_of_inclusion (bgCover sign j l) (mem_iInter.mp h.2 l)).1
  · rw [input]
    exact (liftedTag_of_inclusion (logCover sign j l) (logsAt sign j z hz l).1).1
  · rw [input, background]
    have h : z ∈ (Pt.ordinary.domain ∩ Pt.path.domain) ∩ Pt.input ⁻¹'
        (⋂ l, liftedTagDomain (solvedBackgrounds G sign j l) (τ sign j)) := (rooms sign j hz).1
    rw [← (liftedTag_of_inclusion (bgCover sign j l) (mem_iInter.mp h.2 l)).2]
    rfl
  · rw [input, logarithm, ← (liftedTag_of_inclusion (logCover sign j l) (logsAt sign j z hz l).1).2]
    exact (logsAt sign j z hz l).2

end SheetGraph

end Hilbert16.CleanRoom
