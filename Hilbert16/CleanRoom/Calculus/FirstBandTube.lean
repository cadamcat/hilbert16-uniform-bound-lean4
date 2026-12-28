import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeDepth
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A tube of the first band about the real ray

When the solved first-band determinations of both signs and the first-band rooms of a test contain the real ray
beyond a start, they contain a tube about it. Its depth is continuous and positive everywhere, and equal beyond a
later start to a depth for which the tube lies in all of them.
Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:675–687,905–922`. -/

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

/-- The points of a band of a test whose input is covered by the solved logarithms at the mark of the path. -/
def logRoom {Q : PacketRequest m n k b} (T : PacketTest F n b Q) (sign : Bool) (j : Fin m) : Set ℂ :=
  T.input ⁻¹' ⋂ l, liftedTagDomain (solvedLogarithms G sign j l)
    (pathMark G.old S.context.firstBand T.path.freeLog sign j)

/-- The points of both signs of the first band where the solved determinations, the solved logarithms and the rooms
of a test are defined. -/
def firstBandRoom {Q : PacketRequest m n k b} (T : PacketTest F n b Q) : Set ℂ :=
  ⋂ sign : Bool, (solvedDetermination G T sign S.context.firstBand).domain ∩
    ((T.geometry.room sign S.context.firstBand).domain ∩ G.logRoom T sign S.context.firstBand)

theorem firstBandRoom_open {Q : PacketRequest m n k b} (T : PacketTest F n b Q) : IsOpen (G.firstBandRoom T) := by
  refine isOpen_iInter_of_finite fun sign => ?_
  have cont : ContinuousOn T.input ((solvedDetermination G T sign S.context.firstBand).domain ∩
      (T.geometry.room sign S.context.firstBand).domain) :=
    (testInput_contDiffOn T).continuousOn.mono fun z hz => by
      have h : z ∈ (T.ordinary.domain ∩ T.path.domain) ∩ T.input ⁻¹'
          (⋂ l, liftedTagDomain (solvedBackgrounds G sign S.context.firstBand l)
            (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand)) := hz.1
      exact h.1
  have eq : (solvedDetermination G T sign S.context.firstBand).domain ∩
      ((T.geometry.room sign S.context.firstBand).domain ∩ G.logRoom T sign S.context.firstBand) =
      ((solvedDetermination G T sign S.context.firstBand).domain ∩
        (T.geometry.room sign S.context.firstBand).domain) ∩
        T.input ⁻¹' ⋂ l, liftedTagDomain (solvedLogarithms G sign S.context.firstBand l)
          (pathMark G.old S.context.firstBand T.path.freeLog sign S.context.firstBand) := by
    ext z
    simp only [logRoom, mem_inter_iff, mem_preimage]
    tauto
  rw [eq]
  exact cont.isOpen_inter_preimage ((solvedDetermination G T sign S.context.firstBand).domain_open.inter
    (T.geometry.room sign S.context.firstBand).isOpen_domain)
    (isOpen_iInter_of_finite fun l => liftedTagDomain_open _ _)

/-- A tube about the real ray in the first band of both signs, with a depth which is continuous and positive
everywhere. -/
theorem exists_firstBandTube {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {s η : ℝ} (η0 : 0 < η)
    (ray : ∀ t : ℝ, s < t → (t : ℂ) ∈ G.firstBandRoom T) :
    ∃ δ : ℝ → ℝ, Continuous δ ∧ (∀ t, 0 < δ t) ∧
      ∀ t v : ℝ, s + η < t → |v| < δ t → (t : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom T := by
  obtain ⟨δ, cont, pos, tube⟩ := exists_tubeDepth (G.firstBandRoom_open T) ray
  refine ⟨fun t => δ (max t (s + η)), cont.comp (continuous_id.max continuous_const),
    fun t => pos _ (lt_of_lt_of_le (by linarith) (le_max_right _ _)), fun t v late small => ?_⟩
  have eq : max t (s + η) = t := max_eq_left late.le
  have small' : |v| < δ (max t (s + η)) := small
  rw [eq] at small'
  exact tube t v (by linarith) small'

end SheetGraph

end Hilbert16.CleanRoom
