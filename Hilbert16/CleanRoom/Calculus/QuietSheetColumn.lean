import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLabelGrowth
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.Retest.PrefixSupport
/-! # The sheet read with the old column bounds

The main member, its backgrounds, the equations and the owning
symbols have improved jets at the same old marked input. The graph
representative, its regularity and the defect bounds are retained.
Source: `03-separation.tex:149–205`;
`04-calculus.tex:101–127,223–241,905–977,1077–1086`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}
  {W : PacketRequest m n k b} {T : PacketTest F n b W} {mark : Bool → Fin m → G.Lift}
  {sign : Bool} {j : Fin m} {z : ℂ} {t : Finset (OldItem m q)} {N : ℕ}
  {c C K size mass : ℝ}

/-- A larger common price keeps the same marked sheet read. -/
theorem QuietReadAt.mono {K' : ℝ} (read : QuietReadAt A clean T mark t N c K sign j z)
    (below : z ∈ (T.geometry.room sign j).belowSide) (large : K ≤ K') :
    QuietReadAt A clean T mark t N c K' sign j z := by
  obtain ⟨mass, nonneg, read⟩ := read
  have scale := (T.geometry.scale_re_positive le_rfl below.1).le
  exact ⟨mass, nonneg, read.mono subset_rfl le_rfl large
    (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_right large scale) large)) le_rfl⟩

/-- Assemble the column read of the marked sheet from the improved
bounds of its packet occurrences. -/
theorem quietSheet_of_column_sources
    (s : VectorRepresentativeAt (G.atDepth sign j.castSucc) (mark sign j) (T.input z))
    (prior : SheetReadAt (contextSymbols S) A clean t N c C size mass s)
    (le : C ≤ K) (mass0 : 0 ≤ mass)
    (pay : ∀ a ν, OldItem.raw a ν ∈ t → Source.At j.val a →
      ν ∈ readLabels (contextSymbols S) A clean sign a j.val →
      let f := (packetAtlas (contextSymbols S) A a).raw sign ⟨j.castSucc, prefixOf j.castSucc ν⟩
      let x := (G.atDepth sign j.castSucc).graphInput s.representative (T.input z)
      LiftedBound f (G.erase (mark sign j)) x N size mass →
        LiftedBound f (G.erase (mark sign j)) x N
          (Real.exp (K * ((T.geometry.determination sign j).scale j z).re + K)) mass) :
    QuietReadAt A clean T mark t N c K sign j z := by
  refine ⟨mass, mass0, s, prior.solves, prior.regular,
    fun l sl word hw => (prior.jets l sl word hw).trans le, fun a ν ha at' label => ?_⟩
  have old := (source_bound (symbols := contextSymbols S) (A₀ := A)).mp (prior.raws a ν ha at' label)
  exact (source_bound (symbols := contextSymbols S) (A₀ := A)).mpr (pay a ν ha at' label old)

#print axioms quietSheet_of_column_sources
#print axioms QuietReadAt.mono

end Hilbert16.CleanRoom.Series
