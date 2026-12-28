import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestImplicitGrafts
import Hilbert16.CleanRoom.Tools.RetestPullbackSquare
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The ordinary terminal level of an actual implicit tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {start : Fin (m+1)}

/-- At the terminal level only the ordinary exponent remains. -/
theorem LaterTailAtlas.terminal_series (V : LaterTailAtlas Tag F n b start)
    (terminal : start.val = m) (sign : Bool) :
    (V.tree.array sign).toHahnSeries = HahnSeries.single 0 ((V.tree.array sign).coeff 0) := by
  apply HahnSeries.ext
  funext ν
  rw [HahnSeries.coeff_single]
  by_cases zero : ν = 0
  · subst ν
    rw [if_pos rfl]
    rfl
  · rw [if_neg zero]
    change (V.tree.array sign).coeff ν = 0
    by_contra hn
    exact zero (V.terminal_support terminal sign ν hn)

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R B} {tails : AmbientCoefficientTails S} {basis : OldImplicitTailBasis S}
  {L : OldImplicitTailLibrary S tails basis}

/-- The selected graph's terminal array is the ordinary pullback of the
actual original tail's zero germ. -/
theorem ImplicitTailAtlases.terminal_series (A : ImplicitTailAtlases L G) (i : L.Index)
    (last : L.start i = Fin.last m) (sign : Bool) :
    ((A.atlas i).tree.array sign).toHahnSeries = HahnSeries.single 0
      (G.ordinary.pullback (((L.atlas i).tree.array sign).coeff 0)) := by
  rw [(A.atlas i).terminal_series (congrArg Fin.val last) sign,A.terminal_coefficient i last sign]

variable {Tag' : Type} {M N K : ℕ} {F' : FlagSignature M K} {c : Space N}
  {P' : OrdinaryImplicitProblem Tag' F' N q c u}
  {S' : RealSquarePacketSystem P'} {R' : PacketRealImplicitRoom S'} {B' : RealOrdinaryBranch R'.problem}
  {G' : LiftedImplicitGraph S' R' B'} {tails' : AmbientCoefficientTails S'} {basis' : OldImplicitTailBasis S'}
  {L' : OldImplicitTailLibrary S' tails' basis'}

/-- If the original terminal tails agree after retaining the ordinary
inputs, the two selected implicit terminal germs agree after substitution
on their commuting ordinary limiting graphs. -/
theorem ImplicitTailAtlases.terminal_coefficient_compare
    (A : ImplicitTailAtlases L G) (A' : ImplicitTailAtlases L' G')
    (i : L.Index) (i' : L'.Index) (last : L.start i = Fin.last m) (last' : L'.start i' = Fin.last M)
    (π : Space (N+q) →L[ℝ] Space (n+q)) (πbase : π (Fin.append c u) = Fin.append b u)
    (σ : Space N →L[ℝ] Space n) (σbase : σ c = b)
    (commute : π ∘ G'.ordinary.realInput =ᶠ[𝓝 c] G.ordinary.realInput ∘ σ)
    (sign : Bool)
    (old : ((L'.atlas i').tree.array sign).coeff 0 = ComplexOrdinaryGerm.pullback π
      (π.analyticAt (Fin.append c u)) πbase (((L.atlas i).tree.array sign).coeff 0)) :
    ((A'.atlas i').tree.array sign).coeff 0 =
      ComplexOrdinaryGerm.pullback σ (σ.analyticAt c) σbase (((A.atlas i).tree.array sign).coeff 0) := by
  rw [A.terminal_coefficient i last sign,A'.terminal_coefficient i' last' sign,old]
  exact ComplexOrdinaryGerm.pullback_square π G'.ordinary.realInput G.ordinary.realInput σ
    (π.analyticAt _) G'.ordinary.real_analytic G.ordinary.real_analytic (σ.analyticAt _)
    πbase G'.ordinary.real_base G.ordinary.real_base σbase commute _

#print axioms LaterTailAtlas.terminal_series
#print axioms ImplicitTailAtlases.terminal_series
#print axioms ImplicitTailAtlases.terminal_coefficient_compare

end Hilbert16.Blueprint
