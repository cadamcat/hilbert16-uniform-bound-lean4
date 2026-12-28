import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentMonomialLive
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient retained prefix comparisons -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- Semantic background support agrees for the actual retained
prefixes, including syntactic children whose terminal coefficient is
zero. -/
theorem independentBackgroundPrefixLive_prefix {TU TW : Type}
    {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
    {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)} (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    {d e : ℕ} (hd : d ≤ E.m) (he : e ≤ D.m)
    (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < e) (α : Space d) :
    BackgroundPrefixLive C' sign e he (p.node l) (p.retainedPrefix he α) ↔
      BackgroundPrefixLive C sign d hd l α := by
  simpa only [retainedPrefix,prefixOf_extend] using
    p.independentBackgroundPrefixLive_retained π base injective l sign retained (prefixExtend α) d e hd he aligned

/-- A nonzero value in an inserted coordinate of a background prefix
forces every terminal coefficient of that prefix to vanish. -/
theorem independentBackgroundPrefixLive_inserted_zero {TU TW : Type}
    {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
    {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)} (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    {d : ℕ} (hd : d ≤ D.m) (α : Space d) (j : Fin d)
    (fresh : (⟨j.val,lt_of_lt_of_le j.isLt hd⟩ : Fin D.m) ∉ range p.node)
    (live : BackgroundPrefixLive C' sign d hd (p.node l) α) : α j = 0 := by
  obtain ⟨ν,eq,nonzero⟩ := live
  have kept : exponentOfCoordinates D.m ν ∈ range (raiseExponent p.node) := by
    by_contra absent
    have read := congrArg (fun z => z.coeff (exponentOfCoordinates D.m ν)) retained
    rw [p.independentReindex_new π base _ absent] at read
    exact nonzero read
  obtain ⟨μ,hm⟩ := kept
  have coords := congrArg (exponentCoordinates D.m) hm
  rw [raiseExponent,exponentCoordinates_ofCoordinates,exponentCoordinates_ofCoordinates] at coords
  rw [← eq]
  change ν ⟨j.val,lt_of_lt_of_le j.isLt hd⟩ = 0
  rw [← coords,extendScaleCoefficient_new _ _ _ fresh]

#print axioms retainedPrefix_snoc
#print axioms independentBackgroundPrefixLive_prefix
#print axioms independentBackgroundPrefixLive_inserted_zero

end Hilbert16.CleanRoom.Retention
