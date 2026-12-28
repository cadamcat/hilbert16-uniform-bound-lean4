import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestGraftedSeries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentTailArithmetic
import Hilbert16.CleanRoom.Tools.RetestSymbolBackground
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient symbol background  coefficient comparisons -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OwningSymbols Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {q : ℕ} {u : Space q} {TU TW : Type}
  {C : PacketCore TU E.F (E.n+q) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+q) (Fin.append D.b u)}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  (L : PacketData C) (L' : PacketData C') (i : Fin E.m)
  (hi : i.val+1 < E.m) (hi' : (p.node i).val+1 < D.m)

/-- Extracting a current-background coefficient at a retained owning
band commutes with the full retained array map. -/
theorem independentBackgroundCoef_retained (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (a : ℝ) (sign : Bool) :
    ((backgroundCoef C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign).toHahnSeries =
      p.independentReindexSeries π base (((backgroundCoef C L i hi l a).tail.atlas.tree.array sign).toHahnSeries) := by
  classical
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.independentReindex_retained π base]
    change ((backgroundCoef C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign).coeff (raiseExponent p.node μ) =
      ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (((backgroundCoef C L i hi l a).tail.atlas.tree.array sign).coeff μ)
    rw [backgroundCoef_coeff,backgroundCoef_coeff]
    have ex : exponentCoordinates D.m (raiseExponent p.node μ) (p.node i) = exponentCoordinates E.m μ i := by
      simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
    have iff : ((∀ q : Fin D.m, q.val < (p.node i).val → exponentCoordinates D.m (raiseExponent p.node μ) q = 0) ∧
          exponentCoordinates D.m (raiseExponent p.node μ) (p.node i) = a) ↔
        ((∀ q : Fin E.m, q.val < i.val → exponentCoordinates E.m μ q = 0) ∧ exponentCoordinates E.m μ i = a) := by
      exact and_congr (p.exponent_prefix_zero i μ) (by rw [ex])
    by_cases h : (∀ q : Fin E.m, q.val < i.val → exponentCoordinates E.m μ q = 0) ∧ exponentCoordinates E.m μ i = a
    · rw [if_pos h,if_pos (iff.mpr h)]
      have eq := congrArg (fun z => z.coeff (raiseExponent p.node μ)) (retained sign)
      rw [p.independentReindex_retained π base] at eq
      exact eq
    · rw [if_neg h,if_neg (mt iff.mp h),map_zero]
  · rw [p.independentReindex_new π base _ kept]
    change ((backgroundCoef C' L' (p.node i) hi' (p.node l) a).tail.atlas.tree.array sign).coeff ν = 0
    rw [backgroundCoef_coeff]
    split_ifs
    · have eq := congrArg (fun z => z.coeff ν) (retained sign)
      rw [p.independentReindex_new π base _ kept] at eq
      exact eq
    · rfl

/-- The full owning-band background series retains each actual
coefficient, whether or not its syntactic child occurs. -/
theorem independentBackgroundSeries_retained (l : Fin E.m)
    (retained : ∀ sign, ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    p.IndependentTailSeriesRetained π base (backgroundSeries C L i hi l) (backgroundSeries C' L' (p.node i) hi' (p.node l)) := by
  intro a sign
  unfold TailSeries.hahnCoefficient
  rw [backgroundSeries_coef_array,backgroundSeries_coef_array]
  exact p.independentBackgroundCoef_retained π base L L' i hi hi' l retained a sign

#print axioms independentBackgroundCoef_retained
#print axioms independentBackgroundSeries_retained

end Hilbert16.CleanRoom.Retention
