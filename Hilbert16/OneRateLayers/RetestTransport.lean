import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Finite Taylor transport of formal flag arrays along a retest

A retest supplies an unused-node insertion, an analytic ordinary map and the
actual positive increment packets of the old ordinary coordinates. The finite
Taylor extraction built from exactly these data acts on any formal array; on
a packet's own array it is the extraction of the primitive descent diagram.

Source: `05-elimination.tex:100–182,1038–1051`; `04-calculus.tex:1089–1144`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/-- The finite Taylor extraction of a paired array determined by a retest: its
insertion, its ordinary map and its actual increment arrays. -/
def retestTaylor (R : RetestCoordinates D D') (source : PairedArray m n b) :
    TaylorRetest
      (c := ({context := (), dimension := n', point := b'} : Retest.OrdinaryChart Unit))
      (m' := m') (pairedArrayInChart () source) := by
  classical
  let c : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let inc : Bool → Fin n → Retest.CoefficientArray m' (ComplexChartGerm c) :=
    fun sign j => pairedArrayInChart () (R.increment j).tree.array sign
  have hz : (0 : ComplexChartGerm c).germ = 0 := map_zero (ComplexChartGerm.ringEquiv c)
  exact
    { insertion := R.insertion
      ordinary :=
        { toFun := R.ordinary
          analytic := R.ordinary_analytic
          map_point := R.ordinary_base }
      increment := inc
      incrementSupport := fun sign =>
        ⋃ j ∈ (Set.univ : Set (Fin n)), Function.support (inc sign j).coeff
      exact_increment_support := fun sign ν => by
        simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support]
      increment_left_finite := fun sign =>
        Retest.PrefixLeftFinite.biUnion Set.finite_univ
          (fun j _ => (inc sign j).prefixLeftFinite)
      increment_positive := fun sign ν hν => by
        simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left, Function.mem_support] at hν
        obtain ⟨j, hj⟩ := hν
        refine not_le.mp fun hle => hj ?_
        apply ComplexChartGerm.ext
        change ((R.increment j).tree.array sign).coeff ν = (0 : ComplexChartGerm c).germ
        rw [R.increment_strictly_positive j sign ν hle, hz]
      rawSupport := fun sign =>
        Function.support (R.insertion.seriesRingHom
          (pairedArrayInChart () source sign).toHahnSeries).coeff
      raw_left_finite := fun sign => by
        rw [← Retest.CoefficientArray.toHahnSeries_refine]
        exact ((pairedArrayInChart () source sign).refine R.insertion).prefixLeftFinite
      retained_support := fun _ => subset_rfl }

/-- The finite Taylor transport of one formal array along a retest, on one lateral side. -/
def retestTransport (R : RetestCoordinates D D') (sign : Bool) (a : FlagArray m n b) :
    FlagArray m' n' b' :=
  arrayOfCoeff fun ν => ((retestTaylor R (fun _ => a)).apply sign ν).germ

end Hilbert16.OneRateLayers
