import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Retained-coordinate retests and primitive descent diagrams

Retests preserve old free inputs and exact old scale values, on selected
analytic pullbacks. Every ordinary coordinate increment has an actual
positive packet realization. The descent diagram identifies actual primitive
leaf germs with the finite Taylor operator, separately on both lateral signs.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The finite Taylor extraction of a paired array determined by an
unused-node insertion, an analytic ordinary map and strictly positive
increment arrays of the old ordinary coordinates.
Source: 04-calculus.tex:1089–1144; 05-elimination.tex:100–182. -/
def retestExtraction {m n m' n' : ℕ} {b : Space n} {b' : Space n'}
    (insertion : Retest.FlagInsertion m m') (ordinary : Space n' → Space n)
    (ordinary_analytic : AnalyticAt ℝ ordinary b') (ordinary_base : ordinary b' = b)
    (increment : Fin n → PairedArray m' n' b')
    (positive : ∀ j sign ν, ν ≤ 0 → (increment j sign).coeff ν = 0)
    (source : PairedArray m n b) :
    TaylorRetest
      (c := ({context := (), dimension := n', point := b'} : Retest.OrdinaryChart Unit))
      (m' := m') (pairedArrayInChart () source) := by
  classical
  let c : Retest.OrdinaryChart Unit := { context := (), dimension := n', point := b' }
  let inc : Bool → Fin n → Retest.CoefficientArray m' (ComplexChartGerm c) :=
    fun sign j => pairedArrayInChart () (increment j) sign
  have hz : (0 : ComplexChartGerm c).germ = 0 := map_zero (ComplexChartGerm.ringEquiv c)
  exact
    { insertion := insertion
      ordinary :=
        { toFun := ordinary
          analytic := ordinary_analytic
          map_point := ordinary_base }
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
        change (increment j sign).coeff ν = (0 : ComplexChartGerm c).germ
        rw [positive j sign ν hle, hz]
      rawSupport := fun sign =>
        Function.support (insertion.seriesRingHom
          (pairedArrayInChart () source sign).toHahnSeries).coeff
      raw_left_finite := fun sign => by
        rw [← Retest.CoefficientArray.toHahnSeries_refine]
        exact ((pairedArrayInChart () source sign).refine insertion).prefixLeftFinite
      retained_support := fun _ => subset_rfl }

/-- The saturated refinement, old-coordinate recovery, and arbitrarily small
anchor perturbations of an allowed retest.
The finite Taylor extraction built from the insertion, the ordinary map and
the actual increment arrays has the germ invariance of an allowed retest: an
ordinary germ of the old ordinary coordinates which agrees on the retest domain
with an ordinary germ of the new ordinary coordinates is extracted to exactly
that germ at exponent zero (`germ_invariance`). It is supplied where the
increments are explicit: identity transitions at unused insertions, and a
strictly positive monomial times a bounded unit at a promoted coordinate.
Source: 05-elimination.tex:100–182,1038–1051; 04-calculus.tex:1089–1144;
11-counting.tex:881–923. -/
structure RetestCoordinates {m n k m' n' k' : ℕ} {F : FlagSignature m k}
    {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'}
    (C : RealFlagCoordinates F n b) (D : RealFlagCoordinates F' n' b') where
  insertion : Retest.FlagInsertion m m'
  oldNode : Fin m ↪o Fin m'
  oldFree : Fin k ↪o Fin k'
  free_preserved : ∀ i, oldNode (F.freeNode i) = F'.freeNode (oldFree i)
  exponent_coordinates : ∀ ν i,
    exponentCoordinates m' (insertion.map (exponentOfCoordinates m ν)) (oldNode i) = ν i
  exponent_zero_elsewhere : ∀ ν j, j ∉ Set.range oldNode →
    exponentCoordinates m' (insertion.map (exponentOfCoordinates m ν)) j = 0
  domain : Set (Space (n' + k'))
  domain_open : IsOpen domain
  domain_inside : domain ⊆ D.domain
  oldCoordinates : Space (n' + k') → Space (n + k)
  coordinates_analytic : AnalyticOnNhd ℝ oldCoordinates domain
  old_admissible : ∀ x ∈ domain, oldCoordinates x ∈ C.domain
  exact_scales : ∀ x ∈ domain, ∀ i,
    C.scale (oldCoordinates x) i = D.scale x (oldNode i)
  free_recovery : ∀ x ∈ domain, ∀ i,
    oldCoordinates x (Fin.natAdd n i) = x (Fin.natAdd n' (oldFree i))
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  reference_domain : ∀ᶠ q in atTop, D.reference q ∈ domain
  perturbation : Tendsto (fun q =>
    dist (oldCoordinates (D.reference q)) (C.reference (subsequence q))) atTop (𝓝 0)
  ordinary : Space n' → Space n
  ordinary_analytic : AnalyticAt ℝ ordinary b'
  ordinary_base : ordinary b' = b
  IncrementTag : Fin n → Type
  increment : ∀ j, PacketCore (IncrementTag j) F' n' b'
  increment_data : ∀ j, PacketData (increment j)
  increment_strictly_positive : ∀ j sign ν, ν ≤ 0 →
    ((increment j).tree.array sign).coeff ν = 0
  increment_covered : ∀ j, ∀ᶠ q in atTop, D.reference q ∈ (increment j).realDomain
  increment_identity : ∀ j x hx, x ∈ domain →
    ((increment j).realCentral x hx).value =
      ((oldCoordinates x (Fin.castAdd k j) -
        ordinary (fun l => x (Fin.castAdd k' l)) j : ℝ) : ℂ)
  germ_invariance : ∀ (sign : Bool) (g : Space n → ℂ) (g' : Space n' → ℂ)
    (hg : AnalyticAt ℝ g b) (hg' : AnalyticAt ℝ g' b'),
    (∀ x ∈ domain, g (fun l => oldCoordinates x (Fin.castAdd k l)) =
      g' (fun l => x (Fin.castAdd k' l))) →
    ∀ ν, ((retestExtraction insertion ordinary ordinary_analytic ordinary_base
        (fun j => (increment j).tree.array) increment_strictly_positive
        (fun _ => Retest.CoefficientArray.constantHom m _ (ComplexOrdinaryGerm.ofFun g hg))).apply
          sign ν).germ =
      (Retest.CoefficientArray.constantHom m' _ (ComplexOrdinaryGerm.ofFun g' hg')).coeff ν

/-- A retest of one independent kernel keeps its actual argument identity,
including clocks and all exogenous bounded field copies. -/
structure PrimitiveRetest {a m n k m' n' k' : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates F' n' b'}
    (A : PrimitiveFlagMap model C) (A' : PrimitiveFlagMap model D)
    extends RetestCoordinates C D where
  arguments_identity : ∀ x ∈ domain, A.arguments (oldCoordinates x) = A'.arguments x

/-- The actual primitive coefficient identification. Neither a common name nor
numerical closeness supplies this equality: every target leaf is the specified
finite Taylor extraction of source leaf germs.
Source: 06-additive.tex:1713–1748; 07-regular.tex:643–679; 08-mixed.tex:1381–1423. -/
structure PrimitiveRetestDiagram {a m n k m' n' k' : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates F' n' b'} {A : PrimitiveFlagMap model C}
    {A' : PrimitiveFlagMap model D} (R : PrimitiveRetest A A')
    {word : List (Fin a)} (P : PrimitivePacketConstruction A word)
    (P' : PrimitivePacketConstruction A' word) where
  Context : Type
  sourceContext : Context
  targetContext : Context
  extraction : TaylorRetest
    (c := ({context := targetContext, dimension := n', point := b'} : Retest.OrdinaryChart Context))
    (m' := m') (pairedArrayInChart sourceContext P.core.tree.array)
  insertion_identity : extraction.insertion = R.insertion
  ordinary_identity : extraction.ordinary.toFun = R.ordinary
  increments_identity : ∀ sign j ν,
    ((extraction.increment sign j).coeff ν).germ =
      ((R.increment j).tree.array sign).coeff ν
  coefficient_identity : ∀ sign ν,
    (extraction.apply sign ν).germ = (P'.core.tree.array sign).coeff ν

/-- An actual primitive descent diagram transports zero leaf germs. -/
theorem PrimitiveRetestDiagram.preserves_zero
    {a m n k m' n' k' : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {F' : FlagSignature m' k'} {b : Space n} {b' : Space n'}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates F' n' b'} {A : PrimitiveFlagMap model C}
    {A' : PrimitiveFlagMap model D} {R : PrimitiveRetest A A'}
    {word : List (Fin a)} {P : PrimitivePacketConstruction A word}
    {P' : PrimitivePacketConstruction A' word} (T : PrimitiveRetestDiagram R P P')
    (hzero : P.core.tree.array.IsZero) : P'.core.tree.array.IsZero := by
  have hs : ∀ sign ν,
      ((pairedArrayInChart T.sourceContext P.core.tree.array) sign).coeff ν = 0 := by
    intro sign ν
    apply ComplexChartGerm.ext
    exact hzero sign ν
  have ht := T.extraction.map_zero hs
  intro sign ν
  rw [← T.coefficient_identity sign ν, congrFun (congrFun ht sign) ν]
  rfl

/-- The model library chooses one packet construction for every admissible
flag test and ambient derivative, and supplies its actual retest diagrams.
Every packet is also realized, with its array, in every chart frame inside an
own one, so that packets of several libraries on one chart share one frame.
Source: `04-calculus.tex:90–158,245–313`; `11-counting.tex:838–871`. -/
structure RetestablePrimitiveLibrary {a : ℕ} {K : ScalarKernel a}
    (model : PrimitiveCertificate K) where
  packet : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a)),
      PrimitivePacketConstruction A word
  descent : ∀ (m n k m' n' k' : ℕ) (F : FlagSignature m k) (F' : FlagSignature m' k')
    (b : Space n) (b' : Space n') (C : RealFlagCoordinates F n b)
    (D : RealFlagCoordinates F' n' b') (A : PrimitiveFlagMap model C)
    (A' : PrimitiveFlagMap model D) (R : PrimitiveRetest A A') (word : List (Fin a)),
      Nonempty (PrimitiveRetestDiagram R (packet m n k F b C A word)
        (packet m' n' k' F' b' D A' word))
  chart_frame : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a)),
      ChartFramed A word (packet m n k F b C A word).core.tree.array

  /-- On every admitted flag substitution, the selected library array has
  uniform differentiated bounds on controlled ordinary families.
  Source: `04-calculus.tex:46–77,110–127,1109–1117`; `08-mixed.tex:1428–1438`. -/
  controlled_family_estimates : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a)),
      LocalElimination.PrimitiveSource.PrimitiveArrayControlledFamilyEstimates
        A word (packet m n k F b C A word).core.tree.array

end Hilbert16.Blueprint
