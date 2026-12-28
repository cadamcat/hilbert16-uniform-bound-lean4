import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartDomain
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundSmooth
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartDomainOpen
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartLogSmooth
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-! # Selected flag-chart path data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The chart determination along a free path with an ordinary function that is
analytic on an open region: the triangular logarithms with the path's free
logarithms and the chart backgrounds at the ordinary values.
Source: `02-flags.tex:338–364`; `04-calculus.tex:141–173`. -/
def chartDetermination (E : FlagChartExtension C) (P : FreePath F) (f : ℂ → ComplexSpace n)
    (U : Set ℂ) (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) : BandDetermination P where
  domain := chartDomain E P f U
  domain_open := isOpen_chartDomain E P hU hf
  background := fun z => E.background (f z)
  background_smooth := (chartBackground_contDiffOn E P hU hf).of_le le_top
  logarithm := fun i z => flagLogVector F (E.background (f z)) (P.freeLog z) i
  logarithm_smooth := fun i => (chartLogarithm_contDiffOn E P hU hf i).of_le le_top
  free_identity := fun z _ i => flagLogVector_free F _ _ i
  dependency_identity := fun z _ i hi => flagLogVector_dependent F _ _ hi

/-- The ordinary test coordinates and exponentiated free logarithms at a path point.
Source: `02-flags.tex:32–44,338–349,401–407`; `04-calculus.tex:40–44`. -/
def chartInput (P : FreePath F) (f : ℂ → ComplexSpace n) (z : ℂ) : ComplexSpace (n + k) :=
  Fin.append (f z) (fun l => Complex.exp (P.freeLog z l))

/-- What a selected chart path retains for every later finite request.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77`; `02-flags.tex:366–407`. -/
structure ChartPathContext (E : FlagChartExtension C) (P : FreePath F)
    (f : ℂ → ComplexSpace n) where
  region : Set ℂ
  region_open : IsOpen region
  analytic : AnalyticOnNhd ℂ f region
  width : ℝ
  width_large : 4 ≤ width
  estimates : ∀ (N : ℕ) (S₀ : ℝ), ∃ S, S₀ ≤ S ∧
    Nonempty (PathEstimates P (fun _ _ => chartDetermination E P f region region_open analytic)
      N width S)
  backgrounds : ∀ (N : ℕ) (S₀ : ℝ), ∃ S, S₀ ≤ S ∧ ∀ (j l : Fin m),
    ∃ c : ControlledBackground N, angularRange P j width S ⊆ c.domain ∧
      Set.EqOn c.value (fun z => E.background (f z) l) (angularRange P j width S) ∧
      ∀ u, c.reference u = (P.referenceBackground u l : ℂ)
  ordinary : ∀ (N : ℕ) (S₀ : ℝ), ∃ O : OrdinaryTest n b N, O.value = f ∧ S₀ ≤ O.start ∧
    O.domain ⊆ region
  ordinary_near : ∀ U : Set (ComplexSpace n), IsOpen U → (fun j => (b j : ℂ)) ∈ U →
    ∃ S δ : ℝ, 0 < δ ∧ ∀ z : ℂ, S < z.re → |z.im| < δ → z ∈ region ∧ f z ∈ U
  smallest_free : ∀ z ∈ P.domain, P.freeLog z (pathSmallestFree P) = Complex.exp z

end Hilbert16.OneRateLayers.PathSupply

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- A test on the selected chart path has the chart rooms and the later-order
estimates of its own ordinary function and band determination.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,745–786. -/
def initialChartRetainedTestRoom {R : PacketRequest m n k b}
    (E : FlagChartExtension C) (T : PacketTest F n b R) : Prop :=
  ChartTestRooms E T ∧
    ∃ X : ChartPathContext E T.path T.ordinary.value, ∀ sign j,
      T.geometry.determination sign j =
        chartDetermination E T.path T.ordinary.value X.region X.region_open X.analytic

end Hilbert16.LocalElimination
