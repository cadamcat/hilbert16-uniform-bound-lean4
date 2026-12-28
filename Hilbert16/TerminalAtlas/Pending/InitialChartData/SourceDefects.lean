import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.SourceDefects
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.RootTargets.RootPacket
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
/-! # Vanishing source defects of the constant chart atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- A holomorphic function has zero anti-Cauchy–Riemann defect in each
independent coordinate. -/
theorem analytic_inputDefect_zero {N : ℕ} {f : ComplexSpace N → ℂ}
    {s : Set (ComplexSpace N)} (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s)
    (j : Fin N) {x : ComplexSpace N} (hx : x ∈ s) :
    inputDefect j f x = 0 := by
  have hdiff : DifferentiableAt ℂ f x :=
    (hf.differentiableOn x hx).differentiableAt (hs.mem_nhds hx)
  have hvec : (Pi.single j (Complex.I) : ComplexSpace N) =
      Complex.I • (Pi.single j (1 : ℂ) : ComplexSpace N) := by
    ext i
    by_cases h : i = j
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  change fderiv ℝ f x (Pi.single j Complex.I) -
      Complex.I * fderiv ℝ f x (Pi.single j 1) = 0
  simp only [hdiff.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f x) (Pi.single j Complex.I) -
      Complex.I * (fderiv ℂ f x) (Pi.single j (1 : ℂ)) = 0
  rw [hvec]
  have hI := (fderiv ℂ f x).map_smul Complex.I (Pi.single j (1 : ℂ))
  simpa only [smul_eq_mul, sub_eq_zero] using hI

/-- A holomorphic lifted function has zero source defect along a holomorphic
input, on any open piece of the evaluation domain. -/
theorem holomorphicLifted_defect_zero {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (V : LiftedEvaluation g D input)
    (analytic : ∀ r, AnalyticOnNhd ℂ (g.value r) (g.domain r))
    (U : Set ℂ) (openU : IsOpen U) (within : U ⊆ D)
    (input_analytic : ∀ z ∈ U, AnalyticAt ℂ input z)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d)
    {z : ℂ} (hz : z ∈ U) :
    liftedDefect V word direction z = 0 := by
  have hzD : z ∈ D := within hz
  obtain ⟨W, r, hW, hzW, _, hloc⟩ := V.locally_represented z hzD
  have hopen : IsOpen (W ∩ U) := hW.inter openU
  have hzU : z ∈ W ∩ U := ⟨hzW, hz⟩
  have hin : input z ∈ g.domain r := (hloc z ⟨hzW, hzD⟩).1
  have hjet : AnalyticOnNhd ℂ (complexIndependentJet word (g.value r)) (g.domain r) :=
    ExactZeroCharts.analyticOnNhd_complexIndependentJet (g.domain_open r) (analytic r) word
  cases direction with
  | independent i =>
    change V.jet ((i, true) :: word) z - Complex.I * V.jet ((i, false) :: word) z = 0
    rw [(hloc z ⟨hzW, hzD⟩).2 ((i, true) :: word),
      (hloc z ⟨hzW, hzD⟩).2 ((i, false) :: word)]
    exact analytic_inputDefect_zero (g.domain_open r) hjet i hin
  | path =>
    have hagree : V.jet word =ᶠ[𝓝 z]
        (complexIndependentJet word (g.value r) ∘ input) := by
      filter_upwards [hopen.mem_nhds hzU] with w hw
      exact (hloc w ⟨hw.1, within hw.2⟩).2 word
    have houter : AnalyticAt ℂ (complexIndependentJet word (g.value r)) (input z) :=
      hjet (input z) hin
    have hcomp : AnalyticAt ℂ (complexIndependentJet word (g.value r) ∘ input) z :=
      houter.comp (input_analytic z hz)
    have hderiv : fderiv ℝ (V.jet word) z =
        fderiv ℝ (complexIndependentJet word (g.value r) ∘ input) z :=
      hagree.fderiv_eq
    change fderiv ℝ (V.jet word) z Complex.I - Complex.I * fderiv ℝ (V.jet word) z 1 = 0
    rw [hderiv]
    exact analyticPathSourceDefect_zero hcomp

private theorem backgroundRaw_analytic (l : Fin m) (α : PacketLabel m)
    (r : (flagBackgroundRaw E l α).Representative) :
    AnalyticOnNhd ℂ ((flagBackgroundRaw E l α).value r)
      ((flagBackgroundRaw E l α).domain r) := by
  classical
  change AnalyticOnNhd ℂ
    (fun x => if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0)
    {x | complexOrdinaryPart x ∈ E.domain}
  split_ifs
  · exact analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic l)
  · exact analyticOnNhd_const

/-- The actual ordinary and free test input is holomorphic on every band. -/
theorem band_input_analytic {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
    AnalyticAt ℂ T.input z :=
  Hilbert16.RootTargets.packetInput_analytic
    (T.room_ordinary_range hz).1 (T.geometry.path_domain sign j hz)

/-- Every requested source object is holomorphic on its actual band domain. -/
theorem canonical_source_defect_zero {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (j : Fin m) (a : PacketAtom (initialChartCore C hm E V hV hVsub))
    (ha : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    liftedDefect (a.evaluation (canonicalEvaluation T hchart seed)) word direction z = 0 := by
  let Ev := canonicalEvaluation T hchart seed
  have hinput := band_input_analytic T sign j
  rcases ha with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
  · exact holomorphicLifted_defect_zero (Ev.raw sign ⟨j.castSucc, α⟩)
      (fun _ => analyticOnNhd_const) _ (T.geometry.room sign j).isOpen_domain
      (fun _ _ => mem_univ _) hinput word direction hz
  · exact holomorphicLifted_defect_zero (Ev.background sign j l)
      (backgroundRaw_analytic l ⟨j.castSucc, 0⟩) _ (T.geometry.room sign j).isOpen_domain
      subset_rfl hinput word direction hz
  · exact holomorphicLifted_defect_zero (Ev.backgroundRaw l sign ⟨j.castSucc, α⟩)
      (backgroundRaw_analytic l ⟨j.castSucc, α⟩) _ (T.geometry.room sign j).isOpen_domain
      (canonicalEvaluation_backgroundRaw_domain T hchart seed l sign _ sign j)
      hinput word direction hz

/-- All constant-chart source terms have the literal empty decomposition. -/
def canonicalSourceDecomposition {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (j : Fin m) (a : PacketAtom (initialChartCore C hm E V hV hVsub))
    (ha : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (H : RateThreshold m) :
    SourceDecomposition (canonicalEvaluation T hchart seed) sign j a word direction H := by
  apply sourceDecompositionOfZero
  · rcases ha with ⟨α, rfl, _⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, _⟩
    · exact fun _ _ => mem_univ _
    · exact subset_rfl
    · exact canonicalEvaluation_backgroundRaw_domain T hchart seed l sign _ sign j
  · intro z hz
    exact canonical_source_defect_zero T hchart seed sign j a ha word direction hz

end Hilbert16.TerminalAtlas.InitialChartData
