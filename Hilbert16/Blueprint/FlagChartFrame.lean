import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# The chart frame of a real flag chart

On a real flag chart the free nodes are independent coordinates and every
dependent logarithm is the exact triangular formula in the exponentials of
later nodes and the bounded background. Only the free logarithms are
multivalued. Their real principal determination is used near the real
anchors; along a free path the determination is the path's own free
logarithm, recovered from the smallest free scale, on which the free
logarithm is `exp z`. The backgrounds are holomorphic extensions of the
chart backgrounds near a closed ordinary ball around the germ point.

A packet in the chart frame of a chart extension and a free domain has these
logarithms in every determination, the constant background packets of the
holomorphic chart backgrounds, the real principal determination at real
points, and the real domain of the ordinary ball times the free domain. All
packets in one chart frame share these data literally, whatever primitive
supplies their raw functions.

Source: `02-flags.tex:25–49,288–364`; `04-calculus.tex:90–158`;
`11-counting.tex:838–871`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Determinations of the free logarithms: `none` is the real principal
determination, `some P` the determination continued along the free path `P`. -/
abbrev FlagLift (F : FlagSignature m k) := Option (FreePath F)

/-- The free index of the smallest node of a free path. -/
def pathSmallestFree (P : FreePath F) : Fin k := Classical.choose P.smallest_free

theorem freeNode_pathSmallestFree (P : FreePath F) :
    F.freeNode (pathSmallestFree P) = P.smallestNode :=
  Classical.choose_spec P.smallest_free

/-- The ordinary part of a complex independent point. -/
def complexOrdinaryPart {n : ℕ} (x : ComplexSpace (n + k)) : ComplexSpace n :=
  fun j => x (Fin.castAdd k j)

/-- The free part of a complex independent point. -/
def complexFreePart {n : ℕ} (x : ComplexSpace (n + k)) : ComplexSpace k :=
  fun j => x (Fin.natAdd n j)

/-- The path parameter recovered from the smallest free scale: on a free path
the smallest free logarithm is `exp z`, so `z = log (log X_s)`. -/
def pathSlowCoordinate (P : FreePath F) {n : ℕ} (x : ComplexSpace (n + k)) : ℂ :=
  Complex.log (Complex.log (x (Fin.natAdd n (pathSmallestFree P))))

/-- The free logarithms in one determination. Along a path the determination
is the path's free logarithm at the recovered parameter, corrected by the
principal logarithm of the ratio, so that its exponential is exactly the free
coordinate. -/
def flagFreeLog {n : ℕ} : FlagLift F → ComplexSpace (n + k) → ComplexSpace k
  | none, x => fun l => Complex.log (x (Fin.natAdd n l))
  | some P, x => fun l => P.freeLog (pathSlowCoordinate P x) l +
      Complex.log (x (Fin.natAdd n l) / Complex.exp (P.freeLog (pathSlowCoordinate P x) l))

/-- The open domain of one determination of the free logarithms. -/
def flagFreeLogDomain {n : ℕ} : FlagLift F → Set (ComplexSpace (n + k))
  | none => {x | ∀ l, x (Fin.natAdd n l) ∈ Complex.slitPlane}
  | some P => {x | x (Fin.natAdd n (pathSmallestFree P)) ∈ Complex.slitPlane ∧
      Complex.log (x (Fin.natAdd n (pathSmallestFree P))) ∈ Complex.slitPlane ∧
      pathSlowCoordinate P x ∈ P.domain ∧
      ∀ l, x (Fin.natAdd n l) / Complex.exp (P.freeLog (pathSlowCoordinate P x) l) ∈
        Complex.slitPlane}

/-- One step of the triangular logarithm system: free nodes take the given
free logarithms, dependent nodes the exact formula
`L_i = ∑_j c_{ij} exp L_j + B_i` in the later nodes. -/
def flagLogStep (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    (L : Fin m → ℂ) : Fin m → ℂ := by
  classical
  exact fun i => if h : i ∈ Set.range F.freeNode then lam (Classical.choose h)
    else ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i

/-- The solution of the triangular logarithm system: `m` steps reach the
fixed point, since a dependent node uses only strictly later nodes. -/
def flagLogVector (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k) :
    Fin m → ℂ :=
  (flagLogStep F B lam)^[m] 0

/-- Holomorphic chart backgrounds near a closed ordinary ball around the germ
point. Source: `02-flags.tex:25–49`; `04-calculus.tex:141–158`. -/
structure FlagChartExtension {n : ℕ} {b : Space n} (C : RealFlagCoordinates F n b) where
  radius : ℝ
  radius_positive : 0 < radius
  ball_inside : Metric.closedBall b radius ⊆ C.ordinaryDomain
  domain : Set (ComplexSpace n)
  domain_open : IsOpen domain
  ball_domain : ∀ t ∈ Metric.ball b radius, complexify t ∈ domain
  background : ComplexSpace n → ComplexSpace m
  background_analytic : ∀ l, AnalyticOnNhd ℂ (fun w => background w l) domain
  real_agreement : ∀ t ∈ Metric.ball b radius, ∀ l,
    background (complexify t) l = (C.background t l : ℂ)

/-- The real packet domain: the ordinary ball times a chosen open free domain. -/
def flagRealDomain {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (V : Set (Space k)) : Set (Space (n + k)) :=
  {x | (fun j => x (Fin.castAdd k j)) ∈ Metric.ball b E.radius ∧
    (fun j => x (Fin.natAdd n j)) ∈ V}

/-- The logarithm vector of one determination at a complex independent point. -/
def flagLogarithms {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (t : FlagLift F) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
  flagLogVector F (E.background (complexOrdinaryPart x)) (flagFreeLog t x)

/-- The domain of the logarithms of one determination. -/
def flagLogDomain {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (t : FlagLift F) : Set (ComplexSpace (n + k)) :=
  flagFreeLogDomain t ∩ {x | complexOrdinaryPart x ∈ E.domain}

/-- One step of the triangular scale system: free nodes take the free
coordinates, dependent nodes `Z_i = exp (∑_j c_{ij} Z_j + B_i)`. The scales are
single-valued: no logarithm branch enters. -/
def flagScaleStep (F : FlagSignature m k) (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) : Fin m → ℂ := by
  classical
  exact fun i => if h : i ∈ Set.range F.freeNode then X (Classical.choose h)
    else Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)

/-- The solution of the triangular scale system. -/
def flagScaleVector (F : FlagSignature m k) (B : ComplexSpace m) (X : ComplexSpace k) :
    Fin m → ℂ :=
  (flagScaleStep F B X)^[m] 0

/-- The complex flag scales at a complex independent point. -/
def flagScales {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (x : ComplexSpace (n + k)) : Fin m → ℂ :=
  flagScaleVector F (E.background (complexOrdinaryPart x)) (complexFreePart x)

/-- A holomorphic extension of a real-analytic ordinary function near the
closed ordinary ball of a chart extension. -/
structure FlagOrdinaryExtension {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (f : Space n → ℝ) where
  domain : Set (ComplexSpace n)
  domain_open : IsOpen domain
  ball_domain : ∀ t ∈ Metric.ball b E.radius, complexify t ∈ domain
  value : ComplexSpace n → ℂ
  analytic : AnalyticOnNhd ℂ value domain
  real_agreement : ∀ t ∈ Metric.ball b E.radius, value (complexify t) = (f t : ℂ)

/-- The germ at `b` of a complex-valued function of the ordinary variables
(zero when the function is not analytic at `b`). -/
def ordinaryGermAt {n : ℕ} (b : Space n) (g : Space n → ℂ) : ComplexOrdinaryGerm b := by
  classical
  exact if h : AnalyticAt ℝ g b then ComplexOrdinaryGerm.ofFun g h else 0

/-- The determination of the logarithms in a band of a test on the free path
`P`: the real principal determination on the first band, the path's own
determination on later bands. -/
def flagBandLift {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (j : Fin m) : FlagLift F :=
  if j.val = 0 then none else some P

section ChartRooms

variable {n : ℕ} {b : Space n} {C : RealFlagCoordinates F n b}

/-- A chart extension inside another: a radius at most the other's, a
holomorphic domain inside the other's, and the same holomorphic backgrounds on
it. Source: `02-flags.tex:25–49`; `04-calculus.tex:141–158`. -/
def FlagChartExtension.Inside (E E₀ : FlagChartExtension C) : Prop :=
  E.radius ≤ E₀.radius ∧ E.domain ⊆ E₀.domain ∧
    ∀ w ∈ E.domain, E.background w = E₀.background w

/-- A rate comparison of a coverage threshold: a reference logarithm or the
gap between two reference logarithms, both of which diverge along every
controlled path. -/
def ChartComparison {m : ℕ} (e : RateExpression m × ℝ) : Prop :=
  (∃ j, e.1 = RateExpression.logarithm j) ∨
    ∃ i j : Fin m, i < j ∧ e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))

/-- A test on a flag chart whose band determinations carry the chart
backgrounds at its ordinary values, and whose rooms end within twice their
side width above the side, the side width being at most twice its minimal
polynomial size with a buffer power exceeding the side power by two: the
retained room for finitely many nested polynomial angular buffers and an
increase of the side parameter. The first band reaches below the real ray
only within angular height `1/Λ_0`, where every retained cosine is bounded
below (its inner boundary is the real ray, across which its data are
holomorphic). Source: `04-calculus.tex:128–133`
(item 4 of Assumption calculus-primitive); `02-flags.tex:581–634,656–657`;
`03-separation.tex:114–147`. -/
def ChartTestRooms {R : PacketRequest m n k b} (E : FlagChartExtension C) (T : PacketTest F n b R) :
    Prop :=
  (∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
    (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l) ∧
  (∀ sign j u, (T.geometry.room sign j).start < u →
    (T.geometry.room sign j).upper u ≤
        (T.geometry.room sign j).side u + 2 * (T.geometry.room sign j).sideWidth u ∧
      (T.geometry.room sign j).sideWidth u ≤
        2 / (T.geometry.constant * T.path.rate j u *
          (1 + T.path.referenceLog j u) ^ T.geometry.bufferPower)) ∧
  T.geometry.sidePower + 2 ≤ T.geometry.bufferPower ∧
  ∀ sign (j : Fin m), j.val = 0 → ∀ u, (T.geometry.room sign j).start < u →
    -(1 / T.path.rate j u) ≤ (T.geometry.room sign j).lower u


end ChartRooms

end Hilbert16.OneRateLayers

namespace Hilbert16.Blueprint

open Set Filter Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The regularity of the chart frame of a chart extension: the domains of the
triangular logarithms are open and the logarithms holomorphic there, the
ordinary preimage of the holomorphic domain is open and the backgrounds are
holomorphic on it, the real restrictions of the holomorphic backgrounds have
the germs of the chart backgrounds, and a constant array has its constant at
the zero exponent only. Every chart extension has it
(`Hilbert16.OneRateLayers.flagChartRegular`). It is the proof input of the frame
definitions below; proofs of one proposition are equal, so the frame does not
depend on the proof supplied.
Source: `02-flags.tex:25–49`; `04-calculus.tex:90–100,141–158`. -/
structure FlagChartRegular (E : FlagChartExtension C) : Prop where
  log_open : ∀ t : FlagLift F, IsOpen (flagLogDomain (n := n) E t)
  log_analytic : ∀ (t : FlagLift F) (i : Fin m),
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => flagLogarithms E t x i) (flagLogDomain E t)
  preimage_open : IsOpen {x : ComplexSpace (n + k) | complexOrdinaryPart x ∈ E.domain}
  background_analytic : ∀ l : Fin m,
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x) l)
      {x | complexOrdinaryPart x ∈ E.domain}
  background_germ : ∀ l : Fin m,
    ((fun t : Space n => E.background (complexify t) l : Space n → ℂ) : Germ (𝓝 b) ℂ) =
      ((ordinaryGermAt b (fun t => (C.background t l : ℂ)) : ComplexOrdinaryGerm b) :
        Germ (𝓝 b) ℂ)
  constant_coefficient : ∀ (c : ComplexOrdinaryGerm b) (ν : Space m),
    (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) c).coeff
      (exponentOfCoordinates m ν) = if ν = 0 then c else 0

/-- The lifted logarithm of node `i` in the chart frame: one representative per
determination, the triangular logarithm vector on its domain. It is
`Hilbert16.OneRateLayers.flagLogarithm E i`. -/
def flagFrameLogarithm (E : FlagChartExtension C) (hE : FlagChartRegular E) (i : Fin m) :
    LiftedFunction (FlagLift F) (n + k) where
  Representative := FlagLift F
  tag := id
  domain := flagLogDomain E
  domain_open := hE.log_open
  value := fun t x => flagLogarithms E t x i
  smooth := fun t =>
    ((hE.log_analytic t i).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  overlap := by
    intro r s h x _
    change r = s at h
    subst h
    rfl

/-- The raw function of the background packet of node `l` at a label in the
chart frame: the holomorphic chart background at zero prefixes, zero otherwise,
with one representative per determination. It is
`Hilbert16.OneRateLayers.flagBackgroundRaw E l α`. -/
def flagFrameBackgroundRaw (E : FlagChartExtension C) (hE : FlagChartRegular E) (l : Fin m)
    (α : PacketLabel m) : LiftedFunction (FlagLift F) (n + k) := by
  classical
  exact
  { Representative := FlagLift F
    tag := fun t => t
    domain := fun _ => {x | complexOrdinaryPart x ∈ E.domain}
    domain_open := fun _ => hE.preimage_open
    value := fun _ => fun x => if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0
    smooth := fun _ => by
      have hanalytic : AnalyticOnNhd ℂ
          (fun x : ComplexSpace (n + k) =>
            if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0)
          {x | complexOrdinaryPart x ∈ E.domain} := by
        split_ifs
        · exact hE.background_analytic l
        · exact analyticOnNhd_const
      exact (hanalytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
    overlap := by
      intro r s h x hx
      rfl }

/-- The tree of an ordinary constant: only zero children, the constant at the
zero exponent tuple. It is `Hilbert16.OneRateLayers.flagConstantTree c`. -/
def flagFrameConstantTree
    (hconst : ∀ (c : ComplexOrdinaryGerm b) (ν : Space m),
      (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) c).coeff
        (exponentOfCoordinates m ν) = if ν = 0 then c else 0)
    (c : ComplexOrdinaryGerm b) : PacketTree m n b where
  children := fun _ _ _ => {0}
  children_left_finite := fun _ _ _ _ => (Set.finite_singleton 0).subset Set.inter_subset_left
  array := fun _ => Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) c
  absent_leaf := by
    classical
    intro sign ν j hnot
    have hν : ν ≠ 0 := by
      intro h
      apply hnot
      simp [h, PacketLabel.takePrefix]
    rw [hconst, if_neg hν]

/-- The constant background packet of node `l` in the chart frame. It is
`Hilbert16.OneRateLayers.flagBackgroundAtlas E l`. Source: `04-calculus.tex:141–158`. -/
def flagFrameBackgroundAtlas (E : FlagChartExtension C) (hE : FlagChartRegular E) (l : Fin m) :
    PacketAtlas (FlagLift F) F n b := by
  classical
  exact
  { tree := flagFrameConstantTree hE.constant_coefficient
      (ordinaryGermAt b (fun t => (C.background t l : ℂ)))
    raw := fun _ α => flagFrameBackgroundRaw E hE l α
    raw_independent := by
      intro sign α r x y _ _ hord _
      change (if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0) =
        (if α.2 = 0 then E.background (complexOrdinaryPart y) l else 0)
      have hxy : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
      rw [hxy]
    central := flagFrameBackgroundRaw E hE l (PacketLabel.root m)
    central_holomorphic := fun _ => by
      have h : (PacketLabel.root m).2 = 0 := funext fun i => (Nat.not_lt_zero _ i.isLt).elim
      change AnalyticOnNhd ℂ
        (fun x => if (PacketLabel.root m).2 = 0 then E.background (complexOrdinaryPart x) l else 0)
        {x | complexOrdinaryPart x ∈ E.domain}
      simp only [h, if_true]
      exact hE.background_analytic l
    root_coverage := fun _ r x hx => ⟨⟨r, hx, rfl⟩⟩
    root_identity := fun _ _ _ _ _ => rfl
    coefficient := fun _ ν =>
      { domain := E.domain
        domain_open := E.domain_open
        contains_germ := E.ball_domain b (Metric.mem_ball_self E.radius_positive)
        value := fun w => if ν = 0 then E.background w l else 0
        analytic := by
          split_ifs
          · exact E.background_analytic l
          · exact analyticOnNhd_const
        coefficient_germ := by
          change _ = ((Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
            (ordinaryGermAt b (fun t => (C.background t l : ℂ)))).coeff
              (exponentOfCoordinates m ν) : Germ (𝓝 b) ℂ)
          rw [hE.constant_coefficient]
          by_cases hν : ν = 0
          · simp only [hν, if_true]
            exact hE.background_germ l
          · simp only [hν, if_false]
            rfl }
    terminal_identity := fun _ _ _ _ _ _ => rfl
    absent_raw := by
      intro sign j α a ha r x _
      have ha0 : a ≠ 0 := by simpa [flagFrameConstantTree] using ha
      have hsnoc : (Fin.snoc α a : Space (j.val + 1)) ≠ 0 := by
        intro h
        apply ha0
        simpa using congrFun h (Fin.last j.val)
      change (if (Fin.snoc α a : Space (j.val + 1)) = 0 then
        E.background (complexOrdinaryPart x) l else 0) = 0
      exact if_neg hsnoc }

/-- Coverage of each requested main label at its actual use on the
ready part of the working interval. The raw keeps its own determination
even when it is a child used on a preceding fringe.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–133,141–158. -/
def ChartRawCovered (P : PacketAtlas (FlagLift F) F n b)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (H : RateThreshold m) : Prop :=
  ∀ sign α (z : ℂ), T.InWindow H z.re → T.MainDemandAt R sign α z →
    ∃ r, (P.raw sign α).tag r =
      (if h : α.1.val < m then flagBandLift T.path ⟨α.1.val, h⟩ else some T.path) ∧
      T.input z ∈ (P.raw sign α).domain r

/-- The ordinary chart preimage of a test: path points whose ordinary value
lies in a given complex ordinary set. It is
`Hilbert16.OneRateLayers.chartPreimage T U`. -/
def chartFramePreimage {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (U : Set (ComplexSpace n)) : Set ℂ :=
  {z | z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ U}

/-- An evaluation of a core in the chart frame of `E` along a test whose rooms
lie in the ordinary chart preimage and whose background raw labels are
evaluated there by the frame's global background formulas. For the core of a
chart raw jet this is `Hilbert16.OneRateLayers.ChartBackgroundEvaluation`.
Source: `04-calculus.tex:90–158`. -/
def ChartFrameBackgroundEvaluation (E : FlagChartExtension C) (hE : FlagChartRegular E)
    {core : PacketCore (FlagLift F) F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (Ev : PacketEvaluation core T) : Prop :=
  (∀ sign j, (T.geometry.room sign j).domain ⊆ chartFramePreimage T E.domain) ∧
    ∀ l sign α word z, z ∈ chartFramePreimage T E.domain →
      (Ev.backgroundRaw l sign α).jet word z =
        complexIndependentJet word ((flagFrameBackgroundRaw E hE l α).value none) (T.input z)

/-- The selected evaluations cover the requested labels and background uses
on the working windows of one threshold from the family's comparisons.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,95–109`. -/
def PacketFamilyCoverage {Tag : Type} {K : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation K (A.test i)) : Prop :=
  ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i (z : ℂ), (A.test i).InWindow H z.re →
      (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z

/-- Uniform packet bounds include the common domain threshold of these
very evaluations. Source: `04-calculus.tex:46–77,95–109`. -/
theorem PacketFamilyCoverage.of_bounds {Tag : Type} {K : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation K (A.test i)}
    (B : UniformPacketBounds A E) : PacketFamilyCoverage A E :=
  ⟨B.threshold, B.threshold_expressions, B.coverage⟩

/-- The common threshold covers just the main occurrences for which the
smaller request reads a jet. If there are no derivative words, there
are no such reads. Source: 03-separation.tex:91–147 and
04-calculus.tex:46–77,95–109,288–304. -/
def PacketMainGrowthCoverage {Tag : Type} {K : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation K (A.test i)) (L : PacketRequest m n k b) : Prop :=
  ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    (L.derivatives.Nonempty →
      ∀ i sign (j : Fin m) (α : Space j.val), ∀ z ∈ (A.test i).mainRegion L H sign j α,
        z ∈ (E i).domain sign ⟨j.castSucc, α⟩)

/-- The input packet already covers every main label and domain use
of a smaller growth request at the same locations.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,288–304. -/
theorem PacketMainGrowthCoverage.of_full {Tag : Type} {K : PacketCore Tag F n b}
    {R L : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation K (A.test i)}
    (hL : L.GrowthDemandRefines R) (h : PacketFamilyCoverage A E) :
    PacketMainGrowthCoverage A E L := by
  obtain ⟨H, hH, cover⟩ := h
  refine ⟨H, hH, fun _ i sign j α z hz => (cover i z hz.1.2).1 sign _ ?_⟩
  rcases hz.2 with ⟨j', p, hα, hl, hr⟩ | ⟨v, hv, hb, hs, hl, ho, hr⟩
  · exact Or.inl ⟨j', p, hα, hL.1 hl, hr⟩
  · exact Or.inr ⟨v, hL.2.1 v hv, hb, hs, hl, ho, hr⟩

/-- Label growth of every smaller request on every controlled family of a
finite request containing its growth demands (labels, uses and words,
`PacketRequest.GrowthDemandRefines`) whose jet order is at least `q` and whose side
weight is at least `w`, whose ordinary room lies in the fixed box `B`, on tests
with the chart rooms of `E`, chart-frame background evaluations and common
coverage of the smaller request’s main jet reads, at a constant depending only on the smaller
request. The chart estimates hold on the usable bands with their required sides:
the chart rooms of the tests at a side weight that `w` records.
A controlled family carries the finitely many small real jets the estimates of
the packet read (for a weighted chart the first two); `q` records them. For a
chart raw jet this is `Hilbert16.OneRateLayers.FamilyLabelGrowthFrom`.
Source: `03-separation.tex:91–105`; `04-calculus.tex:46–77,110–126,288–304`;
`08-mixed.tex:1285–1297`. -/
def ChartFrameLabelGrowth (E : FlagChartExtension C) (hE : FlagChartRegular E)
    (core : PacketCore (FlagLift F) F n b) (B : Set (ComplexSpace n)) (q : ℕ) (w : ℝ)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation core (Tf.test i)) (L : PacketRequest m n k b),
    q ≤ R.jetOrder → w ≤ R.minimumSideWeight → R.ordinary.larger ⊆ B →
      (∀ i, ChartTestRooms E (Tf.test i)) →
      (∀ i, ChartFrameBackgroundEvaluation E hE (Ev i)) → L.GrowthDemandRefines R →
        PacketMainGrowthCoverage Tf Ev L → PacketLabelGrowth Tf Ev L (growthBound L)

/-- Finitely many real pole lattices along complex sweeps on a controlled
family, named before safe columns are selected, with the source's controls
uniform over the family. One constant `C` is chosen first; then for every
prescribed value and speed `X`, `V` there is a threshold built from the family's
comparison expressions such that on every real window after the common start of
the rooms where it is ready, the real part of each sweep agrees there with a
twice differentiable real function whose value and speed exceed `X` and `V`,
whose curvature is `|x''/(x')²| ≤ C/x`, and whose speed is at most `C` times the
owner band's scale and rate. On the rooms of the owner band, where the imaginary
part of a sweep is below one, its real part moves from its value at the real
projection by a common vanishing amount. Each sweep has a fixed lattice (offset
and positive period). The index type `σ` is finite in use; finitely many such
data on one family concatenate over a sigma type.
Source: `02-flags.tex:842–877`; `08-mixed.tex:579–644,1285–1297`. -/
structure FamilyPoleSweeps {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (σ : Type) where
  value : ι → σ → ℂ → ℂ
  owner : σ → Fin m
  offset : σ → ℝ
  period : σ → ℝ
  period_positive : ∀ c, 0 < period c
  constant : ℝ
  constant_nonnegative : 0 ≤ constant
  far : ∀ X V : ℝ, ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
    (∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (T.test i).path) atTop atTop) ∧
    ∀ i (a L : ℝ), (T.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + L), H.Ready (T.test i).path u) → ∀ c,
      ∃ x : ℝ → ℝ, Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
        ∀ u ∈ Icc a (a + L), x u = (value i c u).re ∧ X ≤ x u ∧ V ≤ deriv x u ∧
          |deriv (deriv x) u / deriv x u ^ 2| ≤ constant / x u ∧
          deriv x u ≤ constant * (T.test i).path.scale (owner c) u *
            (T.test i).path.rate (owner c) u
  shift : VanishingModulus
  complex_shift : ∀ i c sign z, z ∈ ((T.test i).geometry.room sign (owner c)).domain →
    |(value i c z).im| < 1 → |(value i c z).re - (value i c (z.re : ℂ)).re| ≤ shift.value z.re

/-- A column `u` of member `i` is `δ`-safe for the sweeps, with entering-collar
windows of constant `Cw`: after the common start, every sweep at the real point
`u` is at distance at least `2δ` from its lattice; at the points of the owner
band's rooms on the column it is at distance at least `δ`; and at an exceptional
positive owner, on the entering collar windows (points of the owner's rooms in
the preceding band's collar whose preceding-level reference logarithm is within
`Cw log(2 + D)` of its value at `u`) it is at distance at least `δ`.
Source: `02-flags.tex:852–877`; `03-separation.tex:149–172`. -/
def FamilyPoleSweeps.SafeAt {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {σ : Type} (S : FamilyPoleSweeps T σ)
    (Cw δ : ℝ) (i : ι) (u : ℝ) : Prop :=
  ((T.test i).geometry.commonStart < u →
    ∀ c (q : ℤ), 2 * δ ≤ ‖S.value i c u - ((S.offset c + S.period c * q : ℝ) : ℂ)‖) ∧
  (∀ c sign z, z ∈ ((T.test i).geometry.room sign (S.owner c)).domain → z.re = u →
    ∀ q : ℤ, δ ≤ ‖S.value i c z - ((S.offset c + S.period c * q : ℝ) : ℂ)‖) ∧
  ∀ c (h : 0 < (S.owner c).val),
    (T.test i).path.scale (S.owner c) u /
        Real.rpow ((T.test i).path.referenceLog (S.owner c) u)
          ((T.test i).geometry.sidePower + 3) <
      (T.test i).path.enteringExceptional (S.owner c) →
    ∀ sign z, z ∈ ((T.test i).geometry.room sign (S.owner c)).domain →
      z ∈ ((T.test i).geometry.room sign ⟨(S.owner c).val - 1, by omega⟩).collar →
      (T.test i).geometry.commonStart < z.re →
      |(T.test i).path.referenceLog ⟨(S.owner c).val - 1, by omega⟩ z.re -
          (T.test i).path.referenceLog ⟨(S.owner c).val - 1, by omega⟩ u| ≤
        Cw * Real.log (2 + (T.test i).path.enteringExceptional (S.owner c)) →
      ∀ q : ℤ, δ ≤ ‖S.value i c z - ((S.offset c + S.period c * q : ℝ) : ℂ)‖

/-- Entering-exceptional costs at the sources of differentiated bounds, with one
modulus `ℓₑ` and constant `cₑ` for the whole family. The raw growth of the packets
carries `K` times the entering-exceptional constant of band `j` only on the entering
part of band `j`, at or below its side and outside its fringe (`raw_growth`; on the
fringe `side_growth` has no such term), so a cross clause at another packet's
sources pays it only there: at every active point `z` of a cutoff source, the
constant of every band `j` whose room (of either side) has `z` in that part is at
most `ℓₑ · U + cₑ` at the source's cost `U`; at every active point of a level-`j₀`
join source, that of every later band with the same guard is at most
`ℓₑ · V_{j₀} + cₑ`. At a point of a band-`j₀` room after the common start the guard
holds only for `j = 0` (constant zero) and `j ≥ j₀` (`entering_boundary`,
`contours_nested`), so the constant of an unused earlier band is never asked.
Source: `03-separation.tex:149–158,174–204`; `04-calculus.tex:407–429`. -/
def ChartFrameEnteringCosts {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev) : Prop :=
  ∃ (ℓₑ : VanishingModulus) (cₑ : ℝ),
    (∀ s : PacketSourceIndex D.toUniformPacketBounds, s.term.mechanism.joinIndex = none →
      ∀ z ∈ s.active, ∀ sign (j : Fin m),
        z ∈ ((T.test s.member).geometry.room sign j).belowSide →
        z ∉ ((T.test s.member).geometry.room sign j).fringe →
        (T.test s.member).path.enteringExceptional j ≤
          ℓₑ.value z.re * s.term.cost z + cₑ) ∧
    (∀ (s : PacketSourceIndex D.toUniformPacketBounds) (j₀ : Fin m),
      s.term.mechanism.joinIndex = some j₀ → ∀ z ∈ s.active,
        ∀ sign (j : Fin m), j₀ < j →
          z ∈ ((T.test s.member).geometry.room sign j).belowSide →
          z ∉ ((T.test s.member).geometry.room sign j).fringe →
          (T.test s.member).path.enteringExceptional j ≤
            ℓₑ.value z.re * (T.test s.member).path.joinCost j₀ z.re + cₑ)

/-- Scale domination of differentiated bounds: for every modulus `ℓs` and
constant `cs` there are a modulus `ℓ` and a constant `c` such that (cutoff form)
at every ready point of a room where every current scale is within `ℓs · U + cs`,
and so is the entering-exceptional constant of every band whose room has the point
at or below its side and outside its fringe (the guard of
`ChartFrameEnteringCosts`), the raws, requested background raws, band backgrounds
and band normalizations of the bounds are within `ℓ · U + c` (the factor bounds
`Hilbert16.Blueprint.LossFactorsAt` of `FrameInputs.lean`, stated here in full
because that module imports this one); and (join form) at every ready point where
the later-band scales and, with the same guard, the later bands'
entering-exceptional constants are within `ℓs · V_{j₀} + cs`, the later-band
factors are within `ℓ · V_{j₀} + c` (`JoinFactorsBoundedAt`). With the
entering-exceptional costs of the other packet's sources this gives the cross
clause of a frame library at those sources.
Source: `03-separation.tex:149–158,174–204`; `04-calculus.tex:291–312,407–429`. -/
def ChartFrameScaleDomination {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev) : Prop :=
  ∀ (ℓs : VanishingModulus) (cs : ℝ), ∃ (ℓ : VanishingModulus) (c : ℝ),
    (∀ i sign (j : Fin m) (z : ℂ) (U : ℝ),
      z ∈ ((T.test i).geometry.room sign j).domain → D.threshold.Ready (T.test i).path z.re →
      (∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
        |(((T.test i).geometry.determination sign' j').scale l z).re| +
            logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
          ℓs.value z.re * U + cs) →
      (∀ sign' (j' : Fin m), z ∈ ((T.test i).geometry.room sign' j').belowSide →
        z ∉ ((T.test i).geometry.room sign' j').fringe →
        (T.test i).path.enteringExceptional j' ≤ ℓs.value z.re * U + cs) →
      (∀ sign' α, (T.test i).MainLossDemandAt R sign' α z → ∀ word ∈ R.derivatives,
        z ∈ (Ev i).lossDomain sign' α →
          logPlusNorm (((Ev i).raw sign' α).jet word z) ≤ ℓ.value z.re * U + c) ∧
      (∀ sign' (j' : Fin m) (α : Space j'.val) l,
        RequestedBackgroundLabel R sign' j' α l → ∀ word ∈ R.derivatives,
        (T.test i).BackgroundDemandAt R l sign' ⟨j'.castSucc, α⟩ z →
        z ∈ (Ev i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ →
          logPlusNorm (((Ev i).backgroundRaw l sign' ⟨j'.castSucc, α⟩).jet word z) ≤
            ℓ.value z.re * U + c) ∧
      (∀ l word, word ∈ R.derivatives →
        logPlusNorm (((Ev i).background sign j l).jet word z) ≤ ℓ.value z.re * U + c) ∧
      (∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ word,
        word ∈ R.derivatives →
          logPlusNorm ((D.normalization i sign r hr).jet word z) ≤ ℓ.value z.re * U + c)) ∧
    ∀ i (j₀ : Fin m) (z : ℂ), D.threshold.Ready (T.test i).path z.re →
      (∀ sign (l l' : Fin m), j₀ < l → l ≤ l' → z ∈ ((T.test i).geometry.room sign l).domain →
        |(((T.test i).geometry.determination sign l).scale l' z).re| +
            logPlusNorm (((T.test i).geometry.determination sign l).scale l' z) ≤
          ℓs.value z.re * (T.test i).path.joinCost j₀ z.re + cs) →
      (∀ sign (j : Fin m), j₀ < j → z ∈ ((T.test i).geometry.room sign j).belowSide →
        z ∉ ((T.test i).geometry.room sign j).fringe →
        (T.test i).path.enteringExceptional j ≤
          ℓs.value z.re * (T.test i).path.joinCost j₀ z.re + cs) →
      JoinFactorsBoundedAt T Ev i j₀ z (ℓ.value z.re * (T.test i).path.joinCost j₀ z.re + c)

/-- The cross control of differentiated bounds: entering-exceptional costs at its
sources and scale domination of its factors.
Source: `03-separation.tex:174–204`; `04-calculus.tex:291–312,407–429`. -/
def ChartFrameCrossControl {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev) : Prop :=
  ChartFrameEnteringCosts T D ∧ ChartFrameScaleDomination T D

/-- A column certificate of a packet on one controlled family, for given
evaluations: re-evaluations with the old lifts satisfying `Good`, with
differentiated bounds carrying their cross control (`ChartFrameCrossControl`) and having only
cutoff sources, and
either (a) every column after the path start where the bounds' threshold is ready
is safe, or (b) finite pole sweeps on the family, independent of `δ`, and for every
`δ ∈ (0, 1/2]` re-evaluations and bounds whose safe columns include every ready
column after the common start that is `δ`-safe for the sweeps (with the request's
entering-collar window constant). Safe columns are asked only after the common
start (`UniformPacketBounds.safe_columns`), so branch (b) says nothing before it.
The bounds of branch (b) are chosen after `δ`, so a finite tuple of packets can
concatenate its sweeps and choose one `δ` for all of them.
Source: `02-flags.tex:842–880`; `03-separation.tex:91–112,149–204`. -/
def ChartFrameColumnCertificate {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation core (T.test i))
    (Good : ∀ i, PacketEvaluation core (T.test i) → Prop) : Prop :=
  (∃ Ev' : ∀ i, PacketEvaluation core (T.test i),
    (∀ i, (Ev' i).lift = (Ev i).lift) ∧ (∀ i, Good i (Ev' i)) ∧
    ∃ D : DifferentiatedPacketBounds T Ev', ChartFrameCrossControl T D ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds,
        src.term.mechanism.joinIndex = none) ∧
      ∀ i u, (T.test i).path.start < u →
        D.threshold.Ready (T.test i).path u → SafeColumn (Ev' i) D.threshold D.constant u) ∨
  ∃ (σ : Type) (_ : Finite σ) (S : FamilyPoleSweeps T σ),
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    ∃ Ev' : ∀ i, PacketEvaluation core (T.test i),
      (∀ i, (Ev' i).lift = (Ev i).lift) ∧ (∀ i, Good i (Ev' i)) ∧
      ∃ D : DifferentiatedPacketBounds T Ev', ChartFrameCrossControl T D ∧
        (∀ src : PacketSourceIndex D.toUniformPacketBounds,
          src.term.mechanism.joinIndex = none) ∧
        ∀ i u, (T.test i).geometry.commonStart < u →
        D.threshold.Ready (T.test i).path u → S.SafeAt R.collarWindowConstant δ i u →
          SafeColumn (Ev' i) D.threshold D.constant u

/-- Column certificates on every controlled family of every request `O` refined
by a planned working request, whose tests carry the chart rooms of `E` and cover
the plan's comparisons, weakened to the frame overlay of the planned request on
`O` (the planned demands and normalizations, `O`'s other controls and Taylor
order), for re-evaluations with the old lifts whose background raw labels are
again the frame's global formulas. With `O` the planned working request itself
these are the families of `ChartFrameFamilyBounds`. For a chart raw jet this is
`Hilbert16.OneRateLayers.ChartColumnStructure`.
Source: `02-flags.tex:842–880`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:90–158,245–313`. -/
def ChartFrameColumnStructure (E : FlagChartExtension C) (hE : FlagChartRegular E)
    (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) : Prop :=
  ∀ (R O : PacketRequest m n k b) (hO : (plan R).working.Refines O) (ι : Type)
    (T : ControlledPacketTests F b O ι),
    T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
    ∀ Ev : ∀ i, PacketEvaluation core
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
    (∀ i, ChartFrameBackgroundEvaluation E hE (Ev i)) →
    ChartFrameColumnCertificate (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev
      (fun _ Ev' => ChartFrameBackgroundEvaluation E hE Ev')

/-- A numerical column certificate of a packet on one controlled family, for given evaluations:
re-evaluations with the old lifts satisfying `Good`, with differentiated bounds carrying their
numerical cross control (`NumericalChartFrameCrossControl`) and having only cutoff sources, and
either (a) every column after the path start where the bounds' threshold is ready is safe, or
(b) finite pole sweeps on the family, independent of `δ`, and for every `δ ∈ (0, 1/2]`
re-evaluations and bounds whose safe columns include every ready column after the common start
that is `δ`-safe for the sweeps (with the request's entering-collar window constant). The bounds
of branch (b) are chosen after `δ`, and their numerical entering event and scalar coefficients
are those of these same bounds, so every positive loss level comes after that choice.
Source: `02-flags.tex:842–880`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:291–312,407–429`. -/
def NumericalChartFrameColumnCertificate {Tag : Type} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation core (T.test i))
    (Good : ∀ i, PacketEvaluation core (T.test i) → Prop) : Prop :=
  (∃ Ev' : ∀ i, PacketEvaluation core (T.test i),
    (∀ i, (Ev' i).lift = (Ev i).lift) ∧ (∀ i, Good i (Ev' i)) ∧
    ∃ D : DifferentiatedPacketBounds T Ev', NumericalChartFrameCrossControl T D ∧
      (∀ src : PacketSourceIndex D.toUniformPacketBounds,
        src.term.mechanism.joinIndex = none) ∧
      ∀ i u, (T.test i).path.start < u →
        D.threshold.Ready (T.test i).path u → SafeColumn (Ev' i) D.threshold D.constant u) ∨
  ∃ (σ : Type) (_ : Finite σ) (S : FamilyPoleSweeps T σ),
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    ∃ Ev' : ∀ i, PacketEvaluation core (T.test i),
      (∀ i, (Ev' i).lift = (Ev i).lift) ∧ (∀ i, Good i (Ev' i)) ∧
      ∃ D : DifferentiatedPacketBounds T Ev', NumericalChartFrameCrossControl T D ∧
        (∀ src : PacketSourceIndex D.toUniformPacketBounds,
          src.term.mechanism.joinIndex = none) ∧
        ∀ i u, (T.test i).geometry.commonStart < u →
        D.threshold.Ready (T.test i).path u → S.SafeAt R.collarWindowConstant δ i u →
          SafeColumn (Ev' i) D.threshold D.constant u

/-- Numerical column certificates on every controlled family of every request `O` refined by a
planned working request, whose tests carry the chart rooms of `E` and cover the plan's
comparisons, weakened to the frame overlay of the planned request on `O`, for re-evaluations
with the old lifts whose background raw labels are again the frame's global formulas. The
prefix is that of `ChartFrameColumnStructure`.
Source: `02-flags.tex:842–880`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:90–158,245–313`. -/
def NumericalChartFrameColumnStructure (E : FlagChartExtension C) (hE : FlagChartRegular E)
    (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) : Prop :=
  ∀ (R O : PacketRequest m n k b) (hO : (plan R).working.Refines O) (ι : Type)
    (T : ControlledPacketTests F b O ι),
    T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
    ∀ Ev : ∀ i, PacketEvaluation core
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
    (∀ i, ChartFrameBackgroundEvaluation E hE (Ev i)) →
    NumericalChartFrameColumnCertificate
      (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev
      (fun _ Ev' => ChartFrameBackgroundEvaluation E hE Ev')

/-- Differentiated bounds on every controlled family of a planned request
itself whose tests carry the chart rooms of `E`, for re-evaluations with the
old lifts whose background raw labels are again the frame's global formulas.
For a chart raw jet this is `Hilbert16.OneRateLayers.ChartFamilyBounds`.
Source: `03-separation.tex:91–112`; `04-calculus.tex:90–158`. -/
def ChartFrameFamilyBounds (E : FlagChartExtension C) (hE : FlagChartRegular E)
    (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
    ∀ Ev : ∀ i, PacketEvaluation core (T.test i),
    (∀ i, ChartFrameBackgroundEvaluation E hE (Ev i)) →
    ∃ Ev' : ∀ i, PacketEvaluation core (T.test i),
      Nonempty (DifferentiatedPacketBounds T Ev') ∧ (∀ i, (Ev' i).lift = (Ev i).lift) ∧
      ∀ i, ChartFrameBackgroundEvaluation E hE (Ev' i)

/-- A primitive packet construction in the chart frame of a chart extension `E`
and an open free domain `V`: tag `FlagLift F`; the chart logarithms and the
constant background packets of `E` in every band; the real principal
determination at real points; the ordinary ball of `E` times `V` as real
domain; its packet data; the actual kernel jet; and coverage of the far rooms
of controlled chart-room tests of each planned request by its raw functions, beyond a
threshold depending on the request and its finite controls, and of the controlled
families of chart-room tests of every request with rooms in one fixed box that fit the request and
above a side-weight floor chosen per request; plans that keep a fitting room of a later request;
bounds on
every controlled family of each planned request whose tests carry the chart
rooms of `E`, for re-evaluations with the old lifts and chart-frame background
raws; column certificates on the families of the requests refined by the planned
ones, at the frame overlay (every ready column safe, or finite pole sweeps with
bounds for every small `δ`; bounds with their numerical cross control); and family label
growth on controlled families with ordinary rooms in the fixed coverage box
and the chart rooms of `E`, of jet order and side weight at
least fixed values that its plans carry, at a constant depending only on the shape of the
smaller request. Packets in one chart frame have
literally equal logarithms, background packets, backgrounds, real lift and
free domain.
Source: `02-flags.tex:842–880`; `03-separation.tex:62–112,149–172`;
`04-calculus.tex:90–158,288–304`; `11-counting.tex:838–871`. -/
structure ChartFramePacketOfArguments {a : ℕ} (K : ScalarKernel a)
    (arguments : Space (n + k) → Space a) (word : List (Fin a)) (E : FlagChartExtension C)
    (V : Set (Space k)) where
  core : PacketCore (FlagLift F) F n b
  data : PacketData core
  /-- Cutoff rules are single-valued smooth functions on the chart, independent of the retained
  representative. Source: `03-separation.tex:174–204`; `04-calculus.tex:90–127`. -/
  cutoff_values : ∀ c r s, (core.cutoff c).value r = (core.cutoff c).value s
  /-- Every lift of a cutoff rule is the tag of a representative whose domain contains the domain
  of every representative, so an evaluation may take any lift of the rule on its largest domain.
  Source: `03-separation.tex:174–204`; `04-calculus.tex:90–127`. -/
  cutoff_tags : ∀ c (t : FlagLift F), ∃ r, (core.cutoff c).tag r = t ∧
    ∀ s, (core.cutoff c).domain s ⊆ (core.cutoff c).domain r
  chart_domain : core.realDomain ⊆ C.domain
  scale_identity : ∀ x hx i,
    Real.exp (core.realLogarithm x hx i).value.re = C.scale x i
  background_identity : ∀ x hx i,
    (core.realBackground x hx i).value = (C.background (fun j => x (Fin.castAdd k j)) i : ℂ)
  reference_covered : ∀ᶠ q in atTop, C.reference q ∈ core.realDomain
  actual_jet : ∀ x hx, (core.realCentral x hx).value =
    (independentJet word K.transfer (arguments x) : ℂ)
  regular : FlagChartRegular E
  comparisons : ∀ R : PacketRequest m n k b, (data.plan R).comparisons = []
  states : ∀ h : data.availability.History,
    ChartFrameBackgroundEvaluation E regular
        ((data.availability.state h).evaluation ()) ∧
      OneRateLayers.ChartTestRooms E ((data.availability.state h).family.test ()) ∧
      ∃ R₀, (data.availability.state h).request = (data.plan R₀).working
  logarithm_frame : core.logarithm = fun _ _ i => flagFrameLogarithm E regular i
  backgroundAtlas_frame : core.backgroundAtlas = flagFrameBackgroundAtlas E regular
  realLift_frame : core.realLift = fun _ => none
  ordinaryDomain_frame : core.ordinaryDomain = Metric.ball b E.radius
  freeDomain_frame : core.freeDomain = V
  /-- A fixed ordinary box containing every planned ordinary room. -/
  coverageBox : Set (ComplexSpace n)
  coverageBox_open : IsOpen coverageBox
  coverageBox_germ : (fun j => (b j : ℂ)) ∈ coverageBox
  plan_coverageBox : ∀ R, (data.plan R).working.ordinary.larger ⊆ coverageBox
  /-- One common coverage threshold for a controlled family of each planned request. -/
  family_coverage : ∀ (R : PacketRequest m n k b) {ι : Type}
      (Tf : ControlledPacketTests F b (data.plan R).working ι),
      (∀ i, ChartTestRooms E (Tf.test i)) →
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ i, ChartRawCovered core.toPacketAtlas (Tf.test i) H
  /-- Coverage for tests with common finite ordinary, background and free-path controls. -/
  coverage : ∀ (R : PacketRequest m n k b) (M : ℝ) (p : ℕ) (εm : VanishingModulus),
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ T : PacketTest F n b (data.plan R).working,
          Hilbert16.MixedLayers.PacketTestControls E.background coverageBox M p εm T →
          ChartTestRooms E T →
          ChartRawCovered core.toPacketAtlas T H
  /-- Coverage on every request in fit form: one open ordinary box around the germ and one jet-order
  floor, chosen with the packet, and for each request a side-weight floor, chosen with the request
  before any room or family, such that for every ordinary room inside the box that fits the request in the packet's own
  core (`OrdinaryRoomFits` from the request without items on that room to the request with its
  ordinary domain requirements cleared), every controlled family
  of chart-room tests of a request of jet order at least the floor, with labels, domain uses and
  derivatives among those of the request, rooms in the chart preimage of the room and side weights at least the floor, is covered
  beyond one threshold for the whole family. For the raw atlas of a chart raw jet this is
  `Hilbert16.OneRateLayers.ChartCoverageAll`.
  Source: `04-calculus.tex:46–54,128–134`; `03-separation.tex:91–98`. -/
  coverage_chart : ∃ B : Set (ComplexSpace n), IsOpen B ∧ (fun j => (b j : ℂ)) ∈ B ∧ ∃ p : ℕ,
    ∀ R : PacketRequest m n k b, ∃ w : ℝ, ∀ O : OrdinaryRoom n b, O.larger ⊆ B →
      OrdinaryRoomFits core (PacketRequest.empty O) { R with ordinaryDomainRequirements := [] } →
      ∀ R' : PacketRequest m n k b, R'.labels ⊆ R.labels →
        (∀ u ∈ R'.domainUses, u ∈ R.domainUses) → R'.derivatives ⊆ R.derivatives →
        p ≤ R'.jetOrder →
        ∀ {ι : Type} (Tf : ControlledPacketTests F b R' ι), (∀ i, ChartTestRooms E (Tf.test i)) →
          (∀ i sign j,
            ((Tf.test i).geometry.room sign j).domain ⊆ chartFramePreimage (Tf.test i) O.larger) →
          (∀ i, w ≤ (Tf.test i).geometry.sideWeight) →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
            ∀ i, ChartRawCovered core.toPacketAtlas (Tf.test i) H
  /-- A later request of a planned request whose ordinary room lies in the planned room and fits
  it there (`OrdinaryRoomFits` at the planned request with that room) is planned on that same room.
  For a chart dispersal this is `Hilbert16.OneRateLayers.ChartDispersal.plan_keeps`.
  Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77`. -/
  plan_keeps : ∀ R₀ R', LaterRequestExtension (data.plan R₀).working R' →
    R'.ordinary.larger ⊆ (data.plan R₀).working.ordinary.larger →
    OrdinaryRoomFits core ((data.plan R₀).working.withRoom R'.ordinary) R' →
    (data.plan R').working.ordinary = R'.ordinary
  /-- For such a request the plan adds no requirement that its room does not fit. For a chart
  dispersal this is `Hilbert16.OneRateLayers.ChartDispersal.plan_fits`.
  Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
  plan_fits : ∀ R₀ R', LaterRequestExtension (data.plan R₀).working R' →
    R'.ordinary.larger ⊆ (data.plan R₀).working.ordinary.larger →
    OrdinaryRoomFits core ((data.plan R₀).working.withRoom R'.ordinary) R' →
    OrdinaryRoomFits core ((data.plan R₀).working.withRoom R'.ordinary) (data.plan R').working
  /-- A chart plan adds no transition. A terminal label the plan adds, other than the
  label of a domain use the request already lists, is a window child, below the
  budget, of a transition of the request: on this core's tree at that transition's
  prefix, or on a background tree at the zero prefix. A terminal domain use the
  plan adds is such a child or a fixed use of every plan. A non-terminal addition
  (a zero-prefix band label, a transition parent, an own-band copy) carries no
  terminal coefficient domain.
  Source: `04-calculus.tex:34–39,147–158`; `03-separation.tex:91–112`. -/
  plan_items :
    ∀ R : PacketRequest m n k b,
      (∀ t ∈ (data.plan R).working.transitions, t ∈ R.transitions) ∧
      (∀ x ∈ (data.plan R).working.labels, x ∉ R.labels →
        x.2.1 = Fin.last m →
        (∀ u ∈ R.domainUses, (u.sign, u.label) ≠ x) →
        ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
          ((t.sign = x.1 ∧ a ∈ core.tree.children x.1 t.band t.prefixValues ∧
              x.2 = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m, a ∈ (core.backgroundAtlas l).tree.children x.1 j 0 ∧
              x.2 = PacketLabel.child j 0 a)) ∧
      (∀ u ∈ (data.plan R).working.domainUses, u ∉ R.domainUses →
        u.label.1 = Fin.last m →
        (∀ L, u ∈ (data.plan L).working.domainUses) ∨
        ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
          ((t.sign = u.sign ∧ a ∈ core.tree.children u.sign t.band t.prefixValues ∧
              u.label = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m, a ∈ (core.backgroundAtlas l).tree.children u.sign j 0 ∧
              u.label = PacketLabel.child j 0 a))
  /-- The plans keep the retained joins and their join epsilons, and add only normalizations
  vanishing up to every retained join. Source: `03-separation.tex:106–112,1211–1287`;
  `04-calculus.tex:34–42`. -/
  plan_joinControls : ∀ R,
    (data.plan R).working.retainedJoins = R.retainedJoins ∧
    (∀ j ∈ R.retainedJoins,
      (data.plan R).working.maximumJoinEpsilon j = R.maximumJoinEpsilon j) ∧
    ∀ r ∈ (data.plan R).working.normalizations, r ∉ R.normalizations →
      ∀ j ∈ R.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0
  /-- The chart's plan keeps all items already paid at the selected joins.
  Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
  plan_held : PreparationKeepsHeld core (fun R => (data.plan R).working)
  /-- The planned responses of the data keep the seed's angle and good contour at every join: a primitive is asked at
  every sufficiently vertical given contour and never chooses one; the choice of a more vertical join belongs to the
  calculus. Source: `04-calculus.tex:90–93,128–133,528–537`. -/
  planned_keeps : ∀ R ι A hA hr E, (data.planned_response R ι A hA hr E).KeepsJoins
  growthBound : PacketRequest m n k b → ℝ
  growthBound_sameShape : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
    growthBound R = growthBound R'
  chart_bounds : ChartFrameFamilyBounds E regular core data.plan
  growthJetOrder : ℕ
  growthJetOrder_le_plan : ∀ R : PacketRequest m n k b,
    growthJetOrder ≤ (data.plan R).working.jetOrder
  growthSideWeight : ℝ
  growthSideWeight_le_plan : ∀ R : PacketRequest m n k b,
    growthSideWeight ≤ (data.plan R).working.minimumSideWeight
  columnStructure : NumericalChartFrameColumnStructure E regular core data.plan
  growth : ChartFrameLabelGrowth E regular core coverageBox growthJetOrder growthSideWeight growthBound

/-- The chart-frame packet of an admitted primitive uses its actual independent arguments. -/
abbrev ChartFramePacket {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (A : PrimitiveFlagMap model C) (word : List (Fin a)) (E : FlagChartExtension C)
    (V : Set (Space k)) :=
  ChartFramePacketOfArguments K A.arguments word E V

/-- The primitive packet construction of a packet in a chart frame. -/
def ChartFramePacket.toConstruction {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {A : PrimitiveFlagMap model C} {word : List (Fin a)}
    {E : FlagChartExtension C} {V : Set (Space k)} (Q : ChartFramePacket A word E V) :
    PrimitivePacketConstruction A word where
  Tag := FlagLift F
  core := Q.core
  data := Q.data
  chart_domain := Q.chart_domain
  scale_identity := Q.scale_identity
  background_identity := Q.background_identity
  reference_covered := Q.reference_covered
  actual_jet := Q.actual_jet

/-- An array is realized in every chart frame inside an own one: for an own chart
extension `E₀` and an own open free domain `V₀` that contains a tail of the free
reference inputs, every chart extension inside `E₀` and every open free domain inside
`V₀` that contains a tail of the free reference inputs carry a packet in that chart
frame realizing the array.
Source: `11-counting.tex:838–871`; `04-calculus.tex:90–158`. -/
def ChartFramed {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (A : PrimitiveFlagMap model C) (word : List (Fin a)) (array : PairedArray m n b) : Prop :=
  ∃ (E₀ : FlagChartExtension C) (V₀ : Set (Space k)), IsOpen V₀ ∧
    (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V₀) ∧
    ∀ E : FlagChartExtension C, E.Inside E₀ →
    ∀ V : Set (Space k), IsOpen V → V ⊆ V₀ →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Q : ChartFramePacket A word E V, Q.core.tree.array = array ∧
        (∀ t, Q.core.transitionDomains t = []) ∧
        (∀ x, Q.core.labelDomains x = []) ∧
        (∀ u, Q.core.useDomains u = [])

end Hilbert16.Blueprint
