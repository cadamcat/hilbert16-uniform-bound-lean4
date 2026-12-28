import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.ConstantCoeffExponent
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OneRateLayers.Pending.FlagFreeLogExp
import Hilbert16.OneRateLayers.Pending.FlagLogAnalytic
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.OneRateLayers.Pending.FlagRealBackgroundAnalytic
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.OneRateLayers.Pending.FlagRealDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagRealLogDomain
import Hilbert16.OneRateLayers.Pending.FlagRealLogValue
import Hilbert16.OneRateLayers.Pending.FlagRealScalePos
import Hilbert16.OneRateLayers.Pending.FlagReferenceCovered
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.Pending.PrimitiveJetAnalytic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# The chart part of a primitive flag atlas

The logarithms and backgrounds of a packet on a real flag chart do not
depend on the primitive. The lifted logarithm of a node is the triangular
logarithm vector in each determination; the backgrounds are the holomorphic
chart backgrounds in every band, so consecutive bands have the same
background and the background packets are constant. A primitive supplies
only its raw atlas over the real packet domain (`FlagRawJet`), and the two
parts form a flag atlas.

Source: `02-flags.tex:25–49`; `03-separation.tex:62–112`;
`04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The lifted logarithm of one node: one representative per determination. -/
def flagLogarithm (E : FlagChartExtension C) (i : Fin m) : LiftedFunction (FlagLift F) (n + k) where
  Representative := FlagLift F
  tag := id
  domain := flagLogDomain E
  domain_open := isOpen_flagLogDomain E
  value := fun t x => flagLogarithms E t x i
  smooth := fun t =>
    ((analyticOnNhd_flagLogarithms E t i).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  overlap := by
    intro r s h x _
    change r = s at h
    subst h
    rfl

/-- The raw function of the background packet of node `l` at a label: the
holomorphic chart background at zero prefixes, zero otherwise. -/
def flagBackgroundRaw (E : FlagChartExtension C) (l : Fin m) (α : PacketLabel m) :
    LiftedFunction (FlagLift F) (n + k) := by
  classical
  exact ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
    {x | complexOrdinaryPart x ∈ E.domain}
    (fun x => if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0)
    (isOpen_complexOrdinaryPreimage E.domain_open)
    (by
      split_ifs
      · exact analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic l)
      · exact analyticOnNhd_const)

/-- The tree of an ordinary constant: only zero children, the constant at the
zero exponent tuple. -/
def flagConstantTree (c : ComplexOrdinaryGerm b) : PacketTree m n b where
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
    rw [constantHom_coeff_exponent, if_neg hν]

/-- The constant background packet of node `l`. Source: `04-calculus.tex:141–158`. -/
def flagBackgroundAtlas (E : FlagChartExtension C) (l : Fin m) : PacketAtlas (FlagLift F) F n b := by
  classical
  exact
  { tree := flagConstantTree (ordinaryGermAt b (fun t => (C.background t l : ℂ)))
    raw := fun _ α => flagBackgroundRaw E l α
    raw_independent := by
      intro sign α r x y _ _ hord _
      change (if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0) =
        (if α.2 = 0 then E.background (complexOrdinaryPart y) l else 0)
      have hxy : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
      rw [hxy]
    central := flagBackgroundRaw E l (PacketLabel.root m)
    central_holomorphic := fun _ => by
      have h : (PacketLabel.root m).2 = 0 := funext fun i => (Nat.not_lt_zero _ i.isLt).elim
      change AnalyticOnNhd ℂ
        (fun x => if (PacketLabel.root m).2 = 0 then E.background (complexOrdinaryPart x) l else 0)
        {x | complexOrdinaryPart x ∈ E.domain}
      simp only [h, if_true]
      exact analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic l)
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
          rw [constantHom_coeff_exponent]
          by_cases hν : ν = 0
          · simp only [hν, if_true]
            exact flagBackground_germ E l
          · simp only [hν, if_false]
            rfl }
    terminal_identity := fun _ _ _ _ _ _ => rfl
    absent_raw := by
      intro sign j α a ha r x _
      have ha0 : a ≠ 0 := by simpa [flagConstantTree] using ha
      have hsnoc : (Fin.snoc α a : Space (j.val + 1)) ≠ 0 := by
        intro h
        apply ha0
        simpa using congrFun h (Fin.last j.val)
      change (if (Fin.snoc α a : Space (j.val + 1)) = 0 then
        E.background (complexOrdinaryPart x) l else 0) = 0
      exact if_neg hsnoc }

/-- The raw atlas of a primitive jet over the real packet domain of a chart
extension: actual raw functions in the real principal determination at real
points, with central value the actual kernel jet, and real cutoff rules.
Source: `03-separation.tex:62–112`; `04-calculus.tex:90–158`. -/
structure FlagRawJet {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (A : PrimitiveFlagMap model C) (word : List (Fin a)) (array : PairedArray m n b)
    (E : FlagChartExtension C) extends PacketAtlas (FlagLift F) F n b where
  tree_array : tree.array = array
  freeDomain : Set (Space k)
  freeDomain_open : IsOpen freeDomain
  freeDomain_inside : freeDomain ⊆ C.freeDomain
  reference_free : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ freeDomain
  realCentral : ∀ x ∈ flagRealDomain E freeDomain, RepresentativeAt central none (complexify x)
  realRawRoot : ∀ sign x, x ∈ flagRealDomain E freeDomain →
    Nonempty (RepresentativeAt (raw sign (PacketLabel.root m)) none (complexify x))
  actual_jet : ∀ x hx, (realCentral x hx).value =
    (independentJet word K.transfer (A.arguments x) : ℂ)
  Cutoff : Type
  cutoff : Cutoff → LiftedFunction (FlagLift F) (n + k)
  cutoff_real : ∀ c r x, x ∈ (cutoff c).domain r →
    ((cutoff c).value r x).im = 0 ∧
      0 ≤ ((cutoff c).value r x).re ∧ ((cutoff c).value r x).re ≤ 1

namespace FlagRawJet

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

theorem flagBackgroundRaw_zero (l : Fin m) (j : Fin (m + 1)) (r : FlagLift F)
    (x : ComplexSpace (n + k)) :
    (flagBackgroundRaw E l ⟨j, 0⟩).value r x = E.background (complexOrdinaryPart x) l := by
  classical
  change (if (0 : Space j.val) = 0 then E.background (complexOrdinaryPart x) l else 0) = _
  rw [if_pos rfl]

/-- The packet core of a raw jet with the chart logarithms and backgrounds. -/
def toCore (J : FlagRawJet A word array E) (hm : 0 < m) : PacketCore (FlagLift F) F n b where
  toPacketAtlas := J.toPacketAtlas
  PrimitiveLift := FlagLift F
  primitiveLift := id
  backgroundAtlas := flagBackgroundAtlas E
  background_positive := by
    intro l sign ν hν
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) _).coeff ν = 0
    rw [Retest.CoefficientArray.coeff_constantHom, if_neg (ne_of_lt hν)]
  background_nonnegative_children := by
    intro l sign j a ha
    have : a = 0 := ha
    rw [this]
  background := fun sign j l => (flagBackgroundAtlas E l).raw sign ⟨j.castSucc, 0⟩
  background_raw_identity := fun _ _ _ => rfl
  background_independent := fun sign j l => (flagBackgroundAtlas E l).raw_independent sign _
  logarithm := fun _ _ i => flagLogarithm E i
  flag_identity := by
    intro sign j lift x L B
    have hrep : ∀ i, (L i).representative = lift := fun i => (L i).same_lift
    have hdom : x ∈ flagLogDomain E lift := by
      have h := (L ⟨0, hm⟩).contains
      rw [hrep] at h
      exact h
    have hval : ∀ i, (L i).value = flagLogarithms E lift x i := by
      intro i
      change flagLogarithms E (L i).representative x i = _
      rw [hrep]
    refine ⟨fun l => ?_, fun i hi => ?_⟩
    · rw [hval]
      unfold flagLogarithms
      rw [flagLogVector_free]
      exact exp_flagFreeLog lift hdom.1 l
    · rw [hval]
      have hB : (B i).value = E.background (complexOrdinaryPart x) i :=
        flagBackgroundRaw_zero i j.castSucc _ x
      rw [hB]
      unfold flagLogarithms
      rw [flagLogVector_dependent F _ _ hi]
      simp only [hval, flagLogarithms]
  firstBand := ⟨0, hm⟩
  firstBand_zero := rfl
  realDomain := flagRealDomain E J.freeDomain
  realDomain_open := isOpen_flagRealDomain E J.freeDomain_open
  ordinaryDomain := Metric.ball b E.radius
  ordinaryDomain_open := Metric.isOpen_ball
  ordinary_contains := Metric.mem_ball_self E.radius_positive
  freeDomain := J.freeDomain
  freeDomain_open := J.freeDomain_open
  real_domain_product := fun _ => Iff.rfl
  realLift := fun _ => none
  realLift_locally_fixed := fun x hx =>
    ⟨flagRealDomain E J.freeDomain, isOpen_flagRealDomain E J.freeDomain_open, hx,
      fun _ hy => ⟨hy, rfl⟩⟩
  realCentral := J.realCentral
  realRawRoot := J.realRawRoot
  realFunction := fun x => (independentJet word K.transfer (A.arguments x) : ℂ)
  realFunction_analytic :=
    (analyticOnNhd_primitiveJet A word).mono (flagRealDomain_subset E J.freeDomain_inside)
  realFunction_identity := J.actual_jet
  realLogarithm := fun x hx _ =>
    ⟨none, complexify_mem_flagLogDomain E J.freeDomain_inside hx, rfl⟩
  realBackground := fun x hx _ =>
    ⟨none, (complexify_mem_flagLogDomain E J.freeDomain_inside hx).2, rfl⟩
  realScaleFunction := C.scale
  realScale_analytic := C.scale_analytic.mono (flagRealDomain_subset E J.freeDomain_inside)
  realScale_identity := by
    intro x hx i
    change C.scale x i = Real.exp (flagLogarithms E none (complexify x) i).re
    rw [flagLogarithms_real E J.freeDomain_inside hx i, Complex.ofReal_re,
      Real.exp_log (flagRealDomain_scale_pos E J.freeDomain_inside hx i)]
  realBackgroundFunction := fun x => C.background (fun j => x (Fin.castAdd k j))
  realBackground_analytic := analyticOnNhd_flagRealBackground E J.freeDomain
  realBackground_identity := by
    intro x hx i
    change (flagBackgroundRaw E i ⟨(⟨0, hm⟩ : Fin m).castSucc, 0⟩).value none (complexify x) = _
    rw [flagBackgroundRaw_zero]
    exact E.real_agreement _ hx.1 i
  real_logarithm_values := by
    intro x hx i
    change (flagLogarithms E none (complexify x) i).im = 0
    rw [flagLogarithms_real E J.freeDomain_inside hx i, Complex.ofReal_im]
  real_background_values := by
    intro x hx i
    change ((flagBackgroundRaw E i ⟨(⟨0, hm⟩ : Fin m).castSucc, 0⟩).value none (complexify x)).im = 0
    rw [flagBackgroundRaw_zero]
    change (E.background (complexify (fun j => x (Fin.castAdd k j))) i).im = 0
    rw [E.real_agreement _ hx.1 i, Complex.ofReal_im]
  real_background_bounded := by
    refine ⟨C.backgroundBound, C.backgroundBound_positive, fun x hx i => ?_⟩
    change ‖(flagBackgroundRaw E i ⟨(⟨0, hm⟩ : Fin m).castSucc, 0⟩).value none (complexify x)‖ ≤ _
    rw [flagBackgroundRaw_zero]
    change ‖E.background (complexify (fun j => x (Fin.castAdd k j))) i‖ ≤ _
    rw [E.real_agreement _ hx.1 i, Complex.norm_real]
    have ht : (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
      E.ball_inside (Metric.ball_subset_closedBall hx.1)
    exact (norm_le_pi_norm (C.background (fun j => x (Fin.castAdd k j))) i).trans
      (C.background_bounded _ ht)
  Cutoff := J.Cutoff
  cutoff := J.cutoff
  cutoff_real := J.cutoff_real

/-- A raw jet with the chart part is a flag atlas with the prescribed array. -/
def toAtlas (J : FlagRawJet A word array E) (hm : 0 < m) : FlagAtlas A word array where
  Tag := FlagLift F
  core := J.toCore hm
  tree_array := J.tree_array
  chart_domain := flagRealDomain_subset E J.freeDomain_inside
  scale_identity := fun x hx i => ((J.toCore hm).realScale_identity x hx i).symm
  background_identity := (J.toCore hm).realBackground_identity
  reference_covered := flagReference_covered E J.reference_free
  actual_jet := J.actual_jet

end FlagRawJet

end Hilbert16.OneRateLayers
