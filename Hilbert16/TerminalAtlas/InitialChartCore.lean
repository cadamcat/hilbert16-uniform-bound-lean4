import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ConstantCoeffExponent
import Hilbert16.OneRateLayers.Pending.FlagFreeLogExp
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.OneRateLayers.Pending.FlagRealBackgroundAnalytic
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.OneRateLayers.Pending.FlagRealDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagRealLogDomain
import Hilbert16.OneRateLayers.Pending.FlagRealLogValue
import Hilbert16.OneRateLayers.Pending.FlagRealScalePos
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# A constant packet core on a real flag chart

The raw functions are one at zero prefixes and zero elsewhere. The selected
chart supplies the background atlases, logarithms and principal real lift.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The constant raw function at a prefix, with every flag determination. -/
def initialChartRaw (F : FlagSignature m k) (n : ℕ) (α : PacketLabel m) :
    LiftedFunction (FlagLift F) (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) Set.univ
    (fun _ => if α.2 = 0 then 1 else 0) isOpen_univ analyticOnNhd_const

/-- The constant-one atlas, including its terminal ordinary coefficient germs. -/
def initialChartAtlas : PacketAtlas (FlagLift F) F n b := by
  classical
  exact
  { tree := flagConstantTree (1 : ComplexOrdinaryGerm b)
    raw := fun _ α => initialChartRaw F n α
    raw_independent := fun _ _ _ _ _ _ _ _ _ => rfl
    central := initialChartRaw F n (PacketLabel.root m)
    central_holomorphic := fun _ => analyticOnNhd_const
    root_coverage := fun _ r x hx => ⟨⟨r, hx, rfl⟩⟩
    root_identity := fun _ _ _ _ _ => rfl
    coefficient := fun _ ν =>
      { domain := Set.univ
        domain_open := isOpen_univ
        contains_germ := Set.mem_univ _
        value := fun _ => if ν = 0 then 1 else 0
        analytic := analyticOnNhd_const
        coefficient_germ := by
          change _ = ((Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) 1).coeff
            (exponentOfCoordinates m ν) : Germ (𝓝 b) ℂ)
          rw [constantHom_coeff_exponent]
          split_ifs <;> rfl }
    terminal_identity := fun _ _ _ _ _ _ => rfl
    absent_raw := by
      intro sign j α a ha r x _
      have ha0 : a ≠ 0 := by simpa [flagConstantTree] using ha
      have hsnoc : (Fin.snoc α a : Space (j.val + 1)) ≠ 0 := by
        intro h
        apply ha0
        simpa using congrFun h (Fin.last j.val)
      change (if (Fin.snoc α a : Space (j.val + 1)) = 0 then (1 : ℂ) else 0) = 0
      exact if_neg hsnoc }

/-- The core of the constant-one field, with the prescribed chart frame and
product room. It is constructed before any packet data is supplied. -/
def initialChartCore (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) (V : Set (Space k)) (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) : PacketCore (FlagLift F) F n b where
  toPacketAtlas := initialChartAtlas (F := F) (b := b)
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
        FlagRawJet.flagBackgroundRaw_zero i j.castSucc _ x
      rw [hB]
      unfold flagLogarithms
      rw [flagLogVector_dependent F _ _ hi]
      simp only [hval, flagLogarithms]
  firstBand := ⟨0, hm⟩
  firstBand_zero := rfl
  realDomain := flagRealDomain E V
  realDomain_open := isOpen_flagRealDomain E hV
  ordinaryDomain := Metric.ball b E.radius
  ordinaryDomain_open := Metric.isOpen_ball
  ordinary_contains := Metric.mem_ball_self E.radius_positive
  freeDomain := V
  freeDomain_open := hV
  real_domain_product := fun _ => Iff.rfl
  realLift := fun _ => none
  realLift_locally_fixed := fun x hx =>
    ⟨flagRealDomain E V, isOpen_flagRealDomain E hV, hx,
      fun _ hy => ⟨hy, rfl⟩⟩
  realCentral := fun _ _ => ⟨none, Set.mem_univ _, rfl⟩
  realRawRoot := fun _ _ _ => ⟨⟨none, Set.mem_univ _, rfl⟩⟩
  realFunction := fun _ => 1
  realFunction_analytic := analyticOnNhd_const
  realFunction_identity := fun _ _ => rfl
  realLogarithm := fun x hx _ =>
    ⟨none, complexify_mem_flagLogDomain E hVsub hx, rfl⟩
  realBackground := fun x hx _ =>
    ⟨none, (complexify_mem_flagLogDomain E hVsub hx).2, rfl⟩
  realScaleFunction := C.scale
  realScale_analytic := C.scale_analytic.mono (flagRealDomain_subset E hVsub)
  realScale_identity := by
    intro x hx i
    change C.scale x i = Real.exp (flagLogarithms E none (complexify x) i).re
    rw [flagLogarithms_real E hVsub hx i, Complex.ofReal_re,
      Real.exp_log (flagRealDomain_scale_pos E hVsub hx i)]
  realBackgroundFunction := fun x => C.background (fun j => x (Fin.castAdd k j))
  realBackground_analytic := analyticOnNhd_flagRealBackground E V
  realBackground_identity := by
    intro x hx i
    change (flagBackgroundRaw E i ⟨(⟨0, hm⟩ : Fin m).castSucc, 0⟩).value none (complexify x) = _
    rw [FlagRawJet.flagBackgroundRaw_zero]
    exact E.real_agreement _ hx.1 i
  real_logarithm_values := by
    intro x hx i
    change (flagLogarithms E none (complexify x) i).im = 0
    rw [flagLogarithms_real E hVsub hx i, Complex.ofReal_im]
  real_background_values := by
    intro x hx i
    change ((flagBackgroundRaw E i ⟨(⟨0, hm⟩ : Fin m).castSucc, 0⟩).value none (complexify x)).im = 0
    rw [FlagRawJet.flagBackgroundRaw_zero]
    change (E.background (complexify (fun j => x (Fin.castAdd k j))) i).im = 0
    rw [E.real_agreement _ hx.1 i, Complex.ofReal_im]
  real_background_bounded := by
    refine ⟨C.backgroundBound, C.backgroundBound_positive, fun x hx i => ?_⟩
    change ‖(flagBackgroundRaw E i ⟨(⟨0, hm⟩ : Fin m).castSucc, 0⟩).value none (complexify x)‖ ≤ _
    rw [FlagRawJet.flagBackgroundRaw_zero]
    change ‖E.background (complexify (fun j => x (Fin.castAdd k j))) i‖ ≤ _
    rw [E.real_agreement _ hx.1 i, Complex.norm_real]
    have ht : (fun j => x (Fin.castAdd k j)) ∈ C.ordinaryDomain :=
      E.ball_inside (Metric.ball_subset_closedBall hx.1)
    exact (norm_le_pi_norm (C.background (fun j => x (Fin.castAdd k j))) i).trans
      (C.background_bounded _ ht)
  Cutoff := Empty
  cutoff := Empty.elim
  cutoff_real := fun c => Empty.elim c


end Hilbert16.TerminalAtlas
