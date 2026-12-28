import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RealCoordinateBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TupleJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RealInputs
/-! # Independent derivatives of a real background determination

At a real point the first band uses the real mark. The same mark
persists in a neighborhood, so the representative controls the full
derivative on all independent real inputs.
Source: `04-calculus.tex:90–109,141–158,197–205`,
`05-elimination.tex:120–131`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Background

open Filter Set Hilbert16.Blueprint Hilbert16.AnalyticOperations
open scoped Topology ContDiff

theorem real_restriction {d : ℕ} (f : ComplexSpace d → ℂ) {U : Set (ComplexSpace d)}
    (op : IsOpen U) (smooth : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : Space d} (mem : complexify d x ∈ U) (order : ℕ) {K : ℝ} (pos : 0 ≤ K)
    (jets : ∀ color : Fin order → ComplexDerivativeSlot d,
      ‖complexIndependentJet (List.ofFn color) f (complexify d x)‖ ≤ K) :
    ‖iteratedFDeriv ℝ order (realPart f) x‖ ≤ (2 * (d : ℝ)) ^ order * K := by
  let L := complexify d
  have bound : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [show L z = _ from complexify_apply z, Complex.norm_real]
    exact norm_le_pi_norm z i
  have re : ‖Complex.reCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z
  have op' := op.preimage L.continuous
  have sm : ContDiffOn ℝ order f U := smooth.of_le (by simp)
  have cd : ContDiffAt ℝ order (f ∘ L) x :=
    (sm.contDiffAt (op.mem_nhds mem)).comp x L.contDiff.contDiffAt
  have eq := L.iteratedFDerivWithin_comp_right sm op.uniqueDiffOn op'.uniqueDiffOn mem
    (le_refl (order : ℕ∞ω))
  rw [iteratedFDerivWithin_of_isOpen order op' mem, iteratedFDerivWithin_of_isOpen order op mem] at eq
  change ‖iteratedFDeriv ℝ order (⇑Complex.reCLM ∘ (f ∘ L)) x‖ ≤ _
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left cd le_rfl).trans
    ((mul_le_of_le_one_left (norm_nonneg _) re).trans ?_)
  rw [eq]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => bound)).trans
      (norm_iteratedFDeriv_le_coordinate_jets op smooth mem order pos jets))

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b}

theorem actual_germ {x : Space (n+k)} (hx : x ∈ C.realDomain) (i : Fin m)
    (r : RepresentativeAt (C.background true C.firstBand i) (C.realLift x)
      (complexify (n+k) x)) :
    (fun y => C.realBackgroundFunction y i) =ᶠ[𝓝 x]
      realPart ((C.background true C.firstBand i).value r.representative) := by
  let g := C.background true C.firstBand i
  obtain ⟨U,op,hit,localLift⟩ := C.realLift_locally_fixed x hx
  have near := (complexify (n+k)).continuous.continuousAt.eventually
    ((g.domain_open r.representative).mem_nhds r.contains)
  filter_upwards [op.mem_nhds hit,near] with y hy inside
  obtain ⟨ok,same⟩ := localLift y hy
  let u := C.realBackground y ok i
  have read := g.overlap r.representative u.representative
    (r.same_lift.trans (same.symm.trans u.same_lift.symm)) ⟨inside,u.contains⟩
  exact (congrArg Complex.re (read.trans (C.realBackground_identity y ok i))).symm

#print axioms real_restriction
#print axioms actual_germ

end Hilbert16.CleanRoom.Background
