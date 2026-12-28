import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CompactScalarLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # Original mixed trajectory limits in finite independent clock boxes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

theorem mixedFiniteField_original_derivative {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) (hx : x ∈ K.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => K.solution x s - S.stateCenter)
      (mixedFiniteField S (C.layout x, t, K.solution x t - S.stateCenter)) t := by
  have hL : (C.layout x).1 ≠ 0 := ne_of_gt ((C.admitted x).mp hx).1
  have heq : K.field (x, t, K.solution x t) =
      mixedFiniteField S (C.layout x, t, K.solution x t - S.stateCenter) := by
    simpa only [mixedFiniteField, mixedFiniteArgument, sub_add_cancel,
      mixedProfiles_eq_finite S.left _ _ _ _ hL,
      mixedProfiles_eq_finite S.right _ _ _ _ hL]
      using C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  exact heq ▸ (K.solution_derivative x hx t ht).sub_const S.stateCenter

/-- The original working-state margin constructs the limiting exact mixed
trajectory and its actual analytic field room. Clock and affine-rate faces
may reach zero; no quotient extension is assumed at that corner.
Source: 10-terminal.tex:973–1029; 11-counting.tex:772–789. -/
theorem mixed_finite_corner_trajectory {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (limit : Space a) (converges : Tendsto sequence atTop (𝓝 limit)) :
    ∃ z : ℝ → ℝ, z 0 = (C.layout limit).2.2.2.2.1 - S.stateCenter ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt z (mixedFiniteField S (C.layout limit, t, z t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (C.layout limit, t, z t) ∈ mixedFiniteDomain S := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hworking⟩ := working
  let R := (r + S.stateRadius) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.stateRadius := by dsimp [R]; linarith
  let M := |(C.layout limit).1| + 1
  let N := |(C.layout limit).2.1| + 1
  have hlayout := C.layout.continuous.tendsto limit |>.comp converges
  have hclockL := (continuous_fst.tendsto (C.layout limit)).comp hlayout
  have hclockW := ((continuous_fst.comp continuous_snd).tendsto (C.layout limit)).comp hlayout
  have htailL : ∀ᶠ n in atTop, |(C.layout (sequence n)).1| < M :=
    hclockL.abs.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  have htailW : ∀ᶠ n in atTop, |(C.layout (sequence n)).2.1| < N :=
    hclockW.abs.eventually (gt_mem_nhds (by dsimp [N]; linarith))
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (htailL.and htailW)
  let p := fun n => C.layout (sequence (n + start))
  let B := mixedFiniteParameterBox S M N C.amplitude C.inputRadius C.parameterSlack
  have hp (n : ℕ) : p n ∈ B :=
    mixedFiniteParameterBox_original_mem C _ (admitted _) M N
      ((le_abs_self _).trans (hstart (n + start) (by omega)).1.le)
      ((le_abs_self _).trans (hstart (n + start) (by omega)).2.le)
  have hplim : Tendsto p atTop (𝓝 (C.layout limit)) :=
    hlayout.comp (tendsto_add_atTop_nat start)
  have hp₀ : C.layout limit ∈ B :=
    (mixedFiniteParameterBox_compact S M N C.amplitude C.inputRadius C.parameterSlack).isClosed.mem_of_tendsto
      hplim (Eventually.of_forall hp)
  have hinput := ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd)))).tendsto (C.layout limit)).comp hlayout
  have hilim : Tendsto (fun n => K.solution (sequence (n + start)) 0 - S.stateCenter)
      atTop (𝓝 ((C.layout limit).2.2.2.2.1 - S.stateCenter)) := by
    have hi (n : ℕ) : K.solution (sequence (n + start)) 0 =
        (C.layout (sequence (n + start))).2.2.2.2.1 :=
      (K.solution_initial _ (admitted _)).trans (C.input_identity _ (admitted _))
    simpa only [hi, Function.comp_def] using
      (hinput.sub_const S.stateCenter).comp (tendsto_add_atTop_nat start)
  obtain ⟨L, bound, hbound, hL, hb⟩ := mixedFiniteField_bounds S M N C.amplitude
    C.inputRadius C.parameterSlack R C.amplitude_small C.parameterSlack_small hRS
  obtain ⟨z, hz, hd, hs, _⟩ := scalar_compact_trajectory_limit
    (mixedFiniteField S) B L bound r R hr.le hrR hbound hL hb p (C.layout limit) hp hp₀ hplim
    (fun n t => K.solution (sequence (n + start)) t - S.stateCenter)
    ((C.layout limit).2.2.2.2.1 - S.stateCenter) hilim
    (fun n t ht => mixedFiniteField_original_derivative C _ (admitted _) t ht)
    (fun n t ht => (hworking _ (admitted _) t ht).2.2)
  refine ⟨z, hz, hd, fun t ht => ?_⟩
  exact mixedFiniteBox_subset S M N C.amplitude C.inputRadius C.parameterSlack R
    C.amplitude_small C.parameterSlack_small hRS
    ⟨hp₀, ht, abs_le.mp ((hs t ht).trans hrR.le)⟩

end Hilbert16.RawPackets
