import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
/-! # Both actual undamped cut states enter the same selected state room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

/-- A state neighborhood is chosen after the actual center, and before
one fixed reciprocal cut. Both endpoints enter that SAME neighborhood.
Source: 08-mixed.tex:24–39,285–292; 10-terminal.tex:890–945,973–1029. -/
theorem MixedUndampedInteriorCenter.reciprocal_cut_states
    {sequence : ℕ → Space a} (V : MixedUndampedInteriorCenter C sequence)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      let x := sequence (V.subsequence n)
      let s := mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1
      0 ≤ s ∧ s < 1/2 ∧ |K.solution x s-V.center| < ε ∧
        |K.solution x (1-s)-V.center| < ε := by
  obtain ⟨A,hA,hinterior⟩ := V.interior ε hε
  have hsmall := (mixedReciprocalCut_tendsto A _ _
    (largeL.comp V.strictMono.tendsto_atTop) (largeW.comp V.strictMono.tendsto_atTop)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨A,hA,?_⟩
  filter_upwards [hinterior,hsmall] with n hn hs
  let x := sequence (V.subsequence n)
  let s := mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1
  change s < 1/2 at hs
  have hx := (C.admitted x).mp (admitted (V.subsequence n))
  have hb := mixedReciprocalCut_bounds A (C.layout x).1 (C.layout x).2.1 hA.le hx.1 hx.2.1
  change 0 ≤ s ∧ A ≤ (C.layout x).1*s ∧ A ≤ (C.layout x).2.1*s at hb
  have hs₁ : s ∈ Icc (0 : ℝ) 1 := ⟨hb.1,by linarith only [hs]⟩
  have hs₂ : 1-s ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hs],by linarith only [hb.1]⟩
  have hright : A ≤ (C.layout x).1*(1-s) :=
    hb.2.1.trans (mul_le_mul_of_nonneg_left (by linarith only [hs]) hx.1.le)
  refine ⟨hb.1,hs,hn s hs₁ hb.2.1 hright,?_⟩
  apply hn (1-s) hs₂ hright
  simpa only [sub_sub_cancel] using hb.2.1

/-- The selected actual state center and the fixed-cut admission for
every subsequently chosen positive state radius. -/
structure MixedUndampedCutCenter (sequence : ℕ → Space a) where
  interiorCenter : MixedUndampedInteriorCenter C sequence
  cut_states : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
    let x := sequence (interiorCenter.subsequence n)
    let s := mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1
    0 ≤ s ∧ s < 1/2 ∧ |K.solution x s-interiorCenter.center| < ε ∧
      |K.solution x (1-s)-interiorCenter.center| < ε

/-- Both original divergent clocks produce one actual interior center
and its two admitted cut states, before any new source room is supplied.
Source: 08-mixed.tex:24–39,285–292; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778. -/
theorem mixed_undamped_original_cut_center (hdamp : S.damped = false)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (largeL : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (largeW : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop atTop) :
    Nonempty (MixedUndampedCutCenter C sequence) := by
  obtain ⟨V⟩ := mixed_undamped_original_interior_center C hdamp working sequence admitted largeL
  exact ⟨⟨V,MixedUndampedInteriorCenter.reciprocal_cut_states C V admitted largeL largeW⟩⟩

end Hilbert16.RawPackets
