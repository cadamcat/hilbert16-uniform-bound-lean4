import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
/-! # Endpoint clock limits for the same fixed reciprocal cut -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedReciprocalEndpointRegime (A : ℝ) (L W : ℕ → ℝ) : Prop :=
  (∃ l w : ℝ,
    Tendsto (fun n => mixedReciprocalEndpointLength A (L n) (W n)) atTop (𝓝 l) ∧
    Tendsto (fun n => mixedReciprocalEndpointDamping A (L n) (W n)) atTop (𝓝 w)) ∨
  (Tendsto (fun n => mixedReciprocalEndpointLength A (L n) (W n)) atTop atTop ∧
    Tendsto (fun n => mixedReciprocalEndpointDamping A (L n) (W n)) atTop (𝓝 A)) ∨
  (Tendsto (fun n => mixedReciprocalEndpointLength A (L n) (W n)) atTop (𝓝 A) ∧
    Tendsto (fun n => mixedReciprocalEndpointDamping A (L n) (W n)) atTop atTop)

/-- For a fixed positive cut, every selected original ratio makes both
endpoint clocks finite or leaves exactly one endpoint clock divergent.
The divergent alternatives have the OTHER clock tending to that same cut.
Source: 08-mixed.tex:3–65; 10-terminal.tex:232–256,890–945;
11-counting.tex:724–778. -/
theorem mixed_reciprocal_endpoint_regime (A : ℝ) (hA : 0 < A) (L W : ℕ → ℝ)
    (positive : ∀ n, 0 < L n ∧ 0 < W n)
    (selected : (∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n => W n/L n) atTop (𝓝 r)) ∨
      Tendsto (fun n => W n/L n) atTop atTop) :
    MixedReciprocalEndpointRegime A L W := by
  have mulLarge (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
      Tendsto (fun n => A*(1+f n)) atTop atTop := by
    have hm : ∀ n, f n ≤ 1+f n := fun n => by linarith
    exact (tendsto_atTop_mono hm hf).const_mul_atTop hA
  rcases selected with ⟨r,hr,ratio⟩ | ratio
  · rcases eq_or_lt_of_le hr with hzero | hrpos
    · subst r
      have inverse := mixed_zero_ratio_reciprocal L W positive ratio
      apply Or.inr ∘ Or.inl
      exact ⟨mulLarge _ inverse,by
        simpa only [mixedReciprocalEndpointDamping,add_zero,mul_one] using
          (tendsto_const_nhds (x := A)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add ratio)⟩
    · have inverse : Tendsto (fun n => L n/W n) atTop (𝓝 r⁻¹) := by
        simpa only [inv_div] using ratio.inv₀ hrpos.ne'
      apply Or.inl
      exact ⟨A*(1+r⁻¹),A*(1+r),
        (tendsto_const_nhds (x := A)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add inverse),
        (tendsto_const_nhds (x := A)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add ratio)⟩
  · have inverse : Tendsto (fun n => L n/W n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp ratio
    apply Or.inr ∘ Or.inr
    exact ⟨by
      simpa only [mixedReciprocalEndpointLength,add_zero,mul_one] using
        (tendsto_const_nhds (x := A)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add inverse),
      mulLarge _ ratio⟩

end Hilbert16.RawPackets
