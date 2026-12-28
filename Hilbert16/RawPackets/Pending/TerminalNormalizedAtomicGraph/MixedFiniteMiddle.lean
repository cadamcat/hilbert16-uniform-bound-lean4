import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
/-! # Exact middle reanchoring of the division-free mixed field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem mixedFiniteProfiles_middle_reanchor (R : MixedRateList) (L W δ t : ℝ)
    (e : Space R.count) :
    mixedFiniteProfiles R (L*(1-2*δ)) (W*(1-2*δ)) t (mixedFiniteProfiles R L W δ e) =
      mixedFiniteProfiles R L W (layerMiddleTime δ t) e := by
  ext j
  simp only [mixedFiniteProfiles,mul_assoc,← Real.exp_add]
  congr 2
  dsimp only [layerMiddleTime]
  ring

def mixedFiniteMiddleParameters (S : MixedSpec) (p : MixedFiniteParameters S) (δ v : ℝ) :
    MixedFiniteParameters S :=
  (p.1*(1-2*δ),p.2.1*(1-2*δ),
    mixedFiniteProfiles S.left p.1 p.2.1 δ p.2.2.1,
    mixedFiniteProfiles S.right p.1 p.2.1 δ p.2.2.2.1,v,p.2.2.2.2.2)

/-- The translated middle amplitudes retain the exact original
independent field argument at every time and state.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945. -/
theorem mixedFiniteMiddle_argument (S : MixedSpec) (p : MixedFiniteParameters S) (δ v t z : ℝ) :
    mixedFiniteArgument S (mixedFiniteMiddleParameters S p δ v,t,z) =
      mixedFiniteArgument S (p,layerMiddleTime δ t,z) := by
  dsimp only [mixedFiniteArgument,mixedFiniteMiddleParameters]
  rw [mixedFiniteProfiles_middle_reanchor,mixedFiniteProfiles_middle_reanchor,
    layerMiddleTime_complement]

/-- The middle generator is exactly the original generator multiplied
by the affine change of time. This identity holds before any clock,
amplitude, state or ordinary parameter is specialized.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945. -/
theorem mixedFiniteMiddle_field (S : MixedSpec) (p : MixedFiniteParameters S) (δ v t z : ℝ) :
    mixedFiniteField S (mixedFiniteMiddleParameters S p δ v,t,z) =
      (1-2*δ)*mixedFiniteField S (p,layerMiddleTime δ t,z) := by
  unfold mixedFiniteField
  rw [mixedFiniteMiddle_argument]
  cases h : S.damped <;>
    simp only [h,ite_true,Bool.false_eq_true,ite_false,zero_add,mixedFiniteMiddleParameters] <;> ring

end Hilbert16.RawPackets
