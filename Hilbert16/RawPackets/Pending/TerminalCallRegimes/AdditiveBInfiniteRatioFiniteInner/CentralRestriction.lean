import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Preserving a central independent room under further selection

The independent ball, chamber and actual source kernel stay fixed when
selecting ordinary endpoint data on a further original subsequence.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

def ResidualSourceKernel.restrict_room {S : AdditiveBSpec} (Q : ResidualSourceKernel S)
    {z : ℕ → Space (bDim S)} (room : LargeTerminalCallRoom Q.call z)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    LargeTerminalCallRoom Q.call (fun n => z (σ n)) where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.comp hσ.tendsto_atTop
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    exact ⟨ε, hε, hσ.tendsto_atTop.eventually hmargin⟩
  regime := by
    let q := fun n => (Q.certificate.layout (z n)).1
    let R := fun n => (Q.certificate.layout (z n)).2.1
    have h := room.regime
    change Tendsto (fun n => R n / q n) atTop atTop ∧
      (Tendsto q atTop atTop ∨ ∃ q₀ : ℝ, 1 < q₀ ∧ Tendsto q atTop (𝓝 q₀)) at h
    change Tendsto (fun n => R (σ n) / q (σ n)) atTop atTop ∧
      (Tendsto (fun n => q (σ n)) atTop atTop ∨
        ∃ q₀ : ℝ, 1 < q₀ ∧ Tendsto (fun n => q (σ n)) atTop (𝓝 q₀))
    refine ⟨h.1.comp hσ.tendsto_atTop, ?_⟩
    rcases h.2 with hlarge | ⟨q₀, hq₀, hfinite⟩
    · exact Or.inl (hlarge.comp hσ.tendsto_atTop)
    · exact Or.inr ⟨q₀, hq₀, hfinite.comp hσ.tendsto_atTop⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
