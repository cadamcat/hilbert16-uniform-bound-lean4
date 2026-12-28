import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Independent call regimes on a common selected subsequence -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A selected mixed ratio retains its finite or infinite limit. Thus an
unbalanced guard on a further subsequence has the same actual auxiliary
coordinate, with its identity valid at every selected point.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–750,838–871. -/
theorem terminalLargeClockRegime_subsequence {D : ℕ} (P : PrimitiveCall D)
    (z : ℕ → Space D) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (regime : TerminalLargeClockRegime P z) : TerminalLargeClockRegime P (z ∘ σ) := by
  cases hm : P.primitive.model <;> simp only [TerminalLargeClockRegime, hm] at regime ⊢
  · refine ⟨regime.1.comp hσ, ?_⟩
    rcases regime.2 with hinf | ⟨r, hr, hlim⟩
    · exact Or.inl (hinf.comp hσ)
    · exact Or.inr ⟨r, hr, hlim.comp hσ⟩
  · refine ⟨regime.1.comp hσ, ?_⟩
    rcases regime.2 with hinf | ⟨r, hr, hlim⟩
    · exact Or.inl (hinf.comp hσ)
    · exact Or.inr ⟨r, hr, hlim.comp hσ⟩
  · exact regime.comp hσ
  · exact regime.comp hσ
  · rcases regime with ⟨hL, hW, hbalanced, hratio, haux⟩
    refine ⟨hL.comp hσ, hW.comp hσ, (fun h => (hbalanced h).comp hσ), ?_, ?_⟩
    · rcases hratio with ⟨r, hr⟩ | hinf
      · exact Or.inl ⟨r, hr.comp hσ⟩
      · exact Or.inr (hinf.comp hσ)
    · intro hguard
      rcases hratio with ⟨r, hr⟩ | hinf
      · rcases hguard with hzero | hlarge
        · have heq : r = 0 := tendsto_nhds_unique (hr.comp hσ) hzero
          obtain ⟨i, hi⟩ := haux (Or.inl (by simpa only [heq] using hr))
          exact ⟨i, fun n => hi (σ n)⟩
        · have hupper := (hr.comp hσ).eventually (Iio_mem_nhds (lt_add_one r))
          obtain ⟨n, hn, hm⟩ := (hupper.and (hlarge.eventually_ge_atTop (r + 1))).exists
          exact (not_lt_of_ge hm hn).elim
      · obtain ⟨i, hi⟩ := haux (Or.inr hinf)
        exact ⟨i, fun n => hi (σ n)⟩

def terminalCallRoom_subsequence {D : ℕ} (P : PrimitiveCall D) (z : ℕ → Space D)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) (room : LargeTerminalCallRoom P z) :
    LargeTerminalCallRoom P (z ∘ σ) where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.comp hσ
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := fun i => by
    obtain ⟨ε, hε, hevent⟩ := room.margin i
    exact ⟨ε, hε, hσ.eventually hevent⟩
  regime := terminalLargeClockRegime_subsequence P z σ hσ room.regime

/-- The same ordinary analytic extension or independent affine chamber
works on every further increasing subsequence, on its original library.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–750,838–871. -/
def terminalCallRegime_subsequence {D : ℕ} (P : PrimitiveCall D) (z : ℕ → Space D)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) (regime : TerminalCallSequenceRegime P z) :
    TerminalCallSequenceRegime P (z ∘ σ) := by
  cases regime with
  | ordinary limit radius positive converges extension analytic identity =>
      exact .ordinary limit radius positive (converges.comp hσ) extension analytic identity
  | large room => exact .large (terminalCallRoom_subsequence P z σ hσ room)

end Hilbert16.RawPackets
