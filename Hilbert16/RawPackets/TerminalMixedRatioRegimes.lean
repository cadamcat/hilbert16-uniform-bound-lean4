import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Selected mixed ratios and further terminal subsequences

The ratio regime is selected before its auxiliary graph coordinate is
adjoined. Later subsequences retain that same coordinate and independent
room. Source: 11-counting.tex:724–750,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A selected finite or infinite limit reflects an extreme limit of any
further subsequence. Source: 11-counting.tex:724–750. -/
theorem terminal_ratio_extreme_of_subsequence (f : ℕ → ℝ) (φ : ℕ → ℕ)
    (hφ : StrictMono φ)
    (hnormalized : (∃ v : ℝ, Tendsto f atTop (𝓝 v)) ∨ Tendsto f atTop atTop)
    (hsubsequence : Tendsto (f ∘ φ) atTop (𝓝 0) ∨ Tendsto (f ∘ φ) atTop atTop) :
    Tendsto f atTop (𝓝 0) ∨ Tendsto f atTop atTop := by
  rcases hnormalized with ⟨v, hfinite⟩ | hinfinity
  · rcases hsubsequence with hzero | hinfinity
    · have hv : v = 0 := tendsto_nhds_unique (hfinite.comp hφ.tendsto_atTop) hzero
      exact Or.inl (hv ▸ hfinite)
    · have hupper := (hfinite.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (lt_add_one v))
      have hlower := hinfinity.eventually_gt_atTop (v + 1)
      obtain ⟨q, hq₁, hq₂⟩ := (hupper.and hlower).exists
      exact False.elim (not_lt_of_gt hq₁ hq₂)
  · exact Or.inr hinfinity

/-- Every selected terminal regime survives further subsequences. For a
mixed call the auxiliary coordinate is the original coordinate, read at
the selected indices. Source: 11-counting.tex:724–750,838–871. -/
theorem TerminalLargeClockRegime.reindex {d : ℕ} {P : PrimitiveCall d}
    {z : ℕ → Space d} (h : TerminalLargeClockRegime P z)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : TerminalLargeClockRegime P (z ∘ φ) := by
  cases hm : P.primitive.model with
  | additiveA S C =>
    simp only [TerminalLargeClockRegime, hm] at h ⊢
    refine ⟨h.1.comp hφ.tendsto_atTop, ?_⟩
    rcases h.2 with hl | ⟨r, hr, hc⟩
    · exact Or.inl (hl.comp hφ.tendsto_atTop)
    · exact Or.inr ⟨r, hr, hc.comp hφ.tendsto_atTop⟩
  | additiveB S C =>
    simp only [TerminalLargeClockRegime, hm] at h ⊢
    refine ⟨h.1.comp hφ.tendsto_atTop, ?_⟩
    rcases h.2 with hl | ⟨r, hr, hc⟩
    · exact Or.inl (hl.comp hφ.tendsto_atTop)
    · exact Or.inr ⟨r, hr, hc.comp hφ.tendsto_atTop⟩
  | layer S C =>
    simp only [TerminalLargeClockRegime, hm] at h ⊢
    exact h.comp hφ.tendsto_atTop
  | stable S C =>
    simp only [TerminalLargeClockRegime, hm] at h ⊢
    exact h.comp hφ.tendsto_atTop
  | mixed S C =>
    simp only [TerminalLargeClockRegime, hm] at h ⊢
    rcases h with ⟨h₀, h₁, hslope, hlimit, haux⟩
    refine ⟨h₀.comp hφ.tendsto_atTop, h₁.comp hφ.tendsto_atTop,
      (fun hd => (hslope hd).comp hφ.tendsto_atTop), ?_, ?_⟩
    · rcases hlimit with ⟨r, hr⟩ | hlarge
      · exact Or.inl ⟨r, hr.comp hφ.tendsto_atTop⟩
      · exact Or.inr (hlarge.comp hφ.tendsto_atTop)
    · intro hselected
      have horiginal := terminal_ratio_extreme_of_subsequence _ φ hφ hlimit hselected
      obtain ⟨i, hi⟩ := haux horiginal
      exact ⟨i, fun q => hi (φ q)⟩

/-- Restrict only the reference sequence of an independent large-call
room. Its ordinary ball, chamber, margins and actual kernel stay the same.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–750. -/
def LargeTerminalCallRoom.reindex {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (room : LargeTerminalCallRoom P z) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    LargeTerminalCallRoom P (z ∘ φ) where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.comp hφ.tendsto_atTop
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε, hε, hmargin⟩ := room.margin i
    exact ⟨ε, hε, hφ.tendsto_atTop.eventually hmargin⟩
  regime := room.regime.reindex φ hφ

/-- Retain either the original ordinary extension or the same independent
large-call room along a further subsequence.
Source: 11-counting.tex:724–750,838–871. -/
def TerminalCallSequenceRegime.reindex {d : ℕ} {P : PrimitiveCall d} {z : ℕ → Space d}
    (R : TerminalCallSequenceRegime P z) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    TerminalCallSequenceRegime P (z ∘ φ) := by
  cases R with
  | ordinary limit radius hp hc extension ha hi =>
    exact .ordinary limit radius hp (hc.comp hφ.tendsto_atTop) extension ha hi
  | large room => exact .large (room.reindex φ hφ)

end Hilbert16.RawPackets
