import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Pending.ShiftCopyColumns
import Hilbert16.Separation.Pending.ShiftCopyExists
import Hilbert16.Separation.ShiftedCopies
/-!
# Left columns of a coupled family on its shifted copy

For an admissible common shift and backstep, the shifted copy of a controlled coupled family carries its coupling,
control, proxies and growth, and has safe left columns at every member; preliminary decay transfers to the
copy and an upgrade of the copy returns to the original family with its own proxies.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Moved left columns of a coupled family at an admissible common shift and backstep.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1380–1392. -/
theorem exists_shifted_columns {G : CoupledFamily A E p ell} {B₀ : CoupledProxyFamily G}
    {g₀ : CoupledProxyGrowth G B₀} {Bk ρ : ℝ} (Q : CoupledQuantitativeControl G)
    (hw : CoupledShiftWindow G B₀ g₀ Bk ρ) :
    ∃ (R₁ : PacketRequest m n k b) (A₁ : ControlledPacketTests F b R₁ ι)
      (E₁ : ∀ q, PacketEvaluation C (A₁.test q)) (G₁ : CoupledFamily A₁ E₁ p ell)
      (_ : CoupledQuantitativeControl G₁) (B₁ : CoupledProxyFamily G₁)
      (growth : CoupledProxyGrowth G₁ B₁) (_ : CoupledLeftColumns G₁ B₁ growth),
      (∀ q, (A₁.test q).path = (A.test q).path) ∧
      (PreliminaryCoupledDecay G B₀ → PreliminaryCoupledDecay G₁ B₁) ∧
      (PrecedingTransitionUpgrade G₁ B₁ → Nonempty (PrecedingTransitionUpgrade G B₀)) := by
  -- Increase both parameters by the same amount, preserving the left cut.
  let d := g₀.backstep
  have he (i : ι) : (A.test i).workingAnchor + (ρ + d) - (Bk + d) =
      (A.test i).workingAnchor + ρ - Bk := by ring
  have hw' : CoupledShiftWindow G B₀ g₀ (Bk + d) (ρ + d) := {
    backstep_le := hw.backstep_le.trans (le_add_of_nonneg_right g₀.backstep_nonnegative)
    width := by
      obtain ⟨c, hc, hrate, hwidth⟩ := hw.width
      exact ⟨c, hc, hrate, fun i => (hwidth i).trans (le_add_of_nonneg_right g₀.backstep_nonnegative)⟩
    shift_le := add_le_add hw.shift_le le_rfl
    ordinary_start := fun i => by rw [he]; exact hw.ordinary_start i
    path_start := fun i => by rw [he]; exact hw.path_start i
    room_start := fun i sign j => by rw [he]; exact hw.room_start i sign j
    narrowing_start := fun i => by rw [he]; exact hw.narrowing_start i
    growth_start := fun i => by rw [he]; exact hw.growth_start i
    ready := fun i => by rw [he]; exact hw.ready i
    regular := fun i => by rw [he]; exact hw.regular i
    frontier_clean := fun i => by rw [he]; exact hw.frontier_clean i }
  obtain ⟨M⟩ := exists_coupledShiftCopy Q hw'
  obtain ⟨L⟩ := coupledLeftColumns_of_shiftCopy hw' M
  exact ⟨_, M.family, M.evaluation, M.coupled, M.control, M.proxies, M.growth, L, M.path, M.prelim,
    M.upgrade_back⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_shifted_columns
