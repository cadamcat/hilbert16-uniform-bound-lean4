import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberShiftCopy
import Hilbert16.Separation.ControlledProxyFamilyPackage
import Hilbert16.Separation.Pending.ShiftCopyColumns
import Hilbert16.Separation.Pending.UniformMovedColumns
import Hilbert16.Separation.Pending.UniformShiftWindow
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.AnalyticDepth
/-! # Moved left columns with their constants displayed

The shifted columns of a coupled family (as `exists_shifted_columns`) and the moved left columns of a uniform prefix
family (as `exists_uniform_moved_columns`), with the source precision, the angle bounds of the control, the comparison
of the proxies, the angles and the common starts of the members kept, and an upgrade back of the same precision onto
one proxy family of the coupling with bounded starts. Source: `03-separation.tex:106–112,443–499,799–817,1243–1256`. -/

set_option autoImplicit false

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Moved left columns of a coupled family at an admissible common shift and backstep.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1380–1392. -/
theorem exists_shifted_columns_explicit {G : CoupledFamily A E p ell} {B₀ : CoupledProxyFamily G}
    {g₀ : CoupledProxyGrowth G B₀} {Bk ρ : ℝ} (Q : CoupledQuantitativeControl G)
    (hw : CoupledShiftWindow G B₀ g₀ Bk ρ) :
    ∃ (R₁ : PacketRequest m n k b) (A₁ : ControlledPacketTests F b R₁ ι)
      (E₁ : ∀ q, PacketEvaluation C (A₁.test q)) (G₁ : CoupledFamily A₁ E₁ p ell)
      (Q₁ : CoupledQuantitativeControl G₁) (B₁ : CoupledProxyFamily G₁)
      (growth : CoupledProxyGrowth G₁ B₁) (_ : CoupledLeftColumns G₁ B₁ growth),
      (∀ q, (A₁.test q).path = (A.test q).path) ∧
      (PreliminaryCoupledDecay G B₀ → PreliminaryCoupledDecay G₁ B₁) ∧
      G₁.sourcePrecision = G.sourcePrecision ∧ Q₁.epsilon = Q.epsilon ∧ B₁.comparison = B₀.comparison ∧
      (∀ q j, (A₁.test q).geometry.epsilon j = (A.test q).geometry.epsilon j) ∧
      (∀ q, (A₁.test q).geometry.commonStart = (A.test q).geometry.commonStart) ∧
      ∀ upg : PrecedingTransitionUpgrade G₁ B₁, ∃ U : PrecedingTransitionUpgrade G B₀, U.precision = upg.precision := by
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
  obtain ⟨M, hsp, heps, hcomp, hgeps, hgcs, hback⟩ := exists_coupledShiftCopy_explicit Q hw'
  obtain ⟨L⟩ := coupledLeftColumns_of_shiftCopy hw' M
  exact ⟨_, M.family, M.evaluation, M.coupled, M.control, M.proxies, M.growth, L, M.path, M.prelim,
    hsp, heps, hcomp, hgeps, hgcs, hback⟩

/-- Moved left columns of a uniform prefix family at a positive depth, with the constants kept and an upgrade back of
the same precision onto one proxy family of the coupling whose starts lie within one allowance of the anchors. -/
theorem exists_uniform_moved_columns_explicit {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (hp : 0 < p.val) :
    ∃ (R₁ : PacketRequest m n k b) (A₁ : ControlledPacketTests F b R₁ ℕ)
      (E₁ : ∀ q, PacketEvaluation C (A₁.test q)) (G₁ : CoupledFamily A₁ E₁ p ell)
      (Q₁ : CoupledQuantitativeControl G₁) (B₁ : CoupledProxyFamily G₁)
      (growth : CoupledProxyGrowth G₁ B₁) (_ : CoupledLeftColumns G₁ B₁ growth)
      (B₀ : CoupledProxyFamily P.coupling.coupled),
      ProxyNarrowingControls B₀ ∧
      (∃ K T : ℝ, ∀ q,
        (B₀.narrowing q).geometry.commonStart ≤ max ((P.source.family.test q).workingAnchor + K) T) ∧
      (∀ q, (A₁.test q).path = (P.source.family.test q).path) ∧
      ((∀ B' : CoupledProxyFamily P.coupling.coupled, PreliminaryCoupledDecay P.coupling.coupled B') →
        PreliminaryCoupledDecay G₁ B₁) ∧
      G₁.sourcePrecision = P.coupling.coupled.sourcePrecision ∧ Q₁.epsilon = P.coupling.control.epsilon ∧
      B₁.comparison = B₀.comparison ∧
      (∀ q j, (A₁.test q).geometry.epsilon j = (P.source.family.test q).geometry.epsilon j) ∧
      (∀ q, (A₁.test q).geometry.commonStart = (P.source.family.test q).geometry.commonStart) ∧
      ∀ upg : PrecedingTransitionUpgrade G₁ B₁,
        ∃ U : PrecedingTransitionUpgrade P.coupling.coupled B₀, U.precision = upg.precision := by
  obtain ⟨S⟩ := Packages.separation_source_envelope_proof P.coupling.coupled P.coupling.control
  obtain ⟨B₀, hB₀, hK₀⟩ := exists_controlled_coupled_proxy_family P.coupling.coupled P.coupling.control S
  have hK : ∃ K T : ℝ, ∀ q,
      (B₀.narrowing q).geometry.commonStart ≤ max ((P.source.family.test q).workingAnchor + K) T :=
    hK₀ hp
  obtain ⟨_, ⟨g₀⟩⟩ := coupled_growth_propagation_proof P.coupling.coupled P.coupling.control B₀
  obtain ⟨Bk, ρ, hw⟩ := exists_uniform_shift_window P B₀ g₀ hK
  obtain ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, hpath, hprelim, hsp, heps, hcomp, hgeps, hgcs, hupgrade⟩ :=
    exists_shifted_columns_explicit P.coupling.control hw
  exact ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, B₀, hB₀, hK, hpath, fun hdecay => hprelim (hdecay B₀),
    hsp, heps, hcomp, hgeps, hgcs, hupgrade⟩

#print axioms exists_shifted_columns_explicit
#print axioms exists_uniform_moved_columns_explicit

end Hilbert16.CleanRoom
