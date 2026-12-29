import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceEvaluation
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ChildOldJoinErrors
import Hilbert16.Separation.ControlledProxyFamilyPackage
import Hilbert16.Separation.Pending.ProxyCutFrontierCommon
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Hilbert16.Separation.Pending.UniformShiftWindow
import Hilbert16.Separation.ShiftedColumnsPackage
/-!
# Moved left columns of a uniform prefix family

A copy of the family on the same paths, at later working anchors and a larger backstep, with its
coupling, control, proxies, growth and safe left columns over `ℕ`; preliminary decay of the original
family transfers to the copy, and an upgrade of the copy returns to the original coupling.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Moved left columns of a uniform prefix family at a positive depth.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1336–1427. -/
theorem exists_uniform_moved_columns {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (hp : 0 < p.val) :
    ∃ (R₁ : PacketRequest m n k b) (A : ControlledPacketTests F b R₁ ℕ)
      (E : ∀ q, PacketEvaluation C (A.test q)) (G : CoupledFamily A E p ell)
      (_ : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
      (growth : CoupledProxyGrowth G B) (_ : CoupledLeftColumns G B growth),
      (∀ q, (A.test q).path = (P.source.family.test q).path) ∧
      ((∀ B' : CoupledProxyFamily P.coupling.coupled, PreliminaryCoupledDecay P.coupling.coupled B') →
        PreliminaryCoupledDecay G B) ∧
      (PrecedingTransitionUpgrade G B → ∃ B' : CoupledProxyFamily P.coupling.coupled,
        ProxyNarrowingControls B' ∧
        (∃ K T : ℝ, ∀ q,
          (B'.narrowing q).geometry.commonStart ≤ max ((P.source.family.test q).workingAnchor + K) T) ∧
        Nonempty (PrecedingTransitionUpgrade P.coupling.coupled B')) := by
  obtain ⟨S⟩ := Packages.separation_source_envelope_proof P.coupling.coupled P.coupling.control
  obtain ⟨B₀, hB₀, hK₀⟩ := exists_controlled_coupled_proxy_family P.coupling.coupled P.coupling.control S
  have hK : ∃ K T : ℝ, ∀ q,
      (B₀.narrowing q).geometry.commonStart ≤ max ((P.source.family.test q).workingAnchor + K) T :=
    hK₀ hp
  obtain ⟨_, ⟨g₀⟩⟩ := coupled_growth_propagation_proof P.coupling.coupled P.coupling.control B₀
  obtain ⟨Bk, ρ, hw⟩ := exists_uniform_shift_window P B₀ g₀ hK
  obtain ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, hpath, hprelim, hupgrade⟩ :=
    exists_shifted_columns P.coupling.control hw
  refine ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, hpath, ?_, ?_⟩
  · intro hdecay
    exact hprelim (hdecay B₀)
  · intro hup
    exact ⟨B₀, hB₀, hK, hupgrade hup⟩

end Hilbert16.Separation
