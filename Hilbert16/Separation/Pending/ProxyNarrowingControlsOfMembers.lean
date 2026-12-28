import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ProxyNarrowingControls
/-!
# Common narrowing controls from member controls

If every narrowing of a proxy family keeps its member's geometry controls up to one raw error, one
constant and one buffer power, the narrowings have common controls: the members' geometry errors have
one modulus (`geometry_error_bound`) and their polylogarithmic powers one bound (`polylog_bound`).
Source: 03-separation.tex:321–433,1336–1427 (1358–1360).
-/

noncomputable section

namespace Hilbert16.Separation

open Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Member controls with one raw error, one constant and one buffer power give common narrowing
controls. Source: 03-separation.tex:321–433,1336–1427. -/
theorem proxyNarrowingControls_of_members {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (rawError : VanishingModulus)
    (K : ℝ) (Nb : ℕ) (h : ∀ i, NarrowingControlledBy (B.narrowing i) rawError K Nb) :
    ProxyNarrowingControls B := by
  let e : VanishingModulus :=
    { value := fun u => A.geometry_error.value u + rawError.value u
      nonnegative := fun u =>
        add_nonneg (A.geometry_error.nonnegative u) (rawError.nonnegative u)
      tends_zero := by
        simpa only [add_zero] using A.geometry_error.tends_zero.add rawError.tends_zero }
  refine ⟨e, K, Q.polylogPower, Nb, fun i => ⟨?_, (h i).2.1, ?_, (h i).2.2.2⟩⟩
  · intro u hu
    exact ((h i).1 u).trans (add_le_add_left (A.geometry_error_bound i u hu) _)
  · exact (h i).2.2.1.trans (Q.polylog_bound i)

end Hilbert16.Separation
