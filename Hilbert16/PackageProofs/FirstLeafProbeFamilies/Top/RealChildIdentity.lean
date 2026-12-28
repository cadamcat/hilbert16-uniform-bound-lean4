import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.RealIdentity
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.RealChildGeometry
/-!
# The selected child multiplier on the real ray

The same physical path and lifts identify the raw prefix. The selected
coordinate adds exactly one term to the first band's normalization.
Source: 03-separation.tex:104–112,1104–1111.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint RealChildIdentity
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem probe_child_real_identity {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (hp : p.val + 1 < m)
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (hpath : SamePacketPath G.test next.test)
    (hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift) :
    ∀ sign (u : ℝ), (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign ⟨p.val + 1, hp⟩ →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u *
        Complex.exp ((a : ℂ) * (G.test.geometry.determination sign C.firstBand).scale p u) :=
  Hilbert16.PackageProofs.FiniteChildIsolation.child_real_identity G a hp next hpath hlifts

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
