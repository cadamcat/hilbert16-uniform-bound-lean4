import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.ActualRequest
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar11
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
import Hilbert16.PackageProofs.FiniteChildIsolation.RealIdentity
import Hilbert16.PackageProofs.FiniteChildIsolation.RecordAssembly
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
/-!
# The finite transition on one actual continuation

The same child continuation supplies its native coupled prefix, scalar
isolation estimate, earlier-collar placement and real-ray identity.
A common threshold assembles these into the finite transition record.
Source: 03-separation.tex:1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Assemble the finite transition on the chosen continuation.
Source: 03-separation.tex:1065–1116. -/
theorem separation_finite_child_isolation_proof {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) :
    Nonempty (ChildIsolation G a earlier hp) := by
  obtain ⟨ε, hε, hchoice, hpath, _hanchor, hlifts, _hjoins⟩ :=
    exists_child_collar_history G a earlier hp
  let R' := childRequest G a ε hε
  let hr := childRequest_extension G a ε hε
  obtain ⟨next, hnext⟩ := exists_child_next_prefix G a earlier hp ε hε hchoice
  have hpath' : SamePacketPath G.test next.test := by
    change SamePacketPath G.test ((V.state next.history).family.test ())
    rw [hnext]
    exact hpath
  have hlifts' : (next.evaluation ()).lift = (G.evaluation ()).lift := by
    change ((V.state next.history).evaluation ()).lift = (G.evaluation ()).lift
    rw [hnext]
    exact hlifts
  have hchoice' : ChildCollarChoice G a earlier next.history := by
    rw [hnext]
    exact hchoice
  obtain ⟨evaluation, constant, precision, hconstant, hprecision, hisolation⟩ :=
    exists_child_isolation_estimate hp G a earlier next.history hpath' hlifts' hchoice'
      next.control.zeroth
  exact childIsolation_of_parts G a earlier hp R' hr (childRequest_heldDemandsKept G a ε hε hp) next hnext
    (child_real_identity G a hp next hpath' hlifts') evaluation constant precision
    hconstant hprecision hisolation
    (eventually_isolationCollar_in_domains hp G a earlier next.history hchoice')
    (fun c hc => IsolationEstimate.earlier_collar_eventually G (earlier c hc) next.history hpath'
      hchoice'.taylor (hchoice'.epsilon_earlier c hc))

end Hilbert16.PackageProofs.FiniteChildIsolation
