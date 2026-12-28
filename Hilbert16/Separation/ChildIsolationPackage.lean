import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.Pending.ChildCoupledPrefix
import Hilbert16.Separation.Pending.ChildIsolationAssembly
import Hilbert16.Separation.Pending.ChildIsolationEstimate
import Hilbert16.Separation.Pending.ChildRealIdentity
import Hilbert16.Separation.Pending.EarlierCollarPlacement
/-!
The finite child isolation from the later coupled prefix, the isolation
estimate on its collar and the placement of that collar beyond the earlier
children's selected collars.
Source: 03-separation.tex:1065–1116.
-/

open Filter Hilbert16.Separation

namespace Hilbert16.Blueprint.Packages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Request a later state with a small vertical collar, couple to the child on
it, and estimate the isolation formula on that collar.
Source: 03-separation.tex:1065–1116. -/
theorem separation_finite_child_isolation_proof {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (earlier : EarlierChildrenUpgraded G a) (hp : p.val + 1 < m) :
    Nonempty (ChildIsolation G a earlier hp) := by
  obtain ⟨R', hr, words, next, hnext, hchoice⟩ := exists_child_coupled_prefix G a earlier hp
  have hpath : SamePacketPath G.test ((V.state next.history).family.test ()) := by
    rw [hnext]
    exact V.same_path G.history R' hr words
  have hlifts : ((V.state next.history).evaluation ()).lift = (G.evaluation ()).lift := by
    rw [hnext]
    exact V.lifts G.history R' hr words
  obtain ⟨evaluation, constant, precision, hconstant, hprecision, hisolation⟩ :=
    exists_child_isolation_estimate hp G a earlier next.history hpath hlifts hchoice
      next.control.zeroth
  exact childIsolation_of_parts G a earlier hp R' hr words next hnext
    (child_real_identity G a hp next hpath hlifts) evaluation constant
    precision hconstant hprecision hisolation
    (fun c hc => earlier_collar_eventually G (earlier c hc) next.history hpath hchoice.taylor
      (hchoice.epsilon_earlier c hc))

end Hilbert16.Blueprint.Packages
