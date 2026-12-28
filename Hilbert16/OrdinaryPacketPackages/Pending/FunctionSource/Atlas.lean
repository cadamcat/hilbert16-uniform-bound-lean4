import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Tree
import Hilbert16.Retest.FormalArray
/-! # Ordinary function atlases on retained raw representatives -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Keep the original raw representatives and cut their domains to the
holomorphic ordinary domain. -/
def Input.raw (A : Input n b) (P : RealPacketField Tag F n b) (sign : Bool)
    (α : PacketLabel m) : LiftedFunction Tag (n + k) where
  Representative := (P.core.raw sign α).Representative
  tag := (P.core.raw sign α).tag
  domain := fun r => (P.core.raw sign α).domain r ∩ A.liftedDomain k
  domain_open := fun r => ((P.core.raw sign α).domain_open r).inter A.liftedDomain_open
  value := fun _ => A.rawValue k α
  smooth := fun _ => A.rawValue_smooth α |>.mono inter_subset_right
  overlap := fun _ _ _ _ _ => rfl

/-- The central representatives store the original central determinations. -/
def Input.central (A : Input n b) (P : RealPacketField Tag F n b) :
    LiftedFunction Tag (n + k) where
  Representative := P.core.central.Representative
  tag := P.core.central.tag
  domain := fun r => P.core.central.domain r ∩ A.liftedDomain k
  domain_open := fun r => (P.core.central.domain_open r).inter A.liftedDomain_open
  value := fun _ => A.liftedValue k
  smooth := fun _ => A.liftedValue_smooth |>.mono inter_subset_right
  overlap := fun _ _ _ _ _ => rfl

/-- The function atlas copies all original raw and central determinations.
Source: 04-calculus.tex:95–109,210–241,623–652. -/
def Input.atlas (A : Input n b) (P : RealPacketField Tag F n b) :
    PacketAtlas Tag F n b where
  tree := A.tree m
  raw := A.raw P
  raw_independent := by
    intro sign α r x y _ _ hord _
    have h : (fun j => x (Fin.castAdd k j)) = (fun j => y (Fin.castAdd k j)) := funext hord
    classical
    simp only [Input.raw, Input.rawValue, Input.liftedValue, h]
  central := A.central P
  central_holomorphic := fun _ => A.liftedValue_analytic.mono inter_subset_right
  root_coverage := by
    intro sign r x hx
    exact (P.core.root_coverage sign r x hx.1).map fun s =>
      ⟨s.representative, ⟨s.contains, hx.2⟩, s.same_lift⟩
  root_identity := by
    intro sign lift x r s
    change A.rawValue k (PacketLabel.root m) x = A.liftedValue k x
    exact A.rawValue_root x
  coefficient := A.terminalCoefficient
  terminal_identity := fun _ _ _ _ _ _ => rfl
  absent_raw := by
    intro sign j α a ha r x _
    exact A.rawValue_child j α a (by simpa only [Input.tree, Set.mem_singleton_iff] using ha) x

end Hilbert16.OrdinaryPacketPackages.FunctionSource
