import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedStep
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainState
import Hilbert16.Retest.PrefixSupport
/-!
# A controlled successor in the finite selected chain

The actual finite earlier collection and scalar successor construct a new
state while retaining the matching isolation on the old state.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every nonterminal state extends with its actual isolation attached. -/
theorem leaf_selected_chain_successor (ν : Hilbert16.Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (p : Fin m) (hp : p.val + 1 < m)
    (X : LeafSelectedChainState D ν p) :
    ∃ Y, LeafSelectedChainLink p hp X Y := by
  rcases X with ⟨R, S, G, Q, P, offset, exact₀, floor₀, certified, phase₀, history₀,
    control₀, joins, items, clock, anchor, window⟩
  obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins,
      hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hitems, hconstant, hfar, hP, hloss, isolations⟩ :=
    leaf_native_selected_step_with_isolations ν first p hp S certified Q P exact₀
      history₀ control₀ joins items clock offset anchor window
  have nextJoins : ∀ j ∈ R'.retainedJoins, j < (⟨p.val + 1, hp⟩ : Fin m) := by
    intro j hj
    rw [hjoins] at hj
    have hnext : p < (⟨p.val + 1, hp⟩ : Fin m) := Nat.lt_succ_self _
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hnext
    · exact (joins j hj).trans hnext
  let Y : LeafSelectedChainState D ν ⟨p.val + 1, hp⟩ :=
    ⟨R', S', G', Q', P', offset + shift, hexact, hfloor, hcert, hphase,
      (fun q => (hP q).1), (fun q => (hP q).2.1), nextJoins, hitems, hclock,
      hoffset, Q'.collar_window (Nat.succ_pos _)⟩
  refine ⟨Y, ε, hε, shift, hshift, href, hext, hjoins, hrel, hexpr, hphase,
    hgrowth, rfl, hconstant, hfar, (fun q => (hP q).2.2), hloss, isolations⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
