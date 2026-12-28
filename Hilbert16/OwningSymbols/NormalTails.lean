import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.PrefixLabels
/-!
# Normal tail atlases

A tail atlas under the prefix `π` of band `p` is normal when its children leave
the prefix path only through the prefix itself: before band `p` the only child
on the path is the prefix coordinate, and no child leaves the path. Then every
reachable prefix of length at least `p` lies under `π`, so the raw product
fibers of two normal atlases at the product root consist of the pair of roots.
Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The first coordinates of the label agree with the prefix, as far as both go. -/
def OnPrefixPath (p : Fin m) (π : Space p.val) (α : PacketLabel m) : Prop :=
  ∀ (l : Fin α.1.val) (h : l.val < p.val), α.2 l = π ⟨l.val, h⟩

/-- A normal tail atlas under the prefix `π` of band `p`. -/
def NormalAtlas (p : Fin m) (π : Space p.val) (V : PacketAtlas Tag F n b) : Prop :=
  (∀ sign (j : Fin m) (α : Space j.val) a, a ∈ V.tree.children sign j α →
    OnPrefixPath p π (PacketLabel.child j α a)) ∧
  ∀ sign (j : Fin m) (h : j.val < p.val) (α : Space j.val),
    OnPrefixPath p π ⟨j.castSucc, α⟩ → π ⟨j.val, h⟩ ∈ V.tree.children sign j α

end Hilbert16.OwningSymbols
