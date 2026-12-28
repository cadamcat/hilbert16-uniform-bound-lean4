import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# The collar choice of one finite child transition

The later state of the finite transition to the child `a` on the same path:
Taylor order two, so that its backgrounds are comparable with those of the
earlier children's selected collars; a level-`p` collar parameter at most half
of every earlier child's selected collar parameter and small enough that every
finite multiplier `exp ((a - c) Re Z_p)` is absorbed by half of the earlier
child's precision; and a level-`p` transition with budget larger than `a` on
both sides, whose later truncation children carry requested band labels, so
that their raw growth is bounded.
Source: 03-separation.tex:91–112,1065–1102.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The requested properties of the later state of a finite child transition.
Source: 03-separation.tex:1080–1094 (a small collar parameter absorbs the finite
earlier multipliers, the collar lies beyond every earlier child's selected join,
a transition budget larger than `a`; 1094–1099, finitely many included later
exponents, each with its requested label); 1076 (the selected child on both sides,
with zero insertion if necessary, with its requested label); 91–112 (requests may
raise the Taylor order and add labels); 02-flags.tex:735–760 (finite jet agreement
preserves good collars). -/
structure ChildCollarChoice {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (h : V.History) : Prop where
  taylor : 2 ≤ (V.state h).request.taylorOrder
  epsilon_earlier : ∀ c (hc : c ∈ earlierChildSet C p ell a),
    2 * ((V.state h).family.test ()).geometry.epsilon p ≤
      (earlier c hc).selected.geometry.epsilon p
  epsilon_absorb : ∀ c (hc : c ∈ earlierChildSet C p ell a),
    4 * (a - c) * ((V.state h).family.test ()).geometry.epsilon p ≤ (earlier c hc).precision
  transition : ∀ sign, ∃ budget, a < budget ∧
    (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) ∈
      (V.state h).request.transitions ∧
    ∀ c ∈ C.tree.children sign p (prefixCoefficients ell p), a < c → c < max 0 budget + 1 →
      (sign, PacketLabel.child p (prefixCoefficients ell p) c) ∈ (V.state h).request.labels
  selected : ∀ sign,
    (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈ (V.state h).request.labels

end Hilbert16.Separation
