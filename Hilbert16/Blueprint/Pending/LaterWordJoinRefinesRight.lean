import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Refinement into joins retaining old derivative words -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/- Source: 03-separation.tex:106–112; 04-calculus.tex:101–109.
Copy laterRequestJoin_refines_right, replacing the derivative reflexivity
by inclusion into the right side of the union. Other fields are unchanged. -/
theorem laterWordRequestJoin_refines_right {m n k : ℕ} {b : Space n}
    (Q S' : PacketRequest m n k b) : S'.Refines (laterWordRequestJoin Q S') := by
  rcases laterRequestJoin_refines_right Q S' with
    ⟨hlabels, hjoins, _, hdomain, hweight, hepsilon, htransitions,
      hnormalizations, hjet, htaylor, hbackstep, hsmaller, hlarger, hreq⟩
  refine ⟨hlabels, hjoins, ?_, hdomain, hweight, hepsilon, htransitions,
    hnormalizations, hjet, htaylor, hbackstep, hsmaller, hlarger, hreq⟩
  exact Finset.subset_union_right

end Hilbert16.Blueprint
