import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
/-!
# The child request at the request level

`childRequest G a ε hε` reads only `G.request`; along a uniform prefix family all members share
one request, hence one child request.
Source: 03-separation.tex:91–112,1065–1111.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

open scoped Classical in
/-- The child request at the request level: `childRequest` with the parent request `R` in place of
the prefix's request (it reads nothing else of the prefix).
Source: 03-separation.tex:91–112, 1065–1111. -/
def childRequestAt (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (p : Fin m)
    (ell : Space m) (a ε : ℝ) (hε : 0 < ε) : PacketRequest m n k b where
  labels := R.labels ∪
    ({(true, PacketLabel.child p (prefixCoefficients ell p) a),
      (false, PacketLabel.child p (prefixCoefficients ell p) a)} ∪
      (laterChildLabels C p ell a true ∪ laterChildLabels C p ell a false))
  retainedJoins := insert p R.retainedJoins
  domainUses := R.domainUses
  minimumSideWeight := max R.minimumSideWeight
    (max (Hilbert16.RootTargets.leadingSideWeight F) (2 + ∑ j, |Function.update ell p a j|))
  minimumSideWeight_positive := lt_max_of_lt_left R.minimumSideWeight_positive
  maximumJoinEpsilon := fun j =>
    if j = p then min (R.maximumJoinEpsilon p) ε else R.maximumJoinEpsilon j
  maximumJoinEpsilon_positive := fun j => by
    split_ifs
    · exact lt_min (R.maximumJoinEpsilon_positive p) hε
    · exact R.maximumJoinEpsilon_positive j
  derivatives := R.derivatives
  derivatives_sublist := R.derivatives_sublist
  transitions := R.transitions ++
    [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
      ⟨false, p, prefixCoefficients ell p, childBudget a⟩]
  normalizations := R.normalizations ∪
    (Finset.univ.filter (fun j : Fin m => j ≤ p)).image (childNormalization p a)
  jetOrder := R.jetOrder
  taylorOrder := max R.taylorOrder 2
  backstep := R.backstep
  backstep_positive := R.backstep_positive
  angularBufferPowers := R.angularBufferPowers
  safeIntervalLength := R.safeIntervalLength
  safeIntervalLength_positive := R.safeIntervalLength_positive
  collarWindowConstant := max R.collarWindowConstant 2
  collarWindowConstant_positive := lt_max_of_lt_right two_pos
  ordinary := R.ordinary
  ordinaryDomainRequirements := R.ordinaryDomainRequirements

theorem childRequest_eq_childRequestAt {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a ε : ℝ) (hε : 0 < ε) :
    childRequest G a ε hε = childRequestAt C G.request p ell a ε hε := rfl

end Hilbert16.Separation
