import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.FamilyFirstBandUniform
import Hilbert16.Separation.Pending.RootFamilyCoupling
import Hilbert16.Separation.Pending.UniformCouplingOfExact
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# The family-level first-band coupling along an exact controlled family

Along a controlled family of selected histories whose states are exactly its members, at a
request refining the first-band request and without joins, the first-band coupling with
coefficients `ell` exists at family level over `ℕ`, with its quantitative control, and the
members' first-band prefixes are its restrictions.
Source: 03-separation.tex:270–294,1211–1224,1288–1299,1335–1354.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Assembly: the request facts as in Pending/FirstLeafRoot.lean (from `hroot`), then
`exists_family_first_band_uniform` (raised uniform data), `exists_root_family_coupling` (coupling and
control over ℕ) and `exists_uniform_coupling_of_exact` (members are restrictions). -/
/-- The family-level first-band coupling with coefficients `ell` along an exact controlled family
at a refinement of the first-band request without joins.
Source: 03-separation.tex:270–294,1211–1224,1288–1299,1335–1354. -/
theorem exists_uniform_root_coupling {D : PacketData C} {R R'' : PacketRequest m n k b}
    {ell : Space m} (hroot : (firstLeafRootRequest F R ell).Refines R'')
    (hjoins : R''.retainedJoins = ∅) (S₁ : ControlledHistoryFamily D R'') (exact : S₁.Exact)
    (hclock : ∃ t ∈ S₁.family.threshold.comparisons,
      t.1 = RateExpression.sinceAnchor)
    (hoffset : ∃ M : ℝ, ∀ q,
      (S₁.family.test q).workingAnchor ≤ (S₁.family.test q).path.anchor + M) :
    Nonempty (UniformCoupling S₁ C.firstBand ell) := by
  rcases hroot with ⟨hlabels, _, hderivs, _, hweight, _, _, _, hjet, _, _, _, _⟩
  have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R''.labels :=
    fun sign => hlabels (Finset.mem_union_right _ (Hilbert16.RootTargets.rootLabels_mem m sign))
  have hzeroth : [] ∈ R''.derivatives :=
    hderivs (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_zeroth (n + k)))
  have hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R''.derivatives :=
    fun slot => hderivs
      (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_first (n + k) slot))
  have hleading : Hilbert16.RootTargets.leadingSideWeight F ≤ R''.minimumSideWeight := by
    exact (le_max_left _ _).trans (le_max_right _ _) |>.trans hweight
  have hell : 2 + ∑ j : Fin m, |ell j| ≤ R''.minimumSideWeight := by
    exact (le_max_right _ _).trans (le_max_right _ _) |>.trans hweight
  have hjetorder : 2 ≤ R''.jetOrder := (le_max_right _ _).trans hjet
  obtain ⟨B', ⟨U⟩⟩ := exists_family_first_band_uniform S₁ hlabel hzeroth hfirst hleading hjetorder
    hclock hoffset
  obtain ⟨G, -, ⟨Q⟩⟩ := exists_root_family_coupling (ell := ell) S₁ B' U hell
  obtain ⟨P, -⟩ := exists_uniform_coupling_of_exact S₁ exact G Q (by
    intro j hj
    rw [hjoins] at hj
    simp at hj)
  exact ⟨P⟩

end Hilbert16.Separation
